# /// script
# requires-python = ">=3.12"
# dependencies = [
#   "numpy>=1.26.0",
#   "pillow>=11.0.0",
#   "shapely>=2.0.0",
#   "contourpy>=1.2.0",
#   "fonttools>=4.69.1",
# ]
#
# [tool.orcaslicer.plugin]
# name = "Orca Stencil Studio"
# version = "3.0.0"
# description = "Multi-AI 3D Stencil, Banksy Multi-Layer, Cookie Cutter + Embosser 2-in-1, Curved Mug Stencil, 3D Fabric Stamp & Planner Studio for OrcaSlicer 2.5+"
# author = "SevenLabs 3D (@sevenlabs3d)"
# ///
# -*- coding: utf-8 -*-
"""
Orca Stencil Studio v3.0.0 (by SevenLabs 3D)
100% Offline: numpy + shapely + contourpy + fonttools
- 3 Studio Product Modes:
  1. Classic Stencil (0.9mm Flexible Spray Pro, Coffee/Latte, 1.8mm Decoupage Texture Paste)
  2. 3D Block-Print & Fabric Stamp (Auto X-Mirror, Contour-Cut Base, Snap-Fit Knob/Bar Handle, Keyed Registration Jig)
  3. Bullet Journal & Pen-Trace Drawing Cards (0.7mm Ultrathin, Pen-Calibrated Slots, 6 Planner Templates, Optional Discbound Punch)
- Installed System Fonts Scanner + Custom .TTF/.OTF Upload + 4 Built-in Vector Fonts
- Hardware-Accelerated WebGL 3D Studio Preview + Retina Vector SVG 2D Mockups (T-Shirt, Dotted Notebook, Concrete, Coffee, Wood)
- Printer-Preserving Multi-Object .3MF, Binary .STL, and Vector .SVG Export (0 open edges)
"""
from __future__ import annotations

import base64
import copy  # noqa: F401
import encodings.cp437  # noqa: F401
import io
import json
import math
import os
import pathlib
import re
import struct
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
import xml.etree.ElementTree  # noqa: F401
import zipfile
import zlib
from typing import Any, Dict, List, Optional, Tuple

from PIL import Image, ImageOps

import numpy as np
import numpy.ma  # noqa: F401
import contourpy as _contourpy
from shapely import constrained_delaunay_triangles as _shp_cdt
from shapely.affinity import rotate as _shp_rotate, scale as _shp_scale, translate as _shp_translate
from shapely.geometry import (
    GeometryCollection as _ShpGC,
    LineString as _ShpLineString,
    MultiLineString as _ShpMultiLine,
    MultiPolygon as _ShpMultiPolygon,
    Point as _ShpPoint,
    Polygon as _ShpPolygon,
    box as _shp_box,
)
from shapely.ops import nearest_points as _shp_nearest_points, unary_union as _shp_unary_union

try:
    from fontTools.ttLib import TTFont as _TTFont
    from fontTools.pens.recordingPen import RecordingPen as _RecordingPen
except Exception:
    _TTFont = None
    _RecordingPen = None

try:
    import orca  # type: ignore
except Exception:
    orca = None

PLUGIN_ID = "orca_stencil_studio"
PLUGIN_NAME = "Orca Stencil Studio"
PLUGIN_VERSION = "3.0.0"
PLUGIN_AUTHOR = "SevenLabs 3D (@sevenlabs3d)"

# Vector Stroke Font (Full Latin Accents + Cedilla + Punctuation)
# ---------------------------------------------------------------------------
_STROKE_GLYPHS: Dict[str, List[List[Tuple[float, float]]]] = {
    "A": [[(0.05, 0.0), (0.5, 1.0), (0.95, 0.0)], [(0.22, 0.36), (0.78, 0.36)]],
    "B": [[(0.1, 0.0), (0.1, 1.0), (0.68, 1.0), (0.86, 0.88), (0.86, 0.62), (0.65, 0.52), (0.1, 0.52)],
          [(0.65, 0.52), (0.9, 0.40), (0.9, 0.14), (0.7, 0.0), (0.1, 0.0)]],
    "C": [[(0.9, 0.82), (0.72, 1.0), (0.32, 1.0), (0.1, 0.78), (0.1, 0.22), (0.32, 0.0), (0.72, 0.0), (0.9, 0.18)]],
    "D": [[(0.1, 0.0), (0.1, 1.0), (0.62, 1.0), (0.9, 0.75), (0.9, 0.25), (0.62, 0.0), (0.1, 0.0)]],
    "E": [[(0.88, 1.0), (0.12, 1.0), (0.12, 0.0), (0.88, 0.0)], [(0.12, 0.52), (0.72, 0.52)]],
    "F": [[(0.88, 1.0), (0.12, 1.0), (0.12, 0.0)], [(0.12, 0.52), (0.72, 0.52)]],
    "G": [[(0.9, 0.82), (0.72, 1.0), (0.32, 1.0), (0.1, 0.78), (0.1, 0.22), (0.32, 0.0), (0.75, 0.0), (0.9, 0.18), (0.9, 0.48), (0.55, 0.48)]],
    "H": [[(0.12, 0.0), (0.12, 1.0)], [(0.88, 0.0), (0.88, 1.0)], [(0.12, 0.52), (0.88, 0.52)]],
    "I": [[(0.25, 1.0), (0.75, 1.0)], [(0.5, 1.0), (0.5, 0.0)], [(0.25, 0.0), (0.75, 0.0)]],
    "J": [[(0.25, 1.0), (0.82, 1.0)], [(0.68, 1.0), (0.68, 0.22), (0.5, 0.0), (0.26, 0.0), (0.12, 0.18)]],
    "K": [[(0.12, 0.0), (0.12, 1.0)], [(0.88, 1.0), (0.14, 0.48), (0.88, 0.0)]],
    "L": [[(0.14, 1.0), (0.14, 0.0), (0.88, 0.0)]],
    "M": [[(0.06, 0.0), (0.06, 1.0), (0.5, 0.38), (0.94, 1.0), (0.94, 0.0)]],
    "N": [[(0.12, 0.0), (0.12, 1.0), (0.88, 0.0), (0.88, 1.0)]],
    "O": [[(0.32, 1.0), (0.68, 1.0), (0.9, 0.78), (0.9, 0.22), (0.68, 0.0), (0.32, 0.0), (0.1, 0.22), (0.1, 0.78), (0.32, 1.0)]],
    "P": [[(0.12, 0.0), (0.12, 1.0), (0.7, 1.0), (0.88, 0.84), (0.88, 0.62), (0.7, 0.48), (0.12, 0.48)]],
    "Q": [[(0.32, 1.0), (0.68, 1.0), (0.9, 0.78), (0.9, 0.22), (0.68, 0.0), (0.32, 0.0), (0.1, 0.22), (0.1, 0.78), (0.32, 1.0)], [(0.6, 0.24), (0.94, -0.04)]],
    "R": [[(0.12, 0.0), (0.12, 1.0), (0.7, 1.0), (0.88, 0.84), (0.88, 0.62), (0.7, 0.48), (0.12, 0.48)], [(0.55, 0.48), (0.88, 0.0)]],
    "S": [[(0.86, 0.84), (0.68, 1.0), (0.3, 1.0), (0.12, 0.84), (0.12, 0.66), (0.32, 0.54), (0.68, 0.46), (0.88, 0.34), (0.88, 0.16), (0.68, 0.0), (0.3, 0.0), (0.12, 0.16)]],
    "T": [[(0.08, 1.0), (0.92, 1.0)], [(0.5, 1.0), (0.5, 0.0)]],
    "U": [[(0.12, 1.0), (0.12, 0.24), (0.32, 0.0), (0.68, 0.0), (0.88, 0.24), (0.88, 1.0)]],
    "V": [[(0.08, 1.0), (0.5, 0.0), (0.92, 1.0)]],
    "W": [[(0.04, 1.0), (0.26, 0.0), (0.5, 0.62), (0.74, 0.0), (0.96, 1.0)]],
    "X": [[(0.1, 1.0), (0.9, 0.0)], [(0.9, 1.0), (0.1, 0.0)]],
    "Y": [[(0.08, 1.0), (0.5, 0.48), (0.92, 1.0)], [(0.5, 0.48), (0.5, 0.0)]],
    "Z": [[(0.1, 1.0), (0.9, 1.0), (0.1, 0.0), (0.9, 0.0)]],
    "0": [[(0.32, 1.0), (0.68, 1.0), (0.88, 0.78), (0.88, 0.22), (0.68, 0.0), (0.32, 0.0), (0.12, 0.22), (0.12, 0.78), (0.32, 1.0)]],
    "1": [[(0.28, 0.78), (0.52, 1.0), (0.52, 0.0)], [(0.24, 0.0), (0.8, 0.0)]],
    "2": [[(0.14, 0.78), (0.32, 1.0), (0.7, 1.0), (0.88, 0.82), (0.88, 0.62), (0.12, 0.0), (0.88, 0.0)]],
    "3": [[(0.14, 0.84), (0.32, 1.0), (0.7, 1.0), (0.88, 0.82), (0.88, 0.64), (0.68, 0.52), (0.42, 0.52)], [(0.68, 0.52), (0.88, 0.38), (0.88, 0.16), (0.7, 0.0), (0.32, 0.0), (0.14, 0.16)]],
    "4": [[(0.72, 0.0), (0.72, 1.0), (0.1, 0.34), (0.92, 0.34)]],
    "5": [[(0.84, 1.0), (0.18, 1.0), (0.14, 0.54), (0.66, 0.54), (0.88, 0.38), (0.88, 0.16), (0.68, 0.0), (0.28, 0.0), (0.12, 0.14)]],
    "6": [[(0.84, 0.86), (0.66, 1.0), (0.34, 1.0), (0.14, 0.76), (0.14, 0.2), (0.34, 0.0), (0.68, 0.0), (0.88, 0.18), (0.88, 0.42), (0.68, 0.56), (0.32, 0.56), (0.14, 0.42)]],
    "7": [[(0.12, 1.0), (0.88, 1.0), (0.38, 0.0)]],
    "8": [[(0.32, 0.52), (0.14, 0.68), (0.14, 0.84), (0.32, 1.0), (0.68, 1.0), (0.86, 0.84), (0.86, 0.68), (0.68, 0.52), (0.32, 0.52), (0.12, 0.36), (0.12, 0.16), (0.32, 0.0), (0.68, 0.0), (0.88, 0.16), (0.88, 0.36), (0.68, 0.52)]],
    "9": [[(0.16, 0.14), (0.34, 0.0), (0.66, 0.0), (0.86, 0.24), (0.86, 0.8), (0.66, 1.0), (0.32, 1.0), (0.12, 0.82), (0.12, 0.58), (0.32, 0.44), (0.68, 0.44), (0.86, 0.58)]],
    "!": [[(0.5, 1.0), (0.5, 0.32)], [(0.5, 0.08), (0.5, 0.0)]],
    ".": [[(0.5, 0.08), (0.5, 0.0)]],
    ",": [[(0.54, 0.14), (0.42, -0.06)]],
    "-": [[(0.2, 0.5), (0.8, 0.5)]],
    "&": [[(0.86, 0.0), (0.24, 0.62), (0.24, 0.86), (0.42, 1.0), (0.62, 1.0), (0.74, 0.86), (0.74, 0.72), (0.14, 0.32), (0.14, 0.12), (0.32, 0.0), (0.62, 0.0), (0.88, 0.32)]],
    "♥": [[(0.5, 0.08), (0.12, 0.48), (0.12, 0.78), (0.32, 0.94), (0.5, 0.74), (0.68, 0.94), (0.88, 0.78), (0.88, 0.48), (0.5, 0.08)]],
    "'": [[(0.5, 1.0), (0.44, 0.72)]],
    "+": [[(0.18, 0.5), (0.82, 0.5)], [(0.5, 0.18), (0.5, 0.82)]],
    "/": [[(0.18, 0.0), (0.82, 1.0)]],
    ":": [[(0.5, 0.72), (0.5, 0.66)], [(0.5, 0.16), (0.5, 0.10)]],
    "(": [[(0.68, 1.0), (0.38, 0.74), (0.38, 0.26), (0.68, 0.0)]],
    ")": [[(0.32, 1.0), (0.62, 0.74), (0.62, 0.26), (0.32, 0.0)]],
    "?": [[(0.16, 0.78), (0.34, 1.0), (0.72, 1.0), (0.86, 0.82), (0.86, 0.64), (0.5, 0.46), (0.5, 0.30)], [(0.5, 0.08), (0.5, 0.0)]],
    "#": [[(0.32, 0.0), (0.42, 1.0)], [(0.62, 0.0), (0.72, 1.0)], [(0.14, 0.68), (0.88, 0.68)], [(0.10, 0.32), (0.84, 0.32)]],
    "@": [[(0.84, 0.12), (0.66, 0.0), (0.32, 0.0), (0.12, 0.22), (0.12, 0.78), (0.32, 1.0), (0.72, 1.0), (0.88, 0.78), (0.88, 0.34), (0.72, 0.24), (0.64, 0.34), (0.64, 0.66), (0.42, 0.66), (0.34, 0.44), (0.46, 0.28), (0.64, 0.34)]],
}

# Military stencil cuts built into closed-counter letters when font_style == "military"
_MILITARY_GAPS: Dict[str, List[Tuple[float, float, float, float]]] = {
    "A": [(0.44, 0.24, 0.56, 0.48)],
    "B": [(0.22, 0.0, 0.34, 1.0)],
    "D": [(0.22, 0.0, 0.34, 1.0)],
    "O": [(0.44, -0.05, 0.56, 1.05)],
    "P": [(0.22, 0.42, 0.34, 1.05)],
    "Q": [(0.44, -0.05, 0.56, 1.05)],
    "R": [(0.22, 0.42, 0.34, 1.05)],
    "0": [(0.44, -0.05, 0.56, 1.05)],
    "4": [(0.58, 0.22, 0.70, 0.46)],
    "6": [(0.44, -0.05, 0.56, 0.62)],
    "8": [(0.44, -0.05, 0.56, 1.05)],
    "9": [(0.44, 0.38, 0.56, 1.05)],
}

_DIACRITIC_STROKES: Dict[str, List[List[Tuple[float, float]]]] = {
    "acute": [[(0.42, 1.24), (0.66, 1.42)]],
    "grave": [[(0.58, 1.24), (0.34, 1.42)]],
    "circumflex": [[(0.24, 1.24), (0.50, 1.42), (0.76, 1.24)]],
    "tilde": [[(0.20, 1.28), (0.37, 1.39), (0.63, 1.27), (0.80, 1.38)]],
    "umlaut": [[(0.32, 1.32)], [(0.68, 1.32)]],
    "ring": [[(0.50, 1.24), (0.61, 1.31), (0.58, 1.41), (0.42, 1.41), (0.39, 1.31), (0.50, 1.24)]],
    "cedilla": [[(0.52, 0.0), (0.60, -0.11), (0.44, -0.20), (0.32, -0.15)]],
}

_ACCENT_DECOMP: Dict[str, Tuple[str, str]] = {
    "Á": ("A", "acute"), "À": ("A", "grave"), "Â": ("A", "circumflex"), "Ã": ("A", "tilde"), "Ä": ("A", "umlaut"), "Å": ("A", "ring"),
    "É": ("E", "acute"), "È": ("E", "grave"), "Ê": ("E", "circumflex"), "Ë": ("E", "umlaut"),
    "Í": ("I", "acute"), "Ì": ("I", "grave"), "Î": ("I", "circumflex"), "Ï": ("I", "umlaut"),
    "Ó": ("O", "acute"), "Ò": ("O", "grave"), "Ô": ("O", "circumflex"), "Õ": ("O", "tilde"), "Ö": ("O", "umlaut"),
    "Ú": ("U", "acute"), "Ù": ("U", "grave"), "Û": ("U", "circumflex"), "Ü": ("U", "umlaut"),
    "Ý": ("Y", "acute"), "Ÿ": ("Y", "umlaut"),
    "Ñ": ("N", "tilde"), "Ç": ("C", "cedilla"),
}


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------
def _iter_polys(geom: Any) -> List[_ShpPolygon]:
    if geom is None or geom.is_empty:
        return []
    gt = geom.geom_type
    if gt == "Polygon":
        return [geom]
    if gt in ("MultiPolygon", "GeometryCollection"):
        out: List[_ShpPolygon] = []
        for g in geom.geoms:
            out.extend(_iter_polys(g))
        return out
    return []


def _rounded_rect(x0: float, y0: float, x1: float, y1: float, r: float = 3.0) -> _ShpPolygon:
    r = max(0.0, min(r, (x1 - x0) * 0.45, (y1 - y0) * 0.45))
    if r < 0.05:
        return _shp_box(x0, y0, x1, y1)
    return _shp_box(x0 + r, y0 + r, x1 - r, y1 - r).buffer(r, quad_segs=10)


def _reg_poly(n: int, rad: float, rot_deg: float = 0.0, cx: float = 0.0, cy: float = 0.0) -> _ShpPolygon:
    ang0 = math.radians(rot_deg)
    pts = [(cx + rad * math.cos(ang0 + 2.0 * math.pi * i / n), cy + rad * math.sin(ang0 + 2.0 * math.pi * i / n)) for i in range(n)]
    return _ShpPolygon(pts).buffer(0)


def _star_poly(r_outer: float, r_inner: float, n: int = 5, cx: float = 0.0, cy: float = 0.0) -> _ShpPolygon:
    pts = []
    for i in range(n * 2):
        ang = math.pi * 0.5 + i * math.pi / n
        r = r_outer if i % 2 == 0 else r_inner
        pts.append((cx + r * math.cos(ang), cy + r * math.sin(ang)))
    return _ShpPolygon(pts).buffer(0)


def _heart_poly(w: float, h: float, cx: float = 0.0, cy: float = 0.0) -> _ShpPolygon:
    t = np.linspace(0, 2 * math.pi, 64, endpoint=False)
    hx = 16.0 * (np.sin(t) ** 3)
    hy = 13.0 * np.cos(t) - 5.0 * np.cos(2 * t) - 2.0 * np.cos(3 * t) - np.cos(4 * t)
    hx = (hx - 0.5 * (hx.min() + hx.max())) / max(1e-6, hx.max() - hx.min()) * w + cx
    hy = (hy - 0.5 * (hy.min() + hy.max())) / max(1e-6, hy.max() - hy.min()) * h + cy
    return _ShpPolygon(np.column_stack([hx, hy])).buffer(0)


def _hex_to_rgb(h: str, fallback: Tuple[int, int, int] = (30, 41, 59)) -> Tuple[int, int, int]:
    s = (h or "").strip()
    if re.fullmatch(r"#[0-9a-fA-F]{6}", s):
        return int(s[1:3], 16), int(s[3:5], 16), int(s[5:7], 16)
    return fallback


# ---------------------------------------------------------------------------
# Multi-Line Vector Text Generator (4 Styles + Full Accents)
# ---------------------------------------------------------------------------
def _curve_glyph_list(
    glyph_items: List[Tuple[Any, float]],
    arc_deg: float,
    line_y_offset: float = 0.0,
    char_h: float = 10.0,
) -> Optional[Any]:
    """Bend a horizontal list of (glyph_poly, char_cx) along a circular arc."""
    if not glyph_items:
        return None
    if abs(arc_deg) < 3.0:
        u = _shp_unary_union([g for g, _ in glyph_items]).buffer(0)
        return None if u.is_empty else u
    xs = [cx for _, cx in glyph_items]
    min_x, max_x = min(xs), max(xs)
    mid_x = 0.5 * (min_x + max_x)
    # Estimate full text width including half-glyph margins
    u_flat = _shp_unary_union([g for g, _ in glyph_items]).buffer(0)
    bx0, by0, bx1, by1 = u_flat.bounds
    total_w = max(char_h * 1.2, bx1 - bx0)
    mid_y = 0.5 * (by0 + by1)
    span_rad = math.radians(min(300.0, max(3.0, abs(arc_deg))))
    base_r = max(total_w / span_rad, char_h * 1.35)
    sign = 1.0 if arc_deg > 0 else -1.0
    # Concentric radius shift for multi-line curved text
    r_eff = max(char_h * 0.9, base_r + sign * line_y_offset)
    bent: List[Any] = []
    for g, gcx in glyph_items:
        u_dist = gcx - mid_x
        theta = u_dist / base_r  # radians
        # Move glyph to local origin at (gcx, mid_y)
        gloc = _shp_translate(g, xoff=-gcx, yoff=-mid_y)
        rot_deg = -math.degrees(theta) if sign > 0 else math.degrees(theta)
        grot = _shp_rotate(gloc, rot_deg, origin=(0.0, 0.0))
        tx = r_eff * math.sin(theta)
        ty = sign * (r_eff * math.cos(theta) - base_r)
        bent.append(_shp_translate(grot, xoff=tx, yoff=ty))
    out = _shp_unary_union(bent).buffer(0)
    return None if out.is_empty else out


def _single_line_text_poly(
    text: str,
    max_w: float,
    max_h: float,
    font_style: str = "military",
    cx: float = 0.0,
    cy: float = 0.0,
    letter_spacing: float = 0.0,
    curve_deg: float = 0.0,
    curve_y_off: float = 0.0,
) -> Optional[Any]:
    clean = unicodedata.normalize("NFC", (text or "").strip()).upper()
    if not clean:
        return None
    n = len(clean)
    if font_style == "condensed":
        w_ratio, adv, stroke_k, cap = 0.56, 1.18, 0.112, "square"
    elif font_style == "rounded":
        w_ratio, adv, stroke_k, cap = 0.76, 1.26, 0.118, "round"
    elif font_style == "bold":
        w_ratio, adv, stroke_k, cap = 0.76, 1.26, 0.125, "square"
    else:  # military
        w_ratio, adv, stroke_k, cap = 0.74, 1.28, 0.118, "flat"

    adv = max(0.82, adv * (1.0 + float(np.clip(letter_spacing, -0.18, 0.80))))
    total_u = max(1.0, n * adv - (adv - 1.0))
    has_top_acc = any(ch in _ACCENT_DECOMP and _ACCENT_DECOMP[ch][1] != "cedilla" for ch in clean)
    has_cedilla = any(ch in _ACCENT_DECOMP and _ACCENT_DECOMP[ch][1] == "cedilla" for ch in clean)
    v_top = 1.44 if has_top_acc else 1.0
    v_bot = -0.20 if has_cedilla else 0.0
    v_span = v_top - v_bot

    h = max(3.0, min(max_h / v_span, max_w / (total_u * w_ratio * 1.02)))
    w_unit = h * w_ratio
    total_w = total_u * w_unit
    if total_w > max_w:
        sc = max_w / total_w
        h *= sc
        w_unit *= sc
        total_w = max_w

    stroke_r = max(0.45, h * stroke_k)
    acc_r = max(0.38, stroke_r * 0.80)
    x0 = cx - total_w * 0.5
    y0 = cy - (v_bot + v_top) * 0.5 * h

    parts: List[Any] = []
    for i, ch in enumerate(clean):
        if ch == " ":
            continue
        base_ch, diac = _ACCENT_DECOMP.get(ch, (ch, ""))
        glyph = _STROKE_GLYPHS.get(base_ch)
        if not glyph:
            continue
        gx = x0 + i * adv * w_unit
        char_parts: List[Any] = []
        for seg in glyph:
            pts = [(gx + px * w_unit, y0 + py * h) for px, py in seg]
            if len(pts) == 1:
                char_parts.append(_ShpPoint(pts[0]).buffer(stroke_r, quad_segs=6))
            else:
                char_parts.append(_ShpLineString(pts).buffer(stroke_r, cap_style=cap, join_style="round" if cap == "round" else "bevel", mitre_limit=1.35, quad_segs=6))
        char_u = _shp_unary_union(char_parts).buffer(0)
        if font_style == "military" and base_ch in _MILITARY_GAPS:
            gaps = [
                _shp_box(gx + x1 * w_unit, y0 + y1 * h, gx + x2 * w_unit, y0 + y2 * h)
                for (x1, y1, x2, y2) in _MILITARY_GAPS[base_ch]
            ]
            char_u = char_u.difference(_shp_unary_union(gaps)).buffer(0)
        diac_parts: List[Any] = []
        if diac and diac in _DIACRITIC_STROKES:
            for seg in _DIACRITIC_STROKES[diac]:
                pts = [(gx + px * w_unit, y0 + py * h) for px, py in seg]
                if len(pts) == 1:
                    diac_parts.append(_ShpPoint(pts[0]).buffer(acc_r * 1.15, quad_segs=6))
                else:
                    diac_parts.append(_ShpLineString(pts).buffer(acc_r, cap_style="round", join_style="round", quad_segs=6))
        full_ch = _shp_unary_union(([char_u] if not char_u.is_empty else []) + diac_parts).buffer(0)
        if not full_ch.is_empty:
            parts.append((full_ch, gx + 0.5 * w_unit))
    if not parts:
        return None
    if abs(curve_deg) >= 3.0:
        u = _curve_glyph_list(parts, curve_deg, line_y_offset=curve_y_off, char_h=h)
        if u is None or u.is_empty:
            return None
        return u
    u = _shp_unary_union([g for g, _ in parts]).buffer(0)
    return None if u.is_empty else u


def _multiline_text_poly(
    text: str,
    max_w: float,
    max_h: float,
    font_style: str = "military",
    align: str = "center",
    line_spacing: float = 1.28,
    letter_spacing: float = 0.0,
    curve_deg: float = 0.0,
) -> Optional[Any]:
    raw_lines = [ln.strip() for ln in (text or "").replace("\r", "").split("\n") if ln.strip()]
    if not raw_lines:
        return None
    raw_lines = raw_lines[:5]
    n_lines = len(raw_lines)
    slot_h = max_h / (n_lines + (n_lines - 1) * max(0.12, line_spacing - 1.0))
    step_y = slot_h * line_spacing
    top_cy = (n_lines - 1) * step_y * 0.5
    geoms: List[Any] = []
    for idx, ln in enumerate(raw_lines):
        cy = top_cy - idx * step_y
        p = _single_line_text_poly(
            ln, max_w=max_w, max_h=slot_h, font_style=font_style,
            cx=0.0, cy=0.0 if abs(curve_deg) >= 3.0 else cy,
            letter_spacing=letter_spacing, curve_deg=curve_deg, curve_y_off=cy,
        )
        if p is not None and not p.is_empty:
            if abs(curve_deg) < 3.0:
                minx, _, maxx, _ = p.bounds
                if align == "left":
                    p = _shp_translate(p, xoff=(-max_w * 0.5) - minx)
                elif align == "right":
                    p = _shp_translate(p, xoff=(max_w * 0.5) - maxx)
            geoms.append(p)
    if not geoms:
        return None
    u = _shp_unary_union(geoms).buffer(0)
    if u.is_empty:
        return None
    if abs(curve_deg) >= 3.0:
        bx0, by0, bx1, by1 = u.bounds
        bw, bh = max(1e-3, bx1 - bx0), max(1e-3, by1 - by0)
        sc = min(max_w / bw, max_h / bh)
        u = _shp_translate(u, xoff=-(bx0 + bx1) * 0.5, yoff=-(by0 + by1) * 0.5)
        u = _shp_scale(u, xfact=sc, yfact=sc, origin=(0.0, 0.0)).buffer(0)
    return None if u.is_empty else u


# ---------------------------------------------------------------------------
# 32 Built-In Stencil Icons (5 Categories, 100% Parametric, 0 Open Edges)
# ---------------------------------------------------------------------------
ICON_CATALOG: List[Dict[str, str]] = [
    # Coffee & Baking (8)
    {"id": "coffee_cup", "cat": "coffee", "en": "Coffee Cup", "pt": "Xícara de Café"},
    {"id": "coffee_bean", "cat": "coffee", "en": "Coffee Bean", "pt": "Grão de Café"},
    {"id": "croissant", "cat": "coffee", "en": "Croissant", "pt": "Croissant"},
    {"id": "cupcake", "cat": "coffee", "en": "Cupcake", "pt": "Cupcake"},
    {"id": "heart_swirl", "cat": "coffee", "en": "Latte Heart", "pt": "Coração Latte"},
    {"id": "chef_hat", "cat": "coffee", "en": "Chef Hat", "pt": "Chapéu de Chef"},
    {"id": "smile", "cat": "coffee", "en": "Happy Smile", "pt": "Rosto Feliz"},
    {"id": "star_burst", "cat": "coffee", "en": "Sparkle Star", "pt": "Estrela Brilho"},
    # Workshop & Signs (8)
    {"id": "fragile", "cat": "workshop", "en": "Fragile Glass", "pt": "Frágil (Taça)"},
    {"id": "this_side_up", "cat": "workshop", "en": "This Side Up", "pt": "Este Lado p/ Cima"},
    {"id": "wrench", "cat": "workshop", "en": "Wrench Tool", "pt": "Chave Inglesa"},
    {"id": "gear", "cat": "workshop", "en": "Mechanical Gear", "pt": "Engrenagem"},
    {"id": "voltage", "cat": "workshop", "en": "High Voltage", "pt": "Alta Tensão"},
    {"id": "warning", "cat": "workshop", "en": "Warning Sign", "pt": "Aviso / Atenção"},
    {"id": "recycle", "cat": "workshop", "en": "Recycle Emblem", "pt": "Reciclável"},
    {"id": "arrow_right", "cat": "workshop", "en": "Directional Arrow", "pt": "Seta Direcional"},
    # Nature & Pets (8)
    {"id": "paw", "cat": "nature", "en": "Paw Print", "pt": "Patinha Pet"},
    {"id": "cat", "cat": "nature", "en": "Cat Silhouette", "pt": "Gato"},
    {"id": "butterfly", "cat": "nature", "en": "Butterfly", "pt": "Borboleta"},
    {"id": "pine_tree", "cat": "nature", "en": "Pine Tree", "pt": "Pinheiro"},
    {"id": "palm_tree", "cat": "nature", "en": "Palm Tree", "pt": "Palmeira"},
    {"id": "sun", "cat": "nature", "en": "Radiant Sun", "pt": "Sol Radiante"},
    {"id": "flower", "cat": "nature", "en": "Blossom Flower", "pt": "Flor"},
    {"id": "moon_stars", "cat": "nature", "en": "Crescent & Stars", "pt": "Lua e Estrelas"},
    # Street Art & Deco (8)
    {"id": "crown", "cat": "deco", "en": "Royal Crown", "pt": "Coroa"},
    {"id": "skull", "cat": "deco", "en": "Street Skull", "pt": "Caveira Street"},
    {"id": "rocket", "cat": "deco", "en": "Space Rocket", "pt": "Foguete"},
    {"id": "bolt", "cat": "deco", "en": "Lightning Bolt", "pt": "Raio"},
    {"id": "music", "cat": "deco", "en": "Music Note", "pt": "Nota Musical"},
    {"id": "peace", "cat": "deco", "en": "Peace Sign", "pt": "Símbolo da Paz"},
    {"id": "compass", "cat": "deco", "en": "Compass Rose", "pt": "Rosa dos Ventos"},
    {"id": "anchor", "cat": "deco", "en": "Nautical Anchor", "pt": "Âncora"},
]


def _build_icon_poly(icon_id: str, size: float) -> _ShpPolygon:
    """Builds a centered vector icon scaled cleanly into [-size/2, size/2]."""
    r = size * 0.45
    if icon_id == "coffee_cup":
        cup = _rounded_rect(-r * 0.68, -r * 0.62, r * 0.48, r * 0.22, r * 0.16)
        handle = _ShpPoint(r * 0.50, -r * 0.20).buffer(r * 0.34, quad_segs=12).difference(_ShpPoint(r * 0.50, -r * 0.20).buffer(r * 0.17, quad_segs=10))
        saucer = _rounded_rect(-r * 0.82, -r * 0.84, r * 0.66, -r * 0.68, r * 0.08)
        s1 = _ShpLineString([(-r * 0.34, r * 0.36), (-r * 0.42, r * 0.58), (-r * 0.28, r * 0.84)]).buffer(r * 0.075, cap_style="round")
        s2 = _ShpLineString([(0.0, r * 0.38), (-r * 0.08, r * 0.62), (r * 0.06, r * 0.90)]).buffer(r * 0.075, cap_style="round")
        s3 = _ShpLineString([(r * 0.30, r * 0.36), (r * 0.22, r * 0.58), (r * 0.36, r * 0.82)]).buffer(r * 0.075, cap_style="round")
        g = _shp_unary_union([cup, handle, saucer, s1, s2, s3])
    elif icon_id == "coffee_bean":
        outer = _shp_scale(_ShpPoint(0, 0).buffer(r * 0.92, quad_segs=20), xfact=0.72, yfact=1.0)
        outer = _shp_rotate(outer, -28.0)
        crevice = _ShpLineString([(-r * 0.12, -r * 0.78), (r * 0.14, -r * 0.22), (-r * 0.14, r * 0.22), (r * 0.12, r * 0.78)]).buffer(r * 0.11, cap_style="round")
        crevice = _shp_rotate(crevice, -28.0)
        g = outer.difference(crevice)
    elif icon_id == "croissant":
        c1 = _shp_scale(_ShpPoint(0, 0.06 * r).buffer(r * 0.46, quad_segs=14), xfact=0.82, yfact=1.0)
        c2 = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.48, -r * 0.10).buffer(r * 0.36, quad_segs=12), xfact=0.75, yfact=1.0), 32.0)
        c3 = _shp_rotate(_shp_scale(_ShpPoint(r * 0.48, -r * 0.10).buffer(r * 0.36, quad_segs=12), xfact=0.75, yfact=1.0), -32.0)
        c4 = _ShpPoint(-r * 0.76, -r * 0.38).buffer(r * 0.20, quad_segs=10)
        c5 = _ShpPoint(r * 0.76, -r * 0.38).buffer(r * 0.20, quad_segs=10)
        cut1 = _ShpLineString([(-r * 0.30, r * 0.55), (-r * 0.20, -r * 0.45)]).buffer(r * 0.055)
        cut2 = _ShpLineString([(r * 0.30, r * 0.55), (r * 0.20, -r * 0.45)]).buffer(r * 0.055)
        g = _shp_unary_union([c1, c2, c3, c4, c5]).difference(_shp_unary_union([cut1, cut2]))
    elif icon_id == "cupcake":
        base = _ShpPolygon([(-r * 0.52, -r * 0.85), (r * 0.52, -r * 0.85), (r * 0.72, -r * 0.10), (-r * 0.72, -r * 0.10)])
        f1 = _ShpPoint(-r * 0.42, r * 0.16).buffer(r * 0.36, quad_segs=12)
        f2 = _ShpPoint(r * 0.42, r * 0.16).buffer(r * 0.36, quad_segs=12)
        f3 = _ShpPoint(0.0, r * 0.40).buffer(r * 0.42, quad_segs=14)
        cherry = _ShpPoint(0.0, r * 0.84).buffer(r * 0.16, quad_segs=10)
        gap = _shp_box(-r * 0.8, -r * 0.14, r * 0.8, -r * 0.04)
        g = _shp_unary_union([base.difference(gap), _shp_unary_union([f1, f2, f3]).difference(gap), cherry])
    elif icon_id == "heart_swirl":
        h1 = _heart_poly(r * 1.85, r * 1.65)
        h2 = _heart_poly(r * 1.15, r * 1.02)
        h3 = _heart_poly(r * 0.56, r * 0.50)
        g = h1.difference(h2).union(h3)
    elif icon_id == "chef_hat":
        band = _rounded_rect(-r * 0.58, -r * 0.82, r * 0.58, -r * 0.34, r * 0.08)
        p1 = _ShpPoint(-r * 0.48, r * 0.14).buffer(r * 0.38, quad_segs=12)
        p2 = _ShpPoint(r * 0.48, r * 0.14).buffer(r * 0.38, quad_segs=12)
        p3 = _ShpPoint(0.0, r * 0.38).buffer(r * 0.45, quad_segs=14)
        mid = _shp_box(-r * 0.52, -r * 0.24, r * 0.52, r * 0.22)
        g = _shp_unary_union([band, _shp_unary_union([p1, p2, p3, mid])])
    elif icon_id == "smile":
        ring = _ShpPoint(0, 0).buffer(r * 0.94, quad_segs=24).difference(_ShpPoint(0, 0).buffer(r * 0.78, quad_segs=20))
        e1 = _ShpPoint(-r * 0.32, r * 0.24).buffer(r * 0.14, quad_segs=10)
        e2 = _ShpPoint(r * 0.32, r * 0.24).buffer(r * 0.14, quad_segs=10)
        ang = np.linspace(-math.pi * 0.82, -math.pi * 0.18, 20)
        mouth = _ShpLineString([(r * 0.48 * math.cos(a), r * 0.04 + r * 0.48 * math.sin(a)) for a in ang]).buffer(r * 0.09, cap_style="round")
        g = _shp_unary_union([ring, e1, e2, mouth])
    elif icon_id == "star_burst":
        g = _shp_unary_union([
            _star_poly(r * 0.92, r * 0.34, 4, 0, 0),
            _star_poly(r * 0.36, r * 0.14, 4, -r * 0.64, r * 0.60),
            _star_poly(r * 0.28, r * 0.11, 4, r * 0.66, -r * 0.56),
        ])
    elif icon_id == "fragile":
        bowl = _ShpPolygon([(-r * 0.50, r * 0.88), (r * 0.50, r * 0.88), (r * 0.46, r * 0.22), (r * 0.24, -r * 0.06), (-r * 0.24, -r * 0.06), (-r * 0.46, r * 0.22)])
        crack = _ShpLineString([(0.06 * r, r * 0.92), (-r * 0.08, r * 0.56), (r * 0.10, r * 0.36), (-r * 0.04, r * 0.16)]).buffer(r * 0.055)
        stem = _shp_box(-r * 0.08, -r * 0.72, r * 0.08, -r * 0.04)
        foot = _rounded_rect(-r * 0.44, -r * 0.88, r * 0.44, -r * 0.72, r * 0.06)
        g = _shp_unary_union([bowl.difference(crack), stem, foot])
    elif icon_id == "this_side_up":
        def _up_arrow(x: float) -> Any:
            return _ShpPolygon([
                (x, r * 0.86), (x + r * 0.34, r * 0.30), (x + r * 0.15, r * 0.30),
                (x + r * 0.15, -r * 0.52), (x - r * 0.15, -r * 0.52),
                (x - r * 0.15, r * 0.30), (x - r * 0.34, r * 0.30)
            ])
        bar = _shp_box(-r * 0.86, -r * 0.84, r * 0.86, -r * 0.66)
        g = _shp_unary_union([_up_arrow(-r * 0.44), _up_arrow(r * 0.44), bar])
    elif icon_id == "wrench":
        shaft = _rounded_rect(-r * 0.76, -r * 0.16, r * 0.48, r * 0.16, r * 0.12)
        head = _ShpPoint(r * 0.56, 0.0).buffer(r * 0.42, quad_segs=14)
        jaw = _shp_box(r * 0.48, -r * 0.16, r * 1.05, r * 0.16)
        hole = _ShpPoint(-r * 0.58, 0.0).buffer(r * 0.09, quad_segs=10)
        g = _shp_rotate(_shp_unary_union([shaft, head]).difference(_shp_unary_union([jaw, hole])), 38.0)
    elif icon_id == "gear":
        ring = _ShpPoint(0, 0).buffer(r * 0.72, quad_segs=20)
        teeth = [_shp_rotate(_shp_box(-r * 0.14, r * 0.62, r * 0.14, r * 0.96), i * 45.0, origin=(0, 0)) for i in range(8)]
        bore = _ShpPoint(0, 0).buffer(r * 0.32, quad_segs=16)
        g = _shp_unary_union([ring] + teeth).difference(bore)
    elif icon_id == "voltage":
        tri = _reg_poly(3, r * 0.98, 90.0, 0, -r * 0.10)
        tri_in = _reg_poly(3, r * 0.66, 90.0, 0, -r * 0.10)
        bolt = _ShpPolygon([
            (r * 0.06, r * 0.34), (-r * 0.18, -r * 0.04), (r * 0.02, -r * 0.04),
            (-r * 0.08, -r * 0.44), (r * 0.22, -r * 0.02), (r * 0.02, -r * 0.02)
        ])
        g = tri.difference(tri_in).union(bolt)
    elif icon_id == "warning":
        tri = _reg_poly(3, r * 0.98, 90.0, 0, -r * 0.10)
        tri_in = _reg_poly(3, r * 0.66, 90.0, 0, -r * 0.10)
        bar = _rounded_rect(-r * 0.09, -r * 0.12, r * 0.09, r * 0.34, r * 0.06)
        dot = _ShpPoint(0, -r * 0.30).buffer(r * 0.10, quad_segs=10)
        g = tri.difference(tri_in).union(bar).union(dot)
    elif icon_id == "recycle":
        parts = []
        for k in range(3):
            a = k * 120.0
            arm = _ShpPolygon([(-r * 0.44, r * 0.44), (r * 0.22, r * 0.44), (r * 0.22, r * 0.64), (r * 0.56, r * 0.32), (r * 0.22, 0.0), (r * 0.22, r * 0.20), (-r * 0.44, r * 0.20)])
            parts.append(_shp_rotate(arm, a, origin=(0, 0)))
        g = _shp_unary_union(parts)
    elif icon_id == "arrow_right":
        g = _ShpPolygon([
            (-r * 0.92, r * 0.30), (r * 0.12, r * 0.30), (r * 0.12, r * 0.72),
            (r * 0.94, 0.0), (r * 0.12, -r * 0.72), (r * 0.12, -r * 0.30), (-r * 0.92, -r * 0.30)
        ])
    elif icon_id == "paw":
        pad = _shp_scale(_ShpPoint(0, -r * 0.24).buffer(r * 0.42, quad_segs=14), xfact=1.25, yfact=0.92)
        t1 = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.58, r * 0.26).buffer(r * 0.20, quad_segs=10), xfact=0.82, yfact=1.18), 22.0)
        t2 = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.20, r * 0.56).buffer(r * 0.21, quad_segs=10), xfact=0.82, yfact=1.18), 8.0)
        t3 = _shp_rotate(_shp_scale(_ShpPoint(r * 0.20, r * 0.56).buffer(r * 0.21, quad_segs=10), xfact=0.82, yfact=1.18), -8.0)
        t4 = _shp_rotate(_shp_scale(_ShpPoint(r * 0.58, r * 0.26).buffer(r * 0.20, quad_segs=10), xfact=0.82, yfact=1.18), -22.0)
        g = _shp_unary_union([pad, t1, t2, t3, t4])
    elif icon_id == "cat":
        head = _ShpPoint(0, r * 0.44).buffer(r * 0.34, quad_segs=14)
        e1 = _ShpPolygon([(-r * 0.30, r * 0.62), (-r * 0.36, r * 0.96), (-r * 0.06, r * 0.74)])
        e2 = _ShpPolygon([(r * 0.30, r * 0.62), (r * 0.36, r * 0.96), (r * 0.06, r * 0.74)])
        body = _ShpPolygon([(-r * 0.46, -r * 0.82), (r * 0.46, -r * 0.82), (r * 0.34, r * 0.18), (-r * 0.34, r * 0.18)])
        tail = _ShpLineString([(r * 0.38, -r * 0.72), (r * 0.76, -r * 0.58), (r * 0.84, -r * 0.18), (r * 0.68, r * 0.06)]).buffer(r * 0.10, cap_style="round")
        g = _shp_unary_union([head, e1, e2, body, tail])
    elif icon_id == "butterfly":
        w1 = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.48, r * 0.28).buffer(r * 0.44, quad_segs=14), xfact=1.15, yfact=0.85), -20.0)
        w2 = _shp_rotate(_shp_scale(_ShpPoint(r * 0.48, r * 0.28).buffer(r * 0.44, quad_segs=14), xfact=1.15, yfact=0.85), 20.0)
        w3 = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.38, -r * 0.34).buffer(r * 0.34, quad_segs=12), xfact=1.0, yfact=0.88), 20.0)
        w4 = _shp_rotate(_shp_scale(_ShpPoint(r * 0.38, -r * 0.34).buffer(r * 0.34, quad_segs=12), xfact=1.0, yfact=0.88), -20.0)
        body = _rounded_rect(-r * 0.10, -r * 0.66, r * 0.10, r * 0.62, r * 0.09)
        g = _shp_unary_union([w1, w2, w3, w4, body])
    elif icon_id == "pine_tree":
        t1 = _ShpPolygon([(0, r * 0.94), (r * 0.46, r * 0.28), (-r * 0.46, r * 0.28)])
        t2 = _ShpPolygon([(0, r * 0.54), (r * 0.66, -r * 0.14), (-r * 0.66, -r * 0.14)])
        t3 = _ShpPolygon([(0, r * 0.12), (r * 0.84, -r * 0.56), (-r * 0.84, -r * 0.56)])
        trunk = _shp_box(-r * 0.16, -r * 0.92, r * 0.16, -r * 0.50)
        g = _shp_unary_union([t1, t2, t3, trunk])
    elif icon_id == "palm_tree":
        trunk = _ShpLineString([(-r * 0.18, -r * 0.90), (-r * 0.04, -r * 0.20), (r * 0.06, r * 0.38)]).buffer(r * 0.12, cap_style="flat")
        fronds = []
        for ang, dx, dy in [(-155, -0.78, 0.12), (-125, -0.68, 0.52), (-30, 0.72, 0.48), (15, 0.82, 0.10), (75, 0.08, 0.86)]:
            fr = _ShpLineString([(r * 0.06, r * 0.36), (r * dx * 0.55, r * (0.36 + dy * 0.55)), (r * dx, r * (0.28 + dy * 0.45))]).buffer(r * 0.11, cap_style="round")
            fronds.append(fr)
        g = _shp_unary_union([trunk] + fronds)
    elif icon_id == "sun":
        core = _ShpPoint(0, 0).buffer(r * 0.48, quad_segs=18)
        rays = []
        for i in range(12):
            a = math.radians(i * 30.0)
            p1 = (r * 0.62 * math.cos(a), r * 0.62 * math.sin(a))
            p2 = (r * 0.94 * math.cos(a), r * 0.94 * math.sin(a))
            rays.append(_ShpLineString([p1, p2]).buffer(r * 0.08, cap_style="round"))
        g = _shp_unary_union([core] + rays)
    elif icon_id == "flower":
        petals = [_ShpPoint(r * 0.46 * math.cos(math.radians(i * 60.0)), r * 0.46 * math.sin(math.radians(i * 60.0))).buffer(r * 0.34, quad_segs=12) for i in range(6)]
        center = _ShpPoint(0, 0).buffer(r * 0.24, quad_segs=12)
        g = _shp_unary_union(petals).difference(center)
    elif icon_id == "moon_stars":
        moon = _ShpPoint(-r * 0.10, 0).buffer(r * 0.84, quad_segs=22).difference(_ShpPoint(r * 0.28, r * 0.16).buffer(r * 0.72, quad_segs=20))
        st1 = _star_poly(r * 0.26, r * 0.11, 5, r * 0.52, r * 0.46)
        st2 = _star_poly(r * 0.18, r * 0.08, 5, r * 0.66, -r * 0.10)
        g = _shp_unary_union([moon, st1, st2])
    elif icon_id == "crown":
        g = _ShpPolygon([
            (-r * 0.82, -r * 0.58), (r * 0.82, -r * 0.58), (r * 0.92, r * 0.48),
            (r * 0.42, -r * 0.04), (0.0, r * 0.72), (-r * 0.42, -r * 0.04), (-r * 0.92, r * 0.48)
        ])
    elif icon_id == "skull":
        cranium = _ShpPoint(0, r * 0.18).buffer(r * 0.68, quad_segs=18)
        jaw = _rounded_rect(-r * 0.42, -r * 0.78, r * 0.42, -r * 0.18, r * 0.12)
        e1 = _ShpPoint(-r * 0.26, r * 0.14).buffer(r * 0.18, quad_segs=10)
        e2 = _ShpPoint(r * 0.26, r * 0.14).buffer(r * 0.18, quad_segs=10)
        nose = _ShpPolygon([(0, -r * 0.04), (r * 0.10, -r * 0.26), (-r * 0.10, -r * 0.26)])
        teeth = [_shp_box(x - r * 0.04, -r * 0.80, x + r * 0.04, -r * 0.52) for x in (-r * 0.22, 0.0, r * 0.22)]
        g = _shp_unary_union([cranium, jaw]).difference(_shp_unary_union([e1, e2, nose] + teeth))
    elif icon_id == "rocket":
        body = _ShpPolygon([
            (0, r * 0.96), (r * 0.34, r * 0.36), (r * 0.36, -r * 0.54),
            (-r * 0.36, -r * 0.54), (-r * 0.34, r * 0.36)
        ])
        f1 = _ShpPolygon([(-r * 0.34, -r * 0.14), (-r * 0.76, -r * 0.68), (-r * 0.34, -r * 0.54)])
        f2 = _ShpPolygon([(r * 0.34, -r * 0.14), (r * 0.76, -r * 0.68), (r * 0.34, -r * 0.54)])
        win = _ShpPoint(0, r * 0.14).buffer(r * 0.17, quad_segs=12)
        flame = _ShpPolygon([(-r * 0.18, -r * 0.62), (r * 0.18, -r * 0.62), (0, -r * 0.96)])
        g = _shp_unary_union([body, f1, f2]).difference(win).union(flame)
    elif icon_id == "bolt":
        g = _ShpPolygon([
            (r * 0.16, r * 0.94), (-r * 0.48, -r * 0.04), (r * 0.04, -r * 0.04),
            (-r * 0.18, -r * 0.94), (r * 0.52, r * 0.06), (0.0, r * 0.06)
        ])
    elif icon_id == "music":
        h1 = _ShpPoint(-r * 0.44, -r * 0.58).buffer(r * 0.24, quad_segs=12)
        h2 = _ShpPoint(r * 0.36, -r * 0.42).buffer(r * 0.24, quad_segs=12)
        s1 = _shp_box(-r * 0.28, -r * 0.58, -r * 0.14, r * 0.68)
        s2 = _shp_box(r * 0.52, -r * 0.42, r * 0.66, r * 0.84)
        beam = _ShpPolygon([(-r * 0.28, r * 0.68), (r * 0.66, r * 0.88), (r * 0.66, r * 0.62), (-r * 0.28, r * 0.42)])
        g = _shp_unary_union([h1, h2, s1, s2, beam])
    elif icon_id == "peace":
        ring = _ShpPoint(0, 0).buffer(r * 0.92, quad_segs=24).difference(_ShpPoint(0, 0).buffer(r * 0.72, quad_segs=20))
        vbar = _shp_box(-r * 0.09, -r * 0.82, r * 0.09, r * 0.82)
        l1 = _ShpLineString([(0, 0), (-r * 0.62, -r * 0.56)]).buffer(r * 0.09, cap_style="flat")
        l2 = _ShpLineString([(0, 0), (r * 0.62, -r * 0.56)]).buffer(r * 0.09, cap_style="flat")
        g = _shp_unary_union([ring, vbar, l1, l2])
    elif icon_id == "compass":
        s1 = _star_poly(r * 0.94, r * 0.24, 4, 0, 0)
        s2 = _shp_rotate(_star_poly(r * 0.62, r * 0.18, 4, 0, 0), 45.0, origin=(0, 0))
        ring = _ShpPoint(0, 0).buffer(r * 0.52, quad_segs=20).difference(_ShpPoint(0, 0).buffer(r * 0.40, quad_segs=18))
        g = _shp_unary_union([s1, s2, ring])
    elif icon_id == "anchor":
        stem = _shp_box(-r * 0.10, -r * 0.72, r * 0.10, r * 0.62)
        cross = _shp_box(-r * 0.46, r * 0.24, r * 0.46, r * 0.42)
        top_ring = _ShpPoint(0, r * 0.72).buffer(r * 0.24, quad_segs=14).difference(_ShpPoint(0, r * 0.72).buffer(r * 0.10, quad_segs=10))
        ang = np.linspace(-math.pi * 0.90, -math.pi * 0.10, 24)
        arc = _ShpLineString([(r * 0.72 * math.cos(a), -r * 0.12 + r * 0.68 * math.sin(a)) for a in ang]).buffer(r * 0.11, cap_style="round")
        g = _shp_unary_union([stem, cross, top_ring, arc])
    else:
        g = _star_poly(r * 0.90, r * 0.40, 5)
    return g.buffer(0)


# ---------------------------------------------------------------------------
# Image / Multi-Layer Photo Vectorization (100% NumPy + contourpy + Shapely)
# ---------------------------------------------------------------------------
def _box_blur(arr: np.ndarray, radius: int = 1) -> np.ndarray:
    if radius <= 0:
        return arr
    out = arr.astype(np.float32)
    for _ in range(radius):
        p = np.pad(out, 1, mode="edge")
        out = (
            p[:-2, :-2] + p[:-2, 1:-1] + p[:-2, 2:]
            + p[1:-1, :-2] + p[1:-1, 1:-1] + p[1:-1, 2:]
            + p[2:, :-2] + p[2:, 1:-1] + p[2:, 2:]
        ) / 9.0
    return out


def _prepare_gray_image(
    img_b64: str,
    img_w: int,
    img_h: int,
    brightness: float = 0.0,
    contrast: float = 1.2,
    smooth_level: int = 1,
    invert: bool = False,
    auto_contrast: bool = True,
) -> Optional[np.ndarray]:
    if not img_b64 or img_w < 8 or img_h < 8:
        return None
    raw = base64.b64decode(img_b64)
    arr = np.frombuffer(raw, dtype=np.uint8)
    if arr.size < img_w * img_h:
        return None
    gray = arr[: img_w * img_h].reshape((img_h, img_w)).astype(np.float32)
    if auto_contrast:
        p5, p95 = float(np.percentile(gray, 5)), float(np.percentile(gray, 95))
        if p95 - p5 > 8.0:
            gray = np.clip((gray - p5) / (p95 - p5) * 255.0, 0.0, 255.0)
    gray = np.clip((gray - 128.0) * float(contrast) + 128.0 + float(brightness), 0.0, 255.0)
    if smooth_level > 0:
        gray = _box_blur(gray, int(min(4, smooth_level)))
    if invert:
        gray = 255.0 - gray
    return gray


def _mask_to_cut_poly(
    mask: np.ndarray,
    max_w: float,
    max_h: float,
    min_detail_mm: float = 1.2,
) -> Optional[Any]:
    """Converts a 2D boolean mask (True = cut out) into a clean Shapely polygon."""
    if mask is None or not np.any(mask):
        return None
    h, w = mask.shape
    padded = np.pad(mask.astype(np.float32), 1, mode="constant", constant_values=0.0)
    cg = _contourpy.contour_generator(z=padded)
    filled = cg.filled(0.5, 2.0)
    polys: List[_ShpPolygon] = []
    if filled and len(filled) >= 2:
        pts_list, kind_list = filled[0], filled[1]
        for pts_arr, codes in zip(pts_list, kind_list):
            if pts_arr is None or len(pts_arr) < 3:
                continue
            starts = [i for i, c in enumerate(codes) if int(c) == 1]
            if not starts:
                starts = [0]
            rings = []
            for idx, s0 in enumerate(starts):
                s1 = starts[idx + 1] if idx + 1 < len(starts) else len(pts_arr)
                ring = pts_arr[s0:s1]
                if len(ring) >= 3:
                    rings.append([(float(p[0]) - 1.0, float(h) - (float(p[1]) - 1.0)) for p in ring])
            if rings:
                try:
                    sp = _ShpPolygon(rings[0], rings[1:]).buffer(0)
                    if not sp.is_empty and sp.area > 0.5:
                        polys.append(sp)
                except Exception:
                    pass
    if not polys:
        return None
    u = _shp_unary_union(polys).buffer(0)
    if u.is_empty:
        return None
    minx, miny, maxx, maxy = u.bounds
    bw, bh = max(1e-3, maxx - minx), max(1e-3, maxy - miny)
    sc = min(max_w / bw, max_h / bh)
    cx, cy = 0.5 * (minx + maxx), 0.5 * (miny + maxy)
    u = _shp_translate(u, xoff=-cx, yoff=-cy)
    u = _shp_scale(u, xfact=sc, yfact=sc, origin=(0.0, 0.0))

    # Morphological cleanup: drop holes/specks smaller than min_detail_mm
    md = max(0.3, float(min_detail_mm))
    min_area = (md * md) * 1.15
    u = u.buffer(-md * 0.22, quad_segs=4).buffer(md * 0.22, quad_segs=4).buffer(0)
    kept = [p for p in _iter_polys(u) if p.area >= min_area]
    if not kept:
        return None
    out = _shp_unary_union(kept).buffer(0)
    out = out.simplify(max(0.12, md * 0.14), preserve_topology=True).buffer(0)
    return None if out.is_empty else out


def _demo_portrait_gray(size: int = 96) -> Tuple[str, int, int]:
    """Built-in high-contrast stylized portrait silhouette so Photo mode never opens empty."""
    yy, xx = np.mgrid[0:size, 0:size]
    nx = (xx / (size - 1.0)) * 2.0 - 1.0
    ny = (yy / (size - 1.0)) * 2.0 - 1.0
    img = np.full((size, size), 238.0, dtype=np.float32)
    # Stylized geometric fox / pet portrait with 3 tonal bands
    head = ((nx / 0.58) ** 2 + ((ny - 0.08) / 0.52) ** 2) < 1.0
    ear_l = (nx > -0.68) & (nx < -0.14) & (ny < -0.12) & (ny > -0.82) & ((ny + 0.82) > 1.2 * abs(nx + 0.42))
    ear_r = (nx < 0.68) & (nx > 0.14) & (ny < -0.12) & (ny > -0.82) & ((ny + 0.82) > 1.2 * abs(nx - 0.42))
    neck = (np.abs(nx) < 0.46) & (ny > 0.36) & (ny < 0.92)
    # Mid-tone fur
    img[head | ear_l | ear_r | neck] = 148.0
    # Dark outer mask + ears + eyes + nose
    ear_in_l = (nx > -0.54) & (nx < -0.24) & (ny < -0.22) & (ny > -0.68) & ((ny + 0.68) > 1.3 * abs(nx + 0.40))
    ear_in_r = (nx < 0.54) & (nx > 0.24) & (ny < -0.22) & (ny > -0.68) & ((ny + 0.68) > 1.3 * abs(nx - 0.40))
    cheeks = ((nx / 0.48) ** 2 + ((ny - 0.24) / 0.34) ** 2) < 1.0
    eye_l = ((nx + 0.22) ** 2 + (ny - 0.02) ** 2) < 0.0085
    eye_r = ((nx - 0.22) ** 2 + (ny - 0.02) ** 2) < 0.0085
    nose = ((nx / 0.13) ** 2 + ((ny - 0.28) / 0.09) ** 2) < 1.0
    brow = (np.abs(nx) < 0.42) & (ny > -0.32) & (ny < -0.05) & ((nx ** 2 + (ny + 0.12) ** 2) < 0.18)
    img[cheeks] = 205.0
    img[ear_in_l | ear_in_r | brow] = 68.0
    img[eye_l | eye_r | nose] = 22.0
    u8 = np.clip(img, 0, 255).astype(np.uint8)
    return base64.b64encode(u8.tobytes()).decode("ascii"), size, size


# ---------------------------------------------------------------------------
def _auto_bridge_stencil(
    plate_poly: _ShpPolygon,
    cut_poly: Optional[Any],
    auto_bridges: bool = True,
    bridge_width: float = 1.8,
    bridge_mode: str = "shortest",
    double_bridges: bool = True,
    min_detail_mm: float = 1.2,
    manual_bridges: Optional[List[Dict[str, float]]] = None,
) -> Dict[str, Any]:
    """
    Cuts cut_poly from plate_poly, detects any disconnected floating islands,
    and connects them cleanly back to the main plate with structural bridges.
    """
    bw = float(np.clip(bridge_width, 0.8, 5.0))
    br = bw * 0.5
    bridge_geoms: List[Any] = []

    # Apply manual user-clicked bridges first (always respected)
    if manual_bridges:
        for mb in manual_bridges:
            try:
                x1, y1 = float(mb["x1"]), float(mb["y1"])
                x2, y2 = float(mb["x2"]), float(mb["y2"])
                if math.hypot(x2 - x1, y2 - y1) >= 0.4:
                    bridge_geoms.append(_ShpLineString([(x1, y1), (x2, y2)]).buffer(br, cap_style="round", quad_segs=5))
            except Exception:
                pass

    if cut_poly is None or cut_poly.is_empty:
        return {
            "stencil_2d": plate_poly,
            "cut_final": None,
            "bridges_poly": None,
            "islands_remaining": 0,
            "auto_bridge_count": 0,
            "floating_polys": [],
        }

    # Remove manual bridges from cut_poly
    eff_cut = cut_poly.difference(_shp_unary_union(bridge_geoms)).buffer(0) if bridge_geoms else cut_poly
    raw_stencil = plate_poly.difference(eff_cut).buffer(0)
    comps = sorted(_iter_polys(raw_stencil), key=lambda p: p.area, reverse=True)
    if not comps:
        return {
            "stencil_2d": plate_poly,
            "cut_final": None,
            "bridges_poly": None,
            "islands_remaining": 0,
            "auto_bridge_count": 0,
            "floating_polys": [],
        }

    main_body = comps[0]
    islands = comps[1:]
    min_island_area = max(1.8, (float(min_detail_mm) ** 2) * 1.4)

    # Drop microscopic dust islands so we don't clutter with ugly micro-bridges
    valid_islands: List[_ShpPolygon] = []
    for isl in islands:
        if isl.area >= min_island_area:
            valid_islands.append(isl)
        else:
            # Tiny floating speck -> just let it be cut out cleanly
            pass

    auto_count = 0
    if auto_bridges and valid_islands:
        connected = main_body
        remaining = list(valid_islands)
        # Iteratively bridge the closest island to the connected plate
        for _ in range(len(remaining) + 2):
            if not remaining:
                break
            best_idx = 0
            best_dist = 1e9
            best_pts = None
            for idx, isl in enumerate(remaining):
                p_isl, p_con = _shp_nearest_points(isl, connected)
                d = p_isl.distance(p_con)
                if d < best_dist:
                    best_dist = d
                    best_idx = idx
                    best_pts = (p_isl, p_con)
            isl = remaining.pop(best_idx)
            p1, p2 = best_pts
            # Build directional or shortest bridge
            b_segs = [_make_extended_bridge(p1, p2, br, bridge_mode, isl, connected)]
            auto_count += 1
            # Optional opposite 2nd bridge for large islands so they never twist/bend during spraying
            if double_bridges and isl.area >= 38.0:
                opp = _make_opposite_bridge(isl, connected, p1, p2, br)
                if opp is not None:
                    b_segs.append(opp)
                    auto_count += 1
            for b in b_segs:
                bridge_geoms.append(b)
            connected = _shp_unary_union([connected, isl] + b_segs).buffer(0)

    # Rebuild final stencil with all bridges applied
    all_bridges = _shp_unary_union(bridge_geoms).buffer(0) if bridge_geoms else None
    if all_bridges is not None and not all_bridges.is_empty:
        all_bridges = all_bridges.intersection(plate_poly).buffer(0)
        cut_final = cut_poly.difference(all_bridges).buffer(0)
    else:
        cut_final = cut_poly

    final_stencil = plate_poly.difference(cut_final).buffer(0)
    final_comps = sorted(_iter_polys(final_stencil), key=lambda p: p.area, reverse=True)
    # Remove any leftover micro-specks from final stencil
    if len(final_comps) > 1:
        kept_comps = [final_comps[0]] + [c for c in final_comps[1:] if c.area >= min_island_area]
        final_stencil = _shp_unary_union(kept_comps).buffer(0)
        final_comps = sorted(_iter_polys(final_stencil), key=lambda p: p.area, reverse=True)

    floating_polys = final_comps[1:] if len(final_comps) > 1 else []
    return {
        "stencil_2d": final_stencil,
        "cut_final": cut_final,
        "bridges_poly": all_bridges,
        "islands_remaining": len(floating_polys),
        "auto_bridge_count": auto_count,
        "floating_polys": floating_polys,
    }


def _make_extended_bridge(
    p_isl: _ShpPoint,
    p_con: _ShpPoint,
    br: float,
    mode: str,
    isl: _ShpPolygon,
    connected: Any,
) -> _ShpPolygon:
    x1, y1 = float(p_isl.x), float(p_isl.y)
    x2, y2 = float(p_con.x), float(p_con.y)
    if mode in ("vertical", "horizontal"):
        cx, cy = float(isl.centroid.x), float(isl.centroid.y)
        best = None
        best_d = 1e9
        for sign in (-1.0, 1.0):
            ray = _ShpLineString([(cx, cy), (cx, cy + sign * 250.0)]) if mode == "vertical" else _ShpLineString([(cx, cy), (cx + sign * 250.0, cy)])
            inter = ray.intersection(connected)
            if not inter.is_empty:
                pa, pb = _shp_nearest_points(isl, inter)
                d = pa.distance(pb)
                if d < best_d:
                    best_d = d
                    best = (pa, pb)
        if best is not None and best_d < 35.0:
            x1, y1 = float(best[0].x), float(best[0].y)
            x2, y2 = float(best[1].x), float(best[1].y)
    dx, dy = x2 - x1, y2 - y1
    dist = math.hypot(dx, dy) or 1.0
    ux, uy = dx / dist, dy / dist
    ext = 0.75
    seg = _ShpLineString([(x1 - ux * ext, y1 - uy * ext), (x2 + ux * ext, y2 + uy * ext)])
    return seg.buffer(br, cap_style="flat", quad_segs=5)


def _make_opposite_bridge(
    isl: _ShpPolygon,
    connected: Any,
    p1: _ShpPoint,
    p2: _ShpPoint,
    br: float,
) -> Optional[_ShpPolygon]:
    dx, dy = float(p2.x - p1.x), float(p2.y - p1.y)
    dist = math.hypot(dx, dy) or 1.0
    ux, uy = -dx / dist, -dy / dist  # opposite direction
    cx, cy = float(isl.centroid.x), float(isl.centroid.y)
    ray = _ShpLineString([(cx, cy), (cx + ux * 200.0, cy + uy * 200.0)])
    inter = ray.intersection(connected)
    if inter.is_empty:
        return None
    pa, pb = _shp_nearest_points(isl, inter)
    d = pa.distance(pb)
    if d > min(16.0, max(9.0, dist * 2.2)):
        return None
    dx2, dy2 = float(pb.x - pa.x), float(pb.y - pa.y)
    dist2 = math.hypot(dx2, dy2) or 1.0
    seg = _ShpLineString([(pa.x - dx2 / dist2 * 0.75, pa.y - dy2 / dist2 * 0.75), (pb.x + dx2 / dist2 * 0.75, pb.y + dy2 / dist2 * 0.75)])
    return seg.buffer(br, cap_style="flat", quad_segs=5)


# ---------------------------------------------------------------------------
# Exact Watertight Extrusion (Shapely CDT -> 0 Open Edges)
# ---------------------------------------------------------------------------
def _extrude_poly_2d(geom: Any, z0: float, z1: float) -> Tuple[np.ndarray, np.ndarray]:
    polys = _iter_polys(geom)
    if not polys or z1 <= z0 + 1e-5:
        return np.zeros((0, 3), dtype=np.float64), np.zeros((0, 3), dtype=np.int32)

    all_v: List[Tuple[float, float, float]] = []
    all_t: List[Tuple[int, int, int]] = []
    v_map: Dict[Tuple[int, int, int], int] = {}

    def _add_v(x: float, y: float, z: float) -> int:
        k = (int(round(x * 10000.0)), int(round(y * 10000.0)), int(round(z * 10000.0)))
        idx = v_map.get(k)
        if idx is None:
            idx = len(all_v)
            v_map[k] = idx
            all_v.append((x, y, z))
        return idx

    for p in polys:
        if p.area < 1e-4:
            continue
        p_clean = p.simplify(0.015, preserve_topology=True).buffer(0)
        for sp in _iter_polys(p_clean):
            if sp.area < 1e-4:
                continue
            tris_geom = _shp_cdt(sp)
            cap_edges: Dict[Tuple[int, int], int] = {}
            top_to_bot: Dict[int, int] = {}
            for tri in _iter_polys(tris_geom):
                coords = list(tri.exterior.coords)[:3]
                if len(coords) != 3:
                    continue
                (x0, y0), (x1, y1), (x2, y2) = coords
                cross = (x1 - x0) * (y2 - y0) - (y1 - y0) * (x2 - x0)
                if abs(cross) < 1e-7:
                    continue
                if cross < 0:
                    x1, y1, x2, y2 = x2, y2, x1, y1
                t0, t1, t2 = _add_v(x0, y0, z1), _add_v(x1, y1, z1), _add_v(x2, y2, z1)
                if t0 == t1 or t1 == t2 or t2 == t0:
                    continue
                b0, b1, b2 = _add_v(x0, y0, z0), _add_v(x1, y1, z0), _add_v(x2, y2, z0)
                top_to_bot[t0] = b0
                top_to_bot[t1] = b1
                top_to_bot[t2] = b2
                all_t.append((t0, t1, t2))
                all_t.append((b0, b2, b1))
                for u, v in ((t0, t1), (t1, t2), (t2, t0)):
                    cap_edges[(u, v)] = cap_edges.get((u, v), 0) + 1
            # Exact boundary edges of top cap -> guaranteed watertight 0-open-edge side walls
            for (u, v), cnt in cap_edges.items():
                if cap_edges.get((v, u), 0) == 0 and cnt == 1:
                    bu, bv = top_to_bot[u], top_to_bot[v]
                    all_t.append((bu, bv, v))
                    all_t.append((bu, v, u))

    if not all_t:
        return np.zeros((0, 3), dtype=np.float64), np.zeros((0, 3), dtype=np.int32)
    return np.array(all_v, dtype=np.float64), np.array(all_t, dtype=np.int32)


def _merge_meshes(items: List[Tuple[np.ndarray, np.ndarray]]) -> Tuple[np.ndarray, np.ndarray]:
    vs, ts = [], []
    off = 0
    for v, t in items:
        if len(v) == 0 or len(t) == 0:
            continue
        vs.append(v)
        ts.append(t + off)
        off += len(v)
    if not vs:
        return np.zeros((0, 3), dtype=np.float64), np.zeros((0, 3), dtype=np.int32)
    return np.vstack(vs), np.vstack(ts)


def _count_open_edges(tris: np.ndarray) -> int:
    if len(tris) == 0:
        return 0
    e0 = tris[:, [0, 1]]
    e1 = tris[:, [1, 2]]
    e2 = tris[:, [2, 0]]
    edges = np.vstack([e0, e1, e2])
    edges_sorted = np.sort(edges, axis=1)
    _, counts = np.unique(edges_sorted, axis=0, return_counts=True)
    return int(np.sum(counts != 2))


# ---------------------------------------------------------------------------
# Pure-NumPy PNG Rasterizer (Blueprint 2D + Simulated Painted Surface)
# ---------------------------------------------------------------------------
def _pack_3mf_bytes(plates_3d: List[Tuple[str, np.ndarray, np.ndarray]]) -> bytes:
    """Printer-preserving 3MF (NO Metadata/project_settings.config) with one object per stencil plate."""
    buf = io.BytesIO()
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as zf:
        zf.writestr(
            "[Content_Types].xml",
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<Types xmlns="http://schemas.openxmlformats.org/package/2006/content-types">\n'
            '  <Default Extension="rels" ContentType="application/vnd.openxmlformats-package.relationships+xml"/>\n'
            '  <Default Extension="model" ContentType="application/vnd.ms-package.3dmanufacturing-3dmodel+xml"/>\n'
            "</Types>",
        )
        zf.writestr(
            "_rels/.rels",
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<Relationships xmlns="http://schemas.openxmlformats.org/package/2006/relationships">\n'
            '  <Relationship Target="/3D/3dmodel.model" Id="rel0" Type="http://schemas.microsoft.com/3dmanufacturing/2013/01/3dmodel"/>\n'
            "</Relationships>",
        )
        objs_xml = []
        build_xml = []
        for idx, (name, verts, tris) in enumerate(plates_3d, start=1):
            if len(verts) == 0 or len(tris) == 0:
                continue
            v_lines = "\n".join(f'          <vertex x="{v[0]:.4f}" y="{v[1]:.4f}" z="{v[2]:.4f}"/>' for v in verts)
            t_lines = "\n".join(f'          <triangle v1="{int(t[0])}" v2="{int(t[1])}" v3="{int(t[2])}"/>' for t in tris)
            objs_xml.append(
                f'    <object id="{idx}" name="{name}" type="model">\n'
                f"      <mesh>\n        <vertices>\n{v_lines}\n        </vertices>\n"
                f"        <triangles>\n{t_lines}\n        </triangles>\n      </mesh>\n    </object>"
            )
            build_xml.append(f'    <item objectid="{idx}"/>')

        model_xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<model unit="millimeter" xml:lang="en-US" xmlns="http://schemas.microsoft.com/3dmanufacturing/core/2015/02">\n'
            f'  <metadata name="Application">{PLUGIN_NAME} v{PLUGIN_VERSION}</metadata>\n'
            "  <resources>\n" + "\n".join(objs_xml) + "\n  </resources>\n"
            "  <build>\n" + "\n".join(build_xml) + "\n  </build>\n</model>"
        )
        zf.writestr("3D/3dmodel.model", model_xml)
    return buf.getvalue()


def _pack_stl_bytes(verts: np.ndarray, tris: np.ndarray) -> bytes:
    header = f"{PLUGIN_NAME} v{PLUGIN_VERSION}".encode("ascii")[:80].ljust(80, b"\x00")
    out = bytearray(header)
    out.extend(struct.pack("<I", len(tris)))
    if len(tris):
        v0 = verts[tris[:, 0]]
        v1 = verts[tris[:, 1]]
        v2 = verts[tris[:, 2]]
        nrm = np.cross(v1 - v0, v2 - v0)
        nl = np.linalg.norm(nrm, axis=1, keepdims=True)
        nl[nl < 1e-12] = 1.0
        nrm = nrm / nl
        for i in range(len(tris)):
            out.extend(struct.pack("<12fH",
                float(nrm[i, 0]), float(nrm[i, 1]), float(nrm[i, 2]),
                float(v0[i, 0]), float(v0[i, 1]), float(v0[i, 2]),
                float(v1[i, 0]), float(v1[i, 1]), float(v1[i, 2]),
                float(v2[i, 0]), float(v2[i, 1]), float(v2[i, 2]),
                0,
            ))
    return bytes(out)


def _pack_svg_str(layers_data: List[Dict[str, Any]], plate_hex: str) -> str:
    paths = []
    minx_all, miny_all, maxx_all, maxy_all = 1e9, 1e9, -1e9, -1e9
    x_off = 0.0
    for li, ld in enumerate(layers_data):
        st = _shp_translate(ld["stencil_2d"], xoff=x_off)
        bx0, by0, bx1, by1 = st.bounds
        minx_all, miny_all = min(minx_all, bx0), min(miny_all, by0)
        maxx_all, maxy_all = max(maxx_all, bx1), max(maxy_all, by1)
        x_off += (bx1 - bx0) + 12.0
        for p in _iter_polys(st):
            d_parts = []
            for ring in [p.exterior] + list(p.interiors):
                rc = list(ring.coords)
                if len(rc) >= 3:
                    d_parts.append("M " + " L ".join(f"{x:.2f},{-y:.2f}" for x, y in rc) + " Z")
            if d_parts:
                paths.append(f'  <path d="{" ".join(d_parts)}" fill="{plate_hex}" fill-rule="evenodd" stroke="#0f172a" stroke-width="0.25"/>')
    w = max(20.0, maxx_all - minx_all + 10.0)
    h = max(20.0, maxy_all - miny_all + 10.0)
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" width="{w:.1f}mm" height="{h:.1f}mm" '
        f'viewBox="{minx_all - 5.0:.2f} {-maxy_all - 5.0:.2f} {w:.2f} {h:.2f}">\n'
        + "\n".join(paths) + "\n</svg>"
    )


# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# v2.0.0 Extra Decoupage & Planner Icons + Planner Templates
# ---------------------------------------------------------------------------
EXTRA_ICONS_V2: List[Dict[str, str]] = [
    {"id": "damask", "cat": "deco", "en": "Decoupage Damask", "pt": "Damasco Decoupage"},
    {"id": "botanical_leaf", "cat": "nature", "en": "Botanical Sprig", "pt": "Ramo Botânico"},
    {"id": "vintage_stamp", "cat": "deco", "en": "Vintage Postal Frame", "pt": "Selo Postal Vintage"},
    {"id": "cute_bear", "cat": "deco", "en": "Kawaii Bear", "pt": "Ursinho Kawaii"},
]
ICON_CATALOG.extend(EXTRA_ICONS_V2)

_ORIG_BUILD_ICON_POLY = _build_icon_poly


def _build_icon_poly(icon_id: str, size: float) -> _ShpPolygon:
    r = size * 0.45
    if icon_id == "damask":
        # Symmetrical ornamental flourish for decoupage & texture paste
        center = _shp_scale(_ShpPoint(0, 0).buffer(r * 0.42, quad_segs=18), xfact=0.65, yfact=1.15)
        top_f = _shp_scale(_ShpPoint(0, r * 0.62).buffer(r * 0.24, quad_segs=14), xfact=0.7, yfact=1.1)
        bot_f = _shp_scale(_ShpPoint(0, -r * 0.62).buffer(r * 0.24, quad_segs=14), xfact=0.7, yfact=1.1)
        wing_l = _shp_rotate(_shp_scale(_ShpPoint(-r * 0.48, r * 0.12).buffer(r * 0.34, quad_segs=14), xfact=0.55, yfact=1.1), 35.0)
        wing_r = _shp_rotate(_shp_scale(_ShpPoint(r * 0.48, r * 0.12).buffer(r * 0.34, quad_segs=14), xfact=0.55, yfact=1.1), -35.0)
        curl_l = _ShpPoint(-r * 0.62, -r * 0.34).buffer(r * 0.22, quad_segs=12)
        curl_r = _ShpPoint(r * 0.62, -r * 0.34).buffer(r * 0.22, quad_segs=12)
        cut_c = _shp_scale(_ShpPoint(0, 0).buffer(r * 0.18, quad_segs=12), xfact=0.65, yfact=1.1)
        g = _shp_unary_union([center, top_f, bot_f, wing_l, wing_r, curl_l, curl_r]).difference(cut_c)
        return g.buffer(0)
    if icon_id == "botanical_leaf":
        stem = _ShpLineString([(-r * 0.15, -r * 0.85), (0.0, 0.0), (r * 0.12, r * 0.82)]).buffer(r * 0.06, cap_style="round")
        parts = [stem]
        for yy, side, ang in [(-0.45, -1, 38), (-0.30, 1, -38), (0.05, -1, 35), (0.20, 1, -35), (0.52, -1, 30), (0.62, 1, -30)]:
            lf = _shp_scale(_ShpPoint(0, 0).buffer(r * 0.24, quad_segs=12), xfact=1.35, yfact=0.58)
            lf = _shp_rotate(lf, ang)
            lf = _shp_translate(lf, xoff=side * r * 0.34, yoff=yy * r)
            parts.append(lf)
        top_l = _shp_scale(_ShpPoint(r * 0.14, r * 0.86).buffer(r * 0.20, quad_segs=12), xfact=0.65, yfact=1.15)
        parts.append(top_l)
        return _shp_unary_union(parts).buffer(0)
    if icon_id == "vintage_stamp":
        outer = _rounded_rect(-r * 0.82, -r * 0.72, r * 0.82, r * 0.72, r * 0.08)
        inner = _rounded_rect(-r * 0.62, -r * 0.52, r * 0.62, r * 0.52, r * 0.04)
        notches = []
        for k in range(-4, 5):
            notches.append(_ShpPoint(k * r * 0.19, r * 0.74).buffer(r * 0.065, quad_segs=8))
            notches.append(_ShpPoint(k * r * 0.19, -r * 0.74).buffer(r * 0.065, quad_segs=8))
        for k in range(-3, 4):
            notches.append(_ShpPoint(-r * 0.84, k * r * 0.21).buffer(r * 0.065, quad_segs=8))
            notches.append(_ShpPoint(r * 0.84, k * r * 0.21).buffer(r * 0.065, quad_segs=8))
        frame = outer.difference(inner).difference(_shp_unary_union(notches))
        star = _star_poly(r * 0.28, r * 0.13, 5)
        return _shp_unary_union([frame, star]).buffer(0)
    if icon_id == "cute_bear":
        head = _shp_scale(_ShpPoint(0, -r * 0.08).buffer(r * 0.72, quad_segs=24), xfact=1.08, yfact=0.92)
        ear_l = _ShpPoint(-r * 0.58, r * 0.56).buffer(r * 0.28, quad_segs=16)
        ear_r = _ShpPoint(r * 0.58, r * 0.56).buffer(r * 0.28, quad_segs=16)
        ear_li = _ShpPoint(-r * 0.58, r * 0.56).buffer(r * 0.13, quad_segs=12)
        ear_ri = _ShpPoint(r * 0.58, r * 0.56).buffer(r * 0.13, quad_segs=12)
        snout = _shp_scale(_ShpPoint(0, -r * 0.22).buffer(r * 0.26, quad_segs=16), xfact=1.15, yfact=0.88)
        eye_l = _ShpPoint(-r * 0.30, r * 0.08).buffer(r * 0.085, quad_segs=10)
        eye_r = _ShpPoint(r * 0.30, r * 0.08).buffer(r * 0.085, quad_segs=10)
        nose = _shp_scale(_ShpPoint(0, -r * 0.14).buffer(r * 0.09, quad_segs=10), xfact=1.2, yfact=0.8)
        face = _shp_unary_union([head, ear_l, ear_r]).difference(_shp_unary_union([ear_li, ear_ri, snout, eye_l, eye_r])).union(nose)
        return face.buffer(0)
    return _ORIG_BUILD_ICON_POLY(icon_id, size)


PLANNER_TEMPLATES: List[Dict[str, str]] = [
    {"id": "bujo_master", "en": "Bullet Journal Master (Banners & Waves)", "pt": "Bullet Journal Completo (Banners & Ondas)"},
    {"id": "kawaii_bear", "en": "Kawaii Bear & Planner Icons", "pt": "Ursinho Kawaii & Ícones de Planner"},
    {"id": "dream_unicorn", "en": "Dream Unicorn & Stars", "pt": "Unicórnio & Estrelas"},
    {"id": "geo_shapes", "en": "Geometric Shapes & Checklists", "pt": "Formas Geométricas & Checklists"},
    {"id": "weekly_tracker", "en": "7-Day Habit Tracker & Headers", "pt": "Rastreador de Hábitos 7 Dias"},
    {"id": "decoupage_damask", "en": "Decoupage Botanical & Vintage", "pt": "Decoupage Botânico & Vintage"},
]


# ---------------------------------------------------------------------------
# Installed System Fonts Scanner & TTF/OTF Vectorizer (Zero Startup Popups)
# ---------------------------------------------------------------------------
_FONT_CACHE: Dict[str, Any] = {}
_WIN_FONT_LABELS: Dict[str, str] = {
    "arial": "Arial", "arialbd": "Arial Bold", "ariblk": "Arial Black",
    "bahnschrift": "Bahnschrift", "calibri": "Calibri", "calibrib": "Calibri Bold",
    "cambriab": "Cambria Bold", "comic": "Comic Sans MS", "comicbd": "Comic Sans MS Bold",
    "consolab": "Consolas Bold", "courbd": "Courier New Bold", "framd": "Franklin Gothic",
    "gabriola": "Gabriola (Script)", "georgia": "Georgia", "georgiab": "Georgia Bold",
    "impact": "Impact", "inkfree": "Ink Free", "mvboli": "MV Boli",
    "segoeprb": "Segoe Print Bold", "segoesc": "Segoe Script", "segoeuib": "Segoe UI Bold",
    "seguibl": "Segoe UI Black", "stencil": "Stencil", "tahomabd": "Tahoma Bold",
    "timesbd": "Times New Roman Bold", "trebucbd": "Trebuchet MS Bold", "verdanab": "Verdana Bold",
    "brushsci": "Brush Script MT", "vivaldi": "Vivaldi (Script)",
}


def _list_system_fonts() -> List[Dict[str, str]]:
    """Filename-only scan of installed .ttf/.otf fonts (0 file open() calls during listing)."""
    dirs: List[str] = []
    if os.name == "nt":
        windir = os.environ.get("WINDIR", "C:/Windows")
        dirs.append(os.path.join(windir, "Fonts"))
        localapp = os.environ.get("LOCALAPPDATA", "")
        if localapp:
            dirs.append(os.path.join(localapp, "Microsoft", "Windows", "Fonts"))
    else:
        dirs.extend([
            "/usr/share/fonts",
            os.path.expanduser("~/.local/share/fonts"),
            "/System/Library/Fonts",
            "/Library/Fonts",
            os.path.expanduser("~/Library/Fonts"),
        ])
    seen: Dict[str, str] = {}
    for d in dirs:
        if not d or not os.path.isdir(d):
            continue
        try:
            entries = [(d, fn) for fn in os.listdir(d)] if os.name == "nt" else [
                (dp, fn) for dp, _, fns in os.walk(d) for fn in fns
            ]
        except Exception:
            continue
        for dp, fn in entries:
            low = fn.lower()
            if not (low.endswith(".ttf") or low.endswith(".otf")):
                continue
            stem = os.path.splitext(fn)[0]
            label = _WIN_FONT_LABELS.get(stem.lower())
            if not label:
                label = stem.replace("_", " ").replace("-", " ").strip()
                if label.islower():
                    label = label.title()
            fp = os.path.join(dp, fn).replace("\\", "/")
            if label not in seen:
                seen[label] = fp
    return [{"label": k, "path": v} for k, v in sorted(seen.items(), key=lambda kv: kv[0].lower())][:250]


def _load_ttfont(font_path: str = "", custom_font_b64: str = "") -> Optional[Any]:
    if _TTFont is None:
        return None
    if custom_font_b64:
        key = f"b64:{len(custom_font_b64)}:{custom_font_b64[:24]}"
        if key not in _FONT_CACHE:
            try:
                raw = base64.b64decode(custom_font_b64)
                _FONT_CACHE[key] = _TTFont(io.BytesIO(raw))
            except Exception:
                return None
        return _FONT_CACHE[key]
    if font_path and os.path.isfile(font_path):
        if font_path not in _FONT_CACHE:
            try:
                _FONT_CACHE[font_path] = _TTFont(font_path)
            except Exception:
                return None
        return _FONT_CACHE[font_path]
    return None


def _glyph_to_poly_ttf(font: Any, ch: str) -> Tuple[Optional[Any], float]:
    cmap = font.getBestCmap() or {}
    gid = cmap.get(ord(ch))
    upm = float(font["head"].unitsPerEm)
    if not gid:
        return None, upm * 0.35
    gset = font.getGlyphSet()
    if gid not in gset:
        return None, upm * 0.35
    adv = float(font["hmtx"][gid][0])
    pen = _RecordingPen()
    gset[gid].draw(pen)
    contours: List[List[Tuple[float, float]]] = []
    cur: List[Tuple[float, float]] = []
    for op, pts in pen.value:
        if op == "moveTo":
            if len(cur) >= 3:
                contours.append(cur)
            cur = [pts[0]]
        elif op == "lineTo":
            cur.append(pts[0])
        elif op == "qCurveTo":
            p0 = cur[-1] if cur else (0.0, 0.0)
            for i in range(len(pts)):
                if i < len(pts) - 1:
                    ctrl = pts[i]
                    nxt = pts[i + 1]
                    p2 = nxt if i == len(pts) - 2 else ((ctrl[0] + nxt[0]) * 0.5, (ctrl[1] + nxt[1]) * 0.5)
                    for step in range(1, 5):
                        t = step / 4.0
                        mt = 1.0 - t
                        cur.append((mt * mt * p0[0] + 2 * mt * t * ctrl[0] + t * t * p2[0],
                                    mt * mt * p0[1] + 2 * mt * t * ctrl[1] + t * t * p2[1]))
                    p0 = p2
        elif op == "curveTo":
            p0 = cur[-1] if cur else (0.0, 0.0)
            p1, p2, p3 = pts
            for step in range(1, 6):
                t = step / 5.0
                mt = 1.0 - t
                cur.append((mt**3 * p0[0] + 3 * mt**2 * t * p1[0] + 3 * mt * t**2 * p2[0] + t**3 * p3[0],
                            mt**3 * p0[1] + 3 * mt**2 * t * p1[1] + 3 * mt * t**2 * p2[1] + t**3 * p3[1]))
        elif op in ("closePath", "endPath"):
            if len(cur) >= 3:
                contours.append(cur)
            cur = []
    if len(cur) >= 3:
        contours.append(cur)
    polys = []
    for c in contours:
        if len(c) >= 3:
            p = _ShpPolygon(c).buffer(0)
            if not p.is_empty and p.area > 1.0:
                polys.append(p)
    if not polys:
        return None, adv
    polys.sort(key=lambda p: p.area, reverse=True)
    res = None
    for p in polys:
        res = p if res is None else res.symmetric_difference(p).buffer(0)
    return res, adv


def _ttf_multiline_text_poly(
    text: str,
    max_w: float,
    max_h: float,
    font: Any,
    align: str = "center",
    line_spacing: float = 1.24,
    letter_spacing: float = 0.0,
    curve_deg: float = 0.0,
) -> Optional[Any]:
    lines = [ln.strip() for ln in str(text or "").splitlines() if ln.strip()]
    if not lines:
        return None
    upm = float(font["head"].unitsPerEm)
    extra_adv = upm * 0.65 * float(np.clip(letter_spacing, -0.18, 0.80))
    step_y = upm * line_spacing
    n_lines = len(lines)
    top_cy = (n_lines - 1) * step_y * 0.5
    line_polys: List[Tuple[Any, float, float]] = []
    for idx, ln in enumerate(lines):
        x_cur = 0.0
        glist: List[Tuple[Any, float]] = []
        for ch in ln:
            if ch == " ":
                x_cur += upm * 0.34 + max(0.0, extra_adv * 0.5)
                continue
            gp, adv = _glyph_to_poly_ttf(font, ch)
            if gp is not None and not gp.is_empty:
                glist.append((_shp_translate(gp, xoff=x_cur), x_cur + adv * 0.5))
            x_cur += max(upm * 0.15, adv + extra_adv)
        if glist:
            if abs(curve_deg) >= 3.0:
                u = _curve_glyph_list(glist, curve_deg, line_y_offset=top_cy - idx * step_y, char_h=upm * 0.72)
                if u is not None and not u.is_empty:
                    minx, miny, maxx, maxy = u.bounds
                    line_polys.append((u, maxx - minx, maxy - miny))
            else:
                u = _shp_unary_union([g for g, _ in glist]).buffer(0)
                minx, miny, maxx, maxy = u.bounds
                u = _shp_translate(u, xoff=-minx, yoff=-miny)
                line_polys.append((u, maxx - minx, maxy - miny))
    if not line_polys:
        return None
    if abs(curve_deg) >= 3.0:
        comb = _shp_unary_union([lp for lp, _, _ in line_polys]).buffer(0)
    else:
        max_lw = max(w for _, w, _ in line_polys)
        placed = []
        for i, (lp, lw, _) in enumerate(line_polys):
            if align == "left":
                dx = 0.0
            elif align == "right":
                dx = max_lw - lw
            else:
                dx = (max_lw - lw) * 0.5
            dy = (len(line_polys) - 1 - i) * step_y
            placed.append(_shp_translate(lp, xoff=dx, yoff=dy))
        comb = _shp_unary_union(placed).buffer(0)
    minx, miny, maxx, maxy = comb.bounds
    bw, bh = max(1e-3, maxx - minx), max(1e-3, maxy - miny)
    sc = min(max_w / bw, max_h / bh)
    comb = _shp_translate(comb, xoff=-(minx + maxx) * 0.5, yoff=-(miny + maxy) * 0.5)
    return _shp_scale(comb, xfact=sc, yfact=sc, origin=(0.0, 0.0)).buffer(0)


# ---------------------------------------------------------------------------
# Pen-Trace Slot Converter (Bullet Journal / Gel-Pen Drawing Mode)
# ---------------------------------------------------------------------------
def _to_pen_trace_slots(geom: Any, slot_mm: float = 1.2, dash_len: float = 18.0, gap_len: float = 2.6) -> Optional[Any]:
    """Converts solid shapes into pen-calibrated dashed outline slots with built-in micro-bridges."""
    if geom is None or geom.is_empty:
        return None
    half_w = float(np.clip(slot_mm * 0.5, 0.42, 1.2))
    segs: List[Any] = []
    for poly in _iter_polys(geom):
        rings = [poly.exterior] + list(poly.interiors)
        for ring in rings:
            ls = _ShpLineString(ring.coords)
            L = ls.length
            if L < 3.0:
                continue
            if L <= dash_len * 1.15:
                # Short closed loop: leave one small gap so the inner island stays connected!
                s0 = min(gap_len * 0.5, L * 0.12)
                s1 = max(s0 + 1.0, L - s0)
                sub = _sub_linestring(ls, s0, s1)
                if sub is not None:
                    segs.append(sub.buffer(half_w, cap_style="round", join_style="round"))
            else:
                n_dashes = max(2, int(round(L / (dash_len + gap_len))))
                stride = L / n_dashes
                eff_gap = min(gap_len, stride * 0.25)
                for k in range(n_dashes):
                    s0 = k * stride + eff_gap * 0.5
                    s1 = (k + 1) * stride - eff_gap * 0.5
                    if s1 - s0 > 1.2:
                        sub = _sub_linestring(ls, s0, s1)
                        if sub is not None:
                            segs.append(sub.buffer(half_w, cap_style="round", join_style="round"))
    if not segs:
        return None
    return _shp_unary_union(segs).buffer(0)


def _sub_linestring(ls: _ShpLineString, d0: float, d1: float) -> Optional[_ShpLineString]:
    if d1 <= d0 + 0.4:
        return None
    n_pts = max(4, int(math.ceil((d1 - d0) / 1.5)) + 1)
    pts = [ls.interpolate(d0 + (d1 - d0) * (i / (n_pts - 1))) for i in range(n_pts)]
    coords = [(p.x, p.y) for p in pts]
    return _ShpLineString(coords) if len(coords) >= 2 else None


# ---------------------------------------------------------------------------
# 6 Bullet Journal & Planner Stencil Card Templates
# ---------------------------------------------------------------------------
def _build_planner_template(tpl_id: str, cw: float, ch: float, slot_mm: float = 1.2) -> Optional[Any]:
    """Builds multi-element stationery/Bullet Journal stencil layouts inside [-cw/2, cw/2] x [-ch/2, ch/2]."""
    sw = float(np.clip(slot_mm * 0.5, 0.45, 1.0))
    parts: List[Any] = []
    if tpl_id == "kawaii_bear":
        # Top mini icons (star, house, heart, checkbox)
        top_y = ch * 0.34
        parts.append(_star_poly(min(cw, ch) * 0.08, min(cw, ch) * 0.036, 5, cx=-cw * 0.32, cy=top_y))
        parts.append(_heart_poly(min(cw, ch) * 0.14, min(cw, ch) * 0.12, cx=cw * 0.32, cy=top_y))
        # Banner ribbon across upper-middle
        by = ch * 0.16
        bw = cw * 0.78
        bh = ch * 0.11
        banner = _ShpPolygon([
            (-bw * 0.5, by - bh * 0.5), (bw * 0.5, by - bh * 0.5),
            (bw * 0.42, by), (bw * 0.5, by + bh * 0.5),
            (-bw * 0.5, by + bh * 0.5), (-bw * 0.42, by),
        ])
        parts.append(_to_pen_trace_slots(banner, slot_mm, dash_len=24.0, gap_len=2.4))
        # Kawaii Bear pen-trace outline in lower half (inspired by pink card!)
        bear = _build_icon_poly("cute_bear", min(cw * 0.82, ch * 0.54))
        bear = _shp_translate(bear, yoff=-ch * 0.19)
        bear_slots = _to_pen_trace_slots(bear, slot_mm, dash_len=16.0, gap_len=2.4)
        if bear_slots is not None:
            parts.append(bear_slots)
    elif tpl_id == "dream_unicorn":
        # Wave divider at top
        wy = ch * 0.34
        xs = np.linspace(-cw * 0.42, cw * 0.42, 25)
        wpts = [(float(x), float(wy + math.sin((i / 24.0) * 6.0 * math.pi) * (ch * 0.032))) for i, x in enumerate(xs)]
        parts.append(_ShpLineString(wpts).buffer(sw, cap_style="round"))
        # Stars & Crescent moon
        parts.append(_star_poly(min(cw, ch) * 0.075, min(cw, ch) * 0.034, 5, cx=-cw * 0.32, cy=ch * 0.16))
        parts.append(_star_poly(min(cw, ch) * 0.065, min(cw, ch) * 0.030, 5, cx=cw * 0.32, cy=ch * 0.18))
        moon = _ShpPoint(-cw * 0.30, -ch * 0.30).buffer(min(cw, ch) * 0.085, quad_segs=16).difference(
            _ShpPoint(-cw * 0.25, -ch * 0.28).buffer(min(cw, ch) * 0.075, quad_segs=16)
        )
        parts.append(moon)
        # Crown / cloud + heart outline in center
        cloud = _build_icon_poly("crown", min(cw * 0.64, ch * 0.42))
        cloud = _shp_translate(cloud, yoff=-ch * 0.06)
        cs = _to_pen_trace_slots(cloud, slot_mm, dash_len=15.0, gap_len=2.4)
        if cs is not None:
            parts.append(cs)
        # Progress pill bar at bottom
        parts.append(_rounded_rect(-cw * 0.34, -ch * 0.42, cw * 0.34, -ch * 0.34, 3.0))
    elif tpl_id == "geo_shapes":
        # Top geometric icons grid (inspired by yellow card!)
        cols = 4
        r_s = min(cw / 10.0, ch / 12.0)
        for ci, kind in enumerate(["hex", "tri", "circ", "heart"]):
            gx = -cw * 0.33 + ci * (cw * 0.22)
            gy = ch * 0.32
            if kind == "hex":
                parts.append(_reg_poly(6, r_s, 30.0, gx, gy))
            elif kind == "tri":
                parts.append(_reg_poly(3, r_s, 90.0, gx, gy))
            elif kind == "circ":
                parts.append(_ShpPoint(gx, gy).buffer(r_s * 0.88, quad_segs=18))
            else:
                parts.append(_heart_poly(r_s * 1.9, r_s * 1.7, gx, gy))
        # Zig-zag divider
        zy = ch * 0.12
        zpts = [(-cw * 0.40 + i * (cw * 0.80 / 12.0), zy + (ch * 0.035 if i % 2 == 0 else -ch * 0.035)) for i in range(13)]
        parts.append(_ShpLineString(zpts).buffer(sw, cap_style="round"))
        # 3 Checklist rows (checkbox + line)
        for ri in range(3):
            ry = -ch * 0.04 - ri * (ch * 0.14)
            parts.append(_rounded_rect(-cw * 0.40, ry - ch * 0.038, -cw * 0.28, ry + ch * 0.038, 1.5))
            parts.append(_rounded_rect(-cw * 0.22, ry - ch * 0.025, cw * 0.40, ry + ch * 0.025, 1.5))
    elif tpl_id == "weekly_tracker":
        # Title banner
        parts.append(_rounded_rect(-cw * 0.40, ch * 0.30, cw * 0.40, ch * 0.42, 3.5))
        # 7-day x 4-row habit tracker grid
        cell_w = (cw * 0.78) / 7.0
        cell_h = (ch * 0.46) / 4.0
        for r_i in range(4):
            for c_i in range(7):
                cx_g = -cw * 0.39 + (c_i + 0.5) * cell_w
                cy_g = ch * 0.16 - r_i * cell_h
                parts.append(_rounded_rect(cx_g - cell_w * 0.34, cy_g - cell_h * 0.34, cx_g + cell_w * 0.34, cy_g + cell_h * 0.34, 1.5))
        # Bottom mood circles (5 circles)
        for mi in range(5):
            mx = -cw * 0.32 + mi * (cw * 0.16)
            parts.append(_ShpPoint(mx, -ch * 0.36).buffer(min(cw, ch) * 0.052, quad_segs=16))
    elif tpl_id == "decoupage_damask":
        dm = _build_icon_poly("damask", min(cw * 0.72, ch * 0.62))
        parts.append(_shp_translate(dm, yoff=ch * 0.08))
        lf = _shp_rotate(_build_icon_poly("botanical_leaf", min(cw * 0.52, ch * 0.34)), 90.0)
        parts.append(_shp_translate(lf, yoff=-ch * 0.32))
    else:  # bujo_master
        # Banner + Wave + Checkboxes + Stars + Arrow + Progress bar
        parts.append(_rounded_rect(-cw * 0.40, ch * 0.30, cw * 0.40, ch * 0.41, 3.5))
        xs = np.linspace(-cw * 0.40, cw * 0.40, 25)
        wpts = [(float(x), float(ch * 0.18 + math.sin((i / 24.0) * 6.0 * math.pi) * (ch * 0.028))) for i, x in enumerate(xs)]
        parts.append(_ShpLineString(wpts).buffer(sw, cap_style="round"))
        # 4 icon badges
        for ci, ic_s in enumerate(["star", "heart", "circ", "hex"]):
            gx = -cw * 0.30 + ci * (cw * 0.20)
            gy = ch * 0.02
            rs = min(cw, ch) * 0.075
            if ic_s == "star":
                parts.append(_star_poly(rs, rs * 0.45, 5, gx, gy))
            elif ic_s == "heart":
                parts.append(_heart_poly(rs * 1.9, rs * 1.7, gx, gy))
            elif ic_s == "circ":
                parts.append(_ShpPoint(gx, gy).buffer(rs * 0.85, quad_segs=16))
            else:
                parts.append(_reg_poly(6, rs, 30.0, gx, gy))
        # 3 checklist rows
        for ri in range(3):
            ry = -ch * 0.14 - ri * (ch * 0.12)
            parts.append(_rounded_rect(-cw * 0.40, ry - ch * 0.032, -cw * 0.30, ry + ch * 0.032, 1.2))
            parts.append(_rounded_rect(-cw * 0.24, ry - ch * 0.022, cw * 0.40, ry + ch * 0.022, 1.2))
    valid = [p for p in parts if p is not None and not p.is_empty]
    return _shp_unary_union(valid).buffer(0) if valid else None


# ---------------------------------------------------------------------------
# v2.0.0 Plate Shapes (10 Shapes) + Finger Lift Tab + Discbound Punch
# ---------------------------------------------------------------------------
def _make_discbound_slot(edge_x: float, cy: float) -> _ShpPolygon:
    neck = _shp_box(edge_x - 1.0, cy - 1.5, edge_x + 4.4, cy + 1.5)
    head = _ShpPoint(edge_x + 5.8, cy).buffer(3.2, quad_segs=14)
    return neck.union(head).buffer(0)


def _build_plate_poly_v2(
    shape: str,
    w: float,
    h: float,
    corner_r: float = 5.0,
    hang_hole: bool = False,
    reg_marks: bool = False,
    lift_tab: str = "none",
    discbound_punch: bool = False,
) -> Tuple[_ShpPolygon, _ShpPolygon]:
    if shape == "square":
        s = max(w, h)
        plate = _rounded_rect(-s * 0.5, -s * 0.5, s * 0.5, s * 0.5, corner_r)
        safe = _shp_box(-s * 0.5, -s * 0.5, s * 0.5, s * 0.5)
    elif shape == "round":
        rad = min(w, h) * 0.5
        plate = _ShpPoint(0, 0).buffer(rad, quad_segs=32)
        safe = _ShpPoint(0, 0).buffer(rad, quad_segs=24)
    elif shape == "coffee":
        rad = min(w, h) * 0.5
        disc = _ShpPoint(0, 0).buffer(rad, quad_segs=32)
        handle = _rounded_rect(rad * 0.72, -10.0, rad + 22.0, 10.0, 5.5)
        grip_hole = _ShpPoint(rad + 12.5, 0.0).buffer(3.2, quad_segs=12)
        plate = _shp_unary_union([disc, handle]).difference(grip_hole).buffer(0)
        safe = _ShpPoint(0, 0).buffer(rad, quad_segs=24)
    elif shape == "hexagon":
        rad = min(w, h) * 0.52
        plate = _reg_poly(6, rad, 30.0)
        safe = _reg_poly(6, rad, 30.0)
    elif shape == "corner_l":
        # Decoupage L-Corner stencil for MDF boxes & trays
        arm = max(28.0, min(w, h) * 0.42)
        v_bar = _rounded_rect(-w * 0.5, -h * 0.5, -w * 0.5 + arm, h * 0.5, corner_r)
        h_bar = _rounded_rect(-w * 0.5, h * 0.5 - arm, w * 0.5, h * 0.5, corner_r)
        plate = v_bar.union(h_bar).buffer(0)
        safe = plate
    elif shape == "border_strip":
        # Repeatable decoupage border strip with triangular alignment notches on both ends
        bh = min(h, max(36.0, w * 0.34))
        plate = _rounded_rect(-w * 0.5, -bh * 0.5, w * 0.5, bh * 0.5, min(corner_r, 4.0))
        n_l = _ShpPolygon([(-w * 0.5 - 1.0, -3.5), (-w * 0.5 + 4.5, 0.0), (-w * 0.5 - 1.0, 3.5)])
        n_r = _ShpPolygon([(w * 0.5 + 1.0, -3.5), (w * 0.5 - 4.5, 0.0), (w * 0.5 + 1.0, 3.5)])
        plate = plate.difference(n_l.union(n_r)).buffer(0)
        safe = _shp_box(-w * 0.5 + 6.0, -bh * 0.5, w * 0.5 - 6.0, bh * 0.5)
    elif shape == "arch_card":
        # Cute Stationery Arch Tag Card (inspired by blue/yellow Bullet Journal cards!)
        arch_r = w * 0.5
        body_top = max(-h * 0.1, h * 0.5 - arch_r * 0.65)
        body = _rounded_rect(-w * 0.5, -h * 0.5, w * 0.5, body_top, min(corner_r, 6.0))
        arch = _shp_scale(_ShpPoint(0.0, body_top).buffer(arch_r, quad_segs=28), xfact=1.0, yfact=0.65)
        plate = body.union(arch).buffer(0)
        safe = _shp_box(-w * 0.48, -h * 0.48, w * 0.48, h * 0.44)
    elif shape == "toast_card":
        # Kawaii Toast / Cloud-Top Card (inspired by pink bear card!)
        body = _rounded_rect(-w * 0.5, -h * 0.5, w * 0.5, h * 0.34, min(corner_r, 5.0))
        ear_l = _ShpPoint(-w * 0.28, h * 0.32).buffer(w * 0.24, quad_segs=18)
        ear_r = _ShpPoint(w * 0.28, h * 0.32).buffer(w * 0.24, quad_segs=18)
        mid_t = _ShpPoint(0.0, h * 0.36).buffer(w * 0.26, quad_segs=18)
        plate = _shp_unary_union([body, ear_l, ear_r, mid_t]).buffer(0)
        safe = _shp_box(-w * 0.46, -h * 0.46, w * 0.46, h * 0.42)
    elif shape == "bookmark_card":
        bw = min(w, 60.0)
        bh = max(h, 130.0)
        plate = _rounded_rect(-bw * 0.5, -bh * 0.5, bw * 0.5, bh * 0.5, min(corner_r, 7.0))
        safe = _shp_box(-bw * 0.48, -bh * 0.48, bw * 0.48, bh * 0.48)
    elif shape == "tile_repeat":
        # Seamless Modular Repeat Wall / Tile Stencil with 4-side keyed registration notches
        s = max(w, h)
        plate = _rounded_rect(-s * 0.5, -s * 0.5, s * 0.5, s * 0.5, min(corner_r, 3.0))
        notches = [
            _ShpPolygon([(-s * 0.5 - 1.0, -4.0), (-s * 0.5 + 5.0, 0.0), (-s * 0.5 - 1.0, 4.0)]),
            _ShpPolygon([(s * 0.5 + 1.0, -4.0), (s * 0.5 - 5.0, 0.0), (s * 0.5 + 1.0, 4.0)]),
            _ShpPolygon([(-4.0, s * 0.5 + 1.0), (0.0, s * 0.5 - 5.0), (4.0, s * 0.5 + 1.0)]),
            _ShpPolygon([(-4.0, -s * 0.5 - 1.0), (0.0, -s * 0.5 + 5.0), (4.0, -s * 0.5 - 1.0)]),
        ]
        plate = plate.difference(_shp_unary_union(notches)).buffer(0)
        safe = _shp_box(-s * 0.5 + 7.5, -s * 0.5 + 7.5, s * 0.5 - 7.5, s * 0.5 - 7.5)
    elif shape == "curved_wrap":
        # Curved Cylindrical Wrap Stencil for Mugs / Bottles / Tumblers
        plate = _rounded_rect(-w * 0.5, -h * 0.5, w * 0.5, h * 0.5, min(corner_r, 4.0))
        safe = _shp_box(-w * 0.5, -h * 0.5, w * 0.5, h * 0.5)
    else:  # rect
        plate = _rounded_rect(-w * 0.5, -h * 0.5, w * 0.5, h * 0.5, corner_r)
        safe = _shp_box(-w * 0.5, -h * 0.5, w * 0.5, h * 0.5)

    # Optional Finger Lift Tab (from 3D Print Academy 04:22 — lift stencil without touching wet spray!)
    if lift_tab == "corner" and shape != "coffee":
        minx, miny, maxx, maxy = plate.bounds
        tab = _ShpPoint(maxx - 4.0, maxy - 4.0).buffer(11.0, quad_segs=20)
        plate = plate.union(tab).buffer(0)
    elif lift_tab == "side" and shape != "coffee":
        minx, miny, maxx, maxy = plate.bounds
        tab = _rounded_rect(maxx - 4.0, -13.0, maxx + 14.0, 13.0, 6.0)
        plate = plate.union(tab).buffer(0)

    # Optional Discbound side punch (25.4mm pitch mushroom slots to clip into Discbound notebooks!)
    if discbound_punch and shape not in ("round", "coffee", "hexagon", "corner_l"):
        minx, miny, maxx, maxy = plate.bounds
        span_h = maxy - miny
        n_s = max(2, int((span_h - 16.0) // 25.4) + 1)
        tot = (n_s - 1) * 25.4
        slots = [_make_discbound_slot(minx, -tot * 0.5 + i * 25.4) for i in range(n_s)]
        plate = plate.difference(_shp_unary_union(slots)).buffer(0)
        safe = safe.difference(_shp_box(minx - 2.0, miny - 2.0, minx + 12.0, maxy + 2.0)).buffer(0)

    if hang_hole and shape != "coffee":
        minx, miny, maxx, maxy = plate.bounds
        hy = maxy - 6.5
        plate = plate.difference(_ShpPoint(0.0, hy).buffer(2.6, quad_segs=12)).buffer(0)

    if reg_marks:
        minx, miny, maxx, maxy = safe.bounds
        ins = 7.0
        marks = []
        for cx_m, cy_m in [(minx + ins, maxy - ins), (maxx - ins, maxy - ins), (minx + ins, miny + ins), (maxx - ins, miny + ins)]:
            if safe.contains(_ShpPoint(cx_m, cy_m)):
                c1 = _shp_box(cx_m - 3.0, cy_m - 0.65, cx_m + 3.0, cy_m + 0.65)
                c2 = _shp_box(cx_m - 0.65, cy_m - 3.0, cx_m + 0.65, cy_m + 3.0)
                marks.append(c1.union(c2))
        if marks:
            plate = plate.difference(_shp_unary_union(marks)).buffer(0)

    return plate, safe


# ---------------------------------------------------------------------------
# 3D Block-Print & Fabric Stamp Builder (Mirror + Contour + Snap-Fit Handle + Keyed Reg Jig)
# ---------------------------------------------------------------------------
def _build_stamp_3d_parts(
    art_poly: Optional[Any],
    plate_poly: _ShpPolygon,
    stamp_base_style: str,
    stamp_mirror: bool,
    base_th: float,
    relief_mm: float,
    handle_style: str,
    reg_jig: bool,
    contour_pad: float = 4.0,
) -> Dict[str, Any]:
    """Builds watertight 3D stamp, optional snap-fit handle, and optional keyed registration jig."""
    art_work = art_poly
    if stamp_mirror and art_work is not None and not art_work.is_empty:
        art_work = _shp_scale(art_work, xfact=-1.0, yfact=1.0, origin=(0.0, 0.0)).buffer(0)

    if stamp_base_style == "contour" and art_work is not None and not art_work.is_empty:
        # Anti-smudge contour-cut base hugging the artwork (convex-bridged if disconnected)
        raw_base = art_work.buffer(contour_pad, quad_segs=14).buffer(0)
        polys = _iter_polys(raw_base)
        if len(polys) > 1:
            raw_base = raw_base.convex_hull.buffer(2.0, quad_segs=12).buffer(0)
        stamp_base = raw_base
    else:
        stamp_base = plate_poly

    # Optional recessed snap-fit socket in bottom of base (z=0..1.6mm) so handle snaps in with ZERO supports!
    has_handle = handle_style in ("knob", "bar")
    bx0, by0, bx1, by1 = stamp_base.bounds
    bw, bh = bx1 - bx0, by1 - by0
    bcx, bcy = (bx0 + bx1) * 0.5, (by0 + by1) * 0.5

    parts_out: List[Tuple[str, np.ndarray, np.ndarray, str]] = []
    if has_handle and base_th >= 2.6:
        sock_w = min(22.0, bw * 0.35) if handle_style == "knob" else min(max(36.0, bw * 0.45), 90.0)
        sock_h = min(14.0, bh * 0.25)
        socket = _rounded_rect(bcx - sock_w * 0.5, bcy - sock_h * 0.5, bcx + sock_w * 0.5, bcy + sock_h * 0.5, 2.5)
        base_bot = stamp_base.difference(socket).buffer(0)
        v_b1, t_b1 = _extrude_poly_2d(base_bot, 0.0, 1.6)
        v_b2, t_b2 = _extrude_poly_2d(stamp_base, 1.6, base_th)
        stamp_meshes = [(v_b1, t_b1), (v_b2, t_b2)]
    else:
        v_b, t_b = _extrude_poly_2d(stamp_base, 0.0, base_th)
        stamp_meshes = [(v_b, t_b)]

    if art_work is not None and not art_work.is_empty:
        art_clipped = art_work.intersection(stamp_base).buffer(0)
        if not art_clipped.is_empty:
            v_r, t_r = _extrude_poly_2d(art_clipped, base_th, base_th + relief_mm)
            stamp_meshes.append((v_r, t_r))

    v_st, t_st = _merge_meshes(stamp_meshes)
    parts_out.append(("Stamp_Block", v_st, t_st, "#ea580c"))
    cursor_x = bx1 + 14.0

    # Separate Snap-Fit Handle printed flat on the build plate (0 supports!)
    if has_handle:
        tol = 0.28
        if handle_style == "knob":
            pw_h = min(22.0, bw * 0.35) - tol * 2.0
            ph_h = min(14.0, bh * 0.25) - tol * 2.0
            hx = cursor_x + 18.0
            flange = _ShpPoint(hx, 0.0).buffer(16.0, quad_segs=24)
            stem = _ShpPoint(hx, 0.0).buffer(8.5, quad_segs=20)
            peg = _rounded_rect(hx - pw_h * 0.5, -ph_h * 0.5, hx + pw_h * 0.5, ph_h * 0.5, 2.0)
            v1, t1 = _extrude_poly_2d(flange, 0.0, 4.0)
            v2, t2 = _extrude_poly_2d(stem, 4.0, 22.0)
            v3, t3 = _extrude_poly_2d(peg, 22.0, 23.5)
            vh, th = _merge_meshes([(v1, t1), (v2, t2), (v3, t3)])
            parts_out.append(("Stamp_Knob_Handle", vh, th, "#f97316"))
            cursor_x = hx + 28.0
        else:  # bar handle
            pw_h = min(max(36.0, bw * 0.45), 90.0) - tol * 2.0
            ph_h = min(14.0, bh * 0.25) - tol * 2.0
            hx = cursor_x + pw_h * 0.5 + 8.0
            grip = _rounded_rect(hx - pw_h * 0.5 - 4.0, -9.0, hx + pw_h * 0.5 + 4.0, 9.0, 5.0)
            neck = _rounded_rect(hx - pw_h * 0.5, -ph_h * 0.5, hx + pw_h * 0.5, ph_h * 0.5, 2.0)
            v1, t1 = _extrude_poly_2d(grip, 0.0, 14.0)
            v2, t2 = _extrude_poly_2d(neck, 14.0, 16.0)
            vh, th = _merge_meshes([(v1, t1), (v2, t2)])
            parts_out.append(("Stamp_Grip_Bar", vh, th, "#f97316"))
            cursor_x = hx + pw_h * 0.5 + 16.0

    # Optional Keyed Registration Ring / Alignment Frame (inspired by orange ring at 0:02!)
    if reg_jig:
        jig_outer = stamp_base.buffer(11.0, quad_segs=20).buffer(0)
        jig_inner = stamp_base.buffer(0.45, quad_segs=18).buffer(0)
        # Orientation key notch at bottom-right so stamp always aligns identically
        key_notch = _ShpPoint(bx1 - bw * 0.18, by0 + bh * 0.12).buffer(5.5, quad_segs=14)
        jig_2d = jig_outer.difference(jig_inner).difference(key_notch).buffer(0)
        jx0, jy0, jx1, jy1 = jig_2d.bounds
        jw = jx1 - jx0
        jig_shifted = _shp_translate(jig_2d, xoff=cursor_x + jw * 0.5 - (jx0 + jx1) * 0.5)
        vj, tj = _extrude_poly_2d(jig_shifted, 0.0, max(2.2, base_th * 0.75))
        parts_out.append(("Stamp_Registration_Jig", vj, tj, "#fb923c"))

    return {"parts": parts_out, "stamp_base": stamp_base, "art_mirrored": art_work}


# ---------------------------------------------------------------------------
# Crisp Retina Vector SVG 2D Studio Preview (T-Shirt, Notebook, Concrete, Coffee, Wood)
# ---------------------------------------------------------------------------
def _poly_to_svg_d(geom: Any, sx_fn: Any, sy_fn: Any) -> str:
    segs: List[str] = []
    for p in _iter_polys(geom):
        for ring in [p.exterior] + list(p.interiors):
            coords = list(ring.coords)
            if len(coords) < 3:
                continue
            parts = [f"M{sx_fn(coords[0][0]):.2f},{sy_fn(coords[0][1]):.2f}"]
            for x, y in coords[1:]:
                parts.append(f"L{sx_fn(x):.2f},{sy_fn(y):.2f}")
            parts.append("Z")
            segs.append("".join(parts))
    return " ".join(segs)


def _render_2d_svg_preview(
    layers_data: List[Dict[str, Any]],
    product_mode: str = "stencil",
    view_mode: str = "painted",
    surface: str = "concrete",
    plate_hex: str = "#1f6f5c",
    active_layer: int = 0,
    stamp_art_unmirrored: Optional[Any] = None,
    stamp_base: Optional[Any] = None,
) -> Tuple[str, Dict[str, float]]:
    W = H = 400.0
    safe_idx = 0 if active_layer < 0 else min(active_layer, len(layers_data) - 1)
    ld0 = layers_data[safe_idx]
    ref_poly = stamp_base if (product_mode in ("stamp", "cutter") and stamp_base is not None) else ld0["plate_poly"]
    minx, miny, maxx, maxy = ref_poly.bounds
    pw = max(10.0, maxx - minx)
    ph = max(10.0, maxy - miny)
    cx, cy = (minx + maxx) * 0.5, (miny + maxy) * 0.5
    origin_x, origin_y = W * 0.5, H * 0.5
    if view_mode == "painted" and surface in ("tshirt_white", "tshirt_black"):
        # Fit artwork cleanly inside the T-Shirt chest area (torso x=104..296, chest y=90..290)
        sc = min(162.0 / pw, 185.0 / ph)
        origin_y = 190.0
    elif view_mode == "painted" and surface == "coffee":
        # Fit artwork cleanly inside the latte foam circle (r=154)
        sc = min(210.0 / pw, 210.0 / ph)
    else:
        pad = 26.0
        sc = min((W - 2.0 * pad) / pw, (H - 2.0 * pad) / ph)

    def sx(x: float) -> float:
        return origin_x + (x - cx) * sc

    def sy(y: float) -> float:
        return origin_y - (y - cy) * sc

    vp_map = {"w": W, "h": H, "cx": cx, "cy": cy, "sc": sc}
    body: List[str] = []

    if view_mode == "painted":
        if surface in ("tshirt_white", "tshirt_black"):
            is_blk = surface == "tshirt_black"
            bg = "#1e293b" if not is_blk else "#e2e8f0"
            shirt = "#f8fafc" if not is_blk else "#18181b"
            shirt_str = "#cbd5e1" if not is_blk else "#3f3f46"
            ink = "#111827" if not is_blk else "#f8fafc"
            body.append(f'<rect width="{W}" height="{H}" fill="{bg}"/>')
            # Stylized T-Shirt silhouette
            body.append(
                f'<path d="M120,28 L162,22 Q200,52 238,22 L280,28 L372,88 L342,158 L296,130 L296,386 L104,386 L104,130 L58,158 L28,88 Z" '
                f'fill="{shirt}" stroke="{shirt_str}" stroke-width="2" filter="url(#sh)"/>'
            )
            if product_mode == "stamp" and stamp_art_unmirrored is not None:
                d_art = _poly_to_svg_d(stamp_art_unmirrored, sx, sy)
                if d_art:
                    body.append(f'<path d="{d_art}" fill="{ink}" fill-rule="evenodd" opacity="0.92"/>')
            else:
                for ld in layers_data:
                    d_c = _poly_to_svg_d(ld.get("cut_final"), sx, sy)
                    if d_c:
                        body.append(f'<path d="{d_c}" fill="{ink}" fill-rule="evenodd" opacity="0.90"/>')
        elif surface == "notebook":
            body.append(f'<rect width="{W}" height="{H}" fill="#fdf2f8"/>')
            # Dotted Bullet Journal grid
            body.append('<rect width="400" height="400" fill="url(#dotGrid)"/>')
            ink = "#334155"
            d_c = _poly_to_svg_d(ld0.get("cut_final"), sx, sy)
            if d_c:
                body.append(f'<path d="{d_c}" fill="{ink}" fill-rule="evenodd" opacity="0.88"/>')
        elif surface == "coffee":
            body.append(f'<rect width="{W}" height="{H}" fill="#292524"/>')
            body.append('<circle cx="200" cy="200" r="172" fill="#f5f5f4" stroke="#d6d3d1" stroke-width="8" filter="url(#sh)"/>')
            body.append('<circle cx="200" cy="200" r="154" fill="url(#latteGrad)"/>')
            d_c = _poly_to_svg_d(ld0.get("cut_final"), sx, sy)
            if d_c:
                body.append(f'<path d="{d_c}" fill="#5c2d16" fill-rule="evenodd" opacity="0.86"/>')
        elif surface == "wood":
            body.append(f'<rect width="{W}" height="{H}" fill="url(#woodGrad)"/>')
            ink = "#faf7f2" if product_mode == "stencil" else "#3b2314"
            art_g = stamp_art_unmirrored if (product_mode == "stamp" and stamp_art_unmirrored is not None) else ld0.get("cut_final")
            d_c = _poly_to_svg_d(art_g, sx, sy)
            if d_c:
                body.append(f'<path d="{d_c}" fill="{ink}" fill-rule="evenodd" filter="url(#pasteSh)" opacity="0.93"/>')
        elif product_mode == "cutter" and stamp_base is not None:
            # Baked Cookie / Fondant Mockup for Cookie Cutter + Embosser 2-in-1
            body.append(f'<rect width="{W}" height="{H}" fill="#1e293b"/>')
            d_cookie = _poly_to_svg_d(stamp_base, sx, sy)
            if d_cookie:
                body.append(f'<path d="{d_cookie}" fill="url(#cookieGrad)" stroke="#92400e" stroke-width="2.5" fill-rule="evenodd" filter="url(#sh)"/>')
            if stamp_art_unmirrored is not None:
                d_emb = _poly_to_svg_d(stamp_art_unmirrored, sx, sy)
                if d_emb:
                    body.append(f'<path d="{d_emb}" fill="#b45309" stroke="#78350f" stroke-width="0.8" fill-rule="evenodd" opacity="0.72"/>')
        else:  # concrete / multi-layer Banksy composite
            body.append(f'<rect width="{W}" height="{H}" fill="url(#concGrad)"/>')
            # Rich 4-tone Banksy palette (Dark, Mid, Accent, Highlight)
            paint_cols = ["#0f172a", "#0284c7", "#ef4444", "#f8fafc"]
            if product_mode == "stamp" and stamp_art_unmirrored is not None:
                d_c = _poly_to_svg_d(stamp_art_unmirrored, sx, sy)
                if d_c:
                    body.append(f'<path d="{d_c}" fill="#111827" fill-rule="evenodd" opacity="0.92"/>')
            else:
                iter_list = [(safe_idx, ld0)] if (active_layer >= 0 and len(layers_data) > 1) else list(reversed(list(enumerate(layers_data))))
                for li, ld in iter_list:
                    d_c = _poly_to_svg_d(ld.get("cut_final"), sx, sy)
                    if d_c:
                        col = "#f8fafc" if len(layers_data) == 1 else paint_cols[li % 4]
                        body.append(f'<path d="{d_c}" fill="{col}" fill-rule="evenodd" opacity="0.92"/>')
    else:
        # Blueprint / Cut CAD View
        body.append(f'<rect width="{W}" height="{H}" fill="#0f172a"/>')
        body.append('<rect width="400" height="400" fill="url(#cadGrid)"/>')
        if product_mode == "cutter" and stamp_base is not None:
            d_b = _poly_to_svg_d(stamp_base, sx, sy)
            body.append(f'<path d="{d_b}" fill="rgba(14,165,233,0.18)" stroke="#38bdf8" stroke-width="2.2" fill-rule="evenodd" filter="url(#sh)"/>')
            if stamp_art_unmirrored is not None:
                d_a = _poly_to_svg_d(stamp_art_unmirrored, sx, sy)
                body.append(f'<path d="{d_a}" fill="#f59e0b" stroke="#fef3c7" stroke-width="0.8" fill-rule="evenodd"/>')
        elif product_mode == "stamp" and stamp_base is not None:
            d_b = _poly_to_svg_d(stamp_base, sx, sy)
            body.append(f'<path d="{d_b}" fill="#9a3412" stroke="#fdba74" stroke-width="1.2" fill-rule="evenodd" filter="url(#sh)"/>')
            if stamp_art_unmirrored is not None:
                d_a = _poly_to_svg_d(stamp_art_unmirrored, sx, sy)
                body.append(f'<path d="{d_a}" fill="#fb923c" stroke="#fff7ed" stroke-width="0.7" fill-rule="evenodd"/>')
        else:
            d_s = _poly_to_svg_d(ld0["stencil_2d"], sx, sy)
            body.append(f'<path d="{d_s}" fill="{plate_hex}" stroke="rgba(255,255,255,0.45)" stroke-width="0.9" fill-rule="evenodd" filter="url(#sh)"/>')
            for br in ([ld0["bridges_poly"]] if ld0.get("bridges_poly") is not None else []):
                d_br = _poly_to_svg_d(br, sx, sy)
                if d_br:
                    body.append(f'<path d="{d_br}" fill="#22c55e" opacity="0.88"/>')

    svg = (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {int(W)} {int(H)}" width="{int(W)}" height="{int(H)}">'
        f'<defs>'
        f'<filter id="sh" x="-12%" y="-12%" width="128%" height="128%"><feDropShadow dx="0" dy="5" stdDeviation="6" flood-color="#000" flood-opacity="0.32"/></filter>'
        f'<filter id="pasteSh" x="-8%" y="-8%" width="120%" height="120%"><feDropShadow dx="1" dy="1.8" stdDeviation="1.2" flood-color="#000" flood-opacity="0.35"/></filter>'
        f'<linearGradient id="concGrad" x1="0" y1="0" x2="1" y2="1"><stop offset="0%" stop-color="#78716c"/><stop offset="100%" stop-color="#57534e"/></linearGradient>'
        f'<linearGradient id="woodGrad" x1="0" y1="0" x2="1" y2="1"><stop offset="0%" stop-color="#c69c6d"/><stop offset="100%" stop-color="#9c6f44"/></linearGradient>'
        f'<radialGradient id="latteGrad" cx="45%" cy="40%" r="60%"><stop offset="0%" stop-color="#f5e6d3"/><stop offset="100%" stop-color="#d6b28d"/></radialGradient><radialGradient id="cookieGrad" cx="42%" cy="38%" r="65%"><stop offset="0%" stop-color="#f5c97b"/><stop offset="100%" stop-color="#d98a36"/></radialGradient>'
        f'<pattern id="dotGrid" width="16" height="16" patternUnits="userSpaceOnUse"><circle cx="8" cy="8" r="1.1" fill="#cbd5e1"/></pattern>'
        f'<pattern id="cadGrid" width="20" height="20" patternUnits="userSpaceOnUse"><path d="M 20 0 L 0 0 0 20" fill="none" stroke="rgba(148,163,184,0.12)" stroke-width="0.7"/></pattern>'
        f'</defs>'
        f'{"".join(body)}'
        f'</svg>'
    )
    b64 = "data:image/svg+xml;base64," + base64.b64encode(svg.encode("utf-8")).decode("ascii")
    return b64, vp_map


def _pack_preview_3d_v2(parts: List[Tuple[str, np.ndarray, np.ndarray, str]], bed_mm: float = 256.0) -> Dict[str, Any]:
    if not parts:
        return {"parts": [], "radius": 50.0, "z_min": 0.0, "bed_mm": float(bed_mm)}
    all_v = np.vstack([v for _, v, _, _ in parts if len(v) > 0])
    bmin, bmax = all_v.min(axis=0), all_v.max(axis=0)
    center = (bmin + bmax) * 0.5
    rad = float(max(10.0, np.linalg.norm(bmax - bmin) * 0.5))
    out = []
    for name, v, t, col in parts:
        vc = np.round(v - center, 2)
        out.append({"name": name, "color": col, "v": vc.ravel().tolist(), "t": t.ravel().tolist()})
    return {"parts": out, "radius": round(rad, 2), "z_min": round(float(bmin[2] - center[2]), 2), "bed_mm": float(bed_mm)}


# ---------------------------------------------------------------------------
# Main Engine Class (v2.0.0)
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# v3.0.0: Curved Cylindrical Wrap Stencil Bender (0 Supports, 0 Open Edges)
# ---------------------------------------------------------------------------
def _extrude_curved_stencil(geom: Any, thickness: float, cyl_diam_mm: float = 82.0) -> Tuple[np.ndarray, np.ndarray]:
    """Segmentize and bend a 2D stencil cleanly onto a vertical standing cylinder arc.

    Stands vertically on the build plate (Z = y - y_min) so it prints 100% support-free
    with 0 open edges and exact mug/bottle/tumbler curvature.
    """
    radius = max(25.0, float(cyl_diam_mm) * 0.5)
    # Segmentize geometry finely so curved triangles stay silky smooth along X
    try:
        g_seg = geom.segmentize(5.0)
    except Exception:
        g_seg = geom
    v_flat, t_flat = _extrude_poly_2d(g_seg, 0.0, thickness)
    if len(v_flat) == 0 or len(t_flat) == 0:
        return v_flat, t_flat

    # Subdivide long triangles along X so faces hug the cylinder arc smoothly (0 open edges)
    verts = v_flat.astype(np.float64)
    tris = t_flat.astype(np.int32)
    for _ in range(4):
        p0 = verts[tris[:, 0]]
        p1 = verts[tris[:, 1]]
        p2 = verts[tris[:, 2]]
        dx = np.maximum(np.abs(p0[:, 0] - p1[:, 0]), np.maximum(np.abs(p1[:, 0] - p2[:, 0]), np.abs(p2[:, 0] - p0[:, 0])))
        if float(dx.max()) <= 3.8 or len(tris) > 25000:
            break
        # Uniform 1-to-4 midpoint split keeps mesh 100% conformal (0 T-junctions, 0 open edges!)
        edge_map: Dict[Tuple[int, int], int] = {}
        new_verts = verts.tolist()
        new_tris: List[Tuple[int, int, int]] = []
        def _mid(a: int, b: int) -> int:
            k = (a, b) if a < b else (b, a)
            idx = edge_map.get(k)
            if idx is None:
                va, vb = verts[a], verts[b]
                idx = len(new_verts)
                new_verts.append([(va[0] + vb[0]) * 0.5, (va[1] + vb[1]) * 0.5, (va[2] + vb[2]) * 0.5])
                edge_map[k] = idx
            return idx
        for a, b, c in tris.tolist():
            ab = _mid(a, b)
            bc = _mid(b, c)
            ca = _mid(c, a)
            new_tris.append((a, ab, ca))
            new_tris.append((ab, b, bc))
            new_tris.append((ca, bc, c))
            new_tris.append((ab, bc, ca))
        verts = np.asarray(new_verts, dtype=np.float64)
        tris = np.asarray(new_tris, dtype=np.int32)

    # Map (x, y, z) -> vertical standing cylinder arc:
    # theta = x / R, r_v = R + z, X = r_v * sin(theta), Y = r_v * cos(theta) - R, Z = y - y_min
    theta = verts[:, 0] / radius
    r_v = radius + verts[:, 2]
    y_min = float(verts[:, 1].min())
    out_v = np.empty_like(verts)
    out_v[:, 0] = r_v * np.sin(theta)
    out_v[:, 1] = r_v * np.cos(theta) - radius
    out_v[:, 2] = verts[:, 1] - y_min
    # Jacobian det of (x,y,z)->(X,Y,Z) is -r_v/R < 0 (orientation flips), so swap tri winding to keep outward normals!
    out_t = tris[:, [0, 2, 1]].astype(np.int32)
    return out_v.astype(np.float32), out_t


# ---------------------------------------------------------------------------
# v3.0.0: Cookie Cutter + Matching Embosser Stamp 2-in-1 Builder (0 Open Edges)
# ---------------------------------------------------------------------------
def _build_cookie_cutter_parts(
    art_poly: Optional[Any],
    fallback_plate: _ShpPolygon,
    cutter_height_mm: float = 14.0,
    cutter_margin_mm: float = 4.0,
    cutter_clearance_mm: float = 0.9,
    emboss_depth_mm: float = 2.4,
    cutter_mirror: bool = True,
    cutter_handle: str = "knob",
) -> Dict[str, Any]:
    """Build a matched 2-in-1 Cookie Cutter (blade up, 0 supports) + Embosser Stamp."""
    if art_poly is None or art_poly.is_empty:
        art_poly = _build_icon_poly("heart", 52.0)

    # Create one cohesive outer contour wrapping the artwork
    hull_base = art_poly.buffer(max(2.0, cutter_margin_mm), join_style=1, quad_segs=16).buffer(0)
    polys = _iter_polys(hull_base)
    if len(polys) > 1:
        # Connect disjoint islands softly so it forms 1 continuous cutter outline
        hull_base = hull_base.buffer(4.5, join_style=1).buffer(-4.5, join_style=1).buffer(0)
        polys = _iter_polys(hull_base)
        if len(polys) > 1:
            hull_base = hull_base.convex_hull.buffer(2.0, join_style=1).buffer(0)
    # Fill any interior holes in the outer cutter silhouette so the cutter is a solid closed loop
    outer_polys = [_ShpPolygon(p.exterior) for p in _iter_polys(hull_base)]
    outer_poly = _shp_unary_union(outer_polys).buffer(0)
    if outer_poly.is_empty:
        outer_poly = fallback_plate

    ox0, oy0, ox1, oy1 = outer_poly.bounds
    ocx, ocy = (ox0 + ox1) * 0.5, (oy0 + oy1) * 0.5
    outer_poly = _shp_translate(outer_poly, xoff=-ocx, yoff=-ocy)
    art_centered = _shp_translate(art_poly, xoff=-ocx, yoff=-ocy)

    # Part 1: Chiseled-Blade Cookie Cutter (prints blade UP, 0 supports)
    h_tot = float(np.clip(cutter_height_mm, 10.0, 22.0))
    flange_h = 2.6
    blade_h = 3.2
    wall_top = max(flange_h + 2.0, h_tot - blade_h)

    ring_flange = outer_poly.buffer(3.4, join_style=1).difference(outer_poly).buffer(0)
    ring_wall = outer_poly.buffer(1.65, join_style=1).difference(outer_poly).buffer(0)
    ring_blade = outer_poly.buffer(0.85, join_style=1).difference(outer_poly).buffer(0)

    vf, tf = _extrude_poly_2d(ring_flange, 0.0, flange_h)
    vw, tw = _extrude_poly_2d(ring_wall, flange_h, wall_top)
    vb, tb = _extrude_poly_2d(ring_blade, wall_top, h_tot)
    vc_all, tc_all = _merge_meshes([(vf, tf), (vw, tw), (vb, tb)])

    # Part 2: Matching Embosser Stamp (inset by cutter_clearance_mm so it glides inside cutter!)
    clr = float(np.clip(cutter_clearance_mm, 0.5, 2.2))
    emb_base_poly = outer_poly.buffer(-clr, join_style=1).buffer(0)
    if emb_base_poly.is_empty or emb_base_poly.area < 40.0:
        emb_base_poly = outer_poly.buffer(-0.4, join_style=1).buffer(0)
    art_emb = _shp_scale(art_centered, xfact=-1.0, yfact=1.0, origin=(0.0, 0.0)) if cutter_mirror else art_centered
    art_emb = art_emb.intersection(emb_base_poly.buffer(-0.8)).buffer(0)

    bw_c = (outer_poly.bounds[2] - outer_poly.bounds[0]) + 7.0
    shift_emb = bw_c + 10.0
    emb_base_sh = _shp_translate(emb_base_poly, xoff=shift_emb)
    art_emb_sh = _shp_translate(art_emb, xoff=shift_emb)

    base_th = 2.4
    rel_h = float(np.clip(emboss_depth_mm, 1.4, 4.0))
    ve_b, te_b = _extrude_poly_2d(emb_base_sh, 0.0, base_th)
    emb_meshes = [(ve_b, te_b)]
    if art_emb_sh is not None and not art_emb_sh.is_empty:
        ve_r, te_r = _extrude_poly_2d(art_emb_sh, base_th, base_th + rel_h)
        if len(te_r) > 0:
            emb_meshes.append((ve_r, te_r))
    ve_all, te_all = _merge_meshes(emb_meshes)

    parts: List[Tuple[str, np.ndarray, np.ndarray, str]] = [
        ("Cookie_Cutter", vc_all, tc_all, "#0ea5e9"),
        ("Cookie_Embosser", ve_all, te_all, "#f59e0b"),
    ]

    # Optional support-free snap/glue knob handle printed beside the embosser
    if cutter_handle == "knob":
        hx = shift_emb + (outer_poly.bounds[2] - outer_poly.bounds[0]) * 0.5 + 18.0
        knob_base = _ShpPoint(hx, 0.0).buffer(11.0, quad_segs=24)
        knob_neck = _ShpPoint(hx, 0.0).buffer(6.8, quad_segs=20)
        knob_top = _ShpPoint(hx, 0.0).buffer(10.0, quad_segs=24)
        vk1, tk1 = _extrude_poly_2d(knob_base, 0.0, 3.0)
        vk2, tk2 = _extrude_poly_2d(knob_neck, 3.0, 12.0)
        vk3, tk3 = _extrude_poly_2d(knob_top, 12.0, 16.5)
        vk_all, tk_all = _merge_meshes([(vk1, tk1), (vk2, tk2), (vk3, tk3)])
        parts.append(("Embosser_Handle", vk_all, tk_all, "#64748b"))

    return {
        "parts": parts,
        "outer_poly": outer_poly,
        "emb_base_poly": emb_base_poly,
        "art_unmirrored": art_centered,
    }


# ---------------------------------------------------------------------------
# v3.0.0: Config Store, Upfront Permissions, Multi-AI Engine & Personal Library
# ---------------------------------------------------------------------------
AI_NETWORK_URLS: List[str] = [
    "https://api.cloudflare.com",
    "https://image.pollinations.ai",
    "https://gen.pollinations.ai",
    "https://router.huggingface.co",
    "https://api-inference.huggingface.co",
    "https://generativelanguage.googleapis.com",
    "https://api.openai.com",
    "http://127.0.0.1",
    "http://localhost",
]

_CFG_PATH = pathlib.Path(os.path.expanduser("~")) / ".orca_stencil_studio_cfg.json"
_LIB_DIR = pathlib.Path(os.path.expanduser("~")) / ".orca_stencil_studio_library"

_DEFAULT_CFG: Dict[str, Any] = {
    "theme": "auto",
    "lang": "auto",
    "ai_provider": "cloudflare",
    "cf_account_id": "",
    "cf_api_token": "",
    "cf_model": "@cf/black-forest-labs/flux-1-schnell",
    "cf_img2img_model": "@cf/black-forest-labs/flux-2-klein-4b",
    "ollama_url": "http://127.0.0.1:11434",
    "ollama_model": "x/flux2-klein:4b",
    "gemini_api_key": "",
    "gemini_model": "imagen-3.0-generate-002",
    "openai_api_key": "",
    "openai_model": "gpt-image-1",
    "pollinations_api_key": "",
    "pollinations_model": "flux",
    "hf_token": "",
    "hf_model": "black-forest-labs/FLUX.1-schnell",
    "ai_auto_save": False,
    "ai_save_folder": "",
    "export_folder": "",
}


class StencilConfigStore:
    """Merges ~/.orca_stencil_studio_cfg.json, orca_plugins/config.json, and all bound capabilities."""

    def __init__(self) -> None:
        self._caps: List[Any] = []

    def bind_cap(self, cap: Any) -> None:
        if cap is not None and cap not in self._caps:
            self._caps.append(cap)

    def _orca_config_json_path(self) -> Optional[pathlib.Path]:
        candidates: List[pathlib.Path] = []
        try:
            here = pathlib.Path(__file__).resolve()
            for anc in here.parents:
                if anc.name == "orca_plugins":
                    candidates.append(anc / "config.json")
                    break
        except Exception:
            pass
        appdata = os.environ.get("APPDATA")
        if appdata:
            candidates.append(pathlib.Path(appdata) / "OrcaSlicer" / "orca_plugins" / "config.json")
        home = pathlib.Path(os.path.expanduser("~"))
        candidates.append(home / ".config" / "OrcaSlicer" / "orca_plugins" / "config.json")
        candidates.append(home / "Library" / "Application Support" / "OrcaSlicer" / "orca_plugins" / "config.json")
        for c in candidates:
            try:
                if c.is_file():
                    return c
            except Exception:
                continue
        return None

    @staticmethod
    def _merge_dict(dst: Dict[str, Any], src: Dict[str, Any]) -> None:
        for k, v in src.items():
            if k not in _DEFAULT_CFG:
                continue
            if isinstance(v, str):
                if v.strip() or not str(dst.get(k) or "").strip():
                    dst[k] = v.strip()
            elif v is not None:
                dst[k] = v

    def load(self) -> Dict[str, Any]:
        cfg = dict(_DEFAULT_CFG)
        # 1. Local fallback file
        try:
            if _CFG_PATH.is_file():
                self._merge_dict(cfg, json.loads(_CFG_PATH.read_text(encoding="utf-8")))
        except Exception:
            pass
        # 2. OrcaSlicer global orca_plugins/config.json (shares Script <-> Pages)
        try:
            cpath = self._orca_config_json_path()
            if cpath and cpath.is_file():
                raw = json.loads(cpath.read_text(encoding="utf-8"))
                if isinstance(raw, dict):
                    for k, v in raw.items():
                        kl = str(k).lower()
                        if "stencil_studio" in kl or "stencil studio" in kl:
                            payload = v.get("config") if isinstance(v, dict) and isinstance(v.get("config"), dict) else v
                            if isinstance(payload, dict):
                                self._merge_dict(cfg, payload)
        except Exception:
            pass
        # 3. Bound capabilities get_config()
        for cap in list(self._caps):
            try:
                if hasattr(cap, "get_config"):
                    raw_s = cap.get_config()
                    if isinstance(raw_s, str) and raw_s.strip():
                        parsed = json.loads(raw_s)
                        if isinstance(parsed, dict):
                            self._merge_dict(cfg, parsed)
            except Exception:
                pass
        return cfg

    def save(self, updates: Dict[str, Any]) -> Dict[str, Any]:
        cfg = self.load()
        self._merge_dict(cfg, updates)
        try:
            _CFG_PATH.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
        except Exception:
            pass
        for cap in list(self._caps):
            try:
                if hasattr(cap, "save_config"):
                    cap.save_config(json.dumps(cfg, ensure_ascii=False))
            except Exception:
                pass
        return cfg


_CONFIG_STORE = StencilConfigStore()


def _declare_plugin_permissions() -> None:
    """Declare upfront permissions inside register_capabilities() using OrcaSlicer 2.5+ API."""
    if not orca or not hasattr(orca, "request_permissions"):
        return
    fs_rw: List[str] = [
        str(_CFG_PATH),
        str(_LIB_DIR),
        os.path.join(str(_LIB_DIR), "*"),
    ]
    net_urls: List[str] = list(AI_NETWORK_URLS)
    try:
        cpath = _CONFIG_STORE._orca_config_json_path()
        if cpath and cpath.is_file():
            raw = json.loads(cpath.read_text(encoding="utf-8"))
            if isinstance(raw, dict):
                saved: Dict[str, Any] = {}
                for k, v in raw.items():
                    kl = str(k).lower()
                    if "stencil_studio" in kl or "stencil studio" in kl:
                        payload = v.get("config") if isinstance(v, dict) and isinstance(v.get("config"), dict) else v
                        if isinstance(payload, dict):
                            _CONFIG_STORE._merge_dict(saved, payload)
                for fk in ("ai_save_folder", "export_folder"):
                    fv = str(saved.get(fk) or "").strip()
                    if fv:
                        fs_rw.append(fv)
                        fs_rw.append(os.path.join(fv, "*"))
                ol = str(saved.get("ollama_url") or "").strip()
                if ol.startswith(("http://", "https://")):
                    ps = urllib.parse.urlsplit(ol)
                    if ps.scheme and ps.hostname:
                        orig = f"{ps.scheme}://{ps.hostname}"
                        if orig not in net_urls:
                            net_urls.append(orig)
    except Exception:
        pass

    def _clean(lst: List[str]) -> List[str]:
        seen = set()
        out = []
        for s in lst:
            sv = str(s or "").strip()
            if sv and sv not in seen:
                seen.add(sv)
                out.append(sv)
        return out

    try:
        orca.request_permissions(
            fs_readwrite=_clean(fs_rw),
            network_http=_clean(net_urls),
            threading=True,
        )
    except TypeError:
        try:
            orca.request_permissions(network_http=_clean(net_urls), threading=True)
        except Exception:
            try:
                orca.request_permissions(network_http=_clean(net_urls))
            except Exception:
                pass


def _http_post_json(url: str, payload: Dict[str, Any], headers: Dict[str, str], timeout: int = 90) -> Tuple[bytes, str]:
    body = json.dumps(payload).encode("utf-8")
    req_headers = {"Content-Type": "application/json", "User-Agent": f"OrcaStencilStudio/{PLUGIN_VERSION}"}
    req_headers.update(headers)
    req = urllib.request.Request(url, data=body, headers=req_headers, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(), str(resp.headers.get("Content-Type") or "")


def _http_post_multipart(
    url: str,
    fields: Dict[str, str],
    files: List[Tuple[str, str, str, bytes]],
    headers: Dict[str, str],
    timeout: int = 100,
) -> Tuple[bytes, str]:
    boundary = f"----OrcaStencilBoundary{uuid.uuid4().hex}"
    chunks: List[bytes] = []
    for k, v in fields.items():
        chunks.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode("utf-8"))
    for field_name, fname, mime, fbytes in files:
        chunks.append(
            f'--{boundary}\r\nContent-Disposition: form-data; name="{field_name}"; filename="{fname}"\r\n'
            f'Content-Type: {mime}\r\n\r\n'.encode("utf-8") + fbytes + b"\r\n"
        )
    chunks.append(f"--{boundary}--\r\n".encode("utf-8"))
    body = b"".join(chunks)
    req_headers = {
        "Content-Type": f"multipart/form-data; boundary={boundary}",
        "User-Agent": f"OrcaStencilStudio/{PLUGIN_VERSION}",
    }
    req_headers.update(headers)
    req = urllib.request.Request(url, data=body, headers=req_headers, method="POST")
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read(), str(resp.headers.get("Content-Type") or "")


def _png_bytes_to_gray_payload(raw_bytes: bytes, max_dim: int = 220) -> Tuple[str, int, int, str]:
    """Decode PNG/JPG/WebP bytes via Pillow into (raw_gray_b64, w, h, data_url_png)."""
    im = Image.open(io.BytesIO(raw_bytes))
    im = ImageOps.exif_transpose(im)
    if im.mode in ("RGBA", "LA") or (im.mode == "P" and "transparency" in im.info):
        rgba = im.convert("RGBA")
        bg = Image.new("RGBA", rgba.size, (255, 255, 255, 255))
        im = Image.alpha_composite(bg, rgba).convert("RGB")
    else:
        im = im.convert("RGB")
    # Save <= 1024px preview PNG
    im_prev = im.copy()
    im_prev.thumbnail((1024, 1024), Image.Resampling.LANCZOS)
    pbuf = io.BytesIO()
    im_prev.save(pbuf, format="PNG", optimize=True)
    png_b64 = base64.b64encode(pbuf.getvalue()).decode("ascii")
    # Grayscale tracing buffer <= max_dim
    im_g = im.convert("L")
    im_g.thumbnail((max_dim, max_dim), Image.Resampling.LANCZOS)
    gw, gh = im_g.size
    gray_b64 = base64.b64encode(im_g.tobytes()).decode("ascii")
    return gray_b64, gw, gh, f"data:image/png;base64,{png_b64}"


def _build_stencil_ai_prompt(user_prompt: str, ai_style: str = "stencil", is_img2img: bool = False) -> str:
    core = str(user_prompt or "").strip() or "bold botanical leaf emblem"
    if ai_style == "banksy":
        if is_img2img:
            return (
                f"Convert this photo into a high-contrast 3-tone Banksy street-art stencil illustration ({core}). "
                "Use ONLY flat solid black shadows, flat mid-gray midtones, and pure white background highlights. "
                "Clean bold vector-like shapes, zero background clutter, zero photographic grain or gradients."
            )
        return (
            f"High-contrast 3-tone Banksy street-art stencil illustration of {core}, centered on a pure solid white background. "
            "Flat solid black shadows, flat mid-gray midtones, pure white highlights, bold graphic silhouette, crisp edges, zero fine noise."
        )
    if ai_style == "stamp":
        if is_img2img:
            return (
                f"Convert this photo into a bold vintage black-and-white linocut woodblock stamp illustration ({core}) "
                "on a pure solid white background. Thick carved solid black ink lines only, zero gray shading, no background clutter."
            )
        return (
            f"Bold vintage linocut woodblock stamp illustration of {core}, centered on a pure solid white background. "
            "Solid pure black ink shapes and thick clean carved lines, zero gray gradients, no border frame, ideal for 3D rubber stamp."
        )
    if ai_style == "icon":
        if is_img2img:
            return (
                f"Convert this image into an ultra-bold minimalist flat black vector icon silhouette ({core}) "
                "centered on a pure solid white background. Thick cohesive black shapes only, zero thin lines, zero gray shading, zero background clutter."
            )
        return (
            f"Ultra-bold minimalist flat black vector icon silhouette of {core}, centered on a pure solid white background. "
            "Single cohesive iconic emblem with thick solid black shapes, zero thin lines, zero gray shading, zero background clutter, ideal for 3D-printed stencils and stamps."
        )
    if ai_style == "planner":
        if is_img2img:
            return (
                f"Convert this image into a clean bullet journal and stationery pen-trace drawing template ({core}) "
                "on a pure solid white background. Bold solid black closed outlines arranged neatly for fine-liner pen tracing, zero gray gradients, zero tiny specks."
            )
        return (
            f"Clean bullet journal and stationery pen-trace drawing template of {core}, centered on a pure solid white background. "
            "Bold solid black closed outlines and cute planner icons/frames arranged neatly for tracing with a fine-liner pen, zero gray gradients, zero tiny specks."
        )
    if ai_style == "cutter":
        if is_img2img:
            return (
                f"Convert this photo into a cute bold minimalist black-and-white cookie cutter and embosser line drawing ({core}) "
                "on a pure solid white background. Thick closed outer silhouette contour with simple bold internal detail lines, zero shading."
            )
        return (
            f"Cute bold minimalist black-and-white cookie cutter illustration of {core}, centered on a pure solid white background. "
            "Single cohesive thick outer contour with simple bold internal face or detail lines, pure black on pure white, zero shading."
        )
    # Default: classic stencil
    if is_img2img:
        return (
            f"Convert this photo into a bold high-contrast black-and-white spray-paint stencil silhouette ({core}) "
            "on a pure solid white background. Thick connected black shapes, crisp vector edges, zero gray gradients, remove background clutter."
        )
    return (
        f"Bold high-contrast pure black-and-white stencil silhouette of {core}, centered on a pure solid white background. "
        "Thick connected graphic shapes suitable for 3D-printed spray stencil, crisp edges, zero gray gradients, no thin stray lines."
    )


def _generate_ai_stencil_image(
    prompt: str,
    ai_style: str = "stencil",
    source_png_b64: str = "",
) -> Tuple[bytes, str]:
    """Generate or restyle (Img2Img) a stencil/stamp/cutter image using the configured AI provider."""
    cfg = _CONFIG_STORE.load()
    provider = str(cfg.get("ai_provider") or "cloudflare").lower().strip()
    is_i2i = bool(source_png_b64 and source_png_b64.strip())
    full_prompt = _build_stencil_ai_prompt(prompt, ai_style=ai_style, is_img2img=is_i2i)

    src_bytes = b""
    if is_i2i:
        s_clean = source_png_b64.split(",", 1)[1] if "," in source_png_b64 else source_png_b64
        raw_in = base64.b64decode(s_clean)
        im_in = Image.open(io.BytesIO(raw_in)).convert("RGB")
        im_in.thumbnail((480, 480), Image.Resampling.LANCZOS)
        ibuf = io.BytesIO()
        im_in.save(ibuf, format="PNG", optimize=True)
        src_bytes = ibuf.getvalue()

    try:
        if provider == "cloudflare":
            acc = str(cfg.get("cf_account_id") or "").strip()
            tok = str(cfg.get("cf_api_token") or "").strip()
            if not acc or not tok:
                raise RuntimeError("Configure Cloudflare Account ID & API Token in Plugins -> Configuration.")
            if is_i2i:
                model = str(cfg.get("cf_img2img_model") or "@cf/black-forest-labs/flux-2-klein-4b").strip()
                url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/{model}"
                data, ctype = _http_post_multipart(
                    url,
                    fields={"prompt": full_prompt},
                    files=[("input_image_0", "source.png", "image/png", src_bytes)],
                    headers={"Authorization": f"Bearer {tok}"},
                    timeout=110,
                )
            else:
                model = str(cfg.get("cf_model") or "@cf/black-forest-labs/flux-1-schnell").strip()
                url = f"https://api.cloudflare.com/client/v4/accounts/{acc}/ai/run/{model}"
                data, ctype = _http_post_json(
                    url,
                    payload={"prompt": full_prompt},
                    headers={"Authorization": f"Bearer {tok}"},
                    timeout=90,
                )
            if "json" in ctype.lower() or data[:1] == b"{":
                j = json.loads(data.decode("utf-8", errors="replace"))
                res_obj = j.get("result") if isinstance(j, dict) else None
                b64_img = (res_obj.get("image") if isinstance(res_obj, dict) else None) or (j.get("image") if isinstance(j, dict) else None)
                if not b64_img:
                    raise RuntimeError(f"Cloudflare response missing image: {str(j)[:200]}")
                img_bytes = base64.b64decode(b64_img)
            else:
                img_bytes = data
            label = f"Cloudflare Workers AI ({model.split('/')[-1]})"

        elif provider == "ollama":
            base_url = str(cfg.get("ollama_url") or "http://127.0.0.1:11434").rstrip("/")
            model = str(cfg.get("ollama_model") or "x/flux2-klein:4b").strip()
            payload: Dict[str, Any] = {"model": model, "prompt": full_prompt, "stream": False}
            if is_i2i:
                payload["images"] = [base64.b64encode(src_bytes).decode("ascii")]
            data, _ = _http_post_json(f"{base_url}/api/generate", payload=payload, headers={}, timeout=180)
            j = json.loads(data.decode("utf-8", errors="replace"))
            b64_img = j.get("image") or (j.get("images")[0] if isinstance(j.get("images"), list) and j["images"] else "")
            if not b64_img:
                raise RuntimeError("Local Ollama did not return an image. Ensure an image model like x/flux2-klein:4b is pulled.")
            img_bytes = base64.b64decode(b64_img)
            label = f"Local Ollama ({model})"

        elif provider == "gemini":
            key = str(cfg.get("gemini_api_key") or "").strip()
            if not key:
                raise RuntimeError("Configure Google Gemini API Key in Plugins -> Configuration.")
            if is_i2i:
                url = f"https://generativelanguage.googleapis.com/v1beta/models/gemini-2.0-flash-exp-image-generation:generateContent?key={urllib.parse.quote(key)}"
                payload = {
                    "contents": [{
                        "parts": [
                            {"text": full_prompt},
                            {"inlineData": {"mimeType": "image/png", "data": base64.b64encode(src_bytes).decode("ascii")}},
                        ]
                    }],
                    "generationConfig": {"responseModalities": ["IMAGE", "TEXT"]},
                }
                data, _ = _http_post_json(url, payload=payload, headers={}, timeout=100)
                j = json.loads(data.decode("utf-8", errors="replace"))
                b64_img = ""
                for cand in j.get("candidates") or []:
                    for part in (cand.get("content") or {}).get("parts") or []:
                        if isinstance(part.get("inlineData"), dict) and part["inlineData"].get("data"):
                            b64_img = part["inlineData"]["data"]
                            break
                if not b64_img:
                    raise RuntimeError("Gemini Img2Img returned no image.")
                img_bytes = base64.b64decode(b64_img)
                label = "Google Gemini (Img2Img)"
            else:
                model = str(cfg.get("gemini_model") or "imagen-3.0-generate-002").strip()
                url = f"https://generativelanguage.googleapis.com/v1beta/models/{model}:predict?key={urllib.parse.quote(key)}"
                data, _ = _http_post_json(url, payload={"instances": [{"prompt": full_prompt}], "parameters": {"sampleCount": 1}}, headers={}, timeout=90)
                j = json.loads(data.decode("utf-8", errors="replace"))
                preds = j.get("predictions") or []
                if not preds or not preds[0].get("bytesBase64Encoded"):
                    raise RuntimeError("Gemini Imagen returned no image.")
                img_bytes = base64.b64decode(preds[0]["bytesBase64Encoded"])
                label = f"Google Gemini ({model})"

        elif provider == "openai":
            key = str(cfg.get("openai_api_key") or "").strip()
            if not key:
                raise RuntimeError("Configure OpenAI API Key in Plugins -> Configuration.")
            model = str(cfg.get("openai_model") or "gpt-image-1").strip()
            if is_i2i:
                data, _ = _http_post_multipart(
                    "https://api.openai.com/v1/images/edits",
                    fields={"model": model, "prompt": full_prompt, "size": "1024x1024"},
                    files=[("image", "source.png", "image/png", src_bytes)],
                    headers={"Authorization": f"Bearer {key}"},
                    timeout=110,
                )
            else:
                data, _ = _http_post_json(
                    "https://api.openai.com/v1/images/generations",
                    payload={"model": model, "prompt": full_prompt, "size": "1024x1024"},
                    headers={"Authorization": f"Bearer {key}"},
                    timeout=90,
                )
            j = json.loads(data.decode("utf-8", errors="replace"))
            item0 = (j.get("data") or [{}])[0]
            if item0.get("b64_json"):
                img_bytes = base64.b64decode(item0["b64_json"])
            elif item0.get("url"):
                with urllib.request.urlopen(item0["url"], timeout=45) as r:
                    img_bytes = r.read()
            else:
                raise RuntimeError("OpenAI returned no image data.")
            label = f"OpenAI ({model})"

        elif provider == "huggingface":
            tok = str(cfg.get("hf_token") or "").strip()
            if not tok:
                raise RuntimeError("Configure Hugging Face Token in Plugins -> Configuration.")
            model = str(cfg.get("hf_model") or "black-forest-labs/FLUX.1-schnell").strip()
            url = f"https://router.huggingface.co/hf-inference/models/{model}"
            img_bytes, _ = _http_post_json(url, payload={"inputs": full_prompt}, headers={"Authorization": f"Bearer {tok}"}, timeout=100)
            label = f"Hugging Face ({model.split('/')[-1]})"

        else:  # pollinations
            model = str(cfg.get("pollinations_model") or "flux").strip()
            key = str(cfg.get("pollinations_api_key") or "").strip()
            q = urllib.parse.quote(full_prompt)
            url = f"https://image.pollinations.ai/prompt/{q}?model={urllib.parse.quote(model)}&width=768&height=768&nologo=true"
            hdrs = {"User-Agent": f"OrcaStencilStudio/{PLUGIN_VERSION}"}
            if key:
                hdrs["Authorization"] = f"Bearer {key}"
            req = urllib.request.Request(url, headers=hdrs, method="GET")
            with urllib.request.urlopen(req, timeout=90) as resp:
                img_bytes = resp.read()
            label = f"Pollinations.ai ({model})"

    except urllib.error.HTTPError as he:
        err_body = ""
        try:
            err_body = he.read().decode("utf-8", errors="replace")[:260]
        except Exception:
            pass
        raise RuntimeError(f"HTTP {he.code} from {provider}: {err_body}") from he

    # Optional AI Auto-Save to folder
    if cfg.get("ai_auto_save") and str(cfg.get("ai_save_folder") or "").strip():
        try:
            save_dir = pathlib.Path(str(cfg["ai_save_folder"]).strip())
            save_dir.mkdir(parents=True, exist_ok=True)
            slug = re.sub(r"[^a-z0-9]+", "_", prompt.lower()).strip("_")[:28] or "stencil_ai"
            out_p = save_dir / f"{slug}_{int(time.time())}.png"
            out_p.write_bytes(img_bytes)
        except Exception:
            pass

    return img_bytes, label


class StencilArtLibrary:
    """Persistent Personal Stencil & Stamp Art Library (~/.orca_stencil_studio_library/)."""

    def __init__(self, lib_dir: Optional[pathlib.Path] = None) -> None:
        self._dir = lib_dir or _LIB_DIR

    def _index_path(self) -> pathlib.Path:
        return self._dir / "index.json"

    @staticmethod
    def _safe_id(tid: str) -> str:
        return re.sub(r"[^a-z0-9_]+", "", str(tid or "").lower())[:24]

    def list_items(self) -> List[Dict[str, Any]]:
        try:
            idx = self._index_path()
            if not idx.is_file():
                return []
            raw = json.loads(idx.read_text(encoding="utf-8"))
            if not isinstance(raw, list):
                return []
            out: List[Dict[str, Any]] = []
            for it in raw:
                if not isinstance(it, dict):
                    continue
                tid = self._safe_id(it.get("id", ""))
                fname = os.path.basename(str(it.get("file", "")))
                fpath = self._dir / fname
                if tid and fname and fpath.is_file():
                    turl = ""
                    try:
                        with Image.open(fpath) as tim:
                            tim = tim.convert("RGB")
                            tim.thumbnail((96, 96), Image.Resampling.LANCZOS)
                            tbuf = io.BytesIO()
                            tim.save(tbuf, format="PNG", optimize=True)
                            turl = "data:image/png;base64," + base64.b64encode(tbuf.getvalue()).decode("ascii")
                    except Exception:
                        turl = ""
                    out.append({
                        "id": tid,
                        "name": str(it.get("name") or "Saved Art")[:36],
                        "style": str(it.get("style") or "stencil"),
                        "file": fname,
                        "thumb_url": turl,
                    })
            return out
        except Exception:
            return []

    def _write_index(self, items: List[Dict[str, Any]]) -> None:
        self._dir.mkdir(parents=True, exist_ok=True)
        self._index_path().write_text(json.dumps(items, ensure_ascii=False, indent=2), encoding="utf-8")

    def save_item(self, name: str, png_b64: str, style: str = "stencil") -> Tuple[Dict[str, Any], List[Dict[str, Any]]]:
        self._dir.mkdir(parents=True, exist_ok=True)
        s_clean = png_b64.split(",", 1)[1] if "," in png_b64 else png_b64
        raw_bytes = base64.b64decode(s_clean)
        im = Image.open(io.BytesIO(raw_bytes))
        im.thumbnail((1024, 1024), Image.Resampling.LANCZOS)
        buf = io.BytesIO()
        im.save(buf, format="PNG", optimize=True)
        tid = uuid.uuid4().hex[:10]
        fname = f"art_{tid}.png"
        (self._dir / fname).write_bytes(buf.getvalue())
        clean_name = re.sub(r"[\\r\\n\\t]+", " ", str(name or "")).strip()[:36] or "Saved Art"
        items = self.list_items()
        entry = {"id": tid, "name": clean_name, "style": str(style or "stencil"), "file": fname}
        items.insert(0, entry)
        items = items[:60]
        self._write_index(items)
        return entry, items

    def load_item(self, tid: str) -> Optional[Tuple[Dict[str, Any], bytes]]:
        sid = self._safe_id(tid)
        for it in self.list_items():
            if it["id"] == sid:
                p = self._dir / it["file"]
                if p.is_file():
                    return it, p.read_bytes()
        return None

    def delete_item(self, tid: str) -> List[Dict[str, Any]]:
        sid = self._safe_id(tid)
        items = self.list_items()
        kept = []
        for it in items:
            if it["id"] == sid:
                try:
                    (self._dir / it["file"]).unlink(missing_ok=True)
                except Exception:
                    pass
            else:
                kept.append(it)
        self._write_index(kept)
        return kept


_ART_LIB = StencilArtLibrary()


def _render_config_html(cap: Any = None) -> str:
    if cap is not None:
        _CONFIG_STORE.bind_cap(cap)
    cfg_json = json.dumps(_CONFIG_STORE.load(), ensure_ascii=False)
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1"/>
<style>
:root{{--bg:#0b1220;--panel:#111a2e;--border:#24324d;--fg:#e6eefc;--muted:#94a3b8;--acc:#22b8ff;--acc2:#0ea5e9;color-scheme:dark;}}
@media(prefers-color-scheme:light){{:root{{--bg:#f8fafc;--panel:#ffffff;--border:#cbd5e1;--fg:#0f172a;--muted:#475569;--acc:#0284c7;--acc2:#0369a1;color-scheme:light;}}}}
*{{box-sizing:border-box;font-family:-apple-system,BlinkMacSystemFont,'Segoe UI',Roboto,sans-serif;}}
body{{margin:0;padding:14px;background:var(--bg);color:var(--fg);font-size:13px;}}
.wrap{{max-width:740px;margin:0 auto;display:flex;flex-direction:column;gap:12px;}}
.card{{background:var(--panel);border:1px solid var(--border);border-radius:10px;padding:14px;}}
h2{{margin:0 0 4px 0;font-size:16px;color:var(--acc);}}
.sub{{margin:0 0 10px 0;color:var(--muted);font-size:12px;}}
.sec{{font-size:11px;font-weight:700;text-transform:uppercase;letter-spacing:.05em;color:var(--acc);margin-bottom:8px;}}
.grid{{display:grid;grid-template-columns:1fr 1fr;gap:10px;}}
@media(max-width:560px){{.grid{{grid-template-columns:1fr;}}}}
label{{display:block;font-size:11.5px;color:var(--muted);margin-bottom:3px;font-weight:600;}}
input[type=text],input[type=password],select{{width:100%;padding:7px 9px;border-radius:6px;border:1px solid var(--border);background:var(--bg);color:var(--fg);font-size:12.5px;}}
.chk{{display:flex;align-items:center;gap:6px;cursor:pointer;color:var(--fg);font-size:12.5px;margin-top:6px;}}
.bar{{display:flex;justify-content:space-between;align-items:center;gap:10px;margin-top:4px;}}
button{{background:var(--acc);color:#fff;border:none;border-radius:7px;padding:8px 18px;font-weight:700;cursor:pointer;font-size:13px;}}
button:hover{{background:var(--acc2);}}
.status{{font-size:12px;color:#22c55e;font-weight:600;}}
.hidden{{display:none;}}
</style>
</head>
<body>
<div class="wrap">
  <div class="card">
    <h2>Orca Stencil Studio v{PLUGIN_VERSION}</h2>
    <p class="sub">Multi-AI Stencil, Banksy Multi-Layer, Cookie Cutter + Embosser 2-in-1 &amp; 3D Stamp Studio</p>
    <div class="grid">
      <div><label>Theme</label><select id="theme"><option value="auto">Auto</option><option value="dark">Dark</option><option value="light">Light</option></select></div>
      <div><label>Language</label><select id="lang"><option value="auto">Auto (OrcaSlicer)</option><option value="en">English</option><option value="pt">Português</option><option value="es">Español</option><option value="de">Deutsch</option><option value="fr">Français</option><option value="zh">中文</option><option value="ja">日本語</option></select></div>
    </div>
  </div>

  <div class="card">
    <div class="sec">Multi-AI Stencil &amp; Stamp Provider (Optional)</div>
    <label>Active AI Provider</label>
    <select id="ai_provider" style="margin-bottom:10px;">
      <option value="cloudflare">Cloudflare Workers AI — Free Tier (FLUX.1 + FLUX.2 Klein Img2Img)</option>
      <option value="ollama">Local Ollama (100% Private &amp; Offline)</option>
      <option value="gemini">Google Gemini (Imagen 3 + Img2Img)</option>
      <option value="openai">OpenAI (gpt-image-1)</option>
      <option value="pollinations">Pollinations.ai</option>
      <option value="huggingface">Hugging Face Inference</option>
    </select>

    <div id="p_cloudflare" class="grid">
      <div><label>Cloudflare Account ID</label><input type="text" id="cf_account_id" placeholder="32-char Account ID"/></div>
      <div><label>Cloudflare API Token</label><input type="password" id="cf_api_token" placeholder="Workers AI Token"/></div>
      <div><label>Text-to-Image Model</label><input type="text" id="cf_model"/></div>
      <div><label>Photo-to-Stencil Img2Img Model</label><input type="text" id="cf_img2img_model"/></div>
    </div>
    <div id="p_ollama" class="grid hidden">
      <div><label>Ollama Server URL</label><input type="text" id="ollama_url"/></div>
      <div><label>Ollama Image Model</label><input type="text" id="ollama_model"/></div>
    </div>
    <div id="p_gemini" class="grid hidden">
      <div><label>Gemini API Key</label><input type="password" id="gemini_api_key"/></div>
      <div><label>Imagen Model</label><input type="text" id="gemini_model"/></div>
    </div>
    <div id="p_openai" class="grid hidden">
      <div><label>OpenAI API Key</label><input type="password" id="openai_api_key"/></div>
      <div><label>Image Model</label><input type="text" id="openai_model"/></div>
    </div>
    <div id="p_pollinations" class="grid hidden">
      <div><label>Pollinations API Key (Optional)</label><input type="password" id="pollinations_api_key"/></div>
      <div><label>Model</label><input type="text" id="pollinations_model"/></div>
    </div>
    <div id="p_huggingface" class="grid hidden">
      <div><label>Hugging Face Token</label><input type="password" id="hf_token"/></div>
      <div><label>Model Repo</label><input type="text" id="hf_model"/></div>
    </div>

    <label class="chk"><input type="checkbox" id="ai_auto_save"/> Auto-save generated AI stencil artwork to folder</label>
    <input type="text" id="ai_save_folder" placeholder="e.g. C:\\Users\\You\\Pictures\\StencilArt" style="margin-top:6px;"/>
  </div>

  <div class="card">
    <div class="sec">3D Export Folder (Optional)</div>
    <label>Default Export Folder (.3MF / .STL / .SVG)</label>
    <input type="text" id="export_folder" placeholder="Leave blank for Documents/OrcaSlicer_Exports"/>
  </div>

  <div class="bar">
    <span id="status" class="status"></span>
    <button id="btnSave" type="button">Save Configuration</button>
  </div>
</div>
<script>
const FALLBACK_CFG = {cfg_json};
const FIELDS = ["theme","lang","ai_provider","cf_account_id","cf_api_token","cf_model","cf_img2img_model","ollama_url","ollama_model","gemini_api_key","gemini_model","openai_api_key","openai_model","pollinations_api_key","pollinations_model","hf_token","hf_model","ai_save_folder","export_folder"];
function toggleProv() {{
  const p = document.getElementById("ai_provider").value;
  ["cloudflare","ollama","gemini","openai","pollinations","huggingface"].forEach(k => {{
    document.getElementById("p_" + k).classList.toggle("hidden", k !== p);
  }});
}}
function loadCfg() {{
  let cfg = Object.assign({{}}, FALLBACK_CFG);
  try {{
    if (window.orca && typeof window.orca.getConfig === "function") {{
      const raw = window.orca.getConfig();
      const parsed = typeof raw === "string" ? JSON.parse(raw || "{{}}") : (raw || {{}});
      for (const [k, v] of Object.entries(parsed)) {{
        if (typeof v === "string") {{ if (v.trim() || !(cfg[k] || "").trim()) cfg[k] = v; }}
        else if (v !== undefined && v !== null) cfg[k] = v;
      }}
    }}
  }} catch (e) {{}}
  FIELDS.forEach(id => {{ const el = document.getElementById(id); if (el && cfg[id] !== undefined) el.value = String(cfg[id]); }});
  document.getElementById("ai_auto_save").checked = !!cfg.ai_auto_save;
  toggleProv();
}}
document.getElementById("ai_provider").addEventListener("change", toggleProv);
document.getElementById("btnSave").addEventListener("click", () => {{
  const out = {{}};
  FIELDS.forEach(id => {{ const el = document.getElementById(id); if (el) out[id] = el.value.trim(); }});
  out.ai_auto_save = document.getElementById("ai_auto_save").checked;
  try {{
    if (window.orca && typeof window.orca.saveConfig === "function") window.orca.saveConfig(out);
    document.getElementById("status").textContent = "Configuration saved!";
  }} catch (e) {{
    document.getElementById("status").textContent = "Error: " + e;
  }}
}});
loadCfg();
</script>
</body>
</html>"""


class StencilEngine:
    def __init__(self) -> None:
        self._demo_b64, self._demo_w, self._demo_h = _demo_portrait_gray(96)

    def generate(self, params: Dict[str, Any], for_export: bool = False) -> Dict[str, Any]:
        t0 = time.perf_counter()
        product_mode = str(params.get("product_mode") or "stencil")  # stencil | stamp | planner
        if product_mode not in ("stencil", "stamp", "planner", "cutter"):
            product_mode = "stencil"
        mode = str(params.get("mode") or ("planner" if product_mode == "planner" else "text"))
        plate_shape = str(params.get("plate_shape") or ("arch_card" if product_mode == "planner" else "rect"))
        plate_w = float(np.clip(params.get("plate_w", 150.0), 45.0, 340.0))
        plate_h = float(np.clip(params.get("plate_h", 100.0), 45.0, 340.0))
        margin = float(np.clip(params.get("margin", 12.0), 5.0, 35.0))
        default_th = 0.7 if product_mode == "planner" else 0.9
        thickness = float(np.clip(params.get("thickness", default_th), 0.5, 4.0))
        corner_r = float(np.clip(params.get("corner_r", 5.0), 0.0, 20.0))
        hang_hole = bool(params.get("hang_hole", False))
        anti_bleed_rim = bool(params.get("anti_bleed_rim", False)) and product_mode == "stencil"
        lift_tab = str(params.get("lift_tab") or "none") if product_mode != "stamp" else "none"
        discbound_punch = bool(params.get("discbound_punch", False)) and product_mode != "stamp"

        # Stamp options
        stamp_base_style = str(params.get("stamp_base_style") or "contour")
        stamp_mirror = bool(params.get("stamp_mirror", True))
        stamp_base_mm = float(np.clip(params.get("stamp_base_mm", 3.6), 2.2, 6.5))
        stamp_relief_mm = float(np.clip(params.get("stamp_relief_mm", 3.0), 1.8, 5.0))
        stamp_handle = str(params.get("stamp_handle") or "knob")
        stamp_reg_jig = bool(params.get("stamp_reg_jig", False))

        # Planner / Pen-Trace options
        pen_trace = bool(params.get("pen_trace", product_mode == "planner"))
        pen_slot_mm = float(np.clip(params.get("pen_slot_mm", 1.2), 0.85, 2.2))

        auto_bridges = bool(params.get("auto_bridges", True))
        bridge_width = float(np.clip(params.get("bridge_width", 1.8), 0.8, 5.0))
        bridge_mode = str(params.get("bridge_mode") or "shortest")
        double_bridges = bool(params.get("double_bridges", True))
        min_detail_mm = float(np.clip(params.get("min_detail_mm", 1.2), 0.5, 4.0))
        manual_bridges = list(params.get("manual_bridges") or [])

        bed_mm = float(np.clip(params.get("bed_mm", 256.0), 120.0, 500.0))
        view_mode = str(params.get("view_mode") or "painted")
        default_surf = "tshirt_white" if product_mode == "stamp" else ("notebook" if product_mode == "planner" else "concrete")
        surface = str(params.get("surface") or default_surf)
        plate_hex = str(params.get("plate_hex") or ("#ea580c" if product_mode == "stamp" else "#1f6f5c"))
        active_layer = int(params.get("active_layer", 0))

        num_layers = int(np.clip(params.get("photo_layers", 2), 1, 4)) if (mode == "photo" and product_mode == "stencil") else 1
        reg_marks = (num_layers > 1) or bool(params.get("reg_marks", False))

        plate_poly, safe_poly = _build_plate_poly_v2(
            plate_shape, plate_w, plate_h, corner_r, hang_hole, reg_marks,
            lift_tab=lift_tab, discbound_punch=discbound_punch,
        )
        sx0, sy0, sx1, sy1 = safe_poly.bounds
        inner_margin = margin + (6.0 if reg_marks else 0.0)
        if plate_shape in ("round", "coffee", "hexagon"):
            rad_eff = max(12.0, (min(sx1 - sx0, sy1 - sy0) * 0.5) - inner_margin)
            cw = ch = rad_eff * 1.48
        else:
            cw = max(16.0, (sx1 - sx0) - 2.0 * inner_margin)
            ch = max(16.0, (sy1 - sy0) - 2.0 * inner_margin)

        cut_layers: List[Tuple[str, Optional[Any]]] = []

        if mode == "planner":
            tpl_id = str(params.get("planner_template") or "bujo_master")
            cut_g = _build_planner_template(tpl_id, cw, ch, slot_mm=pen_slot_mm)
            cut_layers.append((f"Planner_{tpl_id}", cut_g))
        elif mode == "text":
            txt = str(params.get("text") or "SEVENLABS\n3D STUDIO")
            font_style = str(params.get("font_style") or "military")
            sys_font_path = str(params.get("sys_font_path") or "")
            custom_font_b64 = str(params.get("custom_font_b64") or "")
            align = str(params.get("text_align") or "center")
            line_sp = float(np.clip(params.get("line_spacing", 1.26), 1.08, 1.8))
            letter_sp = float(np.clip(params.get("letter_spacing", 0.0), -0.18, 0.80))
            text_curve = float(np.clip(params.get("text_curve", 0.0), -180.0, 180.0))
            add_icon = str(params.get("text_icon") or "")
            ttf_font = _load_ttfont(sys_font_path, custom_font_b64) if (custom_font_b64 or sys_font_path) else None

            def _make_txt(w_box: float, h_box: float) -> Optional[Any]:
                if ttf_font is not None:
                    g_t = _ttf_multiline_text_poly(txt, w_box, h_box, ttf_font, align, line_sp, letter_sp, text_curve)
                    if g_t is not None and not g_t.is_empty:
                        return g_t
                return _multiline_text_poly(txt, w_box, h_box, font_style, align, line_sp, letter_sp, text_curve)

            if add_icon:
                icon_p = _build_icon_poly(add_icon, min(cw * 0.28, ch * 0.78))
                icon_p = _shp_translate(icon_p, xoff=-cw * 0.34)
                txt_p = _make_txt(cw * 0.64, ch)
                if txt_p is not None:
                    txt_p = _shp_translate(txt_p, xoff=cw * 0.16)
                cut_g = _shp_unary_union([g for g in (icon_p, txt_p) if g is not None]).buffer(0)
            else:
                cut_g = _make_txt(cw, ch)
            cut_layers.append(("Stencil_Text", cut_g))
        elif mode == "icon":
            icon_id = str(params.get("icon_id") or "coffee_cup")
            icon_scale = float(np.clip(params.get("icon_scale", 1.0), 0.4, 1.15))
            cut_g = _build_icon_poly(icon_id, min(cw, ch) * icon_scale)
            cut_layers.append((f"Stencil_{icon_id}", cut_g))
        elif mode == "logo":
            b64 = str(params.get("img_b64") or self._demo_b64)
            iw = int(params.get("img_w") or self._demo_w)
            ih = int(params.get("img_h") or self._demo_h)
            thr = float(np.clip(params.get("threshold", 135.0), 20.0, 235.0))
            gray = _prepare_gray_image(
                b64, iw, ih,
                brightness=float(params.get("brightness", 0.0)),
                contrast=float(params.get("contrast", 1.25)),
                smooth_level=int(params.get("smooth", 1)),
                invert=bool(params.get("invert", False)),
                auto_contrast=True,
            )
            cut_g = _mask_to_cut_poly(gray < thr, cw, ch, min_detail_mm) if gray is not None else None
            cut_layers.append(("Stencil_Logo", cut_g))
        else:  # photo
            b64 = str(params.get("img_b64") or self._demo_b64)
            iw = int(params.get("img_w") or self._demo_w)
            ih = int(params.get("img_h") or self._demo_h)
            thr = float(np.clip(params.get("threshold", 125.0), 30.0, 225.0))
            gray = _prepare_gray_image(
                b64, iw, ih,
                brightness=float(params.get("brightness", 0.0)),
                contrast=float(params.get("contrast", 1.35)),
                smooth_level=int(params.get("smooth", 1)),
                invert=bool(params.get("invert", False)),
                auto_contrast=True,
            )
            if gray is not None:
                if num_layers == 1:
                    cut_layers.append(("Layer1_Dark", _mask_to_cut_poly(gray < thr, cw, ch, min_detail_mm)))
                elif num_layers == 2:
                    cut_layers.append(("Layer1_Dark", _mask_to_cut_poly(gray < max(25.0, thr * 0.68), cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer2_Mid", _mask_to_cut_poly(gray < min(230.0, thr * 1.28), cw, ch, min_detail_mm)))
                elif num_layers == 3:
                    cut_layers.append(("Layer1_Dark", _mask_to_cut_poly(gray < max(25.0, thr * 0.56), cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer2_Mid", _mask_to_cut_poly(gray < thr, cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer3_Highlight", _mask_to_cut_poly(gray < min(232.0, thr * 1.38), cw, ch, min_detail_mm)))
                else:
                    cut_layers.append(("Layer1_Dark", _mask_to_cut_poly(gray < max(22.0, thr * 0.48), cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer2_Mid", _mask_to_cut_poly(gray < max(45.0, thr * 0.85), cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer3_Accent", _mask_to_cut_poly(gray < min(215.0, thr * 1.18), cw, ch, min_detail_mm)))
                    cut_layers.append(("Layer4_Highlight", _mask_to_cut_poly(gray < min(238.0, thr * 1.48), cw, ch, min_detail_mm)))
            else:
                cut_layers.append(("Layer1_Dark", None))

        # Apply Pen-Trace slot conversion when enabled in Planner mode (for non-planner-template inputs)
        if product_mode == "planner" and pen_trace and mode != "planner":
            cut_layers = [(nm, _to_pen_trace_slots(g, pen_slot_mm)) for nm, g in cut_layers]

        # Apply universal user artwork transform (Scale %, Rotate deg, Offset X/Y mm)
        art_scale = float(np.clip(params.get("art_scale", 100.0), 35.0, 135.0)) / 100.0
        art_rot = float(np.clip(params.get("art_rot", 0.0), -180.0, 180.0))
        art_x = float(np.clip(params.get("art_x", 0.0), -60.0, 60.0))
        art_y = float(np.clip(params.get("art_y", 0.0), -60.0, 60.0))
        if abs(art_scale - 1.0) > 1e-3 or abs(art_rot) > 1e-2 or abs(art_x) > 1e-2 or abs(art_y) > 1e-2:
            def _xf(g: Optional[Any]) -> Optional[Any]:
                if g is None or g.is_empty:
                    return g
                out_g = g
                if abs(art_scale - 1.0) > 1e-3:
                    out_g = _shp_scale(out_g, xfact=art_scale, yfact=art_scale, origin=(0.0, 0.0))
                if abs(art_rot) > 1e-2:
                    out_g = _shp_rotate(out_g, -art_rot, origin=(0.0, 0.0))
                if abs(art_x) > 1e-2 or abs(art_y) > 1e-2:
                    out_g = _shp_translate(out_g, xoff=art_x, yoff=art_y)
                return out_g.buffer(0)
            cut_layers = [(nm, _xf(g)) for nm, g in cut_layers]

        # Shift art center to safe_poly center (important for discbound_punch or corner_l!)
        scx, scy = (sx0 + sx1) * 0.5, (sy0 + sy1) * 0.5
        if abs(scx) > 0.5 or abs(scy) > 0.5:
            cut_layers = [(nm, _shp_translate(g, xoff=scx, yoff=scy) if (g is not None and not g.is_empty) else g) for nm, g in cut_layers]

        # === BRANCH A0: COOKIE CUTTER + MATCHING EMBOSSER STAMP 2-IN-1 ===
        if product_mode == "cutter":
            art_raw = cut_layers[0][1]
            safe_clip = safe_poly.buffer(-max(3.0, margin * 0.35)).buffer(0)
            art_clean = art_raw.intersection(safe_clip).buffer(0) if (art_raw is not None and not art_raw.is_empty) else None
            cc_res = _build_cookie_cutter_parts(
                art_clean, plate_poly,
                cutter_height_mm=float(params.get("cutter_height_mm", 14.0)),
                cutter_margin_mm=float(params.get("cutter_margin_mm", 4.0)),
                cutter_clearance_mm=float(params.get("cutter_clearance_mm", 0.9)),
                emboss_depth_mm=float(params.get("emboss_depth_mm", 2.4)),
                cutter_mirror=bool(params.get("cutter_mirror", True)),
                cutter_handle=str(params.get("cutter_handle") or "knob"),
            )
            parts_3d_col = cc_res["parts"]
            plates_3d = [(nm, v, t) for nm, v, t, _ in parts_3d_col]
            total_tris = sum(len(t) for _, _, t in plates_3d)
            total_oe = sum(_count_open_edges(t) for _, _, t in plates_3d)
            op = cc_res["outer_poly"]
            bx0, by0, bx1, by1 = op.bounds
            sw_mm, sh_mm = bx1 - bx0, by1 - by0
            all_v = np.vstack([v for _, v, _ in plates_3d])
            tot_w = float(all_v[:, 0].max() - all_v[:, 0].min())
            vol_cm3 = (op.area * 2.4 + op.length * 1.4 * float(params.get("cutter_height_mm", 14.0))) / 1000.0 + 4.0
            grams = round(vol_cm3 * 1.24 * 0.65, 1)
            est_min = max(14, int(round(grams * 1.6)))
            fits_bed = (tot_w <= bed_mm - 4.0) and (sh_mm <= bed_mm - 4.0)
            dummy_ld = [{"name": "Cookie_Cutter", "plate_poly": op, "stencil_2d": op, "cut_final": cc_res["art_unmirrored"] or _ShpPolygon(), "bridges": []}]
            preview_svg, vp_map = _render_2d_svg_preview(
                dummy_ld, product_mode="cutter", view_mode=view_mode, surface="concrete",
                plate_hex=plate_hex, active_layer=0, stamp_art_unmirrored=cc_res["art_unmirrored"], stamp_base=op,
            )
            res = {
                "ok": True,
                "preview_png": preview_svg,
                "vp_map": vp_map,
                "preview_3d": _pack_preview_3d_v2(parts_3d_col, bed_mm=bed_mm),
                "triangles": int(total_tris),
                "open_edges": int(total_oe),
                "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
                "filename": f"orca_cookie_cutter_{mode}_{int(round(sw_mm))}x{int(round(sh_mm))}mm.3mf",
                "slicing_tip": "Cookie Cutter Tip: Prints blade UP with 0 supports (2-3 walls, food-safe PLA/PETG, wash by hand or use plastic wrap over dough).",
                "meta": {
                    "plate_w_mm": round(sw_mm, 1),
                    "plate_h_mm": round(sh_mm, 1),
                    "total_w_mm": round(tot_w, 1),
                    "thickness_mm": round(float(params.get("cutter_height_mm", 14.0)), 1),
                    "layer_count": len(plates_3d),
                    "bridge_count": 0,
                    "floating_islands": 0,
                    "grams_pla": grams,
                    "est_min": est_min,
                    "bed_mm": int(round(bed_mm)),
                    "fits_bed": fits_bed,
                },
            }
            if for_export:
                threemf = _pack_3mf_bytes(plates_3d)
                v_comb, t_comb = _merge_meshes([(v, t) for _, v, t in plates_3d])
                stl = _pack_stl_bytes(v_comb, t_comb)
                svg = _pack_svg_str(dummy_ld, plate_hex).encode("utf-8")
                res["b64_3mf"] = base64.b64encode(threemf).decode("ascii")
                res["b64_stl"] = base64.b64encode(stl).decode("ascii")
                res["b64_svg"] = base64.b64encode(svg).decode("ascii")
            return res

        # === BRANCH A: 3D BLOCK-PRINT & FABRIC STAMP MODE ===
        if product_mode == "stamp":
            art_raw = cut_layers[0][1]
            safe_clip = safe_poly.buffer(-max(3.0, margin * 0.4)).buffer(0)
            art_clean = art_raw.intersection(safe_clip).buffer(0) if (art_raw is not None and not art_raw.is_empty) else None
            st_res = _build_stamp_3d_parts(
                art_clean, plate_poly, stamp_base_style, stamp_mirror,
                stamp_base_mm, stamp_relief_mm, stamp_handle, stamp_reg_jig,
            )
            parts_3d_col = st_res["parts"]
            plates_3d = [(nm, v, t) for nm, v, t, _ in parts_3d_col]
            total_tris = sum(len(t) for _, _, t in plates_3d)
            total_oe = sum(_count_open_edges(t) for _, _, t in plates_3d)
            sb = st_res["stamp_base"]
            bx0, by0, bx1, by1 = sb.bounds
            sw_mm, sh_mm = bx1 - bx0, by1 - by0
            all_v = np.vstack([v for _, v, _ in plates_3d])
            tot_w = float(all_v[:, 0].max() - all_v[:, 0].min())
            tot_h = float(all_v[:, 1].max() - all_v[:, 1].min())
            vol_cm3 = (sb.area * stamp_base_mm + (art_clean.area * stamp_relief_mm if art_clean is not None else 0.0)) / 1000.0
            if stamp_handle != "none":
                vol_cm3 += 6.5
            if stamp_reg_jig:
                vol_cm3 += 4.5
            grams = round(vol_cm3 * 1.24 * 0.65, 1)
            est_min = max(12, int(round(grams * 1.5)))
            fits_bed = (sw_mm <= bed_mm - 4.0) and (sh_mm <= bed_mm - 4.0)
            dummy_ld = [{"name": "Stamp", "plate_poly": sb, "stencil_2d": sb, "cut_final": art_clean or _ShpPolygon(), "bridges": []}]
            preview_svg, vp_map = _render_2d_svg_preview(
                dummy_ld, product_mode="stamp", view_mode=view_mode, surface=surface,
                plate_hex=plate_hex, active_layer=0, stamp_art_unmirrored=art_clean, stamp_base=sb,
            )
            res: Dict[str, Any] = {
                "ok": True,
                "preview_png": preview_svg,
                "vp_map": vp_map,
                "preview_3d": _pack_preview_3d_v2(parts_3d_col, bed_mm=bed_mm),
                "triangles": int(total_tris),
                "open_edges": int(total_oe),
                "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
                "filename": f"orca_stamp_{mode}_{int(round(sw_mm))}x{int(round(sh_mm))}mm.3mf",
                "slicing_tip": "Stamp Tip: 3 walls, 20% gyroid infill, Ironing ON top surface for ultra-flat ink transfer (0 supports!).",
                "meta": {
                    "plate_w_mm": round(sw_mm, 1),
                    "plate_h_mm": round(sh_mm, 1),
                    "total_w_mm": round(tot_w, 1),
                    "thickness_mm": round(stamp_base_mm + stamp_relief_mm, 2),
                    "layer_count": len(plates_3d),
                    "bridge_count": 0,
                    "floating_islands": 0,
                    "grams_pla": grams,
                    "est_min": est_min,
                    "bed_mm": int(round(bed_mm)),
                    "fits_bed": fits_bed,
                    "mirrored": stamp_mirror,
                },
            }
            if for_export:
                threemf = _pack_3mf_bytes(plates_3d)
                v_comb, t_comb = _merge_meshes([(v, t) for _, v, t in plates_3d])
                stl = _pack_stl_bytes(v_comb, t_comb)
                svg = _pack_svg_str(dummy_ld, plate_hex).encode("utf-8")
                res["b64_3mf"] = base64.b64encode(threemf).decode("ascii")
                res["b64_stl"] = base64.b64encode(stl).decode("ascii")
                res["b64_svg"] = base64.b64encode(svg).decode("ascii")
            return res

        # === BRANCH B: STENCIL & PLANNER PEN-TRACE MODE ===
        safe_clip = safe_poly.buffer(-max(3.2, margin * 0.45)).buffer(0)
        layers_data: List[Dict[str, Any]] = []
        plates_3d = []
        preview_parts: List[Tuple[str, np.ndarray, np.ndarray, str]] = []
        total_tris = 0
        total_open_edges = 0
        total_bridges = 0
        total_floating = 0

        px0, py0, px1, py1 = plate_poly.bounds
        single_w, single_h = px1 - px0, py1 - py0
        gap_x = 10.0
        total_w = len(cut_layers) * single_w + (len(cut_layers) - 1) * gap_x
        start_x = -total_w * 0.5 + single_w * 0.5
        layer_cols = [plate_hex, "#2563eb", "#dc2626", "#d97706"]
        rim_poly = plate_poly.difference(plate_poly.buffer(-3.2)).buffer(0) if anti_bleed_rim else None

        for li, (lname, raw_cut) in enumerate(cut_layers):
            clipped_cut = raw_cut.intersection(safe_clip).buffer(0) if (raw_cut is not None and not raw_cut.is_empty) else None
            mb_for_layer = [m for m in manual_bridges if int(m.get("layer", 0)) == li]
            br_res = _auto_bridge_stencil(
                plate_poly, clipped_cut,
                auto_bridges=auto_bridges,
                bridge_width=min(bridge_width, 1.4) if product_mode == "planner" else bridge_width,
                bridge_mode=bridge_mode,
                double_bridges=double_bridges,
                min_detail_mm=min(min_detail_mm, 0.7) if product_mode == "planner" else min_detail_mm,
                manual_bridges=mb_for_layer,
            )
            br_res["name"] = lname
            br_res["plate_poly"] = plate_poly
            layers_data.append(br_res)
            total_bridges += br_res["auto_bridge_count"] + len(mb_for_layer)
            total_floating += br_res["islands_remaining"]

            x_shift = start_x + li * (single_w + gap_x)
            st_shifted = _shp_translate(br_res["stencil_2d"], xoff=x_shift)
            if plate_shape == "curved_wrap" and product_mode == "stencil":
                cyl_diam = float(np.clip(params.get("curve_diam_mm", 82.0), 55.0, 160.0))
                v_main, t_main = _extrude_curved_stencil(br_res["stencil_2d"], thickness, cyl_diam_mm=cyl_diam)
                if len(v_main) > 0 and abs(x_shift) > 0.1:
                    v_main = v_main.copy()
                    v_main[:, 0] += x_shift
                parts_m = [(v_main, t_main)]
            else:
                v_main, t_main = _extrude_poly_2d(st_shifted, 0.0, thickness)
                parts_m = [(v_main, t_main)]
            if rim_poly is not None and not rim_poly.is_empty and plate_shape != "curved_wrap":
                vr, tr = _extrude_poly_2d(_shp_translate(rim_poly, xoff=x_shift), thickness, thickness + 1.2)
                parts_m.append((vr, tr))
            if len(cut_layers) > 1 and plate_shape != "curved_wrap":
                lbl_p = _single_line_text_poly(f"L{li + 1}", 14.0, 5.0, "bold", cx=x_shift, cy=py1 - 5.2)
                if lbl_p is not None and not lbl_p.is_empty:
                    lbl_p = lbl_p.intersection(st_shifted).buffer(0)
                    if not lbl_p.is_empty:
                        vl, tl = _extrude_poly_2d(lbl_p, thickness, thickness + 0.6)
                        parts_m.append((vl, tl))

            v_all, t_all = _merge_meshes(parts_m)
            oe = _count_open_edges(t_all)
            total_tris += len(t_all)
            total_open_edges += oe
            plates_3d.append((lname, v_all, t_all))
            preview_parts.append((lname, v_all, t_all, layer_cols[li % len(layer_cols)]))

        area_mm2 = sum(ld["stencil_2d"].area for ld in layers_data)
        vol_cm3 = (area_mm2 * thickness) / 1000.0
        grams = round(vol_cm3 * 1.24, 1)
        est_min = max(4, int(round(grams * 1.65)))
        fits_bed = (total_w <= bed_mm - 4.0) and (single_h <= bed_mm - 4.0)

        preview_svg, vp_map = _render_2d_svg_preview(
            layers_data, product_mode=product_mode, view_mode=view_mode,
            surface=surface, plate_hex=plate_hex, active_layer=active_layer,
        )
        if product_mode == "planner":
            tip = "Planner Tip: 0.7 mm (3–4 layers @ 0.20 mm), 100% solid — ultrathin so gel/ballpoint pens glide smoothly."
        elif thickness >= 1.5:
            tip = "Decoupage Tip: 1.8 mm rigid plate for crisp 3D texture paste / modeling paste relief with a palette knife."
        else:
            tip = "Spray Pro Tip: Slice with 3× 0.30 mm layers (0.9 mm) or 4× 0.20 mm, 100% solid — flexible, durable & zero spray bleed."

        res = {
            "ok": True,
            "preview_png": preview_svg,
            "vp_map": vp_map,
            "preview_3d": _pack_preview_3d_v2(preview_parts, bed_mm=bed_mm),
            "triangles": int(total_tris),
            "open_edges": int(total_open_edges),
            "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 1),
            "filename": f"orca_{product_mode}_{mode}_{int(round(single_w))}x{int(round(single_h))}mm.3mf",
            "slicing_tip": tip,
            "meta": {
                "plate_w_mm": round(single_w, 1),
                "plate_h_mm": round(single_h, 1),
                "total_w_mm": round(total_w, 1),
                "thickness_mm": round(thickness + (1.2 if anti_bleed_rim else 0.0), 2),
                "layer_count": len(layers_data),
                "bridge_count": total_bridges,
                "floating_islands": total_floating,
                "grams_pla": grams,
                "est_min": est_min,
                "bed_mm": int(round(bed_mm)),
                "fits_bed": fits_bed,
            },
        }
        if for_export:
            threemf = _pack_3mf_bytes(plates_3d)
            v_comb, t_comb = _merge_meshes([(v, t) for _, v, t in plates_3d])
            stl = _pack_stl_bytes(v_comb, t_comb)
            svg = _pack_svg_str(layers_data, plate_hex).encode("utf-8")
            res["b64_3mf"] = base64.b64encode(threemf).decode("ascii")
            res["b64_stl"] = base64.b64encode(stl).decode("ascii")
            res["b64_svg"] = base64.b64encode(svg).decode("ascii")
        return res


def _run_self_tests() -> None:
    eng = StencilEngine()
    print(f"=== Self-Test: {PLUGIN_NAME} v{PLUGIN_VERSION} ===")
    # 1. Classic Stencil: 0.9mm Spray Pro + Finger Lift Tab + 4 fonts + PT-BR accents
    for fstyle in ("military", "bold", "rounded", "condensed"):
        r = eng.generate({"product_mode": "stencil", "mode": "text", "text": "CAFÉ DA ADÉLIA\nCORAÇÃO 100%", "font_style": fstyle, "thickness": 0.9, "lift_tab": "corner", "auto_bridges": True}, for_export=True)
        assert r["ok"] and r["open_edges"] == 0 and r["meta"]["floating_islands"] == 0, f"Text {fstyle} failed"
    print("  [PASS] Classic Stencil 0.9mm Spray Pro + Lift Tab + 4 Fonts (PT-BR accents) | oe=0 | float=0")

    # 2. All 36 built-in icons (including 4 new Decoupage/Planner icons)
    for ic in ICON_CATALOG:
        r = eng.generate({"product_mode": "stencil", "mode": "icon", "icon_id": ic["id"], "plate_shape": "coffee" if ic["cat"] == "coffee" else "rect", "plate_w": 110, "plate_h": 110, "auto_bridges": True})
        assert r["ok"] and r["open_edges"] == 0 and r["meta"]["floating_islands"] == 0, f"Icon {ic['id']} failed"
    print(f"  [PASS] All {len(ICON_CATALOG)} Built-in Icons (incl. Damask, Botanical, Vintage Stamp, Kawaii Bear) | oe=0")

    # 3. All 10 plate shapes + Decoupage 1.8mm L-Corner & Repeatable Border
    for shp in ("rect", "square", "round", "coffee", "hexagon", "corner_l", "border_strip", "arch_card", "toast_card", "bookmark_card"):
        r = eng.generate({"product_mode": "stencil", "mode": "icon", "icon_id": "damask", "plate_shape": shp, "thickness": 1.8 if shp in ("corner_l", "border_strip") else 0.9, "lift_tab": "side", "hang_hole": True})
        assert r["ok"] and r["open_edges"] == 0 and r["meta"]["floating_islands"] == 0, f"Shape {shp} failed"
    print("  [PASS] All 10 Plate Shapes (incl. Decoupage L-Corner, Repeatable Border, Arch & Toast Cards) | oe=0")

    # 4. 3D Block-Print & Fabric Stamp Mode (Contour + Knob + Keyed Reg Jig, and Plate + Bar)
    st1 = eng.generate({"product_mode": "stamp", "mode": "icon", "icon_id": "wolf", "stamp_base_style": "contour", "stamp_mirror": True, "stamp_handle": "knob", "stamp_reg_jig": True, "surface": "tshirt_white"}, for_export=True)
    assert st1["ok"] and st1["open_edges"] == 0 and st1["meta"]["layer_count"] == 3, f"Stamp 1 failed: {st1['meta']}"
    st2 = eng.generate({"product_mode": "stamp", "mode": "text", "text": "SEVENLABS\nSTUDIO", "stamp_base_style": "plate", "stamp_handle": "bar", "stamp_reg_jig": False, "plate_w": 190, "plate_h": 220, "surface": "tshirt_black"}, for_export=True)
    assert st2["ok"] and st2["open_edges"] == 0 and st2["meta"]["layer_count"] == 2, f"Stamp 2 failed: {st2['meta']}"
    print(f"  [PASS] 3D Fabric Stamps (Contour+Knob+RegJig={st1['triangles']} tris, T-Shirt Plate+Bar={st2['triangles']} tris) | oe=0")

    # 5. Planner & Pen-Trace Drawing Cards (all 6 templates + Discbound Punch + Pen-Trace Logo)
    for tpl in PLANNER_TEMPLATES:
        rp = eng.generate({"product_mode": "planner", "mode": "planner", "planner_template": tpl["id"], "plate_shape": "toast_card", "plate_w": 95, "plate_h": 135, "thickness": 0.7, "discbound_punch": True}, for_export=(tpl["id"] == "kawaii_bear"))
        assert rp["ok"] and rp["open_edges"] == 0 and rp["meta"]["floating_islands"] == 0, f"Planner {tpl['id']} failed"
    rpl = eng.generate({"product_mode": "planner", "mode": "logo", "pen_trace": True, "plate_shape": "arch_card", "plate_w": 100, "plate_h": 140})
    assert rpl["ok"] and rpl["open_edges"] == 0 and rpl["meta"]["floating_islands"] == 0, "Pen-Trace Logo failed"
    print(f"  [PASS] All {len(PLANNER_TEMPLATES)} Bullet Journal / Planner Cards + Discbound Punch + Pen-Trace Logo | oe=0 | float=0")

    # 6. Multi-layer Photo Stencil (1-3 layers) + Manual bridge + System Font Scanner
    for n_l in (1, 2, 3):
        rf = eng.generate({"product_mode": "stencil", "mode": "photo", "photo_layers": n_l, "view_mode": "painted", "surface": "concrete"}, for_export=(n_l == 3))
        assert rf["ok"] and rf["open_edges"] == 0 and rf["meta"]["floating_islands"] == 0
    sfonts = _list_system_fonts()
    if sfonts:
        rtf = eng.generate({"product_mode": "stencil", "mode": "text", "text": "ORCA 3D", "sys_font_path": sfonts[0]["path"]})
        assert rtf["ok"] and rtf["open_edges"] == 0 and rtf["meta"]["floating_islands"] == 0
    print(f"  [PASS] Multi-Layer Photo (1-3L) + System Font Scanner ({len(sfonts)} fonts) | oe=0")
    print("ALL ORCA STENCIL STUDIO v2.0.0 ENGINE SELF-TESTS PASSED (0 OPEN EDGES, 100% PRINTER-PRESERVING)!")


# ============================================================================
# UI + ORCASLICER 2.5+ PLUGIN REGISTRATION
# ============================================================================
# ---------------------------------------------------------------------------
# Orca Stencil Studio v2.0.0 — 7-Language UX 2.0 WebGL 3D + SVG 2D Studio UI
# ---------------------------------------------------------------------------
def build_ui_html() -> str:
    icons_json = json.dumps(ICON_CATALOG, ensure_ascii=False)
    planners_json = json.dumps(PLANNER_TEMPLATES, ensure_ascii=False)
    html = r"""<!DOCTYPE html>
<html lang="en" data-theme="dark">
<head>
<meta charset="UTF-8"/>
<meta name="viewport" content="width=device-width, initial-scale=1.0"/>
<title>__PLUGIN_NAME__ v__PLUGIN_VERSION__</title>
<style>
:root {
  color-scheme: dark;
  --bg:#0b1120; --panel:#111827; --card:#1e293b; --input-bg:#0f172a; --line:#334155;
  --fg:#f1f5f9; --muted:#94a3b8; --acc:#14b8a6; --acc2:#0d9488; --acc-fg:#042f2e;
  --stamp:#f97316; --plan:#ec4899; --ok:#22c55e; --warn:#f59e0b;
  --vp-hdr:rgba(0,0,0,.22); --vp-bg:#0d1526;
  --bed-bg:rgba(59,130,246,.16); --bed-fg:#60a5fa; --bed-bd:rgba(59,130,246,.38);
  --tip-bg:rgba(20,184,166,.10); --tip-bd:rgba(20,184,166,.28);
  --toast-bg:#0f172a; --toast-fg:#f8fafc;
}
:root[data-theme="light"], body.light {
  color-scheme: light;
  --bg:#eef2f7; --panel:#ffffff; --card:#f8fafc; --input-bg:#ffffff; --line:#cbd5e1;
  --fg:#0f172a; --muted:#475569; --acc:#0f766e; --acc2:#115e59; --acc-fg:#ffffff;
  --stamp:#c2410c; --plan:#be185d; --ok:#15803d; --warn:#b45309;
  --vp-hdr:#e2e8f0; --vp-bg:#f1f5f9;
  --bed-bg:rgba(37,99,235,.10); --bed-fg:#1d4ed8; --bed-bd:rgba(37,99,235,.32);
  --tip-bg:rgba(15,118,110,.09); --tip-bd:rgba(15,118,110,.26);
  --toast-bg:#ffffff; --toast-fg:#0f172a;
}
*{box-sizing:border-box;margin:0;padding:0;font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif;}
html,body{background:var(--bg) !important;color:var(--fg) !important;width:100%;height:100%;overflow:hidden;font-size:12.5px;}
#app{background:var(--bg);color:var(--fg);width:100%;height:100%;min-height:0;display:flex;flex-direction:column;overflow:hidden;transition:background .15s,color .15s;}
#app header{background:var(--panel);border-bottom:1px solid var(--line);padding:8px 14px;display:flex;align-items:center;justify-content:space-between;gap:10px;flex-shrink:0;}
#app .brand{display:flex;align-items:center;gap:8px;font-weight:700;font-size:14px;color:var(--fg);}
#app .badge{background:rgba(20,184,166,.16);color:var(--acc);border:1px solid rgba(20,184,166,.38);padding:2px 7px;border-radius:99px;font-size:10.5px;font-weight:700;}
#app .bed-badge{background:var(--bed-bg);color:var(--bed-fg);border:1px solid var(--bed-bd);}
#app .hdr-right{display:flex;align-items:center;gap:6px;}
#app select,#app input:not([type="checkbox"]):not([type="range"]),#app textarea{
  font-size:12px !important;color:var(--fg) !important;background:var(--input-bg) !important;
  border:1px solid var(--line) !important;border-radius:7px !important;padding:5px 8px !important;outline:none !important;
  width:100%;box-shadow:none !important;
}
#app header select{width:auto;}
#app select option{background:var(--panel) !important;color:var(--fg) !important;}
#app select:focus,#app input:focus,#app textarea:focus{border-color:var(--acc) !important;}
#app button{
  font-size:12px !important;color:var(--fg) !important;background:var(--card) !important;
  border:1px solid var(--line) !important;border-radius:7px !important;padding:5px 9px !important;
  cursor:pointer;font-weight:600;transition:all .15s;box-shadow:none !important;
}
#app button:hover{border-color:var(--acc) !important;color:var(--acc) !important;}
#app button.btn-pri{background:var(--acc) !important;color:var(--acc-fg) !important;border-color:var(--acc) !important;font-weight:700 !important;}
#app button.btn-pri:hover{background:var(--acc2) !important;color:#fff !important;border-color:var(--acc2) !important;}
#app button.btn-sm{padding:4px 8px !important;font-size:11px !important;}
#app .prod-bar{display:grid;grid-template-columns:repeat(4,1fr);gap:6px;padding:8px 12px;background:var(--panel);border-bottom:1px solid var(--line);flex-shrink:0;}
#app .prod-tab{padding:8px 10px;border-radius:9px;border:1px solid var(--line);background:var(--card);color:var(--fg);text-align:center;cursor:pointer;font-weight:700;font-size:12px;display:flex;align-items:center;justify-content:center;gap:6px;transition:all .15s;}
#app .prod-tab:hover{border-color:var(--acc);}
#app .prod-tab.active[data-pm="stencil"]{background:rgba(20,184,166,.16);border-color:var(--acc);color:var(--acc);}
#app .prod-tab.active[data-pm="stamp"]{background:rgba(249,115,22,.16);border-color:var(--stamp);color:var(--stamp);}
#app .prod-tab.active[data-pm="planner"]{background:rgba(236,72,153,.16);border-color:var(--plan);color:var(--plan);}
#app .main{flex:1;display:flex;min-height:0;overflow:hidden;}
#app .sidebar{width:350px;background:var(--panel);border-right:1px solid var(--line);overflow-y:auto;padding:10px;display:flex;flex-direction:column;gap:9px;flex-shrink:0;}
#app .card{background:var(--card);border:1px solid var(--line);border-radius:10px;padding:9px 10px;display:flex;flex-direction:column;gap:6px;}
#app .card-title{font-size:11px;text-transform:uppercase;letter-spacing:.05em;color:var(--muted);font-weight:700;display:flex;align-items:center;justify-content:space-between;}
#app .row{display:flex;gap:6px;align-items:center;}
#app .row > *{flex:1;min-width:0;}
#app .lbl{display:block;font-size:11px;color:var(--muted);margin-bottom:2px;font-weight:600;}
#app .chk{display:flex;align-items:center;gap:6px;font-size:11.5px;color:var(--fg);cursor:pointer;user-select:none;}
#app .chk input{width:auto !important;margin:0;accent-color:var(--acc);}
#app input[type="range"]{width:100%;accent-color:var(--acc);background:transparent !important;border:none !important;padding:2px 0 !important;}
#app .chips{display:flex;flex-wrap:wrap;gap:4px;}
#app button.chip{padding:4px 8px !important;border-radius:6px !important;font-size:11px !important;background:var(--input-bg) !important;color:var(--fg) !important;border:1px solid var(--line) !important;font-weight:600;}
#app button.chip:hover,#app button.chip.active{border-color:var(--acc) !important;color:var(--acc) !important;background:rgba(20,184,166,.12) !important;}
#app .mode-tabs{display:grid;grid-template-columns:repeat(5,1fr);gap:4px;}
#app .mtab{padding:5px 4px;font-size:11px;text-align:center;border-radius:6px;background:var(--input-bg);color:var(--fg);border:1px solid var(--line);cursor:pointer;font-weight:600;}
#app .mtab.active{background:var(--acc);color:var(--acc-fg);border-color:var(--acc);font-weight:700;}
#app .stage{flex:1;display:flex;flex-direction:column;min-width:0;background:var(--bg);}
#app .stage-bar{display:flex;align-items:center;justify-content:space-between;gap:8px;padding:7px 12px;background:var(--panel);border-bottom:1px solid var(--line);flex-wrap:wrap;}
#app .viewports{flex:1;display:grid;grid-template-columns:1fr 1fr;gap:8px;padding:8px;min-height:0;overflow:hidden;}
@media(max-width:1020px){#app .viewports{grid-template-columns:1fr;}}
#app .vp{position:relative;background:var(--card);border:1px solid var(--line);border-radius:11px;overflow:hidden;display:flex;flex-direction:column;}
#app .vp-hdr{padding:5px 10px;border-bottom:1px solid var(--line);display:flex;align-items:center;justify-content:space-between;font-size:11px;font-weight:700;color:var(--muted);background:var(--vp-hdr);}
#app .vp-body{flex:1;position:relative;display:flex;align-items:center;justify-content:center;overflow:hidden;background:var(--vp-bg);}
#img2d{max-width:96%;max-height:96%;object-fit:contain;border-radius:6px;user-select:none;cursor:crosshair;}
#gl3d{width:100%;height:100%;display:block;cursor:grab;}
#gl3d:active{cursor:grabbing;}
#app .tip-bar{padding:5px 12px;background:var(--tip-bg);border-top:1px solid var(--tip-bd);font-size:11.5px;color:var(--fg);display:flex;align-items:center;justify-content:space-between;gap:10px;flex-shrink:0;}
#app .export-bar{padding:7px 12px;background:var(--panel);border-top:1px solid var(--line);display:flex;align-items:center;justify-content:space-between;gap:8px;flex-wrap:wrap;flex-shrink:0;}
#app .stats{display:flex;gap:10px;font-size:11.5px;color:var(--muted);flex-wrap:wrap;}
#app .stats b{color:var(--fg);}
#app .toast{position:fixed;bottom:16px;right:16px;background:var(--toast-bg);color:var(--toast-fg);border:1px solid var(--acc);padding:9px 14px;border-radius:9px;font-size:12px;font-weight:600;box-shadow:0 10px 30px rgba(0,0,0,.28);opacity:0;transform:translateY(8px);pointer-events:none;transition:all .2s;z-index:99;}
#app .toast.show{opacity:1;transform:translateY(0);}
.hidden{display:none !important;}
#app .icon-grid{display:grid;grid-template-columns:repeat(3,1fr);gap:4px;max-height:140px;overflow-y:auto;padding-right:2px;}
#app button.ic-btn{padding:4px 5px !important;font-size:10.5px !important;text-align:center;border-radius:6px !important;background:var(--input-bg) !important;color:var(--fg) !important;border:1px solid var(--line) !important;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;}
#app button.ic-btn.active{border-color:var(--acc) !important;background:rgba(20,184,166,.16) !important;color:var(--acc) !important;font-weight:700 !important;}
#app .kofi{font-size:11px;color:var(--muted);text-decoration:none;white-space:nowrap;}
#app .kofi:hover{color:var(--acc);}
#app .ai-box{margin-top:7px;padding:7px;border:1px solid var(--bd);border-radius:8px;background:var(--bg2);}
#app .ai-hdr{display:flex;align-items:center;justify-content:space-between;gap:6px;margin-bottom:5px;font-size:11px;font-weight:700;color:var(--acc);}
#app .ai-prov{font-size:10px;font-weight:600;padding:1px 6px;border-radius:10px;background:var(--bg3);color:var(--muted);}
#app .ai-styles{display:grid;grid-template-columns:repeat(3,1fr);gap:4px;margin:5px 0;}
#app .ai-st{font-size:10px !important;padding:4px 3px !important;text-align:center;border:1px solid var(--line) !important;border-radius:5px;cursor:pointer;background:var(--input-bg) !important;color:var(--fg) !important;}
#app .ai-st.active{background:var(--acc) !important;color:var(--acc-fg) !important;border-color:var(--acc) !important;font-weight:700 !important;}
#app .ai-chips{display:flex;flex-wrap:wrap;gap:3px;margin:5px 0;}
#app .ai-chip{font-size:10px !important;padding:2px 6px !important;border-radius:10px;border:1px solid var(--bd);background:var(--bg1);color:var(--muted);cursor:pointer;}
#app .ai-chip:hover{color:var(--fg);border-color:var(--acc);}
#app .ai-actions{display:flex;flex-wrap:wrap;gap:4px;margin-top:5px;}
#app .ai-actions button{flex:1 1 auto;font-size:10.5px !important;padding:4px 6px !important;}
#app .ai-status{font-size:10.5px;color:var(--muted);margin-top:4px;min-height:14px;}
#app .lib-strip{display:flex;gap:5px;overflow-x:auto;padding:4px 0 2px;margin-top:5px;}
#app .lib-card{position:relative;flex:0 0 54px;height:54px;border-radius:6px;border:1px solid var(--bd);overflow:hidden;cursor:pointer;background:#fff;}
#app .lib-card:hover{border-color:var(--acc);}
#app .lib-card img{width:100%;height:100%;object-fit:cover;display:block;}
#app .lib-del{position:absolute;top:1px;right:1px;width:15px;height:15px;line-height:13px;text-align:center;border-radius:50%;background:rgba(15,23,42,.82);color:#fff;font-size:10px;border:none;cursor:pointer;padding:0 !important;}
#app .layer-pills{display:inline-flex;gap:3px;align-items:center;margin-left:4px;}
#app .lay-pill{font-size:10.5px !important;padding:2px 7px !important;border-radius:10px;border:1px solid var(--bd);background:var(--bg2);color:var(--fg);cursor:pointer;}
#app .lay-pill.active{background:var(--acc);color:#fff;border-color:var(--acc);font-weight:700;}
#app .island-warn{color:#f59e0b;font-weight:700;}
</style>
</head>
<body>
<div id="app">
<header>
  <div class="brand">
    <span>🎨 __PLUGIN_NAME__</span>
    <span class="badge">v__PLUGIN_VERSION__</span>
    <span style="font-size:11px;color:var(--muted);font-weight:500;">by SevenLabs 3D</span>
  </div>
  <div class="hdr-right">
    <span id="bedBadge" class="badge bed-badge">Bed: 256mm</span>
    <select id="selLang" title="Language">
      <option value="en">EN</option><option value="pt">PT</option><option value="es">ES</option>
      <option value="de">DE</option><option value="fr">FR</option><option value="zh">中文</option><option value="ja">日本語</option>
    </select>
    <button id="btnTheme" class="btn-sm" title="Switch Theme">☀️</button>
  </div>
</header>

<div class="prod-bar">
  <div class="prod-tab active" data-pm="stencil" id="pmStencil">🎨 <span data-i18n="pm_stencil">Classic Stencil</span></div>
  <div class="prod-tab" data-pm="stamp" id="pmStamp">👕 <span data-i18n="pm_stamp">3D Fabric Stamp</span></div>
  <div class="prod-tab" data-pm="planner" id="pmPlanner">📓 <span data-i18n="pm_planner">Planner &amp; Pen Cards</span></div>
  <div class="prod-tab" data-pm="cutter" id="pmCutter">★ <span data-i18n="pm_cutter">Cookie Cutter + Stamp</span></div>
</div>

<div class="main">
  <aside class="sidebar">
    <!-- Quick Presets -->
    <div class="card">
      <div class="card-title"><span data-i18n="sec_presets">Quick Presets</span></div>
      <div class="chips" id="presetChips"></div>
    </div>

    <!-- Content Source -->
    <div class="card">
      <div class="card-title"><span data-i18n="sec_content">Artwork Source</span></div>
      <div class="mode-tabs" id="contentTabs">
        <div class="mtab active" data-mode="text" data-i18n="m_text">Text</div>
        <div class="mtab" data-mode="icon" data-i18n="m_icon">Icon</div>
        <div class="mtab" data-mode="logo" data-i18n="m_logo">Image</div>
        <div class="mtab" data-mode="photo" data-i18n="m_photo">Photo</div>
        <div class="mtab" data-mode="planner" data-i18n="m_planner">Planner</div>
      </div>

      <!-- Text Panel -->
      <div id="paneText">
        <label class="lbl" data-i18n="lbl_text">Text (multi-line)</label>
        <textarea id="inpText" rows="2">SEVENLABS
3D STUDIO</textarea>
        <div class="row" style="margin-top:5px;">
          <div>
            <label class="lbl" data-i18n="lbl_vfont">Built-in Style</label>
            <select id="selFont">
              <option value="military" data-i18n="opt_f_mil">Stencil Military</option>
              <option value="bold" data-i18n="opt_f_bold">Bold Sans</option>
              <option value="rounded" data-i18n="opt_f_rnd">Rounded</option>
              <option value="condensed" data-i18n="opt_f_cond">Condensed</option>
            </select>
          </div>
          <div>
            <label class="lbl" data-i18n="lbl_align">Align</label>
            <select id="selAlign">
              <option value="center" data-i18n="opt_al_c">Center</option>
              <option value="left" data-i18n="opt_al_l">Left</option>
              <option value="right" data-i18n="opt_al_r">Right</option>
            </select>
          </div>
        </div>
        <div style="margin-top:5px;">
          <label class="lbl" data-i18n="lbl_sysfont">Installed System Font (TTF/OTF)</label>
          <div class="row">
            <select id="selSysFont" style="flex:2;"><option value="" data-i18n="opt_sysfont_none">— Use Built-in Vector Font —</option></select>
            <button id="btnUpFont" class="btn-sm" style="flex:0 0 auto;" data-i18n-title="tt_upfont" title="Upload .TTF/.OTF">🔤</button>
            <button id="btnClrFont" class="btn-sm hidden" style="flex:0 0 auto;" data-i18n-title="tt_clear" title="Clear">✕</button>
            <input type="file" id="fileFont" accept=".ttf,.otf" class="hidden"/>
          </div>
        </div>
      </div>

      <!-- Icon Panel -->
      <div id="paneIcon" class="hidden">
        <div class="icon-grid" id="iconGrid"></div>
      </div>

      <!-- Logo / Photo Panel -->
      <div id="paneImage" class="hidden">
        <div class="row">
          <button id="btnUpImg" class="btn-pri btn-sm">🖼️ <span data-i18n="btn_upimg">Upload PNG / JPG / SVG</span></button>
          <input type="file" id="fileImg" accept="image/*" class="hidden"/>
        </div>
        <div class="row" style="margin-top:5px;">
          <div><label class="lbl"><span data-i18n="lbl_thr">Threshold</span>: <span id="vThr">135</span></label><input type="range" id="rngThr" min="25" max="230" value="135"/></div>
          <div><label class="lbl"><span data-i18n="lbl_con">Contrast</span>: <span id="vCon">1.25</span></label><input type="range" id="rngCon" min="0.5" max="2.5" step="0.05" value="1.25"/></div>
        </div>
        <div class="row" style="margin-top:4px;">
          <label class="chk"><input type="checkbox" id="chkInv"/> <span data-i18n="lbl_inv">Invert Dark/Light</span></label>
          <div id="photoLayerWrap" class="hidden">
            <label class="lbl" data-i18n="lbl_layers">Photo Layers</label>
            <select id="selPhotoLayers">
              <option value="1" data-i18n="opt_lay1">1 Layer</option>
              <option value="2" selected data-i18n="opt_lay2">2 Layers</option>
              <option value="3" data-i18n="opt_lay3">3 Layers</option>
              <option value="4" data-i18n="opt_lay4">4 Layers (Banksy)</option>
            </select>
          </div>
        </div>

      </div>

      <!-- Planner Templates Panel -->
      <div id="panePlanner" class="hidden">
        <label class="lbl" data-i18n="lbl_ptpl">Bullet Journal Card Template</label>
        <select id="selPlannerTpl"></select>
      </div>

      <!-- Multi-AI Art Studio (Available on Icon, Image, Photo & Planner) -->
      <div class="ai-box hidden" id="aiStudioBox">
        <div class="ai-hdr">
          <span>✦ <span data-i18n="ai_title">AI Art Studio</span></span>
          <span class="ai-prov" id="aiProvBadge" data-i18n-title="ai_cfg_hint" title="Configure AI provider in Plugins → Configuration">Cloudflare Free</span>
        </div>
        <textarea id="inpAiPrompt" rows="2" data-i18n-ph="ai_ph" placeholder="Describe a stencil, icon, planner doodle, Banksy art, stamp, or cookie cutter..."></textarea>
        <div class="ai-styles" id="aiStyleBtns">
          <button type="button" class="ai-st active" data-aist="stencil" data-i18n="ais_stencil">Stencil</button>
          <button type="button" class="ai-st" data-aist="banksy" data-i18n="ais_banksy">Banksy</button>
          <button type="button" class="ai-st" data-aist="icon" data-i18n="ais_icon">Icon</button>
          <button type="button" class="ai-st" data-aist="planner" data-i18n="ais_planner">Planner</button>
          <button type="button" class="ai-st" data-aist="stamp" data-i18n="ais_stamp">Stamp</button>
          <button type="button" class="ai-st" data-aist="cutter" data-i18n="ais_cutter">Cutter</button>
        </div>
        <div class="ai-chips" id="aiQuickChips"></div>
        <div class="ai-actions">
          <button type="button" id="btnAiGen" class="btn-pri">✦ <span data-i18n="btn_ai_gen">Generate AI</span></button>
          <button type="button" id="btnAiImg2Img" disabled data-i18n="btn_ai_restyle">Photo → LineArt</button>
        </div>
        <div class="ai-actions">
          <button type="button" id="btnAiToggle" class="hidden" data-i18n="btn_ai_orig">Orig / AI</button>
          <button type="button" id="btnAiDl" class="hidden" data-i18n="btn_ai_dl">PNG</button>
          <button type="button" id="btnAiCopy" data-i18n="btn_ai_copy">Copy</button>
          <button type="button" id="btnLibSave" class="hidden" data-i18n="btn_lib_save">+ Library</button>
        </div>
        <div class="ai-status" id="aiStatus"></div>
        <div id="libWrap" class="hidden">
          <div class="lbl" style="margin-top:4px;" data-i18n="lbl_mylib">My Art Library</div>
          <div class="lib-strip" id="libStrip"></div>
        </div>
      </div>
    </div>

    <!-- Artwork Transform & Curve -->
    <div class="card">
      <div class="card-title">
        <span data-i18n="sec_transform">Transform &amp; Curve</span>
        <button id="btnResetXf" class="btn-sm" style="padding:1px 6px !important;font-size:10px !important;" data-i18n="btn_reset_xf">↺ Reset</button>
      </div>
      <div class="row">
        <div><label class="lbl"><span data-i18n="lbl_scale">Scale</span>: <span id="vArtScale">100</span>%</label><input type="range" id="rngArtScale" min="35" max="135" step="1" value="100"/></div>
        <div><label class="lbl"><span data-i18n="lbl_rot">Rotate</span>: <span id="vArtRot">0</span>°</label><input type="range" id="rngArtRot" min="-180" max="180" step="5" value="0"/></div>
      </div>
      <div class="row">
        <div><label class="lbl"><span data-i18n="lbl_offx">Offset X</span>: <span id="vArtX">0</span>mm</label><input type="range" id="rngArtX" min="-60" max="60" step="1" value="0"/></div>
        <div><label class="lbl"><span data-i18n="lbl_offy">Offset Y</span>: <span id="vArtY">0</span>mm</label><input type="range" id="rngArtY" min="-60" max="60" step="1" value="0"/></div>
      </div>
      <div id="textCurveWrap" class="row">
        <div><label class="lbl"><span data-i18n="lbl_curve">Text Curve</span>: <span id="vTextCurve">0</span>°</label><input type="range" id="rngTextCurve" min="-180" max="180" step="5" value="0"/></div>
        <div><label class="lbl"><span data-i18n="lbl_lspace">Spacing</span>: <span id="vLSpace">0</span>%</label><input type="range" id="rngLSpace" min="-15" max="60" step="5" value="0"/></div>
      </div>
    </div>

    <!-- Plate / Dimensions -->
    <div class="card">
      <div class="card-title"><span data-i18n="sec_plate">Plate &amp; Dimensions</span></div>
      <div class="row">
        <div>
          <label class="lbl" data-i18n="lbl_shape">Shape</label>
          <select id="selShape">
            <option value="rect" data-i18n="sh_rect">Rectangle</option>
            <option value="square" data-i18n="sh_square">Square</option>
            <option value="round" data-i18n="sh_round">Round</option>
            <option value="coffee" data-i18n="sh_coffee">Coffee / Latte Handle</option>
            <option value="hexagon" data-i18n="sh_hex">Hexagon</option>
            <option value="corner_l" data-i18n="sh_corner">Decoupage L-Corner</option>
            <option value="border_strip" data-i18n="sh_border">Repeatable Border Strip</option>
            <option value="arch_card" data-i18n="sh_arch">Stationery Arch Card</option>
            <option value="toast_card" data-i18n="sh_toast">Kawaii Toast Card</option>
            <option value="bookmark_card" data-i18n="sh_bmark">Bookmark / Ruler Card</option>
            <option value="curved_wrap" data-i18n="sh_curved">Curved Mug / Bottle Wrap</option>
            <option value="tile_repeat" data-i18n="sh_tile">Seamless Wall / Tile Repeat</option>
          </select>
        </div>
        <div id="thWrap">
          <label class="lbl"><span data-i18n="lbl_th">Thickness</span> (mm)</label>
          <input type="number" id="inpTh" min="0.5" max="4.0" step="0.1" value="0.9"/>
        </div>
      </div>
      <div class="row">
        <div><label class="lbl" data-i18n="lbl_w">Width (mm)</label><input type="number" id="inpW" min="45" max="340" step="5" value="150"/></div>
        <div><label class="lbl" data-i18n="lbl_h">Height (mm)</label><input type="number" id="inpH" min="45" max="340" step="5" value="100"/></div>
        <div><label class="lbl" data-i18n="lbl_margin">Margin</label><input type="number" id="inpMargin" min="5" max="35" step="1" value="12"/></div>
      </div>
      <div id="curveDiamWrap" class="hidden" style="margin-top:4px;">
        <label class="lbl"><span data-i18n="lbl_cdiam">Cylinder Diameter (Mug/Bottle)</span>: Ø <span id="vCurveDiam">82</span> mm</label>
        <input type="range" id="rngCurveDiam" min="55" max="160" step="1" value="82"/>
      </div>
      <div id="stencilExtras">
        <div class="row">
          <div>
            <label class="lbl" data-i18n="lbl_lifttab">Finger Lift Tab</label>
            <select id="selLiftTab">
              <option value="none" data-i18n="lt_none">None</option>
              <option value="corner" data-i18n="lt_corner">Corner Tab (Anti-Smudge)</option>
              <option value="side" data-i18n="lt_side">Side Grip Tab</option>
            </select>
          </div>
          <div>
            <label class="lbl" data-i18n="lbl_bmode">Auto-Bridges</label>
            <select id="selBMode">
              <option value="shortest" data-i18n="bm_short">Smart Shortest</option>
              <option value="vertical" data-i18n="bm_vert">Vertical</option>
              <option value="horizontal" data-i18n="bm_horiz">Horizontal</option>
            </select>
          </div>
        </div>
        <div class="row" style="margin-top:4px;">
          <label class="chk"><input type="checkbox" id="chkAutoBr" checked/> <span data-i18n="chk_autobr">Auto-Bridge Islands</span></label>
          <label class="chk"><input type="checkbox" id="chkDiscPunch"/> <span data-i18n="chk_discpunch">Discbound Edge Slots</span></label>
        </div>
        <div class="row" style="margin-top:3px;">
          <label class="chk"><input type="checkbox" id="chkRim"/> <span data-i18n="chk_rim">Anti-Bleed Rim</span></label>
          <label class="chk"><input type="checkbox" id="chkHang"/> <span data-i18n="chk_hang">Hang Hole</span></label>
        </div>
      </div>

      <!-- Planner Pen-Trace Controls -->
      <div id="plannerExtras" class="hidden">
        <div class="row">
          <label class="chk"><input type="checkbox" id="chkPenTrace" checked/> <span data-i18n="chk_pentrace">Pen-Trace Outline Slots</span></label>
        </div>
        <div style="margin-top:4px;">
          <label class="lbl"><span data-i18n="lbl_penslot">Pen Slot Width</span>: <span id="vPenSlot">1.2</span> mm</label>
          <input type="range" id="rngPenSlot" min="0.9" max="2.0" step="0.1" value="1.2"/>
        </div>
      </div>

      <!-- 3D Fabric Stamp Controls -->
      <div id="stampExtras" class="hidden">
        <div class="row">
          <div>
            <label class="lbl" data-i18n="lbl_stbase">Stamp Base</label>
            <select id="selStampBase">
              <option value="contour" data-i18n="sb_contour">Contour-Cut (Anti-Smudge)</option>
              <option value="plate" data-i18n="sb_plate">Full Plate Block</option>
            </select>
          </div>
          <div>
            <label class="lbl" data-i18n="lbl_sthandle">Snap-Fit Handle</label>
            <select id="selStampHandle">
              <option value="knob" data-i18n="sh_knob">Center Knob (0 Supports)</option>
              <option value="bar" data-i18n="sh_bar">T-Shirt Grip Bar (0 Supports)</option>
              <option value="none" data-i18n="sh_none">Flat Back (For Press/Brayer)</option>
            </select>
          </div>
        </div>
        <div class="row" style="margin-top:4px;">
          <div><label class="lbl"><span data-i18n="lbl_strel">Relief</span>: <span id="vStRel">3.0</span>mm</label><input type="range" id="rngStRel" min="1.8" max="4.5" step="0.2" value="3.0"/></div>
          <div><label class="lbl"><span data-i18n="lbl_stth">Base</span>: <span id="vStBase">3.6</span>mm</label><input type="range" id="rngStBase" min="2.4" max="6.0" step="0.2" value="3.6"/></div>
        </div>
        <div class="row" style="margin-top:4px;">
          <label class="chk"><input type="checkbox" id="chkStMirror" checked/> <span data-i18n="chk_mirror">Auto X-Mirror (For Ink)</span></label>
          <label class="chk"><input type="checkbox" id="chkStJig"/> <span data-i18n="chk_jig">Keyed Alignment Ring</span></label>
        </div>
      </div>

      <!-- Cookie Cutter + Matching Embosser Stamp Controls -->
      <div id="cutterExtras" class="hidden">
        <div class="row">
          <div><label class="lbl"><span data-i18n="lbl_ch">Blade Height</span>: <span id="vCutH">14.0</span>mm</label><input type="range" id="rngCutH" min="10" max="22" step="0.5" value="14"/></div>
          <div><label class="lbl"><span data-i18n="lbl_cm">Halo Margin</span>: <span id="vCutM">4.5</span>mm</label><input type="range" id="rngCutM" min="2.0" max="10.0" step="0.5" value="4.5"/></div>
        </div>
        <div class="row" style="margin-top:4px;">
          <div><label class="lbl"><span data-i18n="lbl_cc">Stamp Fit Gap</span>: <span id="vCutClr">1.2</span>mm</label><input type="range" id="rngCutClr" min="0.5" max="2.5" step="0.1" value="1.2"/></div>
          <div><label class="lbl"><span data-i18n="lbl_ed">Emboss Depth</span>: <span id="vEmbD">2.4</span>mm</label><input type="range" id="rngEmbD" min="1.2" max="4.0" step="0.2" value="2.4"/></div>
        </div>
        <div class="row" style="margin-top:4px;">
          <label class="chk"><input type="checkbox" id="chkCutMirror" checked/> <span data-i18n="chk_cmirror">Auto X-Mirror (Dough)</span></label>
          <label class="chk"><input type="checkbox" id="chkCutHandle" checked/> <span data-i18n="chk_chandle">Stamp Grip Knob</span></label>
        </div>
      </div>
    </div>

    <!-- Custom Export Folder (Gridfinity-Style) -->
    <div class="card">
      <div class="card-title"><span data-i18n="sec_folder">Custom Export Folder (Optional)</span></div>
      <input type="text" id="inpExportDir" data-i18n-ph="ph_folder" placeholder="Default: Documents/OrcaSlicer_Exports"/>
    </div>
  </aside>

  <section class="stage">
    <div class="stage-bar">
      <div class="row" style="flex:0 0 auto;gap:5px;">
        <button id="btnViewPainted" class="btn-sm btn-pri" data-i18n="v_painted">✨ Surface Mockup</button>
        <button id="btnViewBlue" class="btn-sm" data-i18n="v_blue">📐 Blueprint &amp; Bridges</button>
        <select id="selSurface" style="width:165px;">
          <option value="concrete" data-i18n="sf_concrete">Concrete / Wall</option>
          <option value="tshirt_white" data-i18n="sf_twhite">White T-Shirt</option>
          <option value="tshirt_black" data-i18n="sf_tblack">Black T-Shirt</option>
          <option value="notebook" data-i18n="sf_notebook">Dotted Planner Paper</option>
          <option value="coffee" data-i18n="sf_coffee">Latte / Coffee Foam</option>
          <option value="wood" data-i18n="sf_wood">Wood / MDF Decoupage</option>
          <option value="cookie" data-i18n="sf_cookie">Baked Sugar Cookie</option>
        </select>
        <div id="layerBar" class="layer-pills hidden"></div>
      </div>
      <div class="row" style="flex:0 0 auto;gap:5px;">
        <button id="btnCamIso" class="btn-sm" data-i18n="c_iso">Iso</button>
        <button id="btnCamTop" class="btn-sm" data-i18n="c_front">Front</button>
        <button id="btnCamBack" class="btn-sm" data-i18n="c_back">Back</button>
        <button id="btnSpin" class="btn-sm" data-i18n="c_spin">Spin</button>
        <button id="btnUndoBr" class="btn-sm hidden" data-i18n="btn_undobr">↶ Undo Bridge</button>
        <button id="btnClrBr" class="btn-sm hidden" data-i18n="btn_clrbr">Clear Manual Bridges</button>
      </div>
    </div>

    <div class="viewports">
      <div class="vp">
        <div class="vp-hdr">
          <span id="lbl2dTitle" data-i18n="vp_2d">2D Vector Studio Mockup</span>
          <span id="lbl2dHint" style="font-weight:500;font-size:10.5px;" data-i18n="vp_2d_hint">Retina SVG</span>
        </div>
        <div class="vp-body">
          <img id="img2d" alt="2D Preview"/>
        </div>
      </div>
      <div class="vp">
        <div class="vp-hdr">
          <span data-i18n="vp_3d">WebGL 3D Print Preview</span>
          <span id="lbl3dInfo" style="font-weight:500;font-size:10.5px;" data-i18n="vp_3d_hint">Drag to orbit • Scroll to zoom</span>
        </div>
        <div class="vp-body">
          <canvas id="gl3d"></canvas>
        </div>
      </div>
    </div>

    <div class="tip-bar">
      <span id="slicingTip">💡 Spray Pro Tip: Slice with 3× 0.30 mm layers (0.9 mm), 100% solid — flexible &amp; zero spray bleed.</span>
      <a class="kofi" href="https://ko-fi.com/sevenlabs3d" target="_blank">☕ <span data-i18n="kofi_cta">Support SevenLabs 3D</span></a>
    </div>

    <div class="export-bar">
      <div class="stats" id="statsBar">Ready</div>
      <div class="row" style="flex:0 0 auto;gap:6px;">
        <button id="btnExp3mf" class="btn-pri">⬇️ <span data-i18n="btn_3mf">Export .3MF (Printer-Preserving)</span></button>
        <button id="btnExpStl">STL</button>
        <button id="btnExpSvg">SVG</button>
      </div>
    </div>
  </section>
</div>
<div class="toast" id="toast"></div>
</div>

<script>
const ICONS = __ICONS_JSON__;
const PLANNERS = __PLANNERS_JSON__;

const I18N = {
  en: {
    pm_stencil:"Classic Stencil", pm_stamp:"3D Fabric Stamp", pm_planner:"Planner & Pen Cards",
    sec_presets:"Quick Presets", sec_content:"Artwork Source", m_text:"Text", m_icon:"Icon", m_logo:"Image", m_photo:"Photo", m_planner:"Planner",
    lbl_text:"Text (multi-line)", lbl_vfont:"Built-in Style", lbl_align:"Align", lbl_sysfont:"Installed System Font (TTF/OTF)",
    opt_f_mil:"Stencil Military", opt_f_bold:"Bold Sans", opt_f_rnd:"Rounded", opt_f_cond:"Condensed",
    opt_al_c:"Center", opt_al_l:"Left", opt_al_r:"Right", opt_sysfont_none:"— Use Built-in Vector Font —",
    tt_upfont:"Upload .TTF/.OTF", tt_clear:"Clear", tt_theme_light:"Switch to Light Mode", tt_theme_dark:"Switch to Dark Mode",
    btn_upimg:"Upload PNG / JPG / SVG", lbl_thr:"Threshold", lbl_con:"Contrast", lbl_inv:"Invert Dark/Light", lbl_layers:"Photo Layers",
    opt_lay1:"1 Layer", opt_lay2:"2 Layers", opt_lay3:"3 Layers", lbl_ptpl:"Bullet Journal Card Template",
    sec_plate:"Plate & Dimensions", lbl_shape:"Shape", lbl_th:"Thickness", lbl_w:"Width (mm)", lbl_h:"Height (mm)", lbl_margin:"Margin",
    sh_rect:"Rectangle", sh_square:"Square", sh_round:"Round", sh_coffee:"Coffee / Latte Handle", sh_hex:"Hexagon",
    sh_corner:"Decoupage L-Corner", sh_border:"Repeatable Border Strip", sh_arch:"Stationery Arch Card", sh_toast:"Kawaii Toast Card", sh_bmark:"Bookmark / Ruler Card",
    lbl_lifttab:"Finger Lift Tab", lt_none:"None", lt_corner:"Corner Tab (Anti-Smudge)", lt_side:"Side Grip Tab",
    lbl_bmode:"Auto-Bridges", bm_short:"Smart Shortest", bm_vert:"Vertical", bm_horiz:"Horizontal",
    chk_autobr:"Auto-Bridge Islands", chk_discpunch:"Discbound Edge Slots", chk_rim:"Anti-Bleed Rim", chk_hang:"Hang Hole",
    chk_pentrace:"Pen-Trace Outline Slots", lbl_penslot:"Pen Slot Width",
    lbl_stbase:"Stamp Base", sb_contour:"Contour-Cut (Anti-Smudge)", sb_plate:"Full Plate Block",
    lbl_sthandle:"Snap-Fit Handle", sh_knob:"Center Knob (0 Supports)", sh_bar:"T-Shirt Grip Bar (0 Supports)", sh_none:"Flat Back (For Press/Brayer)",
    lbl_strel:"Relief", lbl_stth:"Base", chk_mirror:"Auto X-Mirror (For Ink)", chk_jig:"Keyed Alignment Ring",
    sec_folder:"Custom Export Folder (Optional)", ph_folder:"Default: Documents/OrcaSlicer_Exports",
    v_painted:"✨ Surface Mockup", v_blue:"📐 Blueprint & Bridges",
    sf_concrete:"Concrete / Wall", sf_twhite:"White T-Shirt", sf_tblack:"Black T-Shirt", sf_notebook:"Dotted Planner Paper", sf_coffee:"Latte / Coffee Foam", sf_wood:"Wood / MDF Decoupage",
    c_iso:"Iso", c_front:"Front", c_back:"Back", c_spin:"Spin", btn_clrbr:"Clear Bridges", btn_3mf:"Export .3MF (Printer-Preserving)",
    vp_2d:"2D Vector Studio Mockup", vp_2d_hint:"Retina SVG", vp_3d:"WebGL 3D Print Preview", vp_3d_hint:"Drag to orbit • Scroll to zoom",
    kofi_cta:"Support SevenLabs 3D", bed_lbl:"Bed:", st_ready:"Ready", st_parts:"Parts", st_bridges:"Bridges", st_tris:"Tris", st_open:"0 open",
    pr_spray_pro:"Spray Pro (0.9mm + Tab)", pr_coffee_latte:"☕ Latte Art", pr_decoupage_l:"🌿 Decoupage L-Corner (1.8mm)", pr_decoupage_b:"🎀 Repeatable Border (1.8mm)",
    pr_tshirt_chest:"👕 T-Shirt Chest (190×220)", pr_tshirt_pocket:"🏷️ Pocket Brand (85mm + Ring)", pr_totebag:"👜 Tote Bag (150×170)", pr_vintage_seal:"✉️ Decoupage Stamp",
    pr_kawaii_bear:"🧸 Kawaii Bear Card", pr_bujo_master:"✨ BuJo Banners & Waves", pr_geo_shapes:"🔷 Geo Shapes & Checklists", pr_weekly_tracker:"📅 7-Day Habit Tracker",
    tip_stamp:"Stamp Tip: 3 walls, 20% gyroid infill, Ironing ON top surface for ultra-flat ink transfer (0 supports!).",
    tip_planner:"Planner Tip: 0.7 mm (3–4 layers @ 0.20 mm), 100% solid — ultrathin so gel/ballpoint pens glide smoothly.",
    tip_decoupage:"Decoupage Tip: 1.8 mm rigid plate for crisp 3D texture paste / modeling paste relief with a palette knife.",
    tip_spray:"Spray Pro Tip: Slice with 3× 0.30 mm layers (0.9 mm) or 4× 0.20 mm, 100% solid — flexible, durable & zero spray bleed.",
    sec_transform:"Transform & Curve", btn_reset_xf:"↺ Reset", lbl_scale:"Scale", lbl_rot:"Rotate", lbl_offx:"Offset X", lbl_offy:"Offset Y", lbl_curve:"Text Curve", lbl_lspace:"Spacing", toast_bridge2:"Click 2nd point to place manual bridge", toast_font:"Loaded font: ", toast_img:"Image ready: ", toast_saved:"✅ Saved: ", toast_err:"❌ Export error: "
  },
  pt: {
    pm_stencil:"Estêncil Clássico", pm_stamp:"Carimbo 3D Tecido", pm_planner:"Cartões Planner",
    sec_presets:"Presets Rápidos", sec_content:"Origem da Arte", m_text:"Texto", m_icon:"Ícone", m_logo:"Imagem", m_photo:"Foto", m_planner:"Planner",
    lbl_text:"Texto (várias linhas)", lbl_vfont:"Estilo Embutido", lbl_align:"Alinhar", lbl_sysfont:"Fonte Instalada no Sistema (TTF/OTF)",
    opt_f_mil:"Estêncil Militar", opt_f_bold:"Sans Negrito", opt_f_rnd:"Arredondada", opt_f_cond:"Condensada",
    opt_al_c:"Centralizado", opt_al_l:"Esquerda", opt_al_r:"Direita", opt_sysfont_none:"— Usar Fonte Vetorial Embutida —",
    tt_upfont:"Enviar .TTF/.OTF", tt_clear:"Limpar", tt_theme_light:"Mudar para Modo Claro", tt_theme_dark:"Mudar para Modo Escuro",
    btn_upimg:"Enviar PNG / JPG / SVG", lbl_thr:"Limiar", lbl_con:"Contraste", lbl_inv:"Inverter Claro/Escuro", lbl_layers:"Camadas Foto",
    opt_lay1:"1 Camada", opt_lay2:"2 Camadas", opt_lay3:"3 Camadas", lbl_ptpl:"Template de Bullet Journal",
    sec_plate:"Placa & Dimensões", lbl_shape:"Formato", lbl_th:"Espessura", lbl_w:"Largura (mm)", lbl_h:"Altura (mm)", lbl_margin:"Margem",
    sh_rect:"Retângulo", sh_square:"Quadrado", sh_round:"Redondo", sh_coffee:"Alça Café / Latte", sh_hex:"Hexágono",
    sh_corner:"Cantoneira L Decoupage", sh_border:"Faixa Borda Repetível", sh_arch:"Cartão Arco Papelaria", sh_toast:"Cartão Torrada Kawaii", sh_bmark:"Marcador / Régua",
    lbl_lifttab:"Aba de Pegada", lt_none:"Nenhuma", lt_corner:"Aba de Canto (Anti-Borrão)", lt_side:"Aba Lateral",
    lbl_bmode:"Auto-Pontes", bm_short:"Mais Curta Inteligente", bm_vert:"Vertical", bm_horiz:"Horizontal",
    chk_autobr:"Pontes Automáticas", chk_discpunch:"Furação Discbound", chk_rim:"Borda Anti-Vazamento", chk_hang:"Furo Pendurar",
    chk_pentrace:"Fendas Traço de Caneta", lbl_penslot:"Largura da Fenda",
    lbl_stbase:"Base do Carimbo", sb_contour:"Recorte Contorno (Anti-Borrão)", sb_plate:"Bloco Placa Cheia",
    lbl_sthandle:"Alça Encaixável", sh_knob:"Puxador Central (0 Suportes)", sh_bar:"Barra Camiseta (0 Suportes)", sh_none:"Verso Plano (Prensa/Rolo)",
    lbl_strel:"Relevo", lbl_stth:"Base", chk_mirror:"Espelhar X (Tinta)", chk_jig:"Anel de Alinhamento",
    sec_folder:"Pasta de Exportação (Opcional)", ph_folder:"Padrão: Documents/OrcaSlicer_Exports",
    v_painted:"✨ Simulação Superfície", v_blue:"📐 Blueprint & Pontes",
    sf_concrete:"Concreto / Parede", sf_twhite:"Camiseta Branca", sf_tblack:"Camiseta Preta", sf_notebook:"Papel Pontilhado Planner", sf_coffee:"Espuma de Café / Latte", sf_wood:"Madeira / MDF Decoupage",
    c_iso:"Iso", c_front:"Frente", c_back:"Verso", c_spin:"Girar", btn_clrbr:"Limpar Pontes", btn_3mf:"Exportar .3MF (Preserva Impressora)",
    vp_2d:"Simulação Vetorial 2D", vp_2d_hint:"SVG Retina", vp_3d:"Preview 3D WebGL", vp_3d_hint:"Arraste para girar • Scroll para zoom",
    kofi_cta:"Apoiar SevenLabs 3D", bed_lbl:"Mesa:", st_ready:"Pronto", st_parts:"Peças", st_bridges:"Pontes", st_tris:"Tris", st_open:"0 abertas",
    pr_spray_pro:"Spray Pro (0.9mm + Aba)", pr_coffee_latte:"☕ Latte Art", pr_decoupage_l:"🌿 Cantoneira L (1.8mm)", pr_decoupage_b:"🎀 Borda Repetível (1.8mm)",
    pr_tshirt_chest:"👕 Peito Camiseta (190×220)", pr_tshirt_pocket:"🏷️ Bolso / Logo (85mm + Anel)", pr_totebag:"👜 Ecobag (150×170)", pr_vintage_seal:"✉️ Carimbo Decoupage",
    pr_kawaii_bear:"🧸 Cartão Urso Kawaii", pr_bujo_master:"✨ Banners & Ondas BuJo", pr_geo_shapes:"🔷 Formas Geo & Checklists", pr_weekly_tracker:"📅 Rastreador 7 Dias",
    tip_stamp:"Dica Carimbo: 3 paredes, 20% gyroid, Ironing LIGADO no topo para tinta ultra-plana (0 suportes!).",
    tip_planner:"Dica Planner: 0.7 mm (3–4 camadas a 0.20 mm), 100% sólido — ultrafino para caneta gel deslizar suave.",
    tip_decoupage:"Dica Decoupage: placa rígida de 1.8 mm para massa de textura/modelagem nítida com espátula.",
    tip_spray:"Dica Spray Pro: fatie com 3× 0.30 mm (0.9 mm) ou 4× 0.20 mm, 100% sólido — flexível e sem vazamento.",
    sec_transform:"Transformação & Curva", btn_reset_xf:"↺ Resetar", lbl_scale:"Escala", lbl_rot:"Rotação", lbl_offx:"Posição X", lbl_offy:"Posição Y", lbl_curve:"Texto Curvo", lbl_lspace:"Espaçamento", toast_bridge2:"Clique no 2º ponto para criar a ponte manual", toast_font:"Fonte carregada: ", toast_img:"Imagem pronta: ", toast_saved:"✅ Salvo: ", toast_err:"❌ Erro ao exportar: "
  },
  es: {
    pm_stencil:"Plantilla Clásica", pm_stamp:"Sello 3D Textil", pm_planner:"Tarjetas Planner",
    sec_presets:"Presets Rápidos", sec_content:"Fuente de Arte", m_text:"Texto", m_icon:"Icono", m_logo:"Imagen", m_photo:"Foto", m_planner:"Planner",
    lbl_text:"Texto (multilínea)", lbl_vfont:"Estilo Vectorial", lbl_align:"Alinear", lbl_sysfont:"Fuente del Sistema (TTF/OTF)",
    opt_f_mil:"Esténcil Militar", opt_f_bold:"Sans Negrita", opt_f_rnd:"Redondeada", opt_f_cond:"Condensada",
    opt_al_c:"Centro", opt_al_l:"Izquierda", opt_al_r:"Derecha", opt_sysfont_none:"— Usar Fuente Vectorial Integrada —",
    tt_upfont:"Subir .TTF/.OTF", tt_clear:"Limpiar", tt_theme_light:"Cambiar a Modo Claro", tt_theme_dark:"Cambiar a Modo Oscuro",
    btn_upimg:"Subir PNG / JPG / SVG", lbl_thr:"Umbral", lbl_con:"Contraste", lbl_inv:"Invertir", lbl_layers:"Capas Foto",
    opt_lay1:"1 Capa", opt_lay2:"2 Capas", opt_lay3:"3 Capas", lbl_ptpl:"Plantilla Bullet Journal",
    sec_plate:"Placa y Dimensiones", lbl_shape:"Forma", lbl_th:"Grosor", lbl_w:"Ancho (mm)", lbl_h:"Alto (mm)", lbl_margin:"Margen",
    sh_rect:"Rectángulo", sh_square:"Cuadrado", sh_round:"Redondo", sh_coffee:"Asa Café / Latte", sh_hex:"Hexágono",
    sh_corner:"Esquina L Decoupage", sh_border:"Borde Repetible", sh_arch:"Tarjeta Arco", sh_toast:"Tarjeta Tostada Kawaii", sh_bmark:"Marcapáginas / Regla",
    lbl_lifttab:"Pestaña de Agarre", lt_none:"Ninguna", lt_corner:"Pestaña Esquina", lt_side:"Pestaña Lateral",
    lbl_bmode:"Auto-Puentes", bm_short:"Más Corto Inteligente", bm_vert:"Vertical", bm_horiz:"Horizontal",
    chk_autobr:"Puentes Automáticos", chk_discpunch:"Ranuras Discbound", chk_rim:"Borde Antigoteo", chk_hang:"Orificio Colgar",
    chk_pentrace:"Ranuras Trazo Bolígrafo", lbl_penslot:"Ancho de Ranura",
    lbl_stbase:"Base del Sello", sb_contour:"Corte Contorno (Antimanchas)", sb_plate:"Placa Completa",
    lbl_sthandle:"Mango Encajable", sh_knob:"Perilla Central (0 Soportes)", sh_bar:"Barra Camiseta (0 Soportes)", sh_none:"Espalda Plana (Prensa)",
    lbl_strel:"Relieve", lbl_stth:"Base", chk_mirror:"Espejo X Automático", chk_jig:"Anillo de Alineación",
    sec_folder:"Carpeta de Exportación (Opcional)", ph_folder:"Predeterminado: Documents/OrcaSlicer_Exports",
    v_painted:"✨ Vista Superficie", v_blue:"📐 Plano y Puentes",
    sf_concrete:"Concreto / Pared", sf_twhite:"Camiseta Blanca", sf_tblack:"Camiseta Negra", sf_notebook:"Papel Punteado", sf_coffee:"Espuma de Café", sf_wood:"Madera / MDF Decoupage",
    c_iso:"Iso", c_front:"Frente", c_back:"Dorso", c_spin:"Girar", btn_clrbr:"Limpiar Puentes", btn_3mf:"Exportar .3MF",
    vp_2d:"Estudio Vectorial 2D", vp_2d_hint:"SVG Retina", vp_3d:"Vista Previa 3D WebGL", vp_3d_hint:"Arrastra para rotar • Rueda para zoom",
    kofi_cta:"Apoyar a SevenLabs 3D", bed_lbl:"Cama:", st_ready:"Listo", st_parts:"Piezas", st_bridges:"Puentes", st_tris:"Tris", st_open:"0 abiertos",
    pr_spray_pro:"Spray Pro (0.9mm + Pestaña)", pr_coffee_latte:"☕ Arte Latte", pr_decoupage_l:"🌿 Esquina L (1.8mm)", pr_decoupage_b:"🎀 Borde Repetible (1.8mm)",
    pr_tshirt_chest:"👕 Pecho Camiseta (190×220)", pr_tshirt_pocket:"🏷️ Bolsillo (85mm + Anillo)", pr_totebag:"👜 Bolsa Tela (150×170)", pr_vintage_seal:"✉️ Sello Decoupage",
    pr_kawaii_bear:"🧸 Tarjeta Oso Kawaii", pr_bujo_master:"✨ Banners y Ondas BuJo", pr_geo_shapes:"🔷 Formas Geo y Listas", pr_weekly_tracker:"📅 Hábitos 7 Días",
    tip_stamp:"Consejo Sello: 3 paredes, 20% giroide, Planchado ON arriba para tinta ultra plana (¡0 soportes!).",
    tip_planner:"Consejo Planner: 0.7 mm (3–4 capas a 0.20 mm), 100% sólido — ultrafino para bolígrafos de gel.",
    tip_decoupage:"Consejo Decoupage: placa rígida de 1.8 mm para pasta de textura en relieve con espátula.",
    tip_spray:"Consejo Spray Pro: lamina con 3× 0.30 mm (0.9 mm) o 4× 0.20 mm, 100% sólido — flexible y sin fugas.",
    sec_transform:"Transformar y Curva", btn_reset_xf:"↺ Reiniciar", lbl_scale:"Escala", lbl_rot:"Rotación", lbl_offx:"Posición X", lbl_offy:"Posición Y", lbl_curve:"Texto Curvo", lbl_lspace:"Espaciado", toast_bridge2:"Haz clic en el 2º punto para el puente manual", toast_font:"Fuente cargada: ", toast_img:"Imagen lista: ", toast_saved:"✅ Guardado: ", toast_err:"❌ Error al exportar: "
  },
  de: {
    pm_stencil:"Klassische Schablone", pm_stamp:"3D Textilstempel", pm_planner:"Planner-Karten",
    sec_presets:"Schnell-Presets", sec_content:"Motivquelle", m_text:"Text", m_icon:"Symbol", m_logo:"Bild", m_photo:"Foto", m_planner:"Planner",
    lbl_text:"Text (mehrzeilig)", lbl_vfont:"Vektorstil", lbl_align:"Ausrichtung", lbl_sysfont:"Systemschrift (TTF/OTF)",
    opt_f_mil:"Militär-Schablone", opt_f_bold:"Fett Sans", opt_f_rnd:"Abgerundet", opt_f_cond:"Schmal",
    opt_al_c:"Zentriert", opt_al_l:"Links", opt_al_r:"Rechts", opt_sysfont_none:"— Eingebaute Vektorschrift —",
    tt_upfont:".TTF/.OTF laden", tt_clear:"Löschen", tt_theme_light:"Zum hellen Modus wechseln", tt_theme_dark:"Zum dunklen Modus wechseln",
    btn_upimg:"PNG / JPG / SVG laden", lbl_thr:"Schwelle", lbl_con:"Kontrast", lbl_inv:"Invertieren", lbl_layers:"Foto-Ebenen",
    opt_lay1:"1 Ebene", opt_lay2:"2 Ebenen", opt_lay3:"3 Ebenen", lbl_ptpl:"Bullet-Journal-Vorlage",
    sec_plate:"Platte & Maße", lbl_shape:"Form", lbl_th:"Dicke", lbl_w:"Breite (mm)", lbl_h:"Höhe (mm)", lbl_margin:"Rand",
    sh_rect:"Rechteck", sh_square:"Quadrat", sh_round:"Rund", sh_coffee:"Kaffee / Latte Griff", sh_hex:"Sechseck",
    sh_corner:"Decoupage L-Ecke", sh_border:"Endlos-Bordüre", sh_arch:"Bogen-Karte", sh_toast:"Kawaii Toast-Karte", sh_bmark:"Lesezeichen / Lineal",
    lbl_lifttab:"Grifflasche", lt_none:"Keine", lt_corner:"Ecklasche (Anti-Wisch)", lt_side:"Seitenlasche",
    lbl_bmode:"Auto-Stege", bm_short:"Kürzester Weg", bm_vert:"Vertikal", bm_horiz:"Horizontal",
    chk_autobr:"Auto-Stege", chk_discpunch:"Discbound-Lochung", chk_rim:"Anti-Auslauf-Rand", chk_hang:"Aufhängeloch",
    chk_pentrace:"Stift-Spur-Schlitze", lbl_penslot:"Schlitzbreite",
    lbl_stbase:"Stempelbasis", sb_contour:"Konturschnitt (Sauber)", sb_plate:"Volle Platte",
    lbl_sthandle:"Steckgriff", sh_knob:"Mittelknopf (0 Stützen)", sh_bar:"T-Shirt Griffleiste (0 Stützen)", sh_none:"Flache Rückseite",
    lbl_strel:"Relief", lbl_stth:"Basis", chk_mirror:"Auto X-Spiegeln", chk_jig:"Ausrichtring",
    sec_folder:"Exportordner (Optional)", ph_folder:"Standard: Documents/OrcaSlicer_Exports",
    v_painted:"✨ Oberflächen-Mockup", v_blue:"📐 Blaupause & Stege",
    sf_concrete:"Beton / Wand", sf_twhite:"Weißes T-Shirt", sf_tblack:"Schwarzes T-Shirt", sf_notebook:"Punktraster-Papier", sf_coffee:"Latte-Milchschaum", sf_wood:"Holz / MDF Decoupage",
    c_iso:"Iso", c_front:"Vorne", c_back:"Rückseite", c_spin:"Drehen", btn_clrbr:"Stege löschen", btn_3mf:".3MF exportieren",
    vp_2d:"2D Vektor-Mockup", vp_2d_hint:"Retina SVG", vp_3d:"WebGL 3D-Druckvorschau", vp_3d_hint:"Ziehen zum Drehen • Scrollen für Zoom",
    kofi_cta:"SevenLabs 3D unterstützen", bed_lbl:"Bett:", st_ready:"Bereit", st_parts:"Teile", st_bridges:"Stege", st_tris:"Tris", st_open:"0 offen",
    pr_spray_pro:"Spray Pro (0.9mm + Lasche)", pr_coffee_latte:"☕ Latte Art", pr_decoupage_l:"🌿 Decoupage L-Ecke (1.8mm)", pr_decoupage_b:"🎀 Endlos-Bordüre (1.8mm)",
    pr_tshirt_chest:"👕 T-Shirt Brust (190×220)", pr_tshirt_pocket:"🏷️ Brusttasche (85mm + Ring)", pr_totebag:"👜 Stoffbeutel (150×170)", pr_vintage_seal:"✉️ Decoupage-Stempel",
    pr_kawaii_bear:"🧸 Kawaii Bär Karte", pr_bujo_master:"✨ BuJo Banner & Wellen", pr_geo_shapes:"🔷 Geo-Formen & Listen", pr_weekly_tracker:"📅 7-Tage Tracker",
    tip_stamp:"Stempel-Tipp: 3 Wände, 20% Gyroid, Glätten AN für perfekten Farbauftrag (0 Stützen!).",
    tip_planner:"Planner-Tipp: 0.7 mm (3–4 Schichten à 0.20 mm), 100% massiv — gleitet leicht mit Gelstiften.",
    tip_decoupage:"Decoupage-Tipp: 1.8 mm steife Platte für scharfe Strukturpaste mit dem Spachtel.",
    tip_spray:"Spray-Pro-Tipp: 3× 0.30 mm (0.9 mm) oder 4× 0.20 mm, 100% massiv — flexibel & ohne Unterlaufen.",
    sec_transform:"Transform & Bogen", btn_reset_xf:"↺ Reset", lbl_scale:"Größe", lbl_rot:"Drehen", lbl_offx:"Versatz X", lbl_offy:"Versatz Y", lbl_curve:"Textbogen", lbl_lspace:"Abstand", toast_bridge2:"2. Punkt anklicken für manuellen Steg", toast_font:"Schrift geladen: ", toast_img:"Bild bereit: ", toast_saved:"✅ Gespeichert: ", toast_err:"❌ Exportfehler: "
  },
  fr: {
    pm_stencil:"Pochoir Classique", pm_stamp:"Tampon 3D Textile", pm_planner:"Cartes Planner",
    sec_presets:"Préréglages", sec_content:"Source Visuelle", m_text:"Texte", m_icon:"Icône", m_logo:"Image", m_photo:"Photo", m_planner:"Planner",
    lbl_text:"Texte (multiligne)", lbl_vfont:"Style Vectoriel", lbl_align:"Aligner", lbl_sysfont:"Police Système (TTF/OTF)",
    opt_f_mil:"Pochoir Militaire", opt_f_bold:"Sans Gras", opt_f_rnd:"Arrondi", opt_f_cond:"Condensé",
    opt_al_c:"Centré", opt_al_l:"Gauche", opt_al_r:"Droite", opt_sysfont_none:"— Police Vectorielle Intégrée —",
    tt_upfont:"Importer .TTF/.OTF", tt_clear:"Effacer", tt_theme_light:"Passer en Mode Clair", tt_theme_dark:"Passer en Mode Sombre",
    btn_upimg:"Importer PNG / JPG / SVG", lbl_thr:"Seuil", lbl_con:"Contraste", lbl_inv:"Inverser", lbl_layers:"Couches Photo",
    opt_lay1:"1 Couche", opt_lay2:"2 Couches", opt_lay3:"3 Couches", lbl_ptpl:"Modèle Bullet Journal",
    sec_plate:"Plaque & Dimensions", lbl_shape:"Forme", lbl_th:"Épaisseur", lbl_w:"Largeur (mm)", lbl_h:"Hauteur (mm)", lbl_margin:"Marge",
    sh_rect:"Rectangle", sh_square:"Carré", sh_round:"Rond", sh_coffee:"Poignée Café / Latte", sh_hex:"Hexagone",
    sh_corner:"Coin L Découpage", sh_border:"Bordure Répétable", sh_arch:"Carte Arche", sh_toast:"Carte Toast Kawaii", sh_bmark:"Marque-page / Règle",
    lbl_lifttab:"Languette", lt_none:"Aucune", lt_corner:"Languette Coin", lt_side:"Languette Latérale",
    lbl_bmode:"Auto-Ponts", bm_short:"Plus Court", bm_vert:"Vertical", bm_horiz:"Horizontal",
    chk_autobr:"Ponts Automatiques", chk_discpunch:"Perforation Discbound", chk_rim:"Rebord Anti-Bavure", chk_hang:"Trou Suspension",
    chk_pentrace:"Fentes Tracé Stylo", lbl_penslot:"Largeur Fente",
    lbl_stbase:"Base Tampon", sb_contour:"Découpe Contour", sb_plate:"Plaque Complète",
    lbl_sthandle:"Poignée Clipsable", sh_knob:"Bouton Central (0 Support)", sh_bar:"Barre T-Shirt (0 Support)", sh_none:"Dos Plat (Presse)",
    lbl_strel:"Relief", lbl_stth:"Base", chk_mirror:"Miroir X Auto", chk_jig:"Anneau d'Alignement",
    sec_folder:"Dossier d'Export (Optionnel)", ph_folder:"Par défaut : Documents/OrcaSlicer_Exports",
    v_painted:"✨ Aperçu Surface", v_blue:"📐 Plan & Ponts",
    sf_concrete:"Béton / Mur", sf_twhite:"T-Shirt Blanc", sf_tblack:"T-Shirt Noir", sf_notebook:"Papier Pointillé", sf_coffee:"Mousse de Café", sf_wood:"Bois / MDF Découpage",
    c_iso:"Iso", c_front:"Face", c_back:"Dos", c_spin:"Pivoter", btn_clrbr:"Effacer Ponts", btn_3mf:"Exporter .3MF",
    vp_2d:"Aperçu Vectoriel 2D", vp_2d_hint:"SVG Rétina", vp_3d:"Aperçu 3D WebGL", vp_3d_hint:"Glisser pour tourner • Molette pour zoomer",
    kofi_cta:"Soutenir SevenLabs 3D", bed_lbl:"Plateau :", st_ready:"Prêt", st_parts:"Pièces", st_bridges:"Ponts", st_tris:"Tris", st_open:"0 ouverts",
    pr_spray_pro:"Spray Pro (0.9mm + Languette)", pr_coffee_latte:"☕ Latte Art", pr_decoupage_l:"🌿 Coin L (1.8mm)", pr_decoupage_b:"🎀 Bordure (1.8mm)",
    pr_tshirt_chest:"👕 Poitrine T-Shirt (190×220)", pr_tshirt_pocket:"🏷️ Poche (85mm + Anneau)", pr_totebag:"👜 Tote Bag (150×170)", pr_vintage_seal:"✉️ Tampon Découpage",
    pr_kawaii_bear:"🧸 Carte Ours Kawaii", pr_bujo_master:"✨ Bannières & Vagues", pr_geo_shapes:"🔷 Formes Géo & Listes", pr_weekly_tracker:"📅 Suivi 7 Jours",
    tip_stamp:"Astuce Tampon : 3 parois, 20% gyroïde, Lissage ON au sommet pour un encrage parfait (0 support !).",
    tip_planner:"Astuce Planner : 0.7 mm (3–4 couches à 0.20 mm), 100% plein — ultrafin pour stylos gel.",
    tip_decoupage:"Astuce Découpage : plaque rigide de 1.8 mm pour pâte de structure nette au couteau.",
    tip_spray:"Astuce Spray Pro : 3× 0.30 mm (0.9 mm) ou 4× 0.20 mm, 100% plein — souple et sans bavure.",
    sec_transform:"Transformation & Courbe", btn_reset_xf:"↺ Réinit.", lbl_scale:"Échelle", lbl_rot:"Rotation", lbl_offx:"Décalage X", lbl_offy:"Décalage Y", lbl_curve:"Texte Courbé", lbl_lspace:"Espacement", toast_bridge2:"Cliquez un 2e point pour placer le pont manuel", toast_font:"Police chargée : ", toast_img:"Image prête : ", toast_saved:"✅ Enregistré : ", toast_err:"❌ Erreur d'export : "
  },
  zh: {
    pm_stencil:"经典喷绘模板", pm_stamp:"3D 布料印章", pm_planner:"手账绘图卡",
    sec_presets:"快速预设", sec_content:"图案来源", m_text:"文字", m_icon:"图标", m_logo:"图片", m_photo:"照片", m_planner:"手账",
    lbl_text:"多行文字", lbl_vfont:"内置字体", lbl_align:"对齐", lbl_sysfont:"系统字体 (TTF/OTF)",
    opt_f_mil:"军工喷绘体", opt_f_bold:"粗黑体", opt_f_rnd:"圆体", opt_f_cond:"窄体",
    opt_al_c:"居中", opt_al_l:"左对齐", opt_al_r:"右对齐", opt_sysfont_none:"— 使用内置矢量字体 —",
    tt_upfont:"上传 .TTF/.OTF", tt_clear:"清除", tt_theme_light:"切换浅色模式", tt_theme_dark:"切换深色模式",
    btn_upimg:"上传 PNG / JPG / SVG", lbl_thr:"阈值", lbl_con:"对比度", lbl_inv:"反相", lbl_layers:"照片分层",
    opt_lay1:"1 层", opt_lay2:"2 层", opt_lay3:"3 层", lbl_ptpl:"手账卡片模板",
    sec_plate:"尺寸与板型", lbl_shape:"外形", lbl_th:"厚度", lbl_w:"宽 (mm)", lbl_h:"高 (mm)", lbl_margin:"边距",
    sh_rect:"矩形", sh_square:"正方形", sh_round:"圆形", sh_coffee:"咖啡拉花手柄", sh_hex:"六边形",
    sh_corner:"拼贴 L 型转角", sh_border:"连续花边条", sh_arch:"拱形文具卡", sh_toast:"可爱吐司卡", sh_bmark:"书签 / 直尺卡",
    lbl_lifttab:"防脏提手", lt_none:"无", lt_corner:"转角提手（防蹭脏）", lt_side:"侧边握柄",
    lbl_bmode:"自动连接桥", bm_short:"智能最短", bm_vert:"垂直", bm_horiz:"水平",
    chk_autobr:"自动防孤岛桥", chk_discpunch:"活页盘打孔", chk_rim:"防渗边", chk_hang:"挂孔",
    chk_pentrace:"笔尖描边槽", lbl_penslot:"笔槽宽度",
    lbl_stbase:"印章底座", sb_contour:"贴边轮廓（防沾墨）", sb_plate:"整板底座",
    lbl_sthandle:"卡扣手柄", sh_knob:"中心旋钮（免支撑）", sh_bar:"T恤横杠（免支撑）", sh_none:"平背（压印用）",
    lbl_strel:"凸起高度", lbl_stth:"底厚", chk_mirror:"自动水平镜像", chk_jig:"定位对齐框",
    sec_folder:"自定义导出目录（可选）", ph_folder:"默认：Documents/OrcaSlicer_Exports",
    v_painted:"✨ 表面效果预览", v_blue:"📐 蓝图与连接桥",
    sf_concrete:"水泥 / 墙面", sf_twhite:"白色 T 恤", sf_tblack:"黑色 T 恤", sf_notebook:"点阵手账纸", sf_coffee:"咖啡奶泡", sf_wood:"木板 / MDF 拼贴",
    c_iso:"等轴", c_front:"正面", c_back:"背面", c_spin:"旋转", btn_clrbr:"清除手动桥", btn_3mf:"导出 .3MF",
    vp_2d:"2D 矢量效果预览", vp_2d_hint:"高清 SVG", vp_3d:"WebGL 3D 打印预览", vp_3d_hint:"拖动旋转 • 滚轮缩放",
    kofi_cta:"支持 SevenLabs 3D", bed_lbl:"热床:", st_ready:"就绪", st_parts:"部件", st_bridges:"连接桥", st_tris:"三角面", st_open:"0 破面",
    pr_spray_pro:"喷绘专业版 (0.9mm+提手)", pr_coffee_latte:"☕ 咖啡拉花", pr_decoupage_l:"🌿 L型转角 (1.8mm)", pr_decoupage_b:"🎀 连续花边 (1.8mm)",
    pr_tshirt_chest:"👕 T恤胸口 (190×220)", pr_tshirt_pocket:"🏷️ 口袋标 (85mm+定位)", pr_totebag:"👜 帆布袋 (150×170)", pr_vintage_seal:"✉️ 复古印章",
    pr_kawaii_bear:"🧸 可爱小熊卡", pr_bujo_master:"✨ 手账横幅波浪", pr_geo_shapes:"🔷 几何与清单", pr_weekly_tracker:"📅 7天打卡表",
    tip_stamp:"印章建议：3层墙、20%陀螺填充、开启顶面熨烫，印面更平整（免支撑！）。",
    tip_planner:"手账建议：0.7 mm（3-4层 0.20mm）、100%实心，超薄顺滑适合中性笔。",
    tip_decoupage:"拼贴建议：1.8 mm 刚性厚板，刮涂肌理膏立体感更清晰。",
    tip_spray:"喷绘建议：3×0.30 mm（0.9 mm）或 4×0.20 mm、100%实心，柔韧防渗漆。",
    sec_transform:"缩放与弧形文字", btn_reset_xf:"↺ 重置", lbl_scale:"缩放", lbl_rot:"旋转", lbl_offx:"X 偏移", lbl_offy:"Y 偏移", lbl_curve:"文字弧度", lbl_lspace:"字间距", toast_bridge2:"点击第 2 个点放置手动连接桥", toast_font:"已加载字体：", toast_img:"图片已就绪：", toast_saved:"✅ 已保存：", toast_err:"❌ 导出失败："
  },
  ja: {
    pm_stencil:"クラシックステンシル", pm_stamp:"3D 布用スタンプ", pm_planner:"手帳テンプレート",
    sec_presets:"クイックプリセット", sec_content:"アートソース", m_text:"文字", m_icon:"アイコン", m_logo:"画像", m_photo:"写真", m_planner:"手帳",
    lbl_text:"テキスト（複数行）", lbl_vfont:"内蔵スタイル", lbl_align:"揃え", lbl_sysfont:"システムフォント (TTF/OTF)",
    opt_f_mil:"ミリタリー", opt_f_bold:"太字サンセリフ", opt_f_rnd:"丸ゴシック", opt_f_cond:"長体",
    opt_al_c:"中央", opt_al_l:"左揃え", opt_al_r:"右揃え", opt_sysfont_none:"— 内蔵ベクターフォントを使用 —",
    tt_upfont:".TTF/.OTF を読込", tt_clear:"クリア", tt_theme_light:"ライトモードへ切替", tt_theme_dark:"ダークモードへ切替",
    btn_upimg:"PNG / JPG / SVG を読込", lbl_thr:"しきい値", lbl_con:"コントラスト", lbl_inv:"白黒反転", lbl_layers:"写真レイヤー",
    opt_lay1:"1 レイヤー", opt_lay2:"2 レイヤー", opt_lay3:"3 レイヤー", lbl_ptpl:"バレットジャーナル型",
    sec_plate:"プレート＆サイズ", lbl_shape:"形状", lbl_th:"厚み", lbl_w:"幅 (mm)", lbl_h:"高さ (mm)", lbl_margin:"余白",
    sh_rect:"長方形", sh_square:"正方形", sh_round:"円形", sh_coffee:"ラテアート持ち手", sh_hex:"六角形",
    sh_corner:"デコパージュ L字角", sh_border:"連続ボーダー", sh_arch:"アーチ型カード", sh_toast:"食パン型カード", sh_bmark:"しおり・定規カード",
    lbl_lifttab:"持ち手タブ", lt_none:"なし", lt_corner:"角タブ（汚れ防止）", lt_side:"サイドタブ",
    lbl_bmode:"自動ブリッジ", bm_short:"最短自動", bm_vert:"縦方向", bm_horiz:"横方向",
    chk_autobr:"島を自動接続", chk_discpunch:"ディスクバインド穴", chk_rim:"にじみ防止リム", chk_hang:"吊り穴",
    chk_pentrace:"ペンなぞり溝", lbl_penslot:"ペン溝幅",
    lbl_stbase:"スタンプ台座", sb_contour:"輪郭カット（汚れ防止）", sb_plate:"全面プレート",
    lbl_sthandle:"スナップ取っ手", sh_knob:"中央ノブ（サポート不要）", sh_bar:"Tシャツ用バー（サポート不要）", sh_none:"フラット背面",
    lbl_strel:"凸高さ", lbl_stth:"台座厚", chk_mirror:"自動左右反転", chk_jig:"位置合わせリング",
    sec_folder:"出力フォルダ（任意）", ph_folder:"既定: Documents/OrcaSlicer_Exports",
    v_painted:"✨ 仕上がりプレビュー", v_blue:"📐 設計図＆ブリッジ",
    sf_concrete:"コンクリート / 壁", sf_twhite:"白 Tシャツ", sf_tblack:"黒 Tシャツ", sf_notebook:"ドット方眼ノート", sf_coffee:"ラテ泡", sf_wood:"木製 / MDF デコパージュ",
    c_iso:"斜め", c_front:"表面", c_back:"裏面", c_spin:"回転", btn_clrbr:"手動ブリッジ消去", btn_3mf:".3MF エクスポート",
    vp_2d:"2D ベクタープレビュー", vp_2d_hint:"高精細 SVG", vp_3d:"WebGL 3D 造形プレビュー", vp_3d_hint:"ドラッグで回転 • スクロールで拡大",
    kofi_cta:"SevenLabs 3D を応援", bed_lbl:"ベッド:", st_ready:"準備完了", st_parts:"部品", st_bridges:"ブリッジ", st_tris:"面数", st_open:"穴 0",
    pr_spray_pro:"スプレー Pro (0.9mm+タブ)", pr_coffee_latte:"☕ ラテアート", pr_decoupage_l:"🌿 L字コーナー (1.8mm)", pr_decoupage_b:"🎀 連続ボーダー (1.8mm)",
    pr_tshirt_chest:"👕 Tシャツ胸 (190×220)", pr_tshirt_pocket:"🏷️ ポケット (85mm+枠)", pr_totebag:"👜 トートバッグ (150×170)", pr_vintage_seal:"✉️ デコパージュ印",
    pr_kawaii_bear:"🧸 クマ型カード", pr_bujo_master:"✨ バナー＆波形", pr_geo_shapes:"🔷 図形＆チェック", pr_weekly_tracker:"📅 7日間トラッカー",
    tip_stamp:"スタンプ推奨：壁3周・ジャイロイド20%・上面アイロニングONで均一転写（サポート不要！）。",
    tip_planner:"手帳推奨：0.7 mm（0.20 mm×3〜4層）・100%充填でゲルペンが滑らかに描けます。",
    tip_decoupage:"デコパージュ推奨：1.8 mm厚プレートでモデリングペーストの立体感がくっきり出ます。",
    tip_spray:"スプレー推奨：0.30 mm×3層（0.9 mm）または0.20 mm×4層・100%充填で滲み防止。",
    sec_transform:"サイズ・カーブ調整", btn_reset_xf:"↺ リセット", lbl_scale:"サイズ", lbl_rot:"回転", lbl_offx:"X 位置", lbl_offy:"Y 位置", lbl_curve:"文字カーブ", lbl_lspace:"文字間隔", toast_bridge2:"2点目をクリックして手動ブリッジを配置", toast_font:"フォント読込完了: ", toast_img:"画像準備完了: ", toast_saved:"✅ 保存完了: ", toast_err:"❌ エクスポート失敗: "
  }
};

const I18N_V3 = {
  en: {
    pm_cutter:"Cookie Cutter + Stamp", opt_lay4:"4 Layers (Banksy)",
    sh_curved:"Curved Mug / Bottle Wrap", sh_tile:"Seamless Wall / Tile Repeat", sf_cookie:"Baked Sugar Cookie",
    lbl_cdiam:"Cylinder Diameter (Mug/Bottle)", lbl_ch:"Blade Height", lbl_cm:"Halo Margin", lbl_cc:"Stamp Fit Gap", lbl_ed:"Emboss Depth",
    chk_cmirror:"Auto X-Mirror (Dough)", chk_chandle:"Stamp Grip Knob",
    ai_title:"AI Art Studio", ai_cfg_hint:"Configure AI provider in Plugins -> Configuration",
    ai_ph:"Describe a stencil, Banksy art, stamp, or cookie cutter...",
    ais_stencil:"Stencil", ais_banksy:"Banksy", ais_stamp:"Stamp", ais_cutter:"Cutter", ais_icon:"Icon", ais_planner:"Planner",
    btn_ai_gen:"Generate AI", btn_ai_restyle:"Photo -> LineArt", btn_ai_orig:"Original", btn_ai_ai:"AI Art",
    btn_ai_dl:"PNG", btn_ai_copy:"Copy", btn_lib_save:"+ Library", lbl_mylib:"My Art Library",
    btn_undobr:"↶ Undo Bridge", lay_all:"All",
    pr_banksy_4l:"Banksy 4-Layer Street Art", pr_curved_mug:"Curved Mug Wrap (Ø82mm)", pr_tile_wall:"Seamless Tile Pattern",
    pr_cut_cat:"Cute Cat Cutter + Stamp", pr_cut_coffee:"Coffee Cup Cookie Set", pr_cut_text:"Custom Name Cookie", pr_cut_floral:"Botanical Cookie Set",
    tip_cutter:"Cookie Cutter Pro Tip: Print Blade UP (0 supports) in food-safe PETG/PLA, 3 walls, 0.20mm layers. Hand-wash warm.",
    tip_curved:"Curved Wrap Tip: Stands vertically on build plate with 0 supports! Use 3-4 walls & a 4mm outer brim.",
    st_islands:"Islands", toast_ai_busy:"Generating AI art...", toast_ai_ok:"AI art ready: ", toast_ai_err:"AI error: ",
    toast_copied:"Prompt copied!", toast_lib_saved:"Saved to My Art Library!", toast_lib_loaded:"Loaded from Library: ",
    toast_need_prompt:"Type a prompt or click a quick chip first."
  },
  pt: {
    pm_cutter:"Cortador + Carimbo Biscoito", opt_lay4:"4 Camadas (Banksy)",
    sh_curved:"Curvado Caneca / Garrafa", sh_tile:"Azulejo / Parede Contínua", sf_cookie:"Biscoito Assado",
    lbl_cdiam:"Diâmetro do Cilindro (Caneca)", lbl_ch:"Altura Lâmina", lbl_cm:"Margem Contorno", lbl_cc:"Folga Carimbo", lbl_ed:"Profund. Relevo",
    chk_cmirror:"Espelhar X (Massa)", chk_chandle:"Pegador do Carimbo",
    ai_title:"Estúdio de Arte IA", ai_cfg_hint:"Configure o provedor de IA em Plugins -> Configuração",
    ai_ph:"Descreva um stencil, arte Banksy, carimbo ou cortador...",
    ais_stencil:"Stencil", ais_banksy:"Banksy", ais_stamp:"Carimbo", ais_cutter:"Cortador", ais_icon:"Ícone", ais_planner:"Planner",
    btn_ai_gen:"Gerar IA", btn_ai_restyle:"Foto -> Traço", btn_ai_orig:"Original", btn_ai_ai:"Arte IA",
    btn_ai_dl:"PNG", btn_ai_copy:"Copiar", btn_lib_save:"+ Biblioteca", lbl_mylib:"Minha Biblioteca de Arte",
    btn_undobr:"↶ Desfazer Ponte", lay_all:"Todas",
    pr_banksy_4l:"Banksy 4 Camadas", pr_curved_mug:"Stencil Caneca (Ø82mm)", pr_tile_wall:"Padrão Parede Contínua",
    pr_cut_cat:"Kit Biscoito Gatinho", pr_cut_coffee:"Kit Biscoito Café", pr_cut_text:"Biscoito Nome Personalizado", pr_cut_floral:"Kit Biscoito Botânico",
    tip_cutter:"Dica Cortador: Imprima lâmina PARA CIMA (0 suportes), 3 paredes, 0.20mm em PETG/PLA. Lave com água morna.",
    tip_curved:"Dica Curvado: Imprime em pé na mesa com 0 suportes! Use 3-4 paredes e brim externo de 4mm.",
    st_islands:"Ilhas", toast_ai_busy:"Gerando arte com IA...", toast_ai_ok:"Arte IA pronta: ", toast_ai_err:"Erro na IA: ",
    toast_copied:"Prompt copiado!", toast_lib_saved:"Salvo na Minha Biblioteca!", toast_lib_loaded:"Carregado da Biblioteca: ",
    toast_need_prompt:"Digite um prompt ou clique em uma sugestão primeiro."
  },
  es: {
    pm_cutter:"Cortador + Sello Galleta", opt_lay4:"4 Capas (Banksy)",
    sh_curved:"Curvo Taza / Botella", sh_tile:"Azulejo / Pared Continua", sf_cookie:"Galleta Horneada",
    lbl_cdiam:"Diámetro Cilindro (Taza)", lbl_ch:"Altura Cuchilla", lbl_cm:"Margen Halo", lbl_cc:"Holgura Sello", lbl_ed:"Profund. Relieve",
    chk_cmirror:"Espejo X (Masa)", chk_chandle:"Agarre del Sello",
    ai_title:"Estudio de Arte IA", ai_cfg_hint:"Configura el proveedor IA en Plugins -> Configuración",
    ai_ph:"Describe un stencil, arte Banksy, sello o cortador...",
    ais_stencil:"Stencil", ais_banksy:"Banksy", ais_stamp:"Sello", ais_cutter:"Cortador", ais_icon:"Icono", ais_planner:"Planner",
    btn_ai_gen:"Generar IA", btn_ai_restyle:"Foto -> Línea", btn_ai_orig:"Original", btn_ai_ai:"Arte IA",
    btn_ai_dl:"PNG", btn_ai_copy:"Copiar", btn_lib_save:"+ Biblioteca", lbl_mylib:"Mi Biblioteca de Arte",
    btn_undobr:"↶ Deshacer Puente", lay_all:"Todas",
    pr_banksy_4l:"Banksy 4 Capas", pr_curved_mug:"Curvo Taza (Ø82mm)", pr_tile_wall:"Patrón Pared Continua",
    pr_cut_cat:"Set Galleta Gato", pr_cut_coffee:"Set Galleta Café", pr_cut_text:"Galleta con Nombre", pr_cut_floral:"Set Galleta Botánico",
    tip_cutter:"Consejo Cortador: Imprime cuchilla ARRIBA (0 soportes), 3 paredes, 0.20mm en PETG/PLA.",
    tip_curved:"Consejo Curvo: Se imprime de pie sin soportes. Usa 3-4 paredes y brim de 4mm.",
    st_islands:"Islas", toast_ai_busy:"Generando arte IA...", toast_ai_ok:"Arte IA listo: ", toast_ai_err:"Error IA: ",
    toast_copied:"¡Prompt copiado!", toast_lib_saved:"¡Guardado en Mi Biblioteca!", toast_lib_loaded:"Cargado de Biblioteca: ",
    toast_need_prompt:"Escribe un prompt o elige una sugerencia primero."
  },
  de: {
    pm_cutter:"Ausstecher + Keksstempel", opt_lay4:"4 Ebenen (Banksy)",
    sh_curved:"Gebogen Tasse / Flasche", sh_tile:"Nahtloses Wand-Muster", sf_cookie:"Gebackener Keks",
    lbl_cdiam:"Zylinderdurchmesser", lbl_ch:"Klingenhöhe", lbl_cm:"Randabstand", lbl_cc:"Stempelspiel", lbl_ed:"Prägetiefe",
    chk_cmirror:"Auto X-Spiegeln (Teig)", chk_chandle:"Stempel-Griffknopf",
    ai_title:"KI-Kunststudio", ai_cfg_hint:"KI-Anbieter unter Plugins -> Konfiguration einstellen",
    ai_ph:"Beschreibe Schablone, Banksy-Kunst, Stempel oder Ausstecher...",
    ais_stencil:"Schablone", ais_banksy:"Banksy", ais_stamp:"Stempel", ais_cutter:"Ausstecher", ais_icon:"Symbol", ais_planner:"Planer",
    btn_ai_gen:"KI Generieren", btn_ai_restyle:"Foto -> Linie", btn_ai_orig:"Original", btn_ai_ai:"KI-Bild",
    btn_ai_dl:"PNG", btn_ai_copy:"Kopieren", btn_lib_save:"+ Bibliothek", lbl_mylib:"Meine Kunstbibliothek",
    btn_undobr:"↶ Brücke rückg.", lay_all:"Alle",
    pr_banksy_4l:"Banksy 4-Ebenen", pr_curved_mug:"Tassen-Schablone (Ø82mm)", pr_tile_wall:"Nahtloses Fliesenmuster",
    pr_cut_cat:"Katzen-Ausstecher Set", pr_cut_coffee:"Kaffee-Keks Set", pr_cut_text:"Namens-Keks", pr_cut_floral:"Botanik-Keks Set",
    tip_cutter:"Ausstecher-Tipp: Klinge OBEN (0 Stützen) in PETG/PLA, 3 Wände, 0,20mm drucken.",
    tip_curved:"Gebogen-Tipp: Steht ohne Stützen! 3-4 Wände und 4mm Brim verwenden.",
    st_islands:"Inseln", toast_ai_busy:"KI-Kunst wird erstellt...", toast_ai_ok:"KI-Kunst fertig: ", toast_ai_err:"KI-Fehler: ",
    toast_copied:"Prompt kopiert!", toast_lib_saved:"In Bibliothek gespeichert!", toast_lib_loaded:"Aus Bibliothek geladen: ",
    toast_need_prompt:"Bitte Prompt eingeben oder Vorschlag wählen."
  },
  fr: {
    pm_cutter:"Emporte-Pièce + Tampon", opt_lay4:"4 Couches (Banksy)",
    sh_curved:"Courbé Mug / Bouteille", sh_tile:"Motif Mural Continu", sf_cookie:"Biscuit Cuit",
    lbl_cdiam:"Diamètre Cylindre (Mug)", lbl_ch:"Hauteur Lame", lbl_cm:"Marge Halo", lbl_cc:"Jeu Tampon", lbl_ed:"Profond. Relief",
    chk_cmirror:"Miroir X (Pâte)", chk_chandle:"Poignée Tampon",
    ai_title:"Studio d'Art IA", ai_cfg_hint:"Configurer le fournisseur IA dans Plugins -> Configuration",
    ai_ph:"Décrivez un pochoir, art Banksy, tampon ou emporte-pièce...",
    ais_stencil:"Pochoir", ais_banksy:"Banksy", ais_stamp:"Tampon", ais_cutter:"Emporte-pièce", ais_icon:"Icône", ais_planner:"Agenda",
    btn_ai_gen:"Générer IA", btn_ai_restyle:"Photo -> Trait", btn_ai_orig:"Original", btn_ai_ai:"Art IA",
    btn_ai_dl:"PNG", btn_ai_copy:"Copier", btn_lib_save:"+ Biblio", lbl_mylib:"Ma Bibliothèque d'Art",
    btn_undobr:"↶ Annuler Pont", lay_all:"Toutes",
    pr_banksy_4l:"Banksy 4 Couches", pr_curved_mug:"Pochoir Mug (Ø82mm)", pr_tile_wall:"Motif Carrelage Continu",
    pr_cut_cat:"Kit Biscuit Chat", pr_cut_coffee:"Kit Biscuit Café", pr_cut_text:"Biscuit Prénom", pr_cut_floral:"Kit Biscuit Botanique",
    tip_cutter:"Astuce Emporte-pièce : Lame VERS LE HAUT (0 support) en PETG/PLA, 3 parois, 0,20mm.",
    tip_curved:"Astuce Courbé : S'imprime debout sans support ! Utilisez 3-4 parois et une bordure de 4mm.",
    st_islands:"Îlots", toast_ai_busy:"Génération IA en cours...", toast_ai_ok:"Art IA prêt : ", toast_ai_err:"Erreur IA : ",
    toast_copied:"Prompt copié !", toast_lib_saved:"Enregistré dans Ma Bibliothèque !", toast_lib_loaded:"Chargé : ",
    toast_need_prompt:"Saisissez un prompt ou choisissez une puce."
  },
  zh: {
    pm_cutter:"饼干模具 + 压花印章", opt_lay4:"4 层 (Banksy 街头风)",
    sh_curved:"曲面杯身 / 瓶身模板", sh_tile:"无缝墙面拼接模板", sf_cookie:"烘焙饼干",
    lbl_cdiam:"圆柱直径 (杯子/瓶子)", lbl_ch:"刀刃高度", lbl_cm:"外轮廓边距", lbl_cc:"印章间隙", lbl_ed:"压花深度",
    chk_cmirror:"自动 X 镜像 (面团)", chk_chandle:"印章握柄",
    ai_title:"AI 艺术工作室", ai_cfg_hint:"请在 插件 -> 配置 中设置 AI 服务商",
    ai_ph:"描述镂空模板、Banksy 涂鸦、印章或饼干模具...",
    ais_stencil:"镂空", ais_banksy:"多层涂鸦", ais_stamp:"印章", ais_cutter:"饼干模", ais_icon:"图标", ais_planner:"手账",
    btn_ai_gen:"AI 生成", btn_ai_restyle:"照片转线稿", btn_ai_orig:"原图", btn_ai_ai:"AI 图",
    btn_ai_dl:"PNG", btn_ai_copy:"复制", btn_lib_save:"+ 收藏", lbl_mylib:"我的艺术图库",
    btn_undobr:"↶ 撤销连接桥", lay_all:"全部",
    pr_banksy_4l:"Banksy 4 层涂鸦", pr_curved_mug:"曲面马克杯 (Ø82mm)", pr_tile_wall:"无缝瓷砖拼接",
    pr_cut_cat:"猫咪饼干模具套装", pr_cut_coffee:"咖啡杯饼干套装", pr_cut_text:"定制名字饼干", pr_cut_floral:"植物饼干套装",
    tip_cutter:"饼干模建议：刀刃朝上免支撑打印，3 层墙，0.20mm 层高，食品级 PETG/PLA。",
    tip_curved:"曲面模板建议：直立打印免支撑！3-4 层墙 + 4mm 外裙边。",
    st_islands:"孤岛", toast_ai_busy:"正在生成 AI 图像...", toast_ai_ok:"AI 图像已就绪：", toast_ai_err:"AI 错误：",
    toast_copied:"提示词已复制！", toast_lib_saved:"已保存到我的图库！", toast_lib_loaded:"已加载：",
    toast_need_prompt:"请先输入提示词或点击快捷标签。"
  },
  ja: {
    pm_cutter:"クッキー型 + スタンプ", opt_lay4:"4層 (バンクシー風)",
    sh_curved:"曲面マグ / ボトル用", sh_tile:"シームレス壁紙リピート", sf_cookie:"焼きクッキー",
    lbl_cdiam:"円柱直径 (マグ/ボトル)", lbl_ch:"刃の高さ", lbl_cm:"外枠マージン", lbl_cc:"スタンプ隙間", lbl_ed:"エンボス深さ",
    chk_cmirror:"自動X反転 (生地用)", chk_chandle:"持ち手ノブ",
    ai_title:"AI アートスタジオ", ai_cfg_hint:"プラグイン → 設定 でAIプロバイダーを設定",
    ai_ph:"ステンシル、バンクシー風、スタンプ、クッキー型を入力...",
    ais_stencil:"ステンシル", ais_banksy:"多層アート", ais_stamp:"スタンプ", ais_cutter:"クッキー型", ais_icon:"アイコン", ais_planner:"手帳",
    btn_ai_gen:"AI 生成", btn_ai_restyle:"写真→線画", btn_ai_orig:"元画像", btn_ai_ai:"AI 画像",
    btn_ai_dl:"PNG", btn_ai_copy:"コピー", btn_lib_save:"+ 保存", lbl_mylib:"マイアートライブラリ",
    btn_undobr:"↶ ブリッジ戻す", lay_all:"すべて",
    pr_banksy_4l:"バンクシー4層アート", pr_curved_mug:"曲面マグ用 (Ø82mm)", pr_tile_wall:"シームレスタイル模様",
    pr_cut_cat:"ネコ クッキー型セット", pr_cut_coffee:"コーヒー クッキー型", pr_cut_text:"名入れクッキー型", pr_cut_floral:"ボタニカル クッキー型",
    tip_cutter:"クッキー型推奨：刃を上にしてサポート不要で印刷（壁3周・0.20mm・PETG/PLA）。",
    tip_curved:"曲面推奨：直立配置でサポート不要！壁3〜4周・ブリム4mm推奨。",
    st_islands:"浮島", toast_ai_busy:"AIアート生成中...", toast_ai_ok:"AIアート完成: ", toast_ai_err:"AIエラー: ",
    toast_copied:"プロンプトをコピーしました！", toast_lib_saved:"ライブラリに保存しました！", toast_lib_loaded:"読み込み完了: ",
    toast_need_prompt:"プロンプトを入力するかチップを選んでください。"
  }
};
Object.keys(I18N_V3).forEach(lg => { if (I18N[lg]) Object.assign(I18N[lg], I18N_V3[lg]); });

const AI_CHIPS = {
  stencil: ["Cyberpunk wolf silhouette", "Minimalist mountain badge", "Vintage compass rose"],
  banksy: ["Street art astronaut with balloon", "Pop art roaring lion portrait", "Jazz saxophonist silhouette"],
  icon: ["Minimalist cat silhouette icon", "Coffee cup geometric emblem", "Cute paw print badge"],
  planner: ["Kawaii cat and stars planner doodles", "Botanical wreath monthly header", "Cute bakery bullet journal icons"],
  stamp: ["Botanical wreath handmade seal", "Artisan coffee roaster emblem", "Japanese wave circle stamp"],
  cutter: ["Cute smiling cat face", "Gingerbread star character", "Kawaii dinosaur outline"]
};

const PRESETS = {
  stencil: [
    { id:"spray_pro", i18n:"pr_spray_pro", p:{ mode:"text", plate_shape:"rect", plate_w:160, plate_h:100, thickness:0.9, lift_tab:"corner", surface:"concrete" } },
    { id:"coffee_latte", i18n:"pr_coffee_latte", p:{ mode:"icon", icon_id:"coffee_bean", plate_shape:"coffee", plate_w:105, plate_h:105, thickness:1.2, lift_tab:"none", surface:"coffee" } },
    { id:"decoupage_l", i18n:"pr_decoupage_l", p:{ mode:"icon", icon_id:"damask", plate_shape:"corner_l", plate_w:140, plate_h:140, thickness:1.8, lift_tab:"side", surface:"wood" } },
    { id:"decoupage_b", i18n:"pr_decoupage_b", p:{ mode:"icon", icon_id:"botanical_leaf", plate_shape:"border_strip", plate_w:190, plate_h:65, thickness:1.8, lift_tab:"none", surface:"wood" } },
    { id:"banksy_4l", i18n:"pr_banksy_4l", p:{ mode:"photo", photo_layers:4, plate_shape:"rect", plate_w:150, plate_h:150, thickness:1.0, lift_tab:"corner", surface:"concrete" } },
    { id:"curved_mug", i18n:"pr_curved_mug", p:{ mode:"icon", icon_id:"coffee_bean", plate_shape:"curved_wrap", curve_diam_mm:82, plate_w:95, plate_h:75, thickness:1.2, lift_tab:"none", surface:"concrete" } },
    { id:"tile_wall", i18n:"pr_tile_wall", p:{ mode:"icon", icon_id:"damask", plate_shape:"tile_repeat", plate_w:130, plate_h:130, thickness:1.2, lift_tab:"none", surface:"wood" } }
  ],
  stamp: [
    { id:"tshirt_chest", i18n:"pr_tshirt_chest", p:{ mode:"icon", icon_id:"wolf", plate_shape:"rect", plate_w:190, plate_h:220, stamp_base_style:"plate", stamp_handle:"bar", stamp_reg_jig:false, surface:"tshirt_white" } },
    { id:"tshirt_pocket", i18n:"pr_tshirt_pocket", p:{ mode:"icon", icon_id:"star_burst", plate_shape:"round", plate_w:85, plate_h:85, stamp_base_style:"contour", stamp_handle:"knob", stamp_reg_jig:true, surface:"tshirt_black" } },
    { id:"totebag", i18n:"pr_totebag", p:{ mode:"text", text:"HANDMADE\nSTUDIO", plate_shape:"rect", plate_w:150, plate_h:170, stamp_base_style:"plate", stamp_handle:"bar", stamp_reg_jig:false, surface:"tshirt_white" } },
    { id:"vintage_seal", i18n:"pr_vintage_seal", p:{ mode:"icon", icon_id:"vintage_stamp", plate_shape:"square", plate_w:75, plate_h:75, stamp_base_style:"contour", stamp_handle:"knob", stamp_reg_jig:true, surface:"wood" } }
  ],
  planner: [
    { id:"kawaii_bear", i18n:"pr_kawaii_bear", p:{ mode:"planner", planner_template:"kawaii_bear", plate_shape:"toast_card", plate_w:95, plate_h:135, thickness:0.7, discbound_punch:true, surface:"notebook" } },
    { id:"bujo_master", i18n:"pr_bujo_master", p:{ mode:"planner", planner_template:"bujo_master", plate_shape:"arch_card", plate_w:95, plate_h:140, thickness:0.7, discbound_punch:true, surface:"notebook" } },
    { id:"geo_shapes", i18n:"pr_geo_shapes", p:{ mode:"planner", planner_template:"geo_shapes", plate_shape:"arch_card", plate_w:95, plate_h:140, thickness:0.7, discbound_punch:false, surface:"notebook" } },
    { id:"weekly_tracker", i18n:"pr_weekly_tracker", p:{ mode:"planner", planner_template:"weekly_tracker", plate_shape:"rect", plate_w:110, plate_h:150, thickness:0.7, discbound_punch:true, surface:"notebook" } }
  ],
  cutter: [
    { id:"cut_cat", i18n:"pr_cut_cat", p:{ mode:"icon", icon_id:"cat", plate_w:85, plate_h:85, cutter_height_mm:14, cutter_margin_mm:4.5, cutter_clearance_mm:1.2, emboss_depth_mm:2.4, surface:"cookie" } },
    { id:"cut_coffee", i18n:"pr_cut_coffee", p:{ mode:"icon", icon_id:"coffee_bean", plate_w:85, plate_h:85, cutter_height_mm:14, cutter_margin_mm:4.5, cutter_clearance_mm:1.2, emboss_depth_mm:2.4, surface:"cookie" } },
    { id:"cut_text", i18n:"pr_cut_text", p:{ mode:"text", text:"HAPPY\\nDAY", plate_w:95, plate_h:75, cutter_height_mm:14, cutter_margin_mm:5.0, cutter_clearance_mm:1.2, emboss_depth_mm:2.4, surface:"cookie" } },
    { id:"cut_floral", i18n:"pr_cut_floral", p:{ mode:"icon", icon_id:"botanical_leaf", plate_w:90, plate_h:90, cutter_height_mm:14, cutter_margin_mm:4.5, cutter_clearance_mm:1.2, emboss_depth_mm:2.4, surface:"cookie" } }
  ]
};

const INIT_LANG = "__INIT_LANG__";
const INIT_THEME = "__INIT_THEME__";
const state = {
  lang: (I18N[INIT_LANG] ? INIT_LANG : "en"),
  theme: (INIT_THEME === "light" || INIT_THEME === "dark") ? INIT_THEME : "auto",
  product_mode: "stencil",
  mode: "text",
  text: "SEVENLABS\n3D STUDIO",
  font_style: "military",
  sys_font_path: "",
  custom_font_b64: "",
  text_align: "center",
  art_scale: 100,
  art_rot: 0,
  art_x: 0,
  art_y: 0,
  text_curve: 0,
  letter_spacing: 0.0,
  icon_id: "wolf",
  planner_template: "bujo_master",
  plate_shape: "rect",
  plate_w: 150,
  plate_h: 100,
  margin: 12,
  thickness: 0.9,
  lift_tab: "corner",
  auto_bridges: true,
  bridge_mode: "shortest",
  discbound_punch: false,
  anti_bleed_rim: false,
  hang_hole: false,
  pen_trace: true,
  pen_slot_mm: 1.2,
  stamp_base_style: "contour",
  stamp_handle: "knob",
  stamp_relief_mm: 3.0,
  stamp_base_mm: 3.6,
  stamp_mirror: true,
  stamp_reg_jig: false,
  threshold: 135,
  contrast: 1.25,
  invert: false,
  photo_layers: 2,
  img_b64: "",
  img_w: 0,
  img_h: 0,
  view_mode: "painted",
  surface: "concrete",
  manual_bridges: [],
  active_layer: 0,
  curve_diam_mm: 82.0,
  cutter_height_mm: 14.0,
  cutter_margin_mm: 4.5,
  cutter_clearance_mm: 1.2,
  emboss_depth_mm: 2.4,
  cutter_mirror: true,
  cutter_handle: true,
  bed_mm: 256,
  printer_name: "",
  export_dir: ""
};
let aiState = { style: "stencil", origImg: null, aiImg: null, showingAi: false, lastPngUrl: "", lastPrompt: "", library: [], provider: "cloudflare" };

let vpMap = null, pendingBridgePt = null, debTimer = null, last3d = null, lastResult = null;
let camYaw = 0.55, camPitch = 0.72, camDist = 2.6, camSpin = false, glReady = false;
let gl = null, glProg = null, glBufs = [], glGridBuf = null, glGridCount = 0;

function t(k) {
  const d = I18N[state.lang] || I18N.en;
  return d[k] || I18N.en[k] || k;
}

let themeUserOverride = false;
function resolveThemeMode(mode) {
  if (mode === "light" || mode === "dark") return mode;
  try {
    if (window.matchMedia && window.matchMedia("(prefers-color-scheme: light)").matches) return "light";
  } catch(e) {}
  return "dark";
}
function _setTheme(mode, persist) {
  const resolved = resolveThemeMode(mode);
  const isLight = (resolved === "light");
  state.theme = resolved;
  document.documentElement.setAttribute("data-theme", resolved);
  document.body.classList.toggle("light", isLight);
  const btn = document.getElementById("btnTheme");
  if (btn) {
    btn.textContent = isLight ? "🌙" : "☀️";
    btn.title = isLight ? t("tt_theme_dark") : t("tt_theme_light");
  }
  if (persist) {
    themeUserOverride = true;
    try { localStorage.setItem("sevenlabs_stencil_theme_v2", resolved); } catch(e) {}
  }
}
window.applyTheme = function(mode) {
  if (!themeUserOverride && (mode === "light" || mode === "dark")) {
    _setTheme(mode, false);
  }
};
window.applyAdaptiveTheme = window.applyTheme;

try {
  const savedDir = localStorage.getItem("sevenlabs_stencil_export_dir");
  if (savedDir) state.export_dir = savedDir;
  const savedLang = localStorage.getItem("sevenlabs_stencil_lang_v2");
  if (savedLang && I18N[savedLang]) {
    state.lang = savedLang;
  } else if (!I18N[INIT_LANG] || INIT_LANG === "auto") {
    const nav = String((navigator.language || "en")).toLowerCase().slice(0, 2);
    if (I18N[nav]) state.lang = nav;
  }
  const savedTheme = localStorage.getItem("sevenlabs_stencil_theme_v2");
  if (savedTheme === "light" || savedTheme === "dark") {
    themeUserOverride = true;
    state.theme = savedTheme;
  } else {
    state.theme = resolveThemeMode(INIT_THEME);
  }
  if (window.matchMedia) {
    window.matchMedia("(prefers-color-scheme: light)").addEventListener("change", () => {
      if (!themeUserOverride) _setTheme("auto", false);
    });
  }
} catch(e) {}

function sendHost(obj) {
  const msg = JSON.stringify(obj);
  if (window.orca && typeof window.orca.postMessage === "function") window.orca.postMessage(msg);
  else if (window.chrome && window.chrome.webview && typeof window.chrome.webview.postMessage === "function") window.chrome.webview.postMessage(msg);
  else if (window.webkit && window.webkit.messageHandlers && window.webkit.messageHandlers.orca) window.webkit.messageHandlers.orca.postMessage(msg);
}

function showToast(msg) {
  const el = document.getElementById("toast");
  el.textContent = msg;
  el.classList.add("show");
  clearTimeout(el._tm);
  el._tm = setTimeout(() => el.classList.remove("show"), 3200);
}

function updateBedBadge() {
  const el = document.getElementById("bedBadge");
  if (!el) return;
  el.textContent = (state.printer_name ? state.printer_name + " • " : t("bed_lbl") + " ") + state.bed_mm + "mm";
}

function renderSlicingTip() {
  const el = document.getElementById("slicingTip");
  if (!el) return;
  let k = "tip_spray";
  if (state.product_mode === "cutter") k = "tip_cutter";
  else if (state.product_mode === "stamp") k = "tip_stamp";
  else if (state.product_mode === "planner") k = "tip_planner";
  else if (state.plate_shape === "curved_wrap") k = "tip_curved";
  else if (Number(state.thickness) >= 1.5) k = "tip_decoupage";
  el.textContent = "💡 " + t(k);
}

function renderStats() {
  const el = document.getElementById("statsBar");
  if (!el) return;
  if (!lastResult || !lastResult.meta) {
    el.textContent = t("st_ready");
    return;
  }
  const m = lastResult.meta;
  el.innerHTML =
    `<span><b>${m.plate_w_mm}×${m.plate_h_mm}×${m.thickness_mm}mm</b></span>` +
    `<span>${t("st_parts")}: <b>${m.layer_count}</b></span>` +
    `<span>${t("st_bridges")}: <b>${m.bridge_count}</b></span>` +
    (m.floating_islands > 0 ? `<span class="island-warn">▲ ${t("st_islands")}: ${m.floating_islands}</span>` : "") +
    `<span>~<b>${m.grams_pla}g</b> (${m.est_min}m)</span>` +
    `<span>${t("st_tris")}: <b>${lastResult.triangles}</b> (${t("st_open")})</span>`;
}

function applyI18n() {
  document.documentElement.lang = state.lang;
  document.querySelectorAll("[data-i18n]").forEach(el => {
    const k = el.getAttribute("data-i18n");
    const val = t(k);
    if (val) el.textContent = val;
  });
  document.querySelectorAll("[data-i18n-ph]").forEach(el => {
    const k = el.getAttribute("data-i18n-ph");
    const val = t(k);
    if (val) el.setAttribute("placeholder", val);
  });
  document.querySelectorAll("[data-i18n-title]").forEach(el => {
    const k = el.getAttribute("data-i18n-title");
    const val = t(k);
    if (val) el.setAttribute("title", val);
  });
  _setTheme(state.theme, false);
  updateBedBadge();
  renderSlicingTip();
  renderStats();
}

function renderPresets() {
  const box = document.getElementById("presetChips");
  box.innerHTML = "";
  (PRESETS[state.product_mode] || []).forEach(pr => {
    const b = document.createElement("button");
    b.className = "chip";
    b.textContent = t(pr.i18n);
    b.onclick = () => {
      Object.assign(state, { art_scale: 100, art_rot: 0, art_x: 0, art_y: 0, text_curve: 0, letter_spacing: 0.0 }, pr.p);
      syncUI();
      scheduleGenerate();
    };
    box.appendChild(b);
  });
}

function renderIcons() {
  const grid = document.getElementById("iconGrid");
  grid.innerHTML = "";
  ICONS.forEach(ic => {
    const b = document.createElement("button");
    b.className = "ic-btn" + (state.icon_id === ic.id ? " active" : "");
    b.textContent = ic[state.lang] || (state.lang === "pt" ? ic.pt : ic.en) || ic.en;
    b.onclick = () => { state.icon_id = ic.id; renderIcons(); scheduleGenerate(); };
    grid.appendChild(b);
  });
}

function renderPlanners() {
  const sel = document.getElementById("selPlannerTpl");
  sel.innerHTML = "";
  PLANNERS.forEach(pt => {
    const opt = document.createElement("option");
    opt.value = pt.id;
    opt.textContent = pt[state.lang] || (state.lang === "pt" ? pt.pt : pt.en) || pt.en;
    sel.appendChild(opt);
  });
  sel.value = state.planner_template;
}

function renderAiChips() {
  const box = document.getElementById("aiQuickChips");
  if (!box) return;
  box.innerHTML = "";
  (AI_CHIPS[aiState.style] || AI_CHIPS.stencil).forEach(ch => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "ai-chip";
    b.textContent = ch;
    b.onclick = () => { document.getElementById("inpAiPrompt").value = ch; };
    box.appendChild(b);
  });
}

function renderLibrary() {
  const wrap = document.getElementById("libWrap");
  const strip = document.getElementById("libStrip");
  if (!wrap || !strip) return;
  const items = aiState.library || [];
  wrap.classList.toggle("hidden", items.length === 0);
  strip.innerHTML = "";
  items.forEach(it => {
    const c = document.createElement("div");
    c.className = "lib-card";
    c.title = it.name || "Saved Art";
    const im = document.createElement("img");
    im.src = it.thumb_url || "";
    im.alt = it.name || "";
    c.appendChild(im);
    const del = document.createElement("button");
    del.type = "button";
    del.className = "lib-del";
    del.textContent = "×";
    del.onclick = ev => { ev.stopPropagation(); sendHost({ action: "lib_delete", id: it.id }); };
    c.appendChild(del);
    c.onclick = () => { sendHost({ action: "lib_load", id: it.id }); };
    strip.appendChild(c);
  });
}

function renderLayerBar() {
  const bar = document.getElementById("layerBar");
  if (!bar) return;
  const show = (state.product_mode === "stencil" && state.mode === "photo" && Number(state.photo_layers) > 1);
  bar.classList.toggle("hidden", !show);
  if (!show) return;
  const n = Number(state.photo_layers) || 2;
  if (state.active_layer > n) state.active_layer = 0;
  bar.innerHTML = "";
  const makeBtn = (idx, lbl) => {
    const b = document.createElement("button");
    b.type = "button";
    b.className = "lay-pill" + (state.active_layer === idx ? " active" : "");
    b.textContent = lbl;
    b.onclick = () => { state.active_layer = idx; renderLayerBar(); scheduleGenerate(); };
    bar.appendChild(b);
  };
  makeBtn(0, t("lay_all"));
  for (let i = 1; i <= n; i++) makeBtn(i, "L" + i);
}

function syncUI() {
  document.querySelectorAll(".prod-tab").forEach(el => el.classList.toggle("active", el.dataset.pm === state.product_mode));
  document.querySelectorAll(".mtab").forEach(el => el.classList.toggle("active", el.dataset.mode === state.mode));
  document.getElementById("paneText").classList.toggle("hidden", state.mode !== "text");
  document.getElementById("paneIcon").classList.toggle("hidden", state.mode !== "icon");
  document.getElementById("paneImage").classList.toggle("hidden", state.mode !== "logo" && state.mode !== "photo");
  document.getElementById("photoLayerWrap").classList.toggle("hidden", state.mode !== "photo" || state.product_mode !== "stencil");
  document.getElementById("panePlanner").classList.toggle("hidden", state.mode !== "planner");
  document.getElementById("aiStudioBox").classList.toggle("hidden", state.mode === "text");

  document.getElementById("stencilExtras").classList.toggle("hidden", state.product_mode === "stamp" || state.product_mode === "cutter");
  document.getElementById("stampExtras").classList.toggle("hidden", state.product_mode !== "stamp");
  document.getElementById("plannerExtras").classList.toggle("hidden", state.product_mode !== "planner");
  document.getElementById("cutterExtras").classList.toggle("hidden", state.product_mode !== "cutter");
  document.getElementById("thWrap").classList.toggle("hidden", state.product_mode === "stamp" || state.product_mode === "cutter");
  document.getElementById("curveDiamWrap").classList.toggle("hidden", state.plate_shape !== "curved_wrap" || state.product_mode !== "stencil");
  document.getElementById("rngCurveDiam").value = state.curve_diam_mm;
  document.getElementById("vCurveDiam").textContent = Math.round(state.curve_diam_mm);
  document.getElementById("rngCutH").value = state.cutter_height_mm;
  document.getElementById("vCutH").textContent = Number(state.cutter_height_mm).toFixed(1);
  document.getElementById("rngCutM").value = state.cutter_margin_mm;
  document.getElementById("vCutM").textContent = Number(state.cutter_margin_mm).toFixed(1);
  document.getElementById("rngCutClr").value = state.cutter_clearance_mm;
  document.getElementById("vCutClr").textContent = Number(state.cutter_clearance_mm).toFixed(1);
  document.getElementById("rngEmbD").value = state.emboss_depth_mm;
  document.getElementById("vEmbD").textContent = Number(state.emboss_depth_mm).toFixed(1);
  document.getElementById("chkCutMirror").checked = !!state.cutter_mirror;
  document.getElementById("chkCutHandle").checked = !!state.cutter_handle;

  document.getElementById("inpText").value = state.text;
  document.getElementById("selFont").value = state.font_style;
  document.getElementById("selAlign").value = state.text_align;
  document.getElementById("selShape").value = state.plate_shape;
  document.getElementById("inpW").value = state.plate_w;
  document.getElementById("inpH").value = state.plate_h;
  document.getElementById("inpMargin").value = state.margin;
  document.getElementById("inpTh").value = state.thickness;
  document.getElementById("selLiftTab").value = state.lift_tab;
  document.getElementById("selBMode").value = state.bridge_mode;
  document.getElementById("chkAutoBr").checked = state.auto_bridges;
  document.getElementById("chkDiscPunch").checked = state.discbound_punch;
  document.getElementById("chkRim").checked = state.anti_bleed_rim;
  document.getElementById("chkHang").checked = state.hang_hole;
  document.getElementById("chkPenTrace").checked = state.pen_trace;
  document.getElementById("rngPenSlot").value = state.pen_slot_mm;
  document.getElementById("vPenSlot").textContent = Number(state.pen_slot_mm).toFixed(1);
  document.getElementById("selStampBase").value = state.stamp_base_style;
  document.getElementById("selStampHandle").value = state.stamp_handle;
  document.getElementById("rngStRel").value = state.stamp_relief_mm;
  document.getElementById("vStRel").textContent = Number(state.stamp_relief_mm).toFixed(1);
  document.getElementById("rngStBase").value = state.stamp_base_mm;
  document.getElementById("vStBase").textContent = Number(state.stamp_base_mm).toFixed(1);
  document.getElementById("chkStMirror").checked = state.stamp_mirror;
  document.getElementById("chkStJig").checked = state.stamp_reg_jig;
  document.getElementById("selSurface").value = state.surface;
  document.getElementById("selPlannerTpl").value = state.planner_template;
  document.getElementById("textCurveWrap").classList.toggle("hidden", state.mode !== "text");
  document.getElementById("rngArtScale").value = state.art_scale;
  document.getElementById("vArtScale").textContent = Math.round(state.art_scale);
  document.getElementById("rngArtRot").value = state.art_rot;
  document.getElementById("vArtRot").textContent = Math.round(state.art_rot);
  document.getElementById("rngArtX").value = state.art_x;
  document.getElementById("vArtX").textContent = Math.round(state.art_x);
  document.getElementById("rngArtY").value = state.art_y;
  document.getElementById("vArtY").textContent = Math.round(state.art_y);
  document.getElementById("rngTextCurve").value = state.text_curve;
  document.getElementById("vTextCurve").textContent = Math.round(state.text_curve);
  document.getElementById("rngLSpace").value = Math.round((state.letter_spacing || 0) * 100);
  document.getElementById("vLSpace").textContent = Math.round((state.letter_spacing || 0) * 100);
  document.getElementById("inpExportDir").value = state.export_dir || "";
  document.getElementById("btnViewPainted").classList.toggle("btn-pri", state.view_mode === "painted");
  document.getElementById("btnViewBlue").classList.toggle("btn-pri", state.view_mode === "blueprint");
  document.getElementById("btnClrBr").classList.toggle("hidden", state.manual_bridges.length === 0);
  document.getElementById("btnUndoBr").classList.toggle("hidden", state.manual_bridges.length === 0);
  document.getElementById("btnAiImg2Img").disabled = !(aiState.origImg && aiState.origImg.dataUrl);
  renderLayerBar();
  renderAiChips();
  renderPresets();
  renderIcons();
  renderSlicingTip();
}

function scheduleGenerate() {
  clearTimeout(debTimer);
  debTimer = setTimeout(() => sendHost({ action: "generate", params: state }), 140);
}

// --- WebGL 3D Engine (Hardware Z-Buffer + 3-Point Blinn-Phong PLA + Build Grid) ---
function initWebGL() {
  const cv = document.getElementById("gl3d");
  gl = cv.getContext("webgl", { antialias: true, alpha: true });
  if (!gl) return;
  const vs = `attribute vec3 aPos; attribute vec3 aNorm; uniform mat4 uMVP; uniform mat3 uNMat; varying vec3 vN;
    void main() { gl_Position = uMVP * vec4(aPos, 1.0); vN = normalize(uNMat * aNorm); }`;
  const fs = `precision mediump float; uniform vec3 uCol; uniform float uUnlit; varying vec3 vN;
    void main() {
      if (uUnlit > 0.5) { gl_FragColor = vec4(uCol, 0.42); return; }
      vec3 n = normalize(vN);
      vec3 l1 = normalize(vec3(0.45, 0.65, 0.85));
      vec3 l2 = normalize(vec3(-0.6, -0.3, 0.5));
      float d1 = max(dot(n, l1), 0.0);
      float d2 = max(dot(n, l2), 0.0) * 0.32;
      vec3 h = normalize(l1 + vec3(0.0, 0.0, 1.0));
      float sp = pow(max(dot(n, h), 0.0), 28.0) * 0.28;
      vec3 c = uCol * (0.34 + 0.68 * d1 + d2) + vec3(sp);
      gl_FragColor = vec4(min(c, 1.0), 1.0);
    }`;
  const sh = (tp, src) => { const s = gl.createShader(tp); gl.shaderSource(s, src); gl.compileShader(s); return s; };
  glProg = gl.createProgram();
  gl.attachShader(glProg, sh(gl.VERTEX_SHADER, vs));
  gl.attachShader(glProg, sh(gl.FRAGMENT_SHADER, fs));
  gl.linkProgram(glProg);
  gl.useProgram(glProg);
  gl.enable(gl.DEPTH_TEST);
  glReady = true;
  requestAnimationFrame(drawLoop);
}

function hexToRgbF(hx) {
  const s = (hx || "#14b8a6").replace("#", "");
  return [parseInt(s.slice(0,2),16)/255, parseInt(s.slice(2,4),16)/255, parseInt(s.slice(4,6),16)/255];
}

function upload3d(p3d) {
  last3d = p3d;
  if (!glReady || !p3d) return;
  glBufs.forEach(b => { gl.deleteBuffer(b.vb); gl.deleteBuffer(b.nb); });
  glBufs = [];
  (p3d.parts || []).forEach(part => {
    const v = part.v, tri = part.t;
    const pos = new Float32Array(tri.length * 3);
    const nrm = new Float32Array(tri.length * 3);
    for (let i = 0; i < tri.length; i += 3) {
      const i0 = tri[i]*3, i1 = tri[i+1]*3, i2 = tri[i+2]*3;
      const ax=v[i0], ay=v[i0+1], az=v[i0+2];
      const bx=v[i1], by=v[i1+1], bz=v[i1+2];
      const cx=v[i2], cy=v[i2+1], cz=v[i2+2];
      const ux=bx-ax, uy=by-ay, uz=bz-az, vx=cx-ax, vy=cy-ay, vz=cz-az;
      let nx=uy*vz-uz*vy, ny=uz*vx-ux*vz, nz=ux*vy-uy*vx;
      const nl = Math.hypot(nx, ny, nz) || 1;
      nx/=nl; ny/=nl; nz/=nl;
      const o = i * 3;
      pos[o]=ax; pos[o+1]=ay; pos[o+2]=az; pos[o+3]=bx; pos[o+4]=by; pos[o+5]=bz; pos[o+6]=cx; pos[o+7]=cy; pos[o+8]=cz;
      nrm[o]=nx; nrm[o+1]=ny; nrm[o+2]=nz; nrm[o+3]=nx; nrm[o+4]=ny; nrm[o+5]=nz; nrm[o+6]=nx; nrm[o+7]=ny; nrm[o+8]=nz;
    }
    const vb = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, vb); gl.bufferData(gl.ARRAY_BUFFER, pos, gl.STATIC_DRAW);
    const nb = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, nb); gl.bufferData(gl.ARRAY_BUFFER, nrm, gl.STATIC_DRAW);
    glBufs.push({ vb, nb, count: tri.length, col: hexToRgbF(part.color) });
  });
  const half = (p3d.bed_mm || 256) * 0.5, z0 = (p3d.z_min || 0) - 0.15, step = 20;
  const gpts = [];
  for (let x = -half; x <= half; x += step) { gpts.push(x,-half,z0, x,half,z0); gpts.push(-half,x,z0, half,x,z0); }
  if (glGridBuf) gl.deleteBuffer(glGridBuf);
  glGridBuf = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, glGridBuf);
  gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(gpts), gl.STATIC_DRAW);
  glGridCount = gpts.length / 3;
}

function mat4Mul(a, b) {
  const o = new Float32Array(16);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++)
    o[c*4+r] = a[0*4+r]*b[c*4+0] + a[1*4+r]*b[c*4+1] + a[2*4+r]*b[c*4+2] + a[3*4+r]*b[c*4+3];
  return o;
}

function drawLoop() {
  requestAnimationFrame(drawLoop);
  if (!glReady || !last3d) return;
  if (camSpin) camYaw += 0.008;
  const cv = gl.canvas;
  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  const cw = Math.max(10, Math.round(cv.clientWidth * dpr)), ch = Math.max(10, Math.round(cv.clientHeight * dpr));
  if (cv.width !== cw || cv.height !== ch) { cv.width = cw; cv.height = ch; }
  gl.viewport(0, 0, cw, ch);
  gl.clearColor(0, 0, 0, 0);
  gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

  const rad = last3d.radius || 80;
  const asp = cw / ch, f = 1 / Math.tan(Math.PI / 6), near = rad * 0.05, far = rad * 40;
  const proj = new Float32Array([f/asp,0,0,0, 0,f,0,0, 0,0,(far+near)/(near-far),-1, 0,0,(2*far*near)/(near-far),0]);
  const dist = rad * camDist;
  const cy = Math.cos(camYaw), sy = Math.sin(camYaw), cp = Math.cos(camPitch), sp = Math.sin(camPitch);
  const rotZ = new Float32Array([cy,sy,0,0, -sy,cy,0,0, 0,0,1,0, 0,0,0,1]);
  const rotX = new Float32Array([1,0,0,0, 0,cp,sp,0, 0,-sp,cp,0, 0,0,0,1]);
  const tr = new Float32Array([1,0,0,0, 0,1,0,0, 0,0,1,0, 0,0,-dist,1]);
  const mv = mat4Mul(tr, mat4Mul(rotX, rotZ));
  const mvp = mat4Mul(proj, mv);
  const nmat = new Float32Array([mv[0],mv[1],mv[2], mv[4],mv[5],mv[6], mv[8],mv[9],mv[10]]);

  const aPos = gl.getAttribLocation(glProg, "aPos");
  const aNorm = gl.getAttribLocation(glProg, "aNorm");
  gl.uniformMatrix4fv(gl.getUniformLocation(glProg, "uMVP"), false, mvp);
  gl.uniformMatrix3fv(gl.getUniformLocation(glProg, "uNMat"), false, nmat);

  if (glGridBuf && glGridCount > 0) {
    gl.uniform1f(gl.getUniformLocation(glProg, "uUnlit"), 1.0);
    const gCol = (state.theme === "light") ? [0.50, 0.56, 0.66] : [0.40, 0.50, 0.66];
    gl.uniform3fv(gl.getUniformLocation(glProg, "uCol"), gCol);
    gl.bindBuffer(gl.ARRAY_BUFFER, glGridBuf);
    gl.enableVertexAttribArray(aPos); gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0);
    gl.disableVertexAttribArray(aNorm);
    gl.drawArrays(gl.LINES, 0, glGridCount);
  }
  gl.uniform1f(gl.getUniformLocation(glProg, "uUnlit"), 0.0);
  glBufs.forEach(b => {
    gl.uniform3fv(gl.getUniformLocation(glProg, "uCol"), b.col);
    gl.bindBuffer(gl.ARRAY_BUFFER, b.vb); gl.enableVertexAttribArray(aPos); gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0);
    gl.bindBuffer(gl.ARRAY_BUFFER, b.nb); gl.enableVertexAttribArray(aNorm); gl.vertexAttribPointer(aNorm, 3, gl.FLOAT, false, 0, 0);
    gl.drawArrays(gl.TRIANGLES, 0, b.count);
  });
}

// Orbit controls
let drag3d = false, lx3 = 0, ly3 = 0;
const cv3 = document.getElementById("gl3d");
cv3.addEventListener("mousedown", e => { drag3d = true; lx3 = e.clientX; ly3 = e.clientY; camSpin = false; });
window.addEventListener("mouseup", () => drag3d = false);
window.addEventListener("mousemove", e => {
  if (!drag3d) return;
  camYaw += (e.clientX - lx3) * 0.01;
  camPitch = Math.max(-3.1, Math.min(3.1, camPitch + (e.clientY - ly3) * 0.01));
  lx3 = e.clientX; ly3 = e.clientY;
});
cv3.addEventListener("wheel", e => { e.preventDefault(); camDist = Math.max(1.1, Math.min(6.0, camDist * (e.deltaY > 0 ? 1.1 : 0.91))); }, { passive: false });

// Manual bridge click on Blueprint 2D
document.getElementById("img2d").addEventListener("click", e => {
  if (state.view_mode !== "blueprint" || state.product_mode === "stamp" || state.product_mode === "cutter" || !vpMap) return;
  const r = e.target.getBoundingClientRect();
  const px = (e.clientX - r.left) * (vpMap.w / r.width);
  const py = (e.clientY - r.top) * (vpMap.h / r.height);
  const mx = vpMap.cx + (px - vpMap.w * 0.5) / vpMap.sc;
  const my = vpMap.cy - (py - vpMap.h * 0.5) / vpMap.sc;
  if (!pendingBridgePt) {
    pendingBridgePt = { x: mx, y: my };
    showToast(t("toast_bridge2"));
  } else {
    const tgtLayer = state.active_layer > 0 ? (state.active_layer - 1) : 0;
    state.manual_bridges.push({ x1: pendingBridgePt.x, y1: pendingBridgePt.y, x2: mx, y2: my, layer: tgtLayer });
    pendingBridgePt = null;
    syncUI();
    scheduleGenerate();
  }
});

// Event Listeners
document.querySelectorAll(".prod-tab").forEach(el => el.onclick = () => {
  const pm = el.dataset.pm;
  state.product_mode = pm;
  if (pm === "cutter") {
    state.surface = "cookie";
    state.plate_w = 85; state.plate_h = 85;
    if (state.mode === "planner") state.mode = "icon";
    aiState.style = "cutter";
  } else if (pm === "stamp") {
    state.surface = "tshirt_white";
    if (state.mode === "planner") state.mode = "icon";
    aiState.style = "stamp";
  } else if (pm === "planner") {
    state.mode = "planner";
    state.plate_shape = "toast_card";
    state.plate_w = 95; state.plate_h = 135; state.thickness = 0.7;
    state.surface = "notebook";
  } else {
    if (state.mode === "planner") state.mode = "text";
    state.plate_shape = "rect";
    state.plate_w = 150; state.plate_h = 100; state.thickness = 0.9;
    state.surface = "concrete";
  }
  syncUI();
  scheduleGenerate();
});

function setAiStyleUI(st) {
  if (typeof aiState === "undefined") return;
  aiState.style = st;
  document.querySelectorAll("#aiStyleBtns .ai-st").forEach(x => x.classList.toggle("active", x.dataset.aist === st));
  if (typeof renderAiChips === "function") renderAiChips();
}
document.querySelectorAll(".mtab").forEach(el => el.onclick = () => {
  state.mode = el.dataset.mode;
  if (state.mode === "icon") setAiStyleUI("icon");
  else if (state.mode === "planner") setAiStyleUI("planner");
  else if (state.mode === "photo") setAiStyleUI("banksy");
  else if (state.mode === "logo") {
    setAiStyleUI(state.product_mode === "stamp" ? "stamp" : state.product_mode === "cutter" ? "cutter" : "stencil");
  }
  syncUI();
  scheduleGenerate();
});

const bind = (id, key, fn) => {
  const el = document.getElementById(id);
  if (!el) return;
  el.addEventListener(el.tagName === "TEXTAREA" || el.type === "range" || el.type === "number" || el.type === "text" ? "input" : "change", () => {
    state[key] = fn(el);
    if (key === "pen_slot_mm") document.getElementById("vPenSlot").textContent = Number(state[key]).toFixed(1);
    if (key === "stamp_relief_mm") document.getElementById("vStRel").textContent = Number(state[key]).toFixed(1);
    if (key === "stamp_base_mm") document.getElementById("vStBase").textContent = Number(state[key]).toFixed(1);
    if (key === "threshold") document.getElementById("vThr").textContent = state[key];
    if (key === "contrast") document.getElementById("vCon").textContent = Number(state[key]).toFixed(2);
    if (key === "art_scale") document.getElementById("vArtScale").textContent = Math.round(state[key]);
    if (key === "art_rot") document.getElementById("vArtRot").textContent = Math.round(state[key]);
    if (key === "art_x") document.getElementById("vArtX").textContent = Math.round(state[key]);
    if (key === "art_y") document.getElementById("vArtY").textContent = Math.round(state[key]);
    if (key === "text_curve") document.getElementById("vTextCurve").textContent = Math.round(state[key]);
    if (key === "letter_spacing") document.getElementById("vLSpace").textContent = Math.round(state[key] * 100);
    if (key === "thickness" || key === "plate_shape") { renderSlicingTip(); syncUI(); }
    if (key === "curve_diam_mm") document.getElementById("vCurveDiam").textContent = Math.round(state[key]);
    if (key === "cutter_height_mm") document.getElementById("vCutH").textContent = Number(state[key]).toFixed(1);
    if (key === "cutter_margin_mm") document.getElementById("vCutM").textContent = Number(state[key]).toFixed(1);
    if (key === "cutter_clearance_mm") document.getElementById("vCutClr").textContent = Number(state[key]).toFixed(1);
    if (key === "emboss_depth_mm") document.getElementById("vEmbD").textContent = Number(state[key]).toFixed(1);
    if (key === "photo_layers") renderLayerBar();
    if (key === "export_dir") { try { localStorage.setItem("sevenlabs_stencil_export_dir", state.export_dir); } catch(e){} return; }
    scheduleGenerate();
  });
};
bind("inpText", "text", el => el.value);
bind("selFont", "font_style", el => el.value);
bind("selAlign", "text_align", el => el.value);
bind("selSysFont", "sys_font_path", el => el.value);
bind("selPlannerTpl", "planner_template", el => el.value);
bind("selShape", "plate_shape", el => el.value);
bind("inpW", "plate_w", el => Number(el.value) || 150);
bind("inpH", "plate_h", el => Number(el.value) || 100);
bind("inpMargin", "margin", el => Number(el.value) || 12);
bind("inpTh", "thickness", el => Number(el.value) || 0.9);
bind("selLiftTab", "lift_tab", el => el.value);
bind("selBMode", "bridge_mode", el => el.value);
bind("chkAutoBr", "auto_bridges", el => el.checked);
bind("chkDiscPunch", "discbound_punch", el => el.checked);
bind("chkRim", "anti_bleed_rim", el => el.checked);
bind("chkHang", "hang_hole", el => el.checked);
bind("chkPenTrace", "pen_trace", el => el.checked);
bind("rngPenSlot", "pen_slot_mm", el => Number(el.value));
bind("selStampBase", "stamp_base_style", el => el.value);
bind("selStampHandle", "stamp_handle", el => el.value);
bind("rngStRel", "stamp_relief_mm", el => Number(el.value));
bind("rngStBase", "stamp_base_mm", el => Number(el.value));
bind("chkStMirror", "stamp_mirror", el => el.checked);
bind("chkStJig", "stamp_reg_jig", el => el.checked);
bind("rngThr", "threshold", el => Number(el.value));
bind("rngCon", "contrast", el => Number(el.value));
bind("chkInv", "invert", el => el.checked);
bind("selPhotoLayers", "photo_layers", el => Number(el.value));
bind("selSurface", "surface", el => el.value);
bind("inpExportDir", "export_dir", el => el.value.trim());
bind("rngArtScale", "art_scale", el => Number(el.value));
bind("rngArtRot", "art_rot", el => Number(el.value));
bind("rngArtX", "art_x", el => Number(el.value));
bind("rngArtY", "art_y", el => Number(el.value));
bind("rngTextCurve", "text_curve", el => Number(el.value));
bind("rngLSpace", "letter_spacing", el => Number(el.value) / 100.0);
bind("rngCurveDiam", "curve_diam_mm", el => Number(el.value));
bind("rngCutH", "cutter_height_mm", el => Number(el.value));
bind("rngCutM", "cutter_margin_mm", el => Number(el.value));
bind("rngCutClr", "cutter_clearance_mm", el => Number(el.value));
bind("rngEmbD", "emboss_depth_mm", el => Number(el.value));
bind("chkCutMirror", "cutter_mirror", el => el.checked);
bind("chkCutHandle", "cutter_handle", el => el.checked);

document.getElementById("btnResetXf").addEventListener("click", () => {
  state.art_scale = 100; state.art_rot = 0; state.art_x = 0; state.art_y = 0;
  state.text_curve = 0; state.letter_spacing = 0.0;
  syncUI();
  scheduleGenerate();
});

document.getElementById("selLang").addEventListener("change", e => {
  state.lang = e.target.value;
  try { localStorage.setItem("sevenlabs_stencil_lang_v2", state.lang); } catch(er) {}
  applyI18n();
  renderPresets();
  renderIcons();
  renderPlanners();
});
document.getElementById("btnTheme").addEventListener("click", () => {
  _setTheme(state.theme === "light" ? "dark" : "light", true);
});
document.getElementById("btnViewPainted").onclick = () => { state.view_mode = "painted"; syncUI(); scheduleGenerate(); };
document.getElementById("btnViewBlue").onclick = () => { state.view_mode = "blueprint"; syncUI(); scheduleGenerate(); };
document.getElementById("btnClrBr").onclick = () => { state.manual_bridges = []; syncUI(); scheduleGenerate(); };
document.getElementById("btnUndoBr").onclick = () => { state.manual_bridges.pop(); syncUI(); scheduleGenerate(); };

// Multi-AI Studio Controls
document.querySelectorAll("#aiStyleBtns .ai-st").forEach(btn => {
  btn.onclick = () => {
    aiState.style = btn.dataset.aist;
    document.querySelectorAll("#aiStyleBtns .ai-st").forEach(x => x.classList.toggle("active", x === btn));
    renderAiChips();
  };
});
document.getElementById("btnAiGen").onclick = () => {
  const pr = (document.getElementById("inpAiPrompt").value || "").trim();
  if (!pr) { showToast(t("toast_need_prompt")); return; }
  document.getElementById("aiStatus").textContent = t("toast_ai_busy");
  document.getElementById("btnAiGen").disabled = true;
  sendHost({ action: "ai_generate", prompt: pr, ai_style: aiState.style, source_png_b64: "" });
};
document.getElementById("btnAiImg2Img").onclick = () => {
  if (!aiState.origImg || !aiState.origImg.dataUrl) return;
  const pr = (document.getElementById("inpAiPrompt").value || "").trim() || ("clean high-contrast " + aiState.style + " line art");
  document.getElementById("aiStatus").textContent = t("toast_ai_busy");
  document.getElementById("btnAiImg2Img").disabled = true;
  sendHost({ action: "ai_generate", prompt: pr, ai_style: aiState.style, source_png_b64: aiState.origImg.dataUrl });
};
document.getElementById("btnAiToggle").onclick = () => {
  if (!aiState.origImg || !aiState.aiImg) return;
  aiState.showingAi = !aiState.showingAi;
  const srcObj = aiState.showingAi ? aiState.aiImg : aiState.origImg;
  state.img_b64 = srcObj.b64; state.img_w = srcObj.w; state.img_h = srcObj.h;
  document.getElementById("btnAiToggle").textContent = aiState.showingAi ? t("btn_ai_orig") : t("btn_ai_ai");
  scheduleGenerate();
};
document.getElementById("btnAiDl").onclick = () => {
  if (!aiState.lastPngUrl) return;
  const a = document.createElement("a");
  a.href = aiState.lastPngUrl;
  a.download = "orca_stencil_ai_" + aiState.style + ".png";
  a.click();
};
document.getElementById("btnAiCopy").onclick = () => {
  const pr = (document.getElementById("inpAiPrompt").value || "").trim();
  if (!pr) return;
  if (navigator.clipboard && navigator.clipboard.writeText) {
    navigator.clipboard.writeText(pr).then(() => showToast(t("toast_copied"))).catch(() => {});
  }
};
document.getElementById("btnLibSave").onclick = () => {
  if (!aiState.lastPngUrl) return;
  const nm = (aiState.lastPrompt || "AI Art").slice(0, 32);
  sendHost({ action: "lib_save", name: nm, png_b64: aiState.lastPngUrl, style: aiState.style });
};
document.getElementById("btnCamIso").onclick = () => { camYaw = 0.55; camPitch = 0.72; camSpin = false; };
document.getElementById("btnCamTop").onclick = () => { camYaw = 0.0; camPitch = 0.0; camSpin = false; };
document.getElementById("btnCamBack").onclick = () => { camYaw = 0.0; camPitch = Math.PI; camSpin = false; };
document.getElementById("btnSpin").onclick = () => { camSpin = !camSpin; };

// Custom Font Upload
document.getElementById("btnUpFont").onclick = () => document.getElementById("fileFont").click();
document.getElementById("btnClrFont").onclick = () => {
  state.custom_font_b64 = "";
  document.getElementById("btnClrFont").classList.add("hidden");
  scheduleGenerate();
};
document.getElementById("fileFont").onchange = e => {
  const f = e.target.files[0];
  if (!f) return;
  const rd = new FileReader();
  rd.onload = () => {
    state.custom_font_b64 = String(rd.result).split(",")[1] || "";
    document.getElementById("btnClrFont").classList.remove("hidden");
    showToast(t("toast_font") + f.name);
    scheduleGenerate();
  };
  rd.readAsDataURL(f);
};

// Image Upload -> 140px grayscale buffer
document.getElementById("btnUpImg").onclick = () => document.getElementById("fileImg").click();
document.getElementById("fileImg").onchange = e => {
  const f = e.target.files[0];
  if (!f) return;
  const img = new Image();
  img.onload = () => {
    const maxS = 140, sc = Math.min(1, maxS / Math.max(img.width, img.height));
    const cw = Math.max(16, Math.round(img.width * sc)), ch = Math.max(16, Math.round(img.height * sc));
    const c = document.createElement("canvas"); c.width = cw; c.height = ch;
    const ctx = c.getContext("2d");
    ctx.fillStyle = "#ffffff"; ctx.fillRect(0, 0, cw, ch);
    ctx.drawImage(img, 0, 0, cw, ch);
    const id = ctx.getImageData(0, 0, cw, ch).data;
    const g = new Uint8Array(cw * ch);
    for (let i = 0; i < cw * ch; i++) g[i] = Math.round(0.299*id[i*4] + 0.587*id[i*4+1] + 0.114*id[i*4+2]);
    let bin = ""; for (let i = 0; i < g.length; i++) bin += String.fromCharCode(g[i]);
    state.img_b64 = btoa(bin); state.img_w = cw; state.img_h = ch;
    const sc2 = Math.min(1, 480 / Math.max(img.width, img.height));
    const c2 = document.createElement("canvas"); c2.width = Math.max(32, Math.round(img.width * sc2)); c2.height = Math.max(32, Math.round(img.height * sc2));
    const x2 = c2.getContext("2d"); x2.fillStyle = "#ffffff"; x2.fillRect(0, 0, c2.width, c2.height); x2.drawImage(img, 0, 0, c2.width, c2.height);
    const dUrl = c2.toDataURL("image/png");
    aiState.origImg = { b64: state.img_b64, w: cw, h: ch, dataUrl: dUrl };
    aiState.showingAi = false;
    aiState.lastPngUrl = dUrl;
    aiState.lastPrompt = f.name.replace(/\.[^.]+$/, "");
    document.getElementById("btnLibSave").classList.remove("hidden");
    syncUI();
    showToast(t("toast_img") + f.name);
    scheduleGenerate();
  };
  img.src = URL.createObjectURL(f);
};

// Export buttons
["3mf", "stl", "svg"].forEach(fmt => {
  document.getElementById("btnExp" + fmt.charAt(0).toUpperCase() + fmt.slice(1)).onclick = () => {
    sendHost({ action: "export", fmt, params: state, export_dir: state.export_dir });
  };
});

window.onHostMessage = function(raw) {
  let d = raw;
  if (typeof raw === "string") { try { d = JSON.parse(raw); } catch(e) { return; } }
  if (!d) return;
  if (d.action === "system_fonts") {
    const sel = document.getElementById("selSysFont");
    const curVal = sel.value;
    sel.innerHTML = "";
    const defOpt = document.createElement("option");
    defOpt.value = "";
    defOpt.setAttribute("data-i18n", "opt_sysfont_none");
    defOpt.textContent = t("opt_sysfont_none");
    sel.appendChild(defOpt);
    (d.fonts || []).forEach(f => {
      const o = document.createElement("option"); o.value = f.path; o.textContent = f.label; sel.appendChild(o);
    });
    if (curVal) sel.value = curVal;
  } else if (d.action === "printer_info") {
    if (d.bed_mm) {
      state.bed_mm = d.bed_mm;
      state.printer_name = d.name || "";
      updateBedBadge();
    }
  } else if (d.action === "generated" && d.result) {
    const r = d.result;
    lastResult = r;
    if (r.preview_png) document.getElementById("img2d").src = r.preview_png;
    vpMap = r.vp_map || null;
    if (r.preview_3d) upload3d(r.preview_3d);
    renderSlicingTip();
    renderStats();
  } else if (d.action === "cfg_info") {
    aiState.provider = d.ai_provider || "cloudflare";
    const provLabels = {
      cloudflare:"Cloudflare Free", ollama:"Local Ollama", gemini:"Google Gemini",
      openai:"OpenAI", pollinations:"Pollinations", huggingface:"Hugging Face"
    };
    const pb = document.getElementById("aiProvBadge");
    if (pb) pb.textContent = provLabels[aiState.provider] || aiState.provider;
    if (d.export_folder && !state.export_dir) {
      state.export_dir = d.export_folder;
      const ed = document.getElementById("inpExportDir");
      if (ed) ed.value = state.export_dir;
    }
    aiState.library = d.library || [];
    renderLibrary();
  } else if (d.action === "ai_generated") {
    document.getElementById("btnAiGen").disabled = false;
    document.getElementById("btnAiImg2Img").disabled = !(aiState.origImg && aiState.origImg.dataUrl);
    if (d.ok) {
      aiState.aiImg = { b64: d.img_b64, w: d.img_w, h: d.img_h, dataUrl: d.preview_url || "" };
      aiState.showingAi = true;
      aiState.lastPngUrl = d.preview_url || "";
      aiState.lastPrompt = d.prompt || "";
      state.img_b64 = d.img_b64; state.img_w = d.img_w; state.img_h = d.img_h;
      if (d.ai_style === "banksy") { state.mode = "photo"; state.photo_layers = 4; }
      else if (d.ai_style === "planner") { state.mode = "logo"; state.product_mode = "planner"; }
      else if (d.ai_style === "icon" || state.mode === "icon" || state.mode === "planner") { state.mode = "logo"; }
      else if (state.mode !== "logo" && state.mode !== "photo") { state.mode = "logo"; }
      document.getElementById("aiStatus").textContent = t("toast_ai_ok") + (d.provider_label || "");
      document.getElementById("btnAiToggle").classList.toggle("hidden", !aiState.origImg);
      document.getElementById("btnAiToggle").textContent = t("btn_ai_orig");
      document.getElementById("btnAiDl").classList.remove("hidden");
      document.getElementById("btnLibSave").classList.remove("hidden");
      syncUI();
      scheduleGenerate();
    } else {
      document.getElementById("aiStatus").textContent = t("toast_ai_err") + (d.error || "failed");
      showToast(t("toast_ai_err") + (d.error || "failed"));
    }
  } else if (d.action === "lib_updated") {
    if (d.ok) {
      aiState.library = d.library || [];
      renderLibrary();
      if (d.saved) showToast(t("toast_lib_saved"));
    } else {
      showToast(t("toast_err") + (d.error || "failed"));
    }
  } else if (d.action === "lib_loaded") {
    if (d.ok) {
      state.img_b64 = d.img_b64; state.img_w = d.img_w; state.img_h = d.img_h;
      aiState.origImg = { b64: d.img_b64, w: d.img_w, h: d.img_h, dataUrl: d.preview_url || "" };
      aiState.lastPngUrl = d.preview_url || "";
      aiState.lastPrompt = (d.item && d.item.name) || "Art";
      if (state.mode !== "logo" && state.mode !== "photo") state.mode = "photo";
      document.getElementById("btnAiDl").classList.remove("hidden");
      syncUI();
      scheduleGenerate();
      showToast(t("toast_lib_loaded") + aiState.lastPrompt);
    }
  } else if (d.action === "exported") {
    if (d.ok) showToast(t("toast_saved") + d.path);
    else showToast(t("toast_err") + (d.error || "failed"));
  }
};

if (window.orca && typeof window.orca.onMessage === "function") {
  window.orca.onMessage(window.onHostMessage);
}
window.__orca_on_message = window.onHostMessage;
if (window.chrome && window.chrome.webview && typeof window.chrome.webview.addEventListener === "function") {
  window.chrome.webview.addEventListener("message", ev => window.onHostMessage(ev.data));
}

document.getElementById("selLang").value = state.lang;
_setTheme(state.theme, false);
applyI18n();
renderPlanners();
syncUI();
initWebGL();
sendHost({ action: "init" });
scheduleGenerate();
</script>
</body>
</html>"""
    init_lang = "auto"
    if orca is not None and hasattr(orca, "get_language"):
        try:
            lc = str(orca.get_language() or "").lower()[:2]
            if lc in ("en", "pt", "es", "de", "fr", "zh", "ja"):
                init_lang = lc
        except Exception:
            pass
    init_theme = "auto"
    if orca is not None:
        try:
            if hasattr(orca, "get_theme"):
                th = str(orca.get_theme() or "").lower()
                if "light" in th:
                    init_theme = "light"
                elif "dark" in th:
                    init_theme = "dark"
            elif hasattr(orca, "is_dark_mode"):
                init_theme = "dark" if orca.is_dark_mode() else "light"
        except Exception:
            pass
    html = (
        html.replace("__PLUGIN_NAME__", PLUGIN_NAME)
            .replace("__PLUGIN_VERSION__", PLUGIN_VERSION)
            .replace("__ICONS_JSON__", icons_json)
            .replace("__PLANNERS_JSON__", planners_json)
            .replace("__INIT_LANG__", init_lang)
            .replace("__INIT_THEME__", init_theme)
    )
    return html


def get_html() -> str:
    return build_ui_html()


def get_ui() -> str:
    return build_ui_html()


# ---------------------------------------------------------------------------
# Native OrcaSlicer 2.5+ Plugin Bridge & Registration
# ---------------------------------------------------------------------------
_ENGINE = StencilEngine()
_DOCK_REF: Any = None


def _read_active_orca_printer() -> Optional[Dict[str, Any]]:
    if orca is None:
        return None
    try:
        name = ""
        bed = 256.0
        host = getattr(orca, "host", None)
        if host is not None and hasattr(host, "preset_bundle"):
            bundle = host.preset_bundle()
            if bundle is not None:
                try:
                    pm = bundle.full_config_value("printer_model") or bundle.full_config_value("printer_settings_id")
                    if pm:
                        name = str(pm)
                except Exception:
                    pass
                try:
                    pa = bundle.full_config_value("printable_area")
                    if isinstance(pa, (list, tuple)) and len(pa) >= 3:
                        xs, ys = [], []
                        for pt in pa:
                            s = str(pt).replace(",", "x").split("x")
                            if len(s) >= 2:
                                xs.append(float(s[0]))
                                ys.append(float(s[1]))
                        if xs and ys:
                            bed = min(max(xs) - min(xs), max(ys) - min(ys))
                except Exception:
                    pass
        if not name and hasattr(orca, "get_printer_name"):
            name = str(orca.get_printer_name() or "")
        if hasattr(orca, "get_bed_size"):
            bs = orca.get_bed_size()
            if bs and len(bs) >= 2:
                bed = float(min(bs[0], bs[1]))
        return {"name": name, "bed_mm": int(round(max(100.0, bed)))}
    except Exception:
        return None


def _save_export_file(filename: str, b64_data: str, custom_dir: str = "") -> str:
    raw = base64.b64decode(b64_data)
    out_dir = str(custom_dir or "").strip()
    if not out_dir:
        out_dir = os.path.join(os.path.expanduser("~"), "Documents", "OrcaSlicer_Exports")
    os.makedirs(out_dir, exist_ok=True)
    path = os.path.join(out_dir, filename)
    with open(path, "wb") as f:
        f.write(raw)
    return path


def _dispatch_message(raw: Any, post_fn: Any) -> Dict[str, Any]:
    try:
        req = json.loads(raw) if isinstance(raw, str) else dict(raw or {})
    except Exception:
        return {"ok": False, "error": "invalid_json"}
    act = str(req.get("action") or "")
    if act == "init":
        pinfo = _read_active_orca_printer()
        if pinfo:
            post_fn(json.dumps({"action": "printer_info", **pinfo}))
        fonts = _list_system_fonts()
        post_fn(json.dumps({"action": "system_fonts", "fonts": fonts}))
        cfg = _CONFIG_STORE.load()
        post_fn(json.dumps({
            "action": "cfg_info",
            "ai_provider": cfg.get("ai_provider", "cloudflare"),
            "export_folder": cfg.get("export_folder", ""),
            "theme": cfg.get("theme", "auto"),
            "lang": cfg.get("lang", "auto"),
            "library": _ART_LIB.list_items(),
        }))
        return {"ok": True}
    if act == "ai_generate":
        prompt = str(req.get("prompt") or "").strip()
        ai_style = str(req.get("ai_style") or "stencil").strip()
        src_b64 = str(req.get("source_png_b64") or "").strip()
        def _worker() -> None:
            try:
                raw_bytes, prov_lbl = _generate_ai_stencil_image(prompt, ai_style=ai_style, source_png_b64=src_b64)
                gb64, gw, gh, data_url = _png_bytes_to_gray_payload(raw_bytes)
                post_fn(json.dumps({
                    "action": "ai_generated",
                    "ok": True,
                    "img_b64": gb64,
                    "img_w": gw,
                    "img_h": gh,
                    "preview_url": data_url,
                    "provider_label": prov_lbl,
                    "ai_style": ai_style,
                    "prompt": prompt,
                }))
            except Exception as ex:
                post_fn(json.dumps({"action": "ai_generated", "ok": False, "error": str(ex)}))
        threading.Thread(target=_worker, daemon=True).start()
        return {"ok": True}
    if act == "lib_save":
        try:
            entry, items = _ART_LIB.save_item(
                str(req.get("name") or "Saved Art"),
                str(req.get("png_b64") or ""),
                style=str(req.get("style") or "stencil"),
            )
            post_fn(json.dumps({"action": "lib_updated", "ok": True, "saved": entry, "library": items}))
        except Exception as ex:
            post_fn(json.dumps({"action": "lib_updated", "ok": False, "error": str(ex)}))
        return {"ok": True}
    if act == "lib_load":
        loaded = _ART_LIB.load_item(str(req.get("id") or ""))
        if loaded:
            it, raw_bytes = loaded
            gb64, gw, gh, data_url = _png_bytes_to_gray_payload(raw_bytes)
            post_fn(json.dumps({
                "action": "lib_loaded",
                "ok": True,
                "item": it,
                "img_b64": gb64,
                "img_w": gw,
                "img_h": gh,
                "preview_url": data_url,
            }))
        else:
            post_fn(json.dumps({"action": "lib_loaded", "ok": False, "error": "Not found"}))
        return {"ok": True}
    if act == "lib_delete":
        items = _ART_LIB.delete_item(str(req.get("id") or ""))
        post_fn(json.dumps({"action": "lib_updated", "ok": True, "library": items}))
        return {"ok": True}
    if act == "generate":
        res = _ENGINE.generate(req.get("params") or {}, for_export=False)
        post_fn(json.dumps({"action": "generated", "result": res}))
        return {"ok": True}
    if act == "export":
        fmt = str(req.get("fmt") or "3mf").lower()
        res = _ENGINE.generate(req.get("params") or {}, for_export=True)
        base_fn = str(res.get("filename") or "orca_stencil.3mf")
        if fmt == "stl":
            fn, key = os.path.splitext(base_fn)[0] + ".stl", "b64_stl"
        elif fmt == "svg":
            fn, key = os.path.splitext(base_fn)[0] + ".svg", "b64_svg"
        else:
            fn, key = base_fn, "b64_3mf"
        try:
            saved = _save_export_file(fn, res[key], str(req.get("export_dir") or ""))
            post_fn(json.dumps({"action": "exported", "ok": True, "path": saved}))
        except Exception as ex:
            post_fn(json.dumps({"action": "exported", "ok": False, "error": str(ex)}))
        return {"ok": True}
    return {"ok": False, "error": f"unknown_action:{act}"}


def _open_or_show_dock() -> Any:
    global _DOCK_REF
    if orca is None:
        return None
    if _DOCK_REF is not None:
        try:
            _DOCK_REF.show()
            return _DOCK_REF
        except Exception:
            _DOCK_REF = None

    def _post(msg: str) -> None:
        try:
            if _DOCK_REF is not None:
                if hasattr(_DOCK_REF, "post"):
                    _DOCK_REF.post(msg)
                elif hasattr(_DOCK_REF, "post_message"):
                    _DOCK_REF.post_message(msg)
                elif hasattr(_DOCK_REF, "eval_js"):
                    _DOCK_REF.eval_js(f"window.onHostMessage({json.dumps(msg)})")
        except Exception:
            pass

    def _on_msg(raw: Any) -> None:
        _dispatch_message(raw, _post)

    def _on_close() -> None:
        global _DOCK_REF
        _DOCK_REF = None

    ui = getattr(orca, "ui", None)
    if ui is not None and hasattr(ui, "create_dock_panel"):
        _DOCK_REF = ui.create_dock_panel(
            html=build_ui_html(),
            title=f"{PLUGIN_NAME} v{PLUGIN_VERSION}",
            width=1060,
            height=720,
            on_message=_on_msg,
            on_close=_on_close,
            dock="right",
        )
    elif hasattr(orca, "create_webview_dock"):
        _DOCK_REF = orca.create_webview_dock(
            title=f"{PLUGIN_NAME} v{PLUGIN_VERSION}",
            html=build_ui_html(),
            on_message=_on_msg,
            on_close=_on_close,
        )
    return _DOCK_REF


def _close_dock() -> None:
    global _DOCK_REF
    if _DOCK_REF is not None:
        try:
            _DOCK_REF.close()
        except Exception:
            pass
        _DOCK_REF = None


_ScriptBase = getattr(getattr(orca, "script", None), "ScriptPluginCapabilityBase", object) if orca is not None else object
_PagesBase = getattr(getattr(orca, "pages", None), "PagesPluginCapabilityBase", object) if orca is not None else object
_PluginBase = getattr(orca, "base", object) if orca is not None else object


class StencilPageCapability(_PagesBase):
    def on_load(self) -> None:
        _CONFIG_STORE.bind_cap(self)

    def get_name(self) -> str:
        return PLUGIN_NAME

    def has_config_ui(self) -> bool:
        return True

    def get_default_config(self) -> Dict[str, Any]:
        return dict(_DEFAULT_CFG)

    def get_config_ui(self) -> str:
        _CONFIG_STORE.bind_cap(self)
        return _render_config_html(self)

    def get_ui(self) -> str:
        _CONFIG_STORE.bind_cap(self)
        return build_ui_html()

    def get_html(self) -> str:
        return self.get_ui()

    def on_message(self, raw: Any) -> None:
        _CONFIG_STORE.bind_cap(self)
        def _post(msg: str) -> None:
            try:
                if hasattr(self, "post_message"):
                    self.post_message(msg)
                elif hasattr(self, "eval_js"):
                    self.eval_js(f"window.onHostMessage({json.dumps(msg)})")
            except Exception:
                pass
        _dispatch_message(raw, _post)


class StencilScriptCapability(_ScriptBase):
    def on_load(self) -> None:
        _CONFIG_STORE.bind_cap(self)

    def get_name(self) -> str:
        return PLUGIN_NAME

    def has_config_ui(self) -> bool:
        return True

    def get_default_config(self) -> Dict[str, Any]:
        return dict(_DEFAULT_CFG)

    def get_config_ui(self) -> str:
        _CONFIG_STORE.bind_cap(self)
        return _render_config_html(self)

    def on_unload(self) -> None:
        _close_dock()

    def execute(self) -> Any:
        _CONFIG_STORE.bind_cap(self)
        _open_or_show_dock()
        if orca is not None and hasattr(orca, "ExecutionResult"):
            return orca.ExecutionResult.success(f"{PLUGIN_NAME} v{PLUGIN_VERSION} ready.")
        return True


if orca is not None and hasattr(orca, "plugin"):
    @orca.plugin
    class OrcaStencilStudioPlugin(_PluginBase):
        def register_capabilities(self) -> None:
            _declare_plugin_permissions()
            orca.register_capability(StencilScriptCapability)
            orca.register_capability(StencilPageCapability)


if __name__ == "__main__":
    _run_self_tests()