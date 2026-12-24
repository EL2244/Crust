"""A small SVG kit: words in Inter, mathematics in Source Serif 4, a light and a dark palette."""

import html
import io
import re
from types import SimpleNamespace

import numpy as np
from PIL import Image
from playwright.sync_api import sync_playwright

WIDTH = 560
SANS, SERIF = "Inter, Helvetica, Arial, sans-serif", "'Source Serif 4', Georgia, serif"

# One meaning for each colour: secret, public, message, key. The rest is neutral.
LIGHT = SimpleNamespace(
    page="#ffffff", ink="#1b1f23", sub="#57606a", line="#9aa3ad", rule="#d8dee4", wash="#f3f5f7",
    secret="#b3282d", public="#0069a8", message="#a8487f", key="#9a6200",
    secret_wash="#f9e0e0", public_wash="#d9eaf6", message_wash="#f8e8f1", key_wash="#fdefd0", key_fill="#e69f00",
)
DARK = SimpleNamespace(
    page="#0d1117", ink="#e6edf3", sub="#9ba5b0", line="#6e7681", rule="#30363d", wash="#161b22",
    secret="#ff7b72", public="#58a6ff", message="#e59ccb", key="#e8bd4f",
    secret_wash="#3b1a1c", public_wash="#14304d", message_wash="#2e1c2a", key_wash="#3a2f12", key_fill="#e3b341",
)


class Figure:
    def __init__(self, palette):
        self.c, self.parts, self.heads, self.height = palette, [], set(), 0

    def colour(self, name):
        return getattr(self.c, name, name)

    def runs(self, text, size, fill, math=False, shift=0.0):
        """Splits text into styled runs. $..$ is mathematics, with _ and ^; {name|..} is coloured."""
        out, plain, i = [], "", 0

        def flush():
            nonlocal plain
            if not math:
                out.extend([(plain, SANS, "normal", size, shift, fill)] if plain else [])
            else:
                for word, letters, rest in re.findall(r'"([^"]*)"|([A-Za-zα-ω]+)|([^"A-Za-zα-ω]+)', plain):
                    out.append((word or letters or rest, SERIF, "italic" if letters else "normal", size * 1.08, shift, fill))
            plain = ""

        def group(start):
            depth, j = 1, start + 1
            while depth:
                depth += (text[j] == "{") - (text[j] == "}")
                j += 1
            return text[start + 1 : j - 1], j

        while i < len(text):
            ch = text[i]
            if ch == "$":
                flush()
                math, i = not math, i + 1
            elif ch == "{":
                flush()
                inner, i = group(i)
                name, body = inner.split("|", 1)
                out += self.runs(body, size, self.colour(name), math, shift)
            elif math and ch in "_^":
                flush()
                inner, i = group(i + 1) if text[i + 1] == "{" else (text[i + 1], i + 2)
                out += self.runs(inner, size * 0.78, fill, True, shift + size * (0.24 if ch == "_" else -0.38))
            else:
                plain, i = plain + ch, i + 1
        flush()
        return out

    def text(self, x, y, text, size=15, fill="ink", bold=False, anchor="start", leading=1.3, halo=None):
        """Writes one or more lines and returns the baseline of the last."""
        for n, line in enumerate(text.split("\n")):
            spans, last = "", 0.0
            for s, family, style, fs, shift, colour in self.runs(line, size, self.colour(fill)):
                spans += (f'<tspan dy="{shift - last:.2f}" font-family="{family}" font-style="{style}" '
                          f'font-size="{fs:.2f}" fill="{colour}">{html.escape(s)}</tspan>')
                last = shift
            ring = f' paint-order="stroke" stroke="{self.colour(halo)}" stroke-width="5" stroke-linejoin="round"' if halo else ""
            self.parts.append(f'<text xml:space="preserve" x="{x:.2f}" y="{y + n * size * leading:.2f}" '
                              f'font-weight="{600 if bold else 400}" text-anchor="{anchor}"{ring}>{spans}</text>')
        return y + n * size * leading

    def title(self, title, sub):
        y = self.text(24, 38, title, size=21, bold=True, leading=1.22)
        return self.text(24, y + 25, sub, size=15, fill="sub")

    def path(self, d, stroke="line", width=1.3, fill="none", dash=None, arrow=False):
        stroke = self.colour(stroke)
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        if arrow:
            self.heads.add(stroke)
            extra += f' marker-end="url(#a{stroke[1:]})"'
        self.parts.append(f'<path d="{d}" fill="{self.colour(fill)}" stroke="{stroke}" stroke-width="{width}" '
                          f'stroke-linecap="round" stroke-linejoin="round"{extra}/>')

    def line(self, x1, y1, x2, y2, **style):
        self.path(f"M{x1:.2f},{y1:.2f} L{x2:.2f},{y2:.2f}", **style)

    def poly(self, points, **style):
        self.path("M" + " L".join(f"{x:.2f},{y:.2f}" for x, y in points), **style)

    def rect(self, x, y, w, h, fill="none", stroke="none", width=1.3, r=0, dash=None):
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="{r}" fill="{self.colour(fill)}" '
                          f'stroke="{self.colour(stroke)}" stroke-width="{width}"{extra}/>')

    def circle(self, x, y, r, fill="none", stroke="none", width=1.3, dash=None):
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        self.parts.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{self.colour(fill)}" '
                          f'stroke="{self.colour(stroke)}" stroke-width="{width}"{extra}/>')

    def box(self, x, y, w, h, text, fill="page", stroke="line", ink="ink", size=15, r=6, bold=False, dash=None, width=1.3):
        """A rounded box with centred text."""
        self.rect(x, y, w, h, fill=fill, stroke=stroke, r=r, dash=dash, width=width)
        lines = text.count("\n") + 1
        self.text(x + w / 2, y + h / 2 + size * 0.35 - (lines - 1) * size * 0.62, text, size=size, fill=ink,
                  anchor="middle", leading=1.24, bold=bold)

    def brace(self, x1, x2, y, stroke="line"):
        """A square bracket under a stretch."""
        self.path(f"M{x1:.2f},{y:.2f} v6 H{x2:.2f} v-6", stroke=stroke)

    def svg(self):
        heads = "".join(f'<marker id="a{c[1:]}" viewBox="0 0 10 10" refX="8.5" refY="5" markerWidth="8" markerHeight="8" '
                        f'markerUnits="userSpaceOnUse" orient="auto"><path d="M0,0.5 L10,5 L0,9.5 z" fill="{c}"/></marker>'
                        for c in sorted(self.heads))
        return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {WIDTH} {self.height}" width="{WIDTH}" height="{self.height}">'
                f'<defs>{heads}</defs><rect width="{WIDTH}" height="{self.height}" fill="{self.c.page}"/>{"".join(self.parts)}</svg>')


BOXES = """() => [...document.querySelectorAll('text')].map(t => ({
  text: t.textContent, halo: t.hasAttribute('paint-order'),
  size: Math.max(...[...t.children].map(s => parseFloat(s.getAttribute('font-size')))),
  boxes: [...t.children].filter(s => s.textContent.trim()).map(s => {
    const r = document.createRange(); r.selectNodeContents(s); const b = r.getBoundingClientRect();
    return [b.left, b.top + b.height * .22, b.right, b.bottom - b.height * .22]; })}))"""


def faults(labels, bare, height):
    """Labels that are small, leave the margins, lie on a stroke or overlap."""
    for n, a in enumerate(labels):
        if a["size"] < 14:
            yield f"small: {a['text']}"
        for x1, y1, x2, y2 in a["boxes"]:
            if x1 < 16 or x2 > WIDTH - 16 or y2 > height - 6:
                yield f"outside: {a['text']}"
            under = bare[int(2 * y1) : int(2 * y2) + 1, int(2 * x1) : int(2 * x2) + 1]
            if under.size and under.max() - under.min() > 40 and not a["halo"]:
                yield f"on a stroke: {a['text']}"
            for b in labels[n + 1 :]:
                if any(min(x2, u2) - max(x1, u1) > 0.5 and min(y2, v2) - max(y1, v1) > 0.5 for u1, v1, u2, v2 in b["boxes"]):
                    yield f"overlap: {a['text']} | {b['text']}"


def render(drawings, folder):
    """Writes NAME.png and NAME-dark.png for each drawing, at twice the size, and prints layout faults."""
    with sync_playwright() as p:
        browser = p.chromium.launch(args=["--no-sandbox"])
        for draw in drawings:
            for palette, suffix in ((LIGHT, ""), (DARK, "-dark")):
                figure = Figure(palette)
                draw(figure)
                page = browser.new_context(viewport={"width": WIDTH, "height": figure.height}, device_scale_factor=2).new_page()
                page.set_content(f'<body style="margin:0;background:{palette.page};line-height:0">{figure.svg()}</body>')
                shot = lambda: Image.open(io.BytesIO(page.screenshot())).convert("RGB")
                name = draw.__name__ + suffix + ".png"
                shot().quantize(256, dither=Image.Dither.NONE).save(folder / name, optimize=True)
                labels = page.evaluate(BOXES)
                page.add_style_tag(content="text { visibility: hidden }")
                found = sorted(set(faults(labels, np.array(shot().convert("L")).astype(int), figure.height)))
                print(name, *found, sep="\n  ")
                page.close()
        browser.close()
