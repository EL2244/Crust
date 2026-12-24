"""A small SVG kit. Each figure is drawn twice, for light and for dark pages, and written as NAME.png and NAME-dark.png."""
import html, io, re, shutil
from pathlib import Path
from PIL import Image
from playwright.sync_api import sync_playwright

THEMES = {
    "": dict(page="#ffffff", ink="#1b1f23", sub="#555e68", faint="#6e7781", line="#c5cbd3", rule="#e1e5ea", wash="#eef1f4", grey="#aab3bf",
             orange="#E69F00", blue="#0072B2", green="#009E73", red="#B3282D", onfill="#ffffff",
             orangeT="#A86400", blueT="#0072B2", greenT="#007F5C", redT="#B3282D", orangeW="#fdf0d5", blueW="#e3f0f9", greenW="#dff3ec", redW="#f8dfdf"),
    "-dark": dict(page="#0d1117", ink="#e6edf3", sub="#a5afbb", faint="#8b949e", line="#4a525c", rule="#2d333b", wash="#1c232c", grey="#626c78",
                  orange="#E69F00", blue="#56B4E9", green="#14a882", red="#f47067", onfill="#0d1117",
                  orangeT="#f0b429", blueT="#6cc0ef", greenT="#3fcfa5", redT="#ff8a80", orangeW="#3a2c0c", blueW="#12303f", greenW="#0e3329", redW="#43201f"),
}
SANS, SERIF = "Inter, Helvetica, Arial, sans-serif", "'Source Serif 4', 'DejaVu Serif', serif"
esc = lambda s: html.escape(str(s), quote=False)


def spans(t, size, colour):
    """Mathematics: letters in italics, digits and signs upright; _x or _{..} lowers, ^x or ^{..} raises, "words" stay upright."""
    out = []
    for m in re.finditer(r'([_^])(?:\{([^}]*)\}|(.))|"([^"]*)"|([^_^"]+)', t):
        shift, small = {"_": .22 * size, "^": -.36 * size}.get(m[1], 0), .74 * size if m[1] else size
        if m[4] is not None:
            out.append((f'font-family="{SANS}" font-size="{.88 * size:.1f}"', m[4], 0))
            continue
        for r in re.finditer(r"([A-Za-zα-ωℓ]+)|([^A-Za-zα-ωℓ]+)", m[2] or m[3] or m[5]):
            out.append((f'font-family="{SERIF}" font-size="{small:.1f}"' + (' font-style="italic"' if r[1] else ""), r[0], shift))
    return [(a + f' fill="{colour}"', v, dy) for a, v, dy in out]


class Figure:
    def __init__(s, theme, h, w=540):
        s.c, s.w, s.h, s.parts, s.heads = THEMES[theme], w, h, [], set()

    def col(s, c): return s.c.get(c, c)

    def text(s, x, y, t, size=15.5, c="ink", bold=False, anchor="start", lh=1.32):
        """Words, with mathematics between dollar signs, in which [colour|..] colours a part; returns the last baseline."""
        for line in str(t).split("\n"):
            runs = []
            for i, g in enumerate(line.split("$")):
                if i % 2 == 0: runs += [(f'font-family="{SANS}" font-size="{size}" fill="{s.col(c)}"', g, 0)] * bool(g)
                else:
                    for m in re.finditer(r"\[(\w+)\|([^]]*)\]|([^[]+)", g): runs += spans(m[2] or m[3], 1.08 * size, s.col(m[1] or c))
            body, at = "", 0
            for a, v, dy in runs:
                body += f'<tspan dy="{dy - at:.2f}" {a}>{esc(v)}</tspan>'; at = dy
            s.parts.append(f'<text xml:space="preserve" x="{x:.1f}" y="{y:.1f}" font-weight="{600 if bold else 400}" text-anchor="{anchor}">{body}</text>')
            last, y = y, y + lh * size
        return last

    def title(s, t, sub=None):
        y = s.text(24, 36, t, size=21, bold=True, lh=1.24)
        return s.text(24, y + 25, sub, c="sub") if sub else y

    def path(s, d, c="sub", w=1.3, fill="none", dash=None, arrow=False, op=1):
        if arrow: s.heads.add(s.col(c))
        s.parts.append(f'<path d="{d}" fill="{s.col(fill)}" fill-opacity="{op}" stroke="{s.col(c)}" stroke-width="{w}" stroke-linecap="round" stroke-linejoin="round"'
                       + (f' stroke-dasharray="{dash}"' if dash else "") + (f' marker-end="url(#h{s.col(c)[1:]})"' if arrow else "") + "/>")

    def poly(s, pts, closed=False, **k): s.path("M" + " L".join(f"{x:.2f},{y:.2f}" for x, y in pts) + " Z" * closed, **k)
    def line(s, x1, y1, x2, y2, c="rule", w=1, **k): s.poly([(x1, y1), (x2, y2)], c=c, w=w, **k)
    def rule(s, y): s.line(24, y, s.w - 24, y)

    def rect(s, x, y, w, h, fill="none", c="none", sw=1, r=0, dash=None):
        s.parts.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.2f}" height="{h:.2f}" rx="{r}" fill="{s.col(fill)}" stroke="{s.col(c)}" stroke-width="{sw}"'
                       + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")

    def circle(s, x, y, r, fill="none", c="none", sw=1):
        s.parts.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r:.2f}" fill="{s.col(fill)}" stroke="{s.col(c)}" stroke-width="{sw}"/>')

    def svg(s):
        heads = "".join(f'<marker id="h{c[1:]}" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="8" markerHeight="8" markerUnits="userSpaceOnUse" orient="auto">'
                        f'<path d="M0,0 L10,5 L0,10 z" fill="{c}"/></marker>' for c in sorted(s.heads))
        return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {s.w} {s.h}" width="{s.w}" height="{s.h}"><defs>{heads}</defs>{"".join(s.parts)}</svg>'


BOXES = """() => [...document.querySelectorAll('text')].map(t => { const b = t.getBoundingClientRect();
  return [t.textContent, b.left, b.top + .22 * b.height, b.right, b.bottom - .22 * b.height] })"""


def render(figures):
    """Writes both forms of each figure, and reports labels that overlap or leave the margins."""
    with sync_playwright() as p:
        browser = p.chromium.launch(executable_path=shutil.which("chrome-headless-shell"), args=["--no-sandbox"])
        for name, draw in figures.items():
            for theme in THEMES:
                f = draw(theme)
                page = browser.new_context(viewport={"width": f.w, "height": f.h}, device_scale_factor=2).new_page()
                page.set_content(f'<body style="margin:0;background:{f.c["page"]}">{f.svg()}</body>')
                Image.open(io.BytesIO(page.screenshot())).convert("RGB").quantize(128, dither=Image.Dither.NONE).save(Path(__file__).with_name(name + theme + ".png"), optimize=True)
            boxes = page.evaluate(BOXES)
            for i, (t, x0, y0, x1, y1) in enumerate(boxes):
                if x0 < 14 or x1 > f.w - 14 or y1 > f.h - 4: print(f"{name}: outside the margins: {t}")
                for u, a0, b0, a1, b1 in boxes[i + 1:]:
                    if min(x1, a1) - max(x0, a0) > .5 and min(y1, b1) - max(y0, b0) > .5: print(f"{name}: overlap: {t} | {u}")
        browser.close()
