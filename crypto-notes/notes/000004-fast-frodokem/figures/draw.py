#!/usr/bin/env python3
"""Draws the figures beside this file, each for a light and a dark page. README.md says what it needs."""
import math
import pathlib
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Polygon, Rectangle
from PIL import Image

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "bench"))
from data import CPUS, kcycles, us

plt.rcParams.update({"font.family": ["Inter", "DejaVu Sans"]})
LIGHT = dict(
    page="#ffffff", ink="#1b1f23", sub="#555e68", rule="#c5cbd3", faint="#e6eaee", blank="#e6eaee", grey="#aab3bf",
    blue="#0072B2", orange="#E69F00", green="#009E73", sky="#56B4E9", plum="#6b4c8a",
    blue_text="#0072B2", orange_text="#A86400", green_text="#007F5C", plum_text="#6b4c8a",
    orange_wash="#fdf0d5", on_dark="#ffffff", on_light="#1b1f23",
)
DARK = dict(
    page="#0d1117", ink="#e6edf3", sub="#9aa4af", rule="#434c57", faint="#232a33", blank="#323b46", grey="#6b7682",
    blue="#2f8fd8", orange="#E69F00", green="#12a87d", sky="#7cc4ee", plum="#a583cc",
    blue_text="#6cb6f0", orange_text="#f0b63c", green_text="#45cfa2", plum_text="#c3a6e3",
    orange_wash="#3a2c0c", on_dark="#ffffff", on_light="#0d1117",
)


class Page:
    """A drawing in pixels, with y running down."""

    def __init__(self, c, height, title, subtitle, width=560):
        self.c = c
        self.fig = plt.figure(figsize=(width / 100, height / 100), facecolor=c["page"])
        self.a = self.fig.add_axes((0, 0, 1, 1), xlim=(0, width), ylim=(height, 0))
        self.a.axis("off")
        y = 40
        for line in title.split("\n"):
            self.text(24, y, line, 21, bold=True)
            y += 27
        for line in subtitle.split("\n"):
            self.text(24, y - 3, line, 15, "sub")
            y += 20

    def text(self, x, y, s, size=15, colour="ink", bold=False, ha="left", va="baseline", **k):
        return self.a.text(x, y, s, fontsize=0.72 * size, color=self.c[colour], ha=ha, va=va,
                           fontweight="semibold" if bold else "normal", **k)

    def runs(self, x, y, parts, size=15, bold=False):
        """Pieces of text in several colours, one after another."""
        for s, colour in parts:
            t = self.text(x, y, s, size, colour, bold)
            box = t.get_window_extent(self.fig.canvas.get_renderer())
            x += box.width * 100 / self.fig.dpi
        return x

    def rect(self, x, y, w, h, fill=None, edge=None, lw=1.0, dash=None, z=1):
        self.a.add_patch(Rectangle((x, y), w, h, fc=self.c[fill] if fill else "none", zorder=z,
                                   ec=self.c[edge] if edge else "none", lw=0.72 * lw, ls=dash or "-"))

    def poly(self, points, fill, z=1):
        self.a.add_patch(Polygon(points, fc=self.c[fill], ec="none", zorder=z))

    def line(self, points, colour="rule", lw=1.0, dash=None, z=1):
        self.a.plot(*zip(*points), color=self.c[colour], lw=0.72 * lw, ls=dash or "-", zorder=z,
                    solid_capstyle="butt")

    def arrow(self, p, q, colour="sub", lw=1.4, bend=0.0, z=3):
        self.a.add_patch(FancyArrowPatch(p, q, arrowstyle="-|>,head_length=5,head_width=2.6", color=self.c[colour],
                                         lw=0.72 * lw, connectionstyle=f"arc3,rad={bend}", shrinkA=0, shrinkB=0, zorder=z))

    def save(self, name):
        name += "-dark" * (self.c is DARK)
        path = HERE / f"{name}.png"
        self.fig.savefig(path, dpi=200, facecolor=self.c["page"])
        plt.close(self.fig)
        Image.open(path).convert("RGB").quantize(256, dither=Image.Dither.NONE).save(path, optimize=True)


def block(c):
    """The product S'A, with S' at the left, A above and the result where they meet."""
    p = Page(c, 566, "One step of the fused product S′·A",
             "Drawn at n = 32. At n = 976, A has 122 strips\nof 976 blocks each.")
    n, u, i, j = 32, 7.5, 19, 16
    ax, ay = 296, 166
    sx, sy = 24, ay + n * u + 36

    def grid(x0, y0, rows, columns, every):
        for r in range(rows + 1):
            edge = r in (0, rows)
            p.line([(x0, y0 + r * u), (x0 + columns * u, y0 + r * u)], "rule" if edge else "faint", 1 if edge else 0.7)
        for s in range(0, columns + 1, every):
            edge = s in (0, columns)
            p.line([(x0 + s * u, y0), (x0 + s * u, y0 + rows * u)], "rule" if edge else "faint", 1 if edge else 0.7)

    p.rect(ax + j * u, ay, 8 * u, n * u, "orange_wash")
    grid(ax, ay, n, n, 8)
    for t in range(8):
        p.rect(ax + (j + t) * u, ay + i * u, u, u, "plum", "page", 0.8, z=3)
    p.text(ax, ay - 10, "A, n × n", 15, bold=True)
    p.text(ax + n * u, ay - 10, "columns j to j + 7", 15, "orange_text", True, "right")
    p.arrow((ax + (j + 4) * u, ay + 10), (ax + (j + 4) * u, ay + i * u - 5), "orange_text")
    p.arrow((ax + (j + 4) * u, ay + (i + 1) * u + 5), (ax + (j + 4) * u, sy - 4), "plum")
    p.text(ax + (j + 8) * u + 7, ay + i * u + 9, "row i", 15, "blue_text", True, zorder=4,
           bbox=dict(fc=c["page"], ec="none", pad=1.2))
    for x0, name in ((sx, "S′, 8 × n"), (ax, "S′·A, 8 × n")):
        grid(x0, sy, 8, n, 1)
        p.text(x0, sy - 10, name, 15, bold=True)
    for k in range(8):
        p.rect(sx + i * u, sy + k * u, u, u, "blue", "page", 0.8, z=3)
        p.rect(ax + j * u, sy + k * u, 8 * u, u, "green", "page", 1.2, z=3)
    p.text(sx + (i + 0.5) * u, sy - 10, "column i", 15, "blue_text", True, "center")
    p.arrow((sx + (i + 1) * u + 5, sy + 4 * u), (ax + j * u - 5, sy + 4 * u), "blue_text")
    below = dict(va="top", linespacing=1.35)
    p.text(sx, sy + 8 * u + 12, "Each entry of column i\nmultiplies the whole block.", 15, "blue_text", **below)
    p.text(ax + n * u, sy + 8 * u + 12, "Eight rows of sums stay in eight\nregisters until the strip ends.", 15,
           "green_text", ha="right", **below)
    bx, by, b = 24, ay + 2, 14.5
    for t in range(16):
        p.rect(bx + t * b, by, b, 20, "blue" if t < 2 else "orange" if t < 4 else "blank", "page", 1.2)
    p.text(bx, by - 12, "16 bytes in", 15, bold=True)
    p.text(bx + b, by + 38, "i", 15, "blue_text", True, "center")
    p.text(bx + 3 * b, by + 38, "j", 15, "orange_text", True, "center")
    p.text(bx + 10 * b, by + 38, "zeros", 15, "sub", ha="center")
    y = ay + (i + 0.5) * u - 10
    p.arrow((bx + 5.6 * b, by + 50), (bx + 5.6 * b, y - 8))
    p.text(bx + 6.4 * b, by + 82, "AES-128 under", 15)
    p.text(bx + 6.4 * b, by + 102, "the key seedA", 15)
    for t in range(8):
        p.rect(bx + 2 * t * b, y, 2 * b, 20, "plum", "page", 1.2)
    p.text(bx, y + 40, "a block: eight entries of 16 bits", 15, "plum_text", True)
    p.arrow((bx + 16 * b + 5, y + 10), (ax + j * u - 4, y + 10), "plum")
    p.save("block")


def two_rounds(c):
    """Which of i and j each byte of the AES state depends on. A state is 4 columns of 4 bytes."""
    shift = lambda s: [[s[(col + r) % 4][r] for r in range(4)] for col in range(4)]
    mix = lambda s: [[set().union(*column)] * 4 for column in s]
    start = [[{"i"}, {"i"}, {"j"}, {"j"}]] + [[set()] * 4] * 3
    states = [
        ("The input", "i, j and zeros", start),
        ("Round 1", "S-boxes, ShiftRows", shift(start)),
        ("Round 1", "MixColumns", mix(shift(start))),
        ("Round 2", "S-boxes, ShiftRows", shift(mix(shift(start)))),
        ("Round 2", "MixColumns", mix(shift(mix(shift(start))))),
        ("Round 3", "S-boxes", None),
    ]
    notes = ["four bytes vary", "one to each column", "one index a column",
             "one index a byte", "F(i) ⊕ G(j)", "no longer a sum"]
    p = Page(c, 626, "Dependence of the AES state on i and j\nover the first rounds",
             "The 16 bytes of the AES state, coloured by what they depend on.\nRound keys add constants and change no colour.")
    u, gap, x00 = 33, 58, 24
    for k, (title, step, s) in enumerate(states):
        x0, y0 = x00 + (k % 3) * (4 * u + gap), 186 + (k // 3) * 226
        p.text(x0, y0 - 29, title, 15, bold=True)
        p.text(x0, y0 - 10, step, 15, "sub")
        for col in range(4):
            for r in range(4):
                x, y = x0 + col * u, y0 + r * u
                d = s[col][r] if s else None
                if d is None:
                    p.rect(x, y, u, u, "plum")
                elif len(d) == 2:
                    p.poly([(x, y), (x + u, y), (x, y + u)], "blue")
                    p.poly([(x + u, y), (x + u, y + u), (x, y + u)], "orange")
                else:
                    p.rect(x, y, u, u, {"i": "blue", "j": "orange"}.get(next(iter(d), ""), "blank"))
                p.rect(x, y, u, u, None, "page", 2, z=2)
        if k == 4:
            p.text(x0 + 2 * u, y0 + 4 * u + 20.5, "⊕", 12, ha="center")
            p.text(x0 + 2 * u - 11, y0 + 4 * u + 21, "F(i)", 15, "blue_text", True, "right")
            p.text(x0 + 2 * u + 11, y0 + 4 * u + 21, "G(j)", 15, "orange_text", True)
        else:
            p.text(x0 + 2 * u, y0 + 4 * u + 21, notes[k], 15, "sub", ha="center")
        if k % 3:
            p.arrow((x0 - gap + 12, y0 + 2 * u), (x0 - 12, y0 + 2 * u))
    y = 604
    for x, fill, label in ((24, "blue", "row i"), (104, "orange", "column j"), (212, "blank", "the key only")):
        p.rect(x, y - 12, 14, 14, fill)
        p.text(x + 20, y, label, 15, "sub")
    p.poly([(336, y - 12), (350, y - 12), (336, y + 2)], "blue")
    p.poly([(350, y - 12), (350, y + 2), (336, y + 2)], "orange")
    p.text(356, y, "a sum", 15, "sub")
    p.rect(424, y - 12, 14, 14, "plum")
    p.text(444, y, "both, mixed", 15, "sub")
    p.save("two-rounds")


# Instructions: r an AES round, m a multiply-add, a an addition, x logic or a shuffle. A port is the kinds that it runs.
PORTS = {"zen5": ["rmax", "rmax", "ax", "ax"], "granite-rapids": ["rmax", "max"]}
RUNS = {"rmax": "AES, ×, +", "max": "×, +", "ax": "+"}
FILL = dict(r="blue", m="orange", a="green", x="grey")
KINDS = dict(r="AES round", m="multiply-add", a="addition", x="logic, shuffle")


def pour(core, ops):
    """The kinds with the fewest ports first, in halves, each half to its least loaded port."""
    rows = [[] for _ in PORTS[core]]
    for o in sorted(ops, key=lambda o: sum(o in q for q in PORTS[core])):
        able = [r for r, q in zip(rows, PORTS[core]) if o in q]
        for _ in range(2):
            min(able[::-1], key=len).append(o)
    return [sorted(row, key="rmax".index) for row in rows]


def port_rows(p, x0, y, cw, rows, cycles, rh=20):
    """Rows of half cells, where a blank is idle time."""
    for row in rows:
        row, at = row + [" "] * round(2 * cycles - len(row)), 0
        while at < len(row):
            run = next((k for k in range(at, len(row)) if row[k] != row[at]), len(row)) - at
            if row[at] == " ":
                p.rect(x0 + at * cw / 2 + 0.5, y + 2.5, run * cw / 2 - 3.5, rh - 5, None, "rule", 1.1, (0, (3, 2.4)))
                if run * cw > 160:
                    p.text(x0 + (at + run / 2) * cw / 2, y + rh / 2 + 5, "idle", 14, "sub", ha="center")
                at += run
            else:
                p.rect(x0 + at * cw / 2, y + 2, cw * min(run, 2) / 2 - 2.5, rh - 4, FILL[row[at]])
                at += min(run, 2)
        y += rh
    return y


def legend(p, y, entries):
    p.runs(24, y, [part for colour, word in entries for part in (("■ ", colour), (word + "    ", "sub"))])


def floor(c):
    """One register of A, with all ten rounds."""
    p = Page(c, 500, "Port usage for one register of A",
             "One 512-bit register of A: ten rounds to make it, eight multiply-adds\nto use it. A row is a port, a cell an instruction, a column a cycle.")
    legend(p, 124, [(FILL[k], KINDS[k]) for k in "rm"])
    x0, cw, rh, y = 112, 30, 24, 130
    make, use = pour("granite-rapids", "r" * 10), pour("granite-rapids", "m" * 8)
    apart = [a + [" "] * (20 - len(a)) + b for a, b in zip(make, use)]
    for title, core, rows in (("Zen 5", "zen5", pour("zen5", "r" * 10 + "m" * 8) + [[]]),
                              ("Intel, one loop to encrypt and one to multiply", "granite-rapids", apart),
                              ("Intel, the fused loop", "granite-rapids", pour("granite-rapids", "r" * 10 + "m" * 8))):
        cycles = max(map(len, rows)) / 2
        y += 36
        p.text(24, y, title, 15, bold=True)
        p.text(536, y, f"{cycles:g} cycles", 15, "sub", ha="right")
        y += 9
        for k, word in enumerate([RUNS[q] for q in PORTS[core]] + ["integer"] * (core == "zen5")):
            p.text(24, y + rh * k + 17, word, 14, "sub")
        y = port_rows(p, x0, y, cw, rows, cycles, rh)
    p.save("floor")


def ports(c):
    """A step of S'A: two registers of A, with rounds 3 to 10."""
    step = {"vnni": "r" * 16 + "m" * 16 + "x" * 4, "wino": "r" * 16 + "m" * 9 + "a" * 16 + "x" * 4}
    p = Page(c, 584, "Port usage with and without\nWinograd’s inner product",
             "Two 512-bit registers of A, each with rounds 3 to 10.\nA row is a port, a cell an instruction, a column a cycle.")
    legend(p, 150, [(FILL[k], KINDS[k]) for k in "rmax"])
    x0, cw, y = 100, 19.5, 162
    for core, name in (("zen5", "Zen 5"), ("granite-rapids", "Intel Granite Rapids")):
        for variant, word in (("vnni", "plain"), ("wino", "Winograd")):
            rows = pour(core, step[variant])
            cycles = max(map(len, rows)) / 2
            measured = kcycles(core, "solo", "kernels", f"aes_sa_{variant}/0") * 1000 / (976 * 976 / 64)
            y += 32
            p.text(24, y, f"{name}, {word}", 15, bold=True)
            p.text(536, y, f"bound {cycles:g} cycles, measured {measured:.0f}", 15, "sub", ha="right")
            y += 9
            for k, q in enumerate(PORTS[core]):
                p.text(24, y + 20 * k + 15, RUNS[q], 14, "sub")
            y = port_rows(p, x0, y, cw, rows, cycles)
    p.save("ports")


def bars(p, y, scale, title, note, parts):
    """A timeline. A part is a lane, a start, a length, a colour and a label."""
    p.text(24, y, title, 15, bold=True)
    p.text(536, y, note, 14, "sub", ha="right")
    y += 9
    for lane, at, w, fill, label in parts:
        p.rect(24 + at * scale, y + 27 * lane, w * scale - 2, 25, fill)
        if fill.endswith("wash"):
            p.rect(24.6 + at * scale, y + 27 * lane + 0.6, w * scale - 3.2, 23.8, None, "orange", 1.2, (0, (3, 2.4)))
        p.text(24 + (at + w / 2) * scale - 1, y + 27 * lane + 17.5, label, 14.5,
               {"green": "on_dark", "orange_wash": "ink"}.get(fill, "on_light"), ha="center")
    return y + 27 * (1 + max(lane for lane, *_ in parts))


HASHING = [("orange", "product"), ("sky", "SHAKE, vector"), ("green", "SHAKE, scalar"), ("grey", "the rest")]


def account(c):
    """Microseconds. The first three rows add up parts, and the others are whole operations."""
    whole = lambda lib, op: us("zen5", "solo", lib, f"976-AES {op}")
    part = lambda routine: us("zen5", "solo", "kernels", routine)
    out, into, both = part("sponge2_squeeze"), part("sponge2_absorb"), part("sponge2_both")
    plain, wino, full = part("aes_sa_vnni/0"), part("aes_sa_wino/0"), part("aes_sa_wino/116")
    ghz = round(kcycles("zen5", "solo", "kernels", "aes_sa_wino/0") / wino, 1)
    least = lambda instructions: instructions / 2 * 976 * 976 / 32 / ghz / 1000
    ten, rest, lag = least(18), whole("ours", "decaps") - both - full, both * 8 / 116
    n = lambda word, t: f"{word}  {t:.0f}"

    def series(title, note, product, fill="orange"):
        parts = [(0, 0, out, "sky", n("S′", out)), (0, out, product, fill, n("product", product)),
                 (0, out + product, out, "sky", n("E′", out)), (0, 2 * out + product, into, "sky", n("hash", into)),
                 (0, 2 * out + product + into, rest, "grey", "")]
        return f"{title}: {sum(round(w) for _, _, w, *_ in parts)}", note, parts

    two, dec, enc = whole("ours-no-inner", "decaps"), whole("ours", "decaps"), whole("ours", "encaps")
    front = [(0, 0, both, "sky", n("S′", both)), (1, 0, both, "sky", "hash")]
    rows = [
        series("The fused loop, steps in series", "product at its port bound", ten, "orange_wash"),
        series("Two rounds shared", f"product timed, bound {least(16):.0f}", plain),
        series("Winograd’s product", f"product timed, bound {least(12.5):.0f}", wino),
        (f"The hash beside S′: {two:.0f}", "timed whole",
         front + [(0, both, wino, "orange", n("product", wino)), (0, both + wino, out, "sky", n("E′", out)),
                  (0, both + wino + out, two - both - wino - out, "grey", "")]),
        (f"E′ inside the product: {dec:.0f}", "timed whole",
         front + [(0, both, full, "orange", n("product", full)), (1, both, full, "green", "E′"),
                  (0, both + full, rest, "grey", "")]),
        (f"An encapsulation: {enc:.0f}", f"timed whole; {whole('ours', 'import+encaps'):.0f} from the encoded key",
         [(0, 0, out, "sky", n("S′", out)), (0, out, wino, "orange", n("product", wino)),
          (0, out + wino, both, "sky", n("E′", both)), (1, out + wino + lag, both, "sky", "hash"),
          (0, out + wino + both + lag, enc - out - wino - both - lag, "grey", "")]),
    ]
    p = Page(c, 650, "A decapsulation, technique by technique",
             "FrodoKEM-976-AES on Zen 5, in µs, with a loaded key.\nEach row keeps the changes above it. Stacked bars run together.")
    legend(p, 124, HASHING)
    y, scale = 130, 514 / (2 * out + ten + into + rest)
    for k, row in enumerate(rows):
        if k == 5:
            y += 14
            p.line([(24, y + 4), (536, y + 4)], "rule")
        y = bars(p, y + 32, scale, *row)
    p.save("account")


def timeline(c):
    """Thousands of cycles. Totals are of whole operations, parts of the routines timed alone."""
    total = lambda cpu, op: kcycles(cpu, "solo", "ours", f"976-AES {op}")
    part = lambda cpu, routine: kcycles(cpu, "solo", "kernels", routine)
    rest = lambda cpu, op, x: (0, x, total(cpu, op) - x, "grey", "")
    z, plain, full = part("zen5", "sponge2_both"), part("zen5", "aes_sa_wino/0"), part("zen5", "aes_sa_wino/116")
    g, one, two = part("graviton4", ARM_KECCAK) * 1.16, part("graviton4", "sa_mla/1"), part("graviton4", "sa_mla/2")
    lag, inside = z * 8 / 116, 116 / 122
    rows = [
        ("Zen 5", "zen5", "encaps",
         [(0, 0, z, "sky", "S′"), (0, z, plain, "orange", "product"), (0, z + plain, z, "sky", "E′"),
          (1, z + plain + lag, z, "sky", "hash"), rest("zen5", "encaps", 2 * z + plain + lag)]),
        ("Zen 5", "zen5", "decaps",
         [(0, 0, z, "sky", "S′"), (1, 0, z, "sky", "hash"), (0, z, full, "orange", "product"),
          (1, z, full, "green", "E′"), rest("zen5", "decaps", z + full)]),
        ("Graviton 4", "graviton4", "encaps",
         [(0, 0, g, "green", "S′"), (0, g, one, "orange", "product"), (1, g, one * inside, "green", "E′"),
          (0, g + one, g, "green", "hash"), rest("graviton4", "encaps", 2 * g + one)]),
        ("Graviton 4", "graviton4", "decaps",
         [(0, 0, g, "green", "S′"), (0, g, two, "orange", "product"),
          (1, g, two * inside, "green", "E′ and hash, in turn"), rest("graviton4", "decaps", g + two)]),
    ]
    p = Page(c, 532, "Overlap of the hashing on x86-64 and on Arm",
             "FrodoKEM-976-AES, in thousands of cycles, with the key loaded.\nStacked bars run together.")
    legend(p, 124, HASHING)
    y = 130
    for name, cpu, op, parts in rows:
        y = bars(p, y + 32, 514 / total("graviton4", "encaps"), f"{name}, {op}ulation: {total(cpu, op):.0f}", "", parts)
    p.save("timeline")


ARM_KECCAK = "keccak_f1600_x1_scalar/100"
MAKER = {"granite-rapids": "Intel", "zen5": "AMD", "graviton4": "Arm"}


def processors(p, y, rh):
    """The names down the left side, by maker, and the middle of each row."""
    found = []
    for cpu, name in CPUS:
        if cpu in MAKER:
            y += 14
            p.text(24, y - 6, MAKER[cpu].upper(), 12.5, "sub", True)
            y += 14
        p.text(24, y + 5, name, 15)
        found.append((cpu, y))
        y += rh
    return found, y - rh / 2


def speed(c):
    """Encapsulation from the bytes of the public key, on both sides."""
    p = Page(c, 736, "Encapsulation at n = 976 on eleven\nserver processors",
             "Microseconds, from the encoded public key, in repeated calls.\nThe factor is the time of liboqs over that of this implementation.")
    x0, x1, lo, hi = 166, 494, 90, 7500
    at = lambda t: x0 + (x1 - x0) * math.log(t / lo) / math.log(hi / lo)
    x = p.runs(24, 150, [("● ", "ink"), ("this implementation    ", "sub"), ("○ ", "ink"), ("liboqs 0.15      ", "sub")])
    for label, colour in (("AES", "blue"), ("SHAKE", "orange")):
        p.line([(x, 145), (x + 18, 145)], colour, 2.4)
        x = p.runs(x + 24, 150, [(label + "     ", colour + "_text")], bold=True)
    rows, bottom = processors(p, 178, 41)
    for t in (100, 200, 500, 1000, 2000, 5000):
        p.line([(at(t), 172), (at(t), bottom)], "faint")
        p.text(at(t), bottom + 20, f"{t:,}", 14, "sub", ha="center")
    p.text(536, bottom + 20, "µs", 14, "sub", ha="right")
    clear = dict(zorder=4, bbox=dict(fc=c["page"], ec="none", pad=0.6))
    for cpu, y in rows:
        if cpu == "cascade-lake":
            p.text(24, y + 21, "without VAES", 12.5, "sub")
        for dy, prg, colour in ((-9, "AES", "blue"), (9, "SHAKE", "orange")):
            ours, theirs = (us(cpu, "solo", lib, f"976-{prg} import+encaps") for lib in ("ours", "oqs"))
            p.line([(at(ours), y + dy), (at(theirs), y + dy)], colour, 2, z=2)
            p.a.plot([at(theirs)], [y + dy], "o", ms=6, mfc=c["page"], mec=c[colour], mew=1.3, zorder=5)
            p.a.plot([at(ours)], [y + dy], "o", ms=6.6, mfc=c[colour], mec=c[colour], mew=0, zorder=5)
            p.text(at(ours) - 9, y + dy + 5, f"{ours:,.0f}", 13.5, colour + "_text", ha="right", **clear)
            p.text(at(theirs) + 9, y + dy + 5, f"× {theirs / ours:.1f}", 13.5, "sub", **clear)
    p.save("speed")


def speedup(c):
    """The time of liboqs over that of this implementation, for the three operations."""
    ops = (("keygen", "blue", "o", "key generation"), ("import+encaps", "green", "s", "encapsulation from the encoded key"),
           ("decaps", "orange", "D", "decapsulation, key loaded"))
    p = Page(c, 610, "Speedup over liboqs 0.15 at n = 976", "Repeated calls on one core.")
    for (op, colour, mark, label), (x, y) in zip(ops, ((30, 100), (172, 100), (30, 122))):
        p.a.plot([x], [y - 5], mark, ms=6, color=c[colour])
        p.text(x + 12, y, label, 15, "sub")
    rows, bottom = processors(p, 172, 30)
    for prg, x0, top in (("AES", 160, 6), ("SHAKE", 410, 3.4)):
        at = lambda r: x0 + 42 * (r - 1)
        p.text(x0, 156, f"A from {prg}", 15, bold=True)
        for r in range(1, int(top) + 1):
            p.line([(at(r), 168), (at(r), bottom)], "rule" if r == 1 else "faint")
            p.text(at(r), bottom + 20, str(r), 14, "sub", ha="center")
        for cpu, y in rows:
            for k, (op, colour, mark, _) in enumerate(ops):
                ratio = us(cpu, "solo", "oqs", f"976-{prg} {op}") / us(cpu, "solo", "ours", f"976-{prg} {op}")
                p.a.plot([at(ratio)], [y + 6 * (k - 1)], mark, ms=5.4, color=c[colour], zorder=3)
    p.save("speedup")


for colours in (LIGHT, DARK):
    for figure in (block, floor, two_rounds, ports, account, speed, timeline, speedup):
        figure(colours)
