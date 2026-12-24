#!/usr/bin/env python3
"""draw.py [NAME..]: draws the figures of the README. The small examples are computed here, and sizes come from params/suites.json and params/recorded.json."""
import json, sys
from math import exp, log2, pi
from pathlib import Path
from kit import Figure, render
sys.path.append(str(Path(__file__).parent.parent / "params"))
import recorded

PARAMS = json.loads((Path(__file__).parent.parent / "params/suites.json").read_text())
SUITES = {z["name"]: z for z in PARAMS["suites"]}
P = 37                                                                 # the small example: 6^2 + 1
MU = 4


def digits(theme):
    ev = lambda a, b: (a + 6 * b) % P                                  # Y -> 6, and t = 6 - Y has norm 37
    def lift(mu):
        c0, c1 = round(6 * mu / P), round(mu / P)                      # mu / t = mu (6 + Y) / 37, rounded
        return mu - 6 * c0 - c1, c0 - 6 * c1
    short = {lift(mu) for mu in range(P)}
    assert all(ev(*lift(mu)) == mu for mu in range(P)) and max(max(abs(a), abs(b)) for a, b in short) == 3
    A, B, u, top = 7, 6, 31, 118
    f = Figure(theme, top + (2 * B + 1) * u + 124)
    f.title("Plaintexts modulo $t = 6 − Y$\nin a ring of degree 2", "The point $a + bY$ carries the label $a + 6b$ mod 37.")
    at = lambda a, b: (284 + u * a, top + u * (B - b + .5))
    for a, b in short:
        x, y = at(a, b); f.rect(x - u / 2, y - u / 2, u, u, fill="blueW")
    for a, b in short:
        x, y = at(a, b)
        for da, db in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            if (a + da, b + db) not in short:
                f.line(x + u / 2 * (da or -1), y - u / 2 * (db or -1), x + u / 2 * (da or 1), y - u / 2 * (db or 1), c="blue", w=1.5)
    for a in range(-A, A + 1):
        for b in range(-B, B + 1):
            x, y = at(a, b); v = ev(a, b)
            if v == 0: f.circle(x, y, 12, fill="ink")
            if v == MU: f.circle(x, y, 12, fill="orange")
            c = "onfill" if v == 0 else "#1b1f23" if v == MU else "ink" if (a, b) in short else "grey"
            f.text(x, y + 4.8, v, size=13.5, c=c, bold=v in (0, MU), anchor="middle")
    y = top + (2 * B + 1) * u
    f.line(50, top + 2, 50, y + 2, c="line"); f.line(50, y + 2, 516, y + 2, c="line")
    for v in (-6, -3, 0, 3, 6):
        t = str(v).replace("-", "−")
        f.text(42, at(0, v)[1] + 5, t, size=13.5, c="sub", anchor="end"); f.text(at(v, 0)[0], y + 20, t, size=13.5, c="sub", anchor="middle")
    f.text(50, top - 6, "$b$", anchor="middle"); f.text(518, y + 20, "$a$", anchor="end")
    y += 54
    f.rect(24, y - 13, 16, 16, fill="blueW", c="blue", sw=1.3); f.text(50, y, "each residue once, with digits $a, b$ of size at most 3", c="sub")
    f.circle(32, y + 19, 7.5, fill="ink"); f.text(50, y + 24, "the multiples of $t = 6 − Y$, which represent zero", c="sub")
    f.circle(32, y + 43, 7.5, fill="orange"); f.text(50, y + 48, f"one coset: all representatives of {MU}", c="sub")
    return f


def smoothing(theme):
    rho = lambda x, s: exp(-pi * x * x / s ** 2)
    S, step, span = 6, .01, 6                                          # S: width of the Gaussian on a coset of Z
    xs = [i * step for i in range(-900, 901)]
    def law(points, s):
        total = sum(w for _, w in points)
        return [sum(w * rho(x - c, s) for c, w in points) / (s * total) for x in xs]
    fixed = lambda c: [(c, 1)]
    coset = lambda c: [(j + c, rho(j + c, S)) for j in range(-12, 13)]
    gap = lambda a, b: sum(abs(p - q) for p, q in zip(a, b)) * step / 2
    f = Figure(theme, 536)
    f.title("Noise flooding and smoothing\nin one dimension", "Two blinds, orange and blue, blurred by noise of growing width.")
    W, H = 152, 78
    for col, s in enumerate((.3, 1, 2)):
        x0 = 24 + col * (W + 18)
        f.text(x0 + W / 2, 128, f"noise of width $η = {s:g}$", size=14.5, c="sub", anchor="middle")
        for row, kind in enumerate((fixed, coset)):
            a, b = law(kind(-.25), s), law(kind(.25), s)
            base, peak, d = 266 + row * 172, max(max(a), max(b)), gap(a, b)
            pts = lambda law: [(x0 + W * (x + span) / (2 * span), base - H * v / peak) for x, v in list(zip(xs, law))[::2] if abs(x) <= span]
            f.line(x0, base, x0 + W, base, c="line")
            f.poly(pts(a), c="orange", w=1.7, fill="orange", op=.16)
            f.poly(pts(b), c="blue", w=1.7, dash="4 3" if d < .01 else None)
            f.text(x0 + W / 2, base + 22, f"distance {d:.2f}" if d > .01 else f"distance $2^{{−{-log2(d):.0f}}}$", size=14.5, anchor="middle")
    f.rule(140)
    f.text(24, 166, "Flooding: one fixed point for each blind", bold=True)
    f.text(24, 338, "Smoothing: a Gaussian draw from the coset of each blind", bold=True)
    f.rule(476)
    f.text(24, 500, "The width $η$ is in units of the gap within a coset. The distance falls\nlike $1/η$ in the upper row and like exp$(−πη^2)$ in the lower.", size=14.5, c="sub")
    return f


def session(theme):
    v = SUITES["V192"]; z = v["sizes"]
    f = Figure(theme, 604)
    f.title("One verifiable evaluation", "Orange is known to the client alone, blue to the server alone.")
    L, R, k, x, mu, ga, be = 24, 516, "[blueT|k]", "[orangeT|x]", "[orangeT|μ]", "[orangeT|γ]", "[orangeT|β]"
    enc = lambda a: '"Enc"(' + a + ")"
    def badge(x, y, n): f.circle(x, y - 5, 9, fill="ink"); f.text(x, y, n, size=13.5, c="onfill", bold=True, anchor="middle")
    def message(y, text, size, right, n):
        f.line(*((150, y, 390, y) if right else (390, y, 150, y)), c="ink", w=1.5, arrow=True)
        f.text(258, y - 10, text, anchor="middle"); badge(368, y - 10, n); f.text(270, y + 20, size, size=14, c="sub", anchor="middle")
    f.text(L, 98, "Client", bold=True, size=17); f.text(R, 98, "Server", bold=True, size=17, anchor="end")
    f.rect(14, 110, 512, 76, fill="wash", r=6)
    message(149, f"$ {enc(k)}$ and key proof", f"published once, {(z['pk'] + z['pi_pk_mean']) / 1e3:.0f} kB", False, 2)
    f.text(L, 154, "validates", c="sub", size=14.5); f.text(R, 154, "publishes", c="sub", size=14.5, anchor="end")
    steps = ((f"{'$' + x}$, a hash of the input and the public key", ()), (f"{'$' + ga}$ random, {'$' + mu} = {ga} / {x}$", ()),
             (f"{'$' + be}$, a short polynomial drawn from the coset of {'$' + mu}$", (1, 2)), (f"$c = {be} · {enc(k)} + {enc(ga)}$, with {v['slots'] - 1} check slots", (4,)))
    for i, (t, ns) in enumerate(steps):
        f.text(L, 216 + 25 * i, t)
        for j, n in enumerate(ns): badge((388 if i == 2 else 350) + 22 * j, 216 + 25 * i, n)
    message(336, "$c$ and client proof", f"{z['ct'] / 1e3:.1f} + {z['proof_mean'] / 1e3:.1f} kB", True, 3)
    f.text(R, 384, f'checks the proof\n$z = "Dec"(c) = {mu}{k} + {ga} = {mu}({k} + {x})$', anchor="end", lh=1.55)
    message(450, "$χ(z)$ and check hash", f"{z['response']} bytes", False, 4)
    f.text(L, 498, f"tests the hash\n$χ(z) / χ({mu}) = χ({k} + {x})$, hashed to give the output", lh=1.55)
    f.rule(542)
    for n, (x0, y, t) in enumerate(((24, 566, "small digits"), (220, 566, "smoothing under a validated key"), (24, 590, "the client's proof"), (220, 590, "hidden checks")), 1):
        badge(x0 + 9, y, n); f.text(x0 + 26, y, t, size=14.5, c="sub")
    return f


def cost(theme):
    kB = lambda *parts: tuple(SUITES["V192"]["sizes"][p] / 1e3 for p in parts)
    other = lambda k, *parts: (recorded.kB(*(f"{k}.{p}" for p in parts)),)
    rows = [("Sylvanite V192", kB("ct", "proof_mean", "response"), kB("pk", "pi_pk_mean")),
            ("Beasley, request alone", other("beasley", "req"), None), ("LeOPaRd", other("leo", "req", "resp"), other("leo", "key")),
            ("T-LeOPaRd, per server", other("tleo", "req", "resp"), None),
            *((f"Albrecht–Gur, {recorded.shown(k + '.level')} bits", other(k, "req", "resp"), other(k, "key")) for k in ("ag.lo", "ag.hi"))]
    f = Figure(theme, 540)
    f.title("Sizes of two-message lattice VOPRFs", "A selection, in kilobytes.")
    x0, scale = 196, 276 / 420
    for part, head, top in ((1, "One evaluation", 100), (2, "The key", 318)):
        f.text(24, top, head, bold=True)
        y = top + 12
        for r in rows:
            if r[part] is None: continue
            f.text(24, y + 15, r[0], size=14.5, c="ink" if r is rows[0] else "sub")
            x = x0
            for j, b in enumerate(r[part]):
                f.rect(x, y, max(b * scale - 1, .8), 20, fill=("blue", "orange", "ink")[j] if r is rows[0] else "line" if r is rows[1] else "grey", r=1.5); x += b * scale
            f.text(x + 6, y + 15, f"{sum(r[part]):.3g}" if r is rows[0] else recorded.cut(sum(r[part])), size=14.5)
            y += 30
    f.rule(464)
    f.rect(24, 480, 14, 14, fill="blue", r=1.5); f.text(46, 492, "ciphertext, or matrices of the key", size=14.5, c="sub")
    f.rect(300, 480, 14, 14, fill="orange", r=1.5); f.text(322, 492, "proof", size=14.5, c="sub")
    f.text(24, 520, "Levels, query bounds and the kind of check differ between the rows.", size=14.5, c="sub")
    return f


FIGURES = {g.__name__: g for g in (digits, smoothing, session, cost)}
render({n: FIGURES[n] for n in sys.argv[1:] or FIGURES})
