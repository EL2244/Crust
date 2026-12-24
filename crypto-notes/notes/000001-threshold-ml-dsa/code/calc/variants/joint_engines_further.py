"""Inputs and further figures of proofs/lower-bounds/joint-engines.md, beside joint_engines.py.

Run:  python3 joint_engines_further.py
Constants are read from the stored outputs that compute them, as named at each read. The chance of a pass is the fitted rate of section 2,
the clipped part is that of a normal exponent, and part 4 interpolates the bounds of Table 2, so parts 2 and 4 are estimates. Part 3 is exact.
"""
import itertools
import re
import sys
from collections import Counter
from math import exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from mpmath import erfc, findroot, mp, mpf
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq, minimize, minimize_scalar

CALC, N1, N2, T, failed = Path(__file__).resolve().parent.parent, 1280, 1536, 17, []
mp.dps = 60
tail = lambda x: erfc(mpf(x) / mp.sqrt(2)) / 2


def read(name, pattern):
    return [float(x) for x in re.search(pattern, (CALC / name).read_text()).groups()]


def check(name, holds, shown=""):
    print(("ok   " if holds else "FAIL ") + name + (": " + shown if shown else ""))
    if not holds:
        failed.append(name)


print("1. Calls on a pass: slope and term, mean bit transfers for a pair at p = 0.8, 0.7 and 0.6, and the attempts at which the count ends")


def transfers(p, slope, term):
    rho = ((log(1 / p) + term) / slope) ** 2
    return 0 if rho >= T else -(N1 + N2) / 2 * log2(brentq(lambda x: sum(x ** i for i in range(T)) - rho, 1e-9, 1 - 1e-12))


b_any, = read("variants/any_law.out", r"b at the reference widths, by geometric means: \S+ (\S+)")
b_any /= (exp(1) * sqrt(pi * (N1 + N2))) ** (1 / (N1 + N2))      # that line takes r_0 = sigma sqrt(n), and the lemma the radius of a ball of volume e^(h + 1)
level, gain = read("bounds/reject-gauss.out", r"K = 8.0: .*level (\S+), .*gain (\S+)")
b0, = read("bounds/reject-gauss.out", r"b0 = (\S+) at the weights")
root, = read("bounds/reject-gauss.out", r"discount at least .*root (\S+)")
for name, slope, term, want in (("any pieces, 7.4 b and 0.021 by Lemma 8 of any-law.md", 7.4 * b_any, 0.021, (380, 65, 0)),
                                ("Gaussian pieces, L sqrt(Gamma) b0 and -2 ln(1 - x) at K = 8 by reject-gauss.md", level * root * b0, -2 * log(1 - gain), (1200, 400, 120))):
    got = [transfers(p, slope, term) for p in (0.8, 0.7, 0.6)]
    check(name, all(a <= v <= 1.09 * a for a, v in zip(want, got)), f"{slope:.4f} and {term:.4f}; " + ", ".join(f"{v:.0f}" for v in got) + f"; {exp(slope * sqrt(T) - term):.2f}")
check("control: at nine tenths of the slopes the counts at 0.8 fall under 380 and 1,200", transfers(0.8, 0.9 * 7.4 * b_any, 0.021) < 380 and transfers(0.8, 0.9 * level * root * b0, -2 * log(1 - gain)) < 1200)

print("2. Capacity for each pair, on the fitted rate and at a nearer clip")
B1, B2 = read("bounds/squares.out", r"standard key, first part: (\S+)\n.*standard key, second part: (\S+)")
shift = lambda g1, g2: sqrt(B1 ** 2 * (1 + T / g1) + B2 ** 2 * (1 + T / g2))
capacity = lambda g1, g2: N1 / 2 * log2(1 + g1) + N2 / 2 * log2(1 + g2)


def clipped(k, b):
    """log2 of the clipped part in Theorem 6 (c), exactly, for an exponent of mean -b^2/2 and deviation b that is clipped k deviations over its mean."""
    top = mp.exp(mpf(k) * b - mpf(b) ** 2 / 2)
    return float(mp.log(tail(k - b) - 2 * top * tail(k) + top ** 2 * mp.exp(mpf(b) ** 2) * tail(k + b), 2)) / 2


admitted = lambda b, q: brentq(lambda k: 2 * clipped(k, b) + q, 4, 10)      # the loss over 2^q passes is half of 2^q times the squared part


def least(b):
    """The least capacity over ratios with a shift of at most b."""
    second = lambda g1: T / ((b * b - B1 ** 2 * (1 + T / g1)) / B2 ** 2 - 1)
    low = log(T * B1 ** 2 / (b * b - B1 ** 2 - B2 ** 2))
    return minimize_scalar(lambda v: capacity(exp(v), second(exp(v))), bounds=(low + 1e-6, 6), method="bounded", options=dict(xatol=1e-9)).fun


term = lambda q: (log2(12.7) - q) / 2
check("the clipped part at nine deviations and a shift of 0.05 is about 2^-38, and 1.5 times it lies under a hundredth of the first term of (c) at 2^59 and 2^64 passes",
      round(clipped(9, 0.05)) == -38 and 150 * 2 ** clipped(9, 0.05) < 2 ** term(64), f"2^{clipped(9, 0.05):.2f}; 2^{term(59):.1f} and 2^{term(64):.1f}")
check("control: at seven deviations it passes both first terms", clipped(7, 0.05) > term(59), f"2^{clipped(7, 0.05):.1f}")
rows = []
for p in (0.5, 0.4, 0.25):
    far, near = log(0.93 / p) / 9, brentq(lambda b: 0.93 * exp(-admitted(b, 59) * b) - p, 0.05, 0.3)
    rows.append((least(far), least(near)))
    print(f"  pass {p}: fitted rate, shift {far:.3f}: {rows[-1][0]:,.0f} bits, 15 times that {15 * rows[-1][0] / 8000:.2f} kB | clip {admitted(near, 59):.2f}, shift {near:.3f}: {rows[-1][1]:,.0f} bits, {15 * rows[-1][1] / 8000:.2f} kB")
check("the fitted rate gives 3,800, 2,550 and 1,400 or more, and the nearest clip for half a nat over 2^59 passes lowers all three", all(a <= f < a + 50 and n < f for a, (f, n) in zip((3800, 2550, 1400), rows)))
for name, clip in (("nine deviations", lambda b: 9), ("the nearest clip", lambda b: admitted(b, 59))):
    r = minimize(lambda v: capacity(*np.exp(v)) / (0.93 * exp(-clip(shift(*np.exp(v))) * shift(*np.exp(v)))), [-1, 0.3], method="Nelder-Mead")
    print(f"  paying for each attempt, at {name}: {r.fun:,.0f} bits, at a shift of {shift(*np.exp(r.x)):.3f}")

print("3. One hidden bit among T signers, modulo 5, on one random transfer for each pair")
Q = 5


def run(t, bits, show=False, bare=False):
    """Signer 1 has the sign d of its pair with 2, and signer j > 1 the sign of its choice b in the pair with 1. Signers join one after another, and the shares sum to the
    product y of the signs so far. The hidden bit is (1 - y)/2, whose shares each signer forms alone. Given all bits each value is an affine form in the uniform values d and r, kept as a vector with the constant last.
    Gives the product, what each signer holds and what it sends. show: the last signer also sends its choice. bare: its pair with 1 has r = 0."""
    pairs = list(itertools.combinations(range(t), 2))
    unit = lambda k: np.eye(2 * len(pairs) + 1, dtype=int)[k]
    sign, b = 1 - 2 * bits[0], dict(zip(pairs, bits[1:]))
    d = {p: sign * unit(-1) if k == 0 else unit(2 * k) for k, p in enumerate(pairs)}
    r = {p: 0 * unit(0) if bare and p == (0, t - 1) else unit(2 * k + 1) for k, p in enumerate(pairs)}
    s = {p: r[p] + b[p] * d[p] for p in pairs}
    held = [([bits[0]] * (h == 0) + [b[p] for p in pairs if p[1] == h], [x[p] for p in pairs for x, end in ((d, 0), (r, 0), (s, 1)) if p[end] == h]) for h in range(t)]
    sent, share = [([], []) for _ in range(t)], [d[0, 1] + 2 * r[0, 1], -2 * s[0, 1]]
    for j in range(2, t):
        own = 0 * unit(0)
        for i in range(j):
            turn = b[i, j] ^ b[0, j]
            sent[j][0].extend([turn] * (i > 0))
            side, mask = (-d[i, j], r[i, j] + d[i, j]) if turn else (d[i, j], r[i, j])
            sent[i][1].append(share[i] - side)
            own = own - 2 * (b[0, j] * sent[i][1][-1] + s[i, j])
            share[i] = share[i] + 2 * mask
        share.append(own)
    sent[-1][0].extend([b[0, t - 1]] * show)
    y = sign * np.prod([1 - 2 * b[0, j] for j in range(1, t)])
    assert ((sum(share) - y * unit(-1)) % Q == 0).all()
    return y, held, sent


def flat(forms):
    """The values that a list of affine forms takes, all with one chance: a basis of the directions in echelon form, and the point that it leaves."""
    m, basis = np.array(forms).T % Q, []
    rows, point = list(m[:-1]), m[-1]
    for col in range(len(forms)):
        pivot = next((x for x in rows if x[col]), None)
        if pivot is not None:
            pivot = pivot * pow(int(pivot[col]), -1, Q) % Q
            rows, basis = [(x - x[col] * pivot) % Q for x in rows], [(x - x[col] * pivot) % Q for x in basis] + [pivot]
            point = (point - point[col] * pivot) % Q
    return tuple(map(tuple, basis)), tuple(point)


def hidden(t, **change):
    """For each signer, whether the view of all others has one distribution for both products; and the values that the last signer's message takes."""
    views, last = [{1: Counter(), -1: Counter()} for _ in range(t)], Counter()
    for bits in itertools.product((0, 1), repeat=1 + t * (t - 1) // 2):
        y, held, sent = run(t, bits, **change)
        last[tuple(sent[-1][0]), len(sent[-1][1])] += 1
        for h in range(t):
            seen = [x for i in range(t) for x in ([held[i]] * (i != h) + [sent[i]])]
            views[h][y][tuple(v for x in seen for v in x[0]), flat([v for x in seen for v in x[1]])] += 1
    return [v[1] == v[-1] for v in views], last


for t in (3, 4, 5):
    hid, last = hidden(t)
    check(f"T = {t}: the bit is hidden from each coalition of all but one, and the last signer sends the T - 2 fair bits that Theorem 4 asks at n = 1, w = 2 and no deficit",
          all(hid) and len(last) == 2 ** (t - 2) and len(set(last.values())) == 1 and all(len(k[0]) == t - 2 and k[1] == 0 for k in last), f"{t - 2}")
check("control: if the last of four also sends its choice, it hides nothing", hidden(4, show=True)[0] == [True, True, True, False])
check("control: with no mask in the pair of the first and the last, the views differ", not all(hidden(4, bare=True)[0]))

print("4. Gates at 17 of 25")
z = findroot(lambda x: mp.log(tail(x), 2) + 128, 13)
far = findroot(lambda x: mp.log(tail(z - x) / tail(z), 2) - 1, 0.05)
check("two normal distributions at a distance D differ by one bit on an event of 2^-128 at D^2 = 2^-8.5", round(2 * float(mp.log(far, 2)), 1) == -8.5,
      f"2^{2 * float(mp.log(far, 2)):.2f}; over 2^64 passes at a shift of 0.05 this is J = 2^{2 * float(mp.log(far / 0.05, 2)) - 64:.1f}")
wider = findroot(lambda x: mp.log(tail(z / 2 ** 0.5 - x) / tail(z / 2 ** 0.5), 2) - 1, 0.05)
check("control: on an event near 2^-66 the distance is larger", 2 * float(mp.log(wider, 2)) > -8, f"2^{2 * float(mp.log(wider, 2)):.2f}")
cells = {(float(a), int(b)): -float(c) - 0.3 for a, b, c in re.findall(r"ratio (\S+), J = 2\^(-\d+): \d+: bound (\S+),", (CALC / "variants/joint_engines.out").read_text())}
gs, ts = sorted({g for g, _ in cells}), sorted({t for _, t in cells})
table = RegularGridInterpolator((np.log(gs), ts), np.array([[cells[g, t] for t in ts] for g in gs]), bounds_error=False, fill_value=None)


def gates(lev):
    """The level J that each part has at the least count, on the grid of joint_engines.py and on its printed bounds, which have one decimal."""
    best, y = (1e99,), np.linspace(0.02, 0.98, 49)
    for g1, g2 in itertools.product(np.geomspace(gs[0], 12, 20), np.geomspace(2, gs[-1], 24)):
        j1, j2 = lev + np.log2(y / (B1 ** 2 * (1 + T / g1) * (1 + 1 / g1))), lev + np.log2((1 - y) / (B2 ** 2 * (1 + T / g2) * (1 + 1 / g2)))
        n = N1 * table(np.c_[np.log(g1) + 0 * y, j1]) + N2 * table(np.c_[np.log(g2) + 0 * y, j2])
        best = min(best, (n.min() / (0.93 * exp(-9 * shift(g1, g2))), j1[n.argmin()], j2[n.argmin()]))
    return best[1:]


for name, lev in (("half a nat over 2^59 passes", log2(12.7) - 59), ("over 2^64", log2(12.7) - 64), ("one bit over 2^64", 2 * float(mp.log(far, 2)) - 64)):
    print("  %s: the count reads the table at J = 2^%.1f and 2^%.1f (its columns run from 2^%d to 2^%d)" % (name, *gates(lev), ts[-1], ts[0]))
B, = read("variants/moulin_tables_constants.out", r"ok   3 \| [^|]*\|[^|]*\| (\S+) \|")
test, form = read("variants/moulin_tables_costs.out", r"17 of 25[^\n]*\n(?:[^\n]*\n)*? +at 3.2: row 3,[^\n]*?test (\S+), format (\S+);")
shares = [float(x) for x in re.findall(r"row 3,[^\n]*?format (\S+);", (CALC / "variants/moulin_tables_costs.out").read_text())]
check("Frazil at 17 of 25 signs with 0.56, where the fit gives 0.55", round(test * form, 2) == 0.56 and round(0.93 * exp(-9 * B), 2) == 0.55,
      f"test {test} times format {form} is {test * form:.3f}; the fit at {B} is {0.93 * exp(-9 * B):.3f}; the format alone passes {min(shares)} to {max(shares)}")
sys.exit(1 if failed else 0)
