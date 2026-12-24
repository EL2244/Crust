"""Trees in place of the two ripples in key generation for the number in a ring (proofs/serac-variants-joined.md, sections 3 and 5).

Run:  python3 moulin_variants_keytrees.py        (a few seconds)

In step 3 full adders bring the numbers of a line down to two words, one tree of carries gives Q, and a second one the 20 digits of the fold.
Both forms of the adders run in the clear on bits. Prices are the counts of moulin_variants_keycosts.py, on the rows of Table 1, with the gates
and rounds of the trees for those of the ripples.
"""
import sys
from pathlib import Path

import numpy as np

from _exact_gates import ONE, ZERO, Circuit

HERE, bad, rng = Path(__file__).resolve().parent, [], np.random.default_rng(1)
KC = {"__file__": str(HERE / "moulin_variants_keycosts.py"), "__name__": "part"}
exec((HERE / "moulin_variants_keycosts.py").read_text().split('print("1. Controls")')[0], KC)
q, C0, CASES, ripples = KC["q"], 2 ** 20 - 8191, 4000, KC["line"]
ROWS = (5, 2, 2), (9, 4, 2), (17, 8, 2), (17, 8, 5), (25, 8, 2), (25, 8, 3), (25, 8, 5), (25, 12, 2), (25, 12, 5), (31, 15, 2)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def price(row, line):
    """kB sent, kB received and rounds, where line(f) gives the gates of a line and the round of its last digit."""
    KC["line"] = line
    parts, down, _, rounds, _ = KC["keygen"](*row)
    return sum(parts.values()), down, rounds


wires = lambda a, n, r: [(int.from_bytes(np.packbits((a >> i & 1).astype(np.uint8), bitorder="little").tobytes(), "little"), r) for i in range(n)]
number = lambda c, ws: sum(np.unpackbits(np.frombuffer(c.val(w).to_bytes(CASES // 8, "little"), np.uint8), bitorder="little").astype(np.int64) << i for i, w in enumerate(ws))
value = lambda: np.r_[0, 8 * 0x11111, 1, rng.integers(0, 9, (CASES - 3, 5)) @ 16 ** np.arange(5)]
owned = lambda n: np.choose(rng.integers(0, 5, (n, CASES)), [2 ** 23 - 1, q, 0, q - 1, rng.integers(0, 2 ** 23, (n, CASES))])      # a cheater may own any 23 bits


def squeeze(c, cols, keep, top):
    """Full adders, and half adders if one bit may stay, on the earliest bits of each column. No carry leaves column top - 1."""
    cols = [list(x) for x in cols] + [[] for _ in range(top - len(cols))]
    for i, col in enumerate(cols):
        while len(col) > keep:
            col.sort(key=lambda w: w[1])
            a, b, d = (col[:3] + [ZERO])[:3]
            if i + 1 < top:
                cols[i + 1].append(c.place([(c.xor(a, d), c.xor(b, d))], [d]))
            col[:3] = [c.xor(a, b, d)]
    return [(col + [ZERO] * keep)[:keep] for col in cols]


def tree(c, cols, want, wrong=False):
    """The digits in want of the sum of two words, from carries that halve their range at powers of two. Each product is formed once."""
    G, P = {}, {}
    half = lambda lo, hi: lo + (1 << (hi - lo - 1).bit_length() - 1)

    def passes(lo, hi):
        if (lo, hi) not in P:
            P[lo, hi] = c.xor(*cols[lo]) if hi - lo == 1 else c.mul(passes(half(lo, hi), hi), passes(lo, half(lo, hi)))
        return P[lo, hi]

    def makes(lo, hi):
        if (lo, hi) not in G:
            m = hi - lo > 1 and half(lo, hi)
            G[lo, hi] = c.xor(makes(m, hi), c.mul(passes(m, hi - (wrong and hi - m > 1)), makes(lo, m))) if m else c.mul(*cols[lo])
        return G[lo, hi]
    return [c.xor(*cols[i], makes(0, i) if i else ZERO) for i in want]


def adders(f, trees, wrong=False):
    """Gates of a line, the round of its last digit, and the number of false lines. Owned bits stand from round 2 on, and the reply from round 7."""
    c, h, Y, V = Circuit(CASES), (f + 1).bit_length(), value(), owned(f + 1)
    ops = [wires(v, 23, 2) for v in V] + [wires((Y + C0 - V.sum(0)) % q, 23, 7)]
    T = squeeze(c, [[o[i] for o in ops] for i in range(23)], 1 + trees, 23 + h)
    Q = tree(c, T, range(23, 23 + h)) if trees else [x[0] for x in T[23:]]
    cols = [T[i] + ([c.no(Q[i]) if i < h else ONE] if i < 13 else Q[i - 13:i - 12]) for i in range(20)]
    digits = tree(c, squeeze(c, cols, 2, 20), range(20), wrong) if trees else [x[0] for x in squeeze(c, cols, 1, 20)]
    return c.count["", "kept"], max(w[1] for w in digits), int((number(c, digits) != Y).sum())


print("1. The circuits")
TREES = {}
for f in (2, 4, 8, 12, 15):
    a, TREES[f] = adders(f, False), adders(f, True)
    check(f"f = {f}: ripples take {a[0]} gates up to round {a[1]}, as in the count, and trees {TREES[f][0]} up to round {TREES[f][1]}; false lines {a[2]} and {TREES[f][2]} of {CASES}", a[:2] == ripples(f) and a[2] == TREES[f][2] == 0)
check("control: a tree that skips the top digit of a range gives %d false lines" % (x := adders(8, True, True)[2]), x > 0)
print("2. N, f, keys of: kB sent; received; rounds, with ripples | with trees")
res = [(price(r, ripples), price(r, lambda f: TREES[f][:2])) for r in ROWS]
for r, (a, t) in zip(ROWS, res):
    print("   %d, %d, %d: %.0f; %.0f; %d | %.0f (%+.1f%%); %.0f (%+.1f%%); %d" % (*r, *a, t[0], 100 * t[0] / a[0] - 100, t[1], 100 * t[1] / a[1] - 100, t[2]))
saved, more = [a[2] - t[2] for a, t in res], [100 * t[0] / a[0] - 100 for a, t in res]
print(f"   trees save {min(saved)} to {max(saved)} rounds and send {min(more):.1f} to {max(more):.1f}% more")
sys.exit(1 if bad else 0)
