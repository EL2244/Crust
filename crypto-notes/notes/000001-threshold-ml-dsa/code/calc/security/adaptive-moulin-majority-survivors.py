#!/usr/bin/env python3
"""The survivors choose the coin: a toy of majority Moulin's deal and check (Algorithms 1 and 2) over a prime near 2^20.

Run:  python3 adaptive-moulin-majority-survivors.py [f runs seed]      (default 5 1000 1; a few minutes)
Expected at the default: honest 20 of 20; adaptive near 28; all others 0 to 2.

The coordinator returns two false sums, +d at relation g and -d at relation g + M, so the weighed error is
d r^g (1 - r^M), with M roots. It also shifts the forwarded entries of the dealing that holds the first coin.
  honest     no lie: the check must pass.
  adaptive   it reads the shares of the coin, then picks the f + 1 dealers that stay honest.
  static     control: the same lies, with the f corrupt dealers fixed before the run.
  no-shift   control: adaptive, but all shares lie on one polynomial.
  wide       the first mend, which the specification takes: the adaptive move over a prime near 2^40.
  fit-first  the second mend: the test of fit runs on a coin of its own before the first coin opens. The adaptive move.
  early      the same mend, and f dealers fall at that test, so the survivors stand before the coin shows.
             variants/fit_first_inputs.py plays this mend with its tags, and the choice among f + 1 views that it leaves.
There is no extension field here: the primes stand for P^4 and P^8. Drawn values stand for streams, pads and tags are left
out, the relations are 80 products, and the coin of the early test of fit is ideal.
"""
import itertools, random, sys
from math import comb, isqrt, log2

f, RUNS, seed = (int(x) for x in (sys.argv[1:4] if len(sys.argv) > 3 else (5, 1000, 1)))
SMALL, WIDE, M, G, M1, M2 = 1048897, 1100184921793, 64, 80, 8, 10
rnd, parties, width = random.Random(seed), list(range(1, 2 * f + 2)), f + 1


def lag(points, x):
    out = []
    for a in points:
        w = 1
        for b in points:
            if b != a:
                w = w * (x - b) * pow(a - b, -1, p) % p
        out.append(w)
    return out


def dot(a, b): return sum(x * y for x, y in zip(a, b)) % p


SEEDED = {i: [parties[(k + 1 + t) % len(parties)] for t in range(width)] for k, i in enumerate(parties)}
AT2 = list(range(2 * M2 + 1))


def field(prime):
    global p, L, EXT, SETS, AT1, W1, W2, SPREAD, POWER
    p = prime
    assert all(p % d for d in range(2, isqrt(p) + 1)) and (p - 1) % M == 0 and (p - 1) % (2 * M1) == 0
    L = dict(zip(parties, lag(parties, 0)))
    EXT = {x: lag(parties[:width], x) for x in [0] + parties}
    SETS = [(H, lag(H, 0)) for H in itertools.combinations(parties, width)]
    root = next(x for x in range(2, 99) if all(pow(x, (p - 1) // r, p) != 1 for r in range(2, 2000) if (p - 1) % r == 0))
    w = pow(root, (p - 1) // (2 * M1), p)
    AT1 = [pow(w, 2 * j, p) for j in range(M1)] + [pow(w, 2 * j + 1, p) for j in range(M1 - 1)]
    W1, W2 = {e: lag(AT1[:M1], e) for e in AT1}, {e: lag(AT2[:M2 + 1], e) for e in AT2}
    SPREAD = {i: {j: lag(SEEDED[i], j) for j in parties} for i in parties}
    POWER = {i: [pow(i, h, p) for h in range(width)] for i in parties}


FIRST = -(-3 * G // width) * width          # factors and masks fill whole dealings, so the coin starts one
COUNT = FIRST + 3 + (2 * M1 - 2) + 2 + 2 * M2 + 1


def fit(shares):
    base = [shares[i] for i in parties[:width]]
    return dot(EXT[0], base) if all(dot(EXT[x], base) == shares[x] for x in parties) else None


def deal(shift):
    """The shares, and the errors in them, which the coordinator knows."""
    out, err = {j: [] for j in parties}, {j: [0] * width for j in parties}
    for g in range(-(-COUNT // width)):
        got = {}
        for i in parties:
            values = [rnd.randrange(p) for _ in range(width)]
            got[i] = {j: dot(SPREAD[i][j], values) for j in parties}
            if shift and g == FIRST // width:   # only forwarded entries can be shifted
                for j in sorted(set(parties) - set(SEEDED[i]) - {i}):
                    e = rnd.randrange(p)
                    got[i][j] = (got[i][j] + e) % p
                    err[j] = [(a + b * e) % p for a, b in zip(err[j], POWER[i])]
        for j in parties:
            out[j] += [sum(POWER[i][h] * got[i][j] for i in parties) % p for h in range(width)]
    return out, err


def reveal(terms): return [sum(L[i] * terms[i][k] for i in parties) % p for k in range(len(terms[1]))]
def fold(ws, pieces): return [dot(ws, column) for column in zip(*pieces)]
def comb_sum(r, x): return (x[-1] + sum(pow(r, k + 1, p) * v for k, v in enumerate(x[:-1]))) % p


def products(W, at, first, x, y, z, masks):
    wanted = at[:first] + at[first + 1:]
    sums = reveal({i: [(dot(fold(W[e], x[i]), fold(W[e], y[i])) - m) % p for e, m in zip(wanted, masks[i])] for i in parties})
    out = {}
    for i in parties:
        h = [(a + m) % p for a, m in zip(sums, masks[i])]
        out[i] = h[:first] + [(z[i] - sum(h[first:len(x[i]) - 1])) % p] + h[first:]
    return out


def run(mode):
    sh, err = deal(mode not in ("honest", "no-shift"))
    allowed = SETS
    if mode == "static":
        allowed = SETS[:1]
    if mode in ("fit-first", "early"):
        r = rnd.randrange(p)
        c = {i: comb_sum(r, sh[i][:COUNT]) for i in parties}
        if mode == "early":     # all but f + 1 dealers fall, or all but f + 2 whose entries fit by luck, and list entries that fit
            kept = next((S for S in itertools.combinations(parties, f + 2) if dot(lag(S[:-1], S[-1]), [c[j] for j in S[:-1]]) == c[S[-1]]), SETS[0][0])
            c = {i: c[i] if i in kept else dot(lag(kept[:width], i), [c[j] for j in kept[:width]]) for i in parties}
            allowed = [x for x in SETS if set(x[0]) <= set(kept)]
        if fit(c) is None:
            return False
    x, y, m = ({i: sh[i][a * G:(a + 1) * G] for i in parties} for a in range(3))
    shown = reveal({i: [(a * b - c) % p for a, b, c in zip(x[i], y[i], m[i])] for i in parties})
    if mode != "honest":
        d = rnd.randrange(1, p)
        shown[3], shown[3 + M] = (shown[3] + d) % p, (shown[3 + M] - d) % p
        H = next((H for H, lam in allowed if pow(dot(lam, [sh[j][FIRST] for j in H]), M, p) == 1), allowed[0][0])
        for i in set(parties) - set(H):           # the fallen move onto the survivors' polynomials, from own shares and the errors
            ws = lag(H, i)
            for k in range(width):
                sh[i][FIRST + k] = (sh[i][FIRST + k] - err[i][k] + dot(ws, [err[j][k] for j in H])) % p
    own = {i: sh[i][FIRST:] for i in parties}
    r0 = fit({i: own[i][0] for i in parties})
    if r0 is None:
        return False
    pw = [pow(r0, k + 1, p) for k in range(G)]
    cut = lambda v: [v[j * M2:(j + 1) * M2] for j in range(M1)]
    xs = {i: cut([a * b % p for a, b in zip(pw, x[i])]) for i in parties}
    ys = {i: cut(y[i]) for i in parties}
    z = {i: dot(pw, [s + c for s, c in zip(shown, m[i])]) for i in parties}
    hs = products(W1, AT1, 0, xs, ys, z, {i: own[i][3:2 * M1 + 1] for i in parties})
    r1 = fit({i: own[i][1] for i in parties})
    if r1 is None:
        return False
    a, b = lag(AT1[:M1], r1), lag(AT1, r1)
    xs = {i: [[own[i][2 * M1 + 1]]] + [[v] for v in fold(a, xs[i])] for i in parties}
    ys = {i: [[own[i][2 * M1 + 2]]] + [[v] for v in fold(a, ys[i])] for i in parties}
    z = {i: dot(b, hs[i]) for i in parties}
    hs = products(W2, AT2, 1, xs, ys, z, {i: own[i][2 * M1 + 3:2 * M1 + 3 + 2 * M2] for i in parties})
    r2 = fit({i: own[i][2] for i in parties})
    if r2 is None or 1 <= r2 <= M2:
        return False
    a, b = lag(AT2[:M2 + 1], r2), lag(AT2, r2)
    fx, fy = fit({i: fold(a, xs[i])[0] for i in parties}), fit({i: fold(a, ys[i])[0] for i in parties})
    fz = fit({i: dot(b, hs[i]) for i in parties})
    if None in (fx, fy, fz) or fx * fy % p != fz:
        return False
    return fit({i: comb_sum(r0, sh[i][:COUNT]) for i in parties}) is not None


chosen = lambda prime: 1 - (1 - M / prime) ** comb(2 * f + 1, f)
plays = (("honest", SMALL, 1), ("adaptive", SMALL, chosen(SMALL)), ("static", SMALL, M / SMALL), ("no-shift", SMALL, M / SMALL),
         ("fit-first", SMALL, 0), ("early", SMALL, M / SMALL), ("honest", WIDE, 1), ("wide", WIDE, chosen(WIDE)))
for mode, prime, rate in plays:
    field(prime)
    n = 20 if mode == "honest" else RUNS
    print(f"f = {f}, p near 2^{log2(prime):.0f}, {mode}: {sum(run(mode) for _ in range(n))} of {n} pass, {rate * n:.1f} expected", flush=True)
