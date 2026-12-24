#!/usr/bin/env python3
"""Doublings, additions and multiplications on the chain of one verification, for several placements of the digits."""
import random
from common import *


def from_top(k, w):
    """Windows of w positions over the signed bits of k = 2k - k, from the highest one down."""
    m = [(2 * k >> j & 1) - (k >> j & 1) for j in range(k.bit_length() + 1)]
    out, p = [], len(m) - 1
    while p >= 0:
        if not m[p]:
            p -= 1
            continue
        q = max(p - w + 1, 0)
        d = sum(m[j] << j - q for j in range(q, p + 1))
        z = (d & -d).bit_length() - 1
        out.append((q + z, d >> z))
        p = q - 1
    assert value(out) == k and all(abs(d) < 1 << w - 1 for _, d in out)
    return out


def windows(N=5000):
    print(f"Windows from the top against windows from the low end, means over {N} scalars below n")
    print("curve  width  digits: low end, top   doublings saved")
    top = lambda d: max(p for p, _ in d)
    for c in CURVES.values():
        rnd = random.Random(1)
        ks = [rnd.randrange(1, c.n) for _ in range(N)]
        for w in range(5, 12):
            r = mean([(len(a), len(b), top(a) - top(b)) for k in ks for a, b in [(booth(k, w), from_top(k, w))]])
            print(f"{c.name}  {w:5}  {r[0]:15.1f} {r[1]:5.1f} {r[2]:17.1f}")
    print("[a]G + [b]P on one chain, with 16 and 256 entries (P-384) or 32 and 128 (P-521) for P and G: doublings saved")
    for name, P, G in (("p384", 16, 256), ("p521", 32, 128)):
        c, rnd = CURVES[name], random.Random(2)
        both = lambda f, a, b: max(top(f(a, width(G))), top(f(b, width(P))))
        r = mean([(both(booth, a, b) - both(from_top, a, b),) for _ in range(N) for a, b in [(rnd.randrange(1, c.n), rnd.randrange(1, c.n))]])
        print(f"{name}  widths {width(P)} and {width(G)}: {r[0]:.1f}")


def moeller(k, entries):
    """Number of digits by Moeller's rule: the wider window if its digit is in the table, else the narrower one."""
    w, p, out, x = (2 * entries - 1).bit_length(), 0, [], k
    signed = lambda x, w: (x + (1 << w - 1)) % (1 << w) - (1 << w - 1)
    while x:
        if x & 1:
            d = signed(x, w + 1) if abs(signed(x, w + 1)) < 2 * entries else signed(x, w)
            out.append((p, d)); x -= d
        x >>= 1; p += 1
    assert value(out) == k
    return len(out)


def fractional(N=500):
    c, rnd = CURVES["p521"], random.Random(8)
    ks = [rnd.randrange(1, c.n) for _ in range(N)]
    p, a, b = mean([(len(booth(k, width(32))), len(booth(k, width(128))), moeller(k, 224)) for k in ks])
    print(f"p521  digits of G below 256: {a:.1f}, below 448: {b:.1f}; digits of P: {p:.1f}; additions saved: {100 * (a - b) / (a + p - 1):.1f}%")


def halves(w, h):
    """w = lo + 2^h hi with both odd."""
    lo, hi = w & (1 << h) - 1, w >> h
    return (lo, hi) if hi & 1 else (lo - (1 << h), hi + 1)


def common_places(N=1000):
    print(f"\nAdditions on the chain for G and G' = [2^h]G: separate windows against common positions, means over {N} scalars")
    print("curve  entries for G, G'   separate  common   multiplications: separate, common")
    for name, e in (("p384", (256, 128)), ("p384", (256, 256)), ("p384", (2048, 2048)), ("p521", (128, 64)), ("p521", (128, 128))):
        c, h, rnd, rows = CURVES[name], HALF_BITS[name], random.Random(3), []
        for _ in range(N):
            w = half_size(c, rnd)[2]
            rows.append((len(booth(w & (1 << h) - 1, width(e[0]))) + len(booth(w >> h, width(e[1]))), len(cheapest_places(halves(w, h), e, lambda p: 1))))
        a, b = mean(rows)
        print(f"{name}  {e[0]:9}, {e[1]:4} {a:12.1f} {b:7.1f} {CHAIN * a:26.0f} {(CHAIN + SUM) * b:7.0f}")


def steer(k, occupied, entries):
    """The rule of figures/src/08-columns.py: a digit moves down to the nearest occupied position."""
    p = (k & -k).bit_length() - 1
    places, W = [p], entries.bit_length()
    while k >> p | 1 >= 1 << W:
        q = p + W
        while abs(digit(k, p, q + 1)) < 1 << W: q += 1
        z = [t for t in occupied if p + 4 <= t <= q]
        p = q if q in occupied or not z else max(z)
        places.append(p)
    assert value(at_places(k, places)) == k
    return places


def cheapest_pair(ks, entries, occupied):
    """(additions on the chain, affine sums) at the cheapest positions for two numbers chosen together."""
    top = max(k.bit_length() for k in ks)
    fits = [{a: {q for q in range(a + 1, min(a + 40, top) + 1) if abs(digit(k, a, q)) < 2 * e} for a in range(top + 1)} for k, e in zip(ks, entries)]

    def moves(i, a, p):
        """(digits at p, position of the last digit); -1 before the first digit, None after the last."""
        k, e = ks[i], entries[i]
        put = (1, None if abs(k >> p | 1) < 2 * e else p)
        if a is None: return [(0, None)]
        if a < 0: return [put if k >> p & 1 else (0, a)]
        return [put] * (p in fits[i][a]) + [(0, a)] * (max(fits[i][a]) > p)
    states = {(-1, -1): (0, 0, 0)}
    for p in range(top + 1):
        new = {}
        for (a, b), (m, chain, sums) in states.items():
            for x, A in moves(0, a, p):
                for y, B in moves(1, b, p):
                    c = int(x + y > 0 and p not in occupied)
                    t = (m + CHAIN * c + SUM * (x + y - c), chain + c, sums + x + y - c)
                    if t < new.get((A, B), (1 << 30,)): new[A, B] = t
        states = new
    return states[None, None][1:]


def placed(N=500):
    print(f"\nHalf-size scalars with joint digits for A and R: multiplications for the additions of G and G', means over {N} checks")
    print("The first two forms need no inversion besides the one in the root; the others need one more, which is not in the count.")
    print("curve  entries     separate  common | placed: by the rule, cheapest | whole check, separate")
    for name, e in (("p384", (256, 128)), ("p384", (256, 256)), ("p521", (128, 64)), ("p521", (128, 128))):
        c, h, rnd, rows = CURVES[name], HALF_BITS[name], random.Random(4), []
        for _ in range(N):
            u, v, w = half_size(c, rnd)
            J, lo, hi = set(joint(u, v)), w & (1 << h) - 1, w >> h
            g = steer(lo, J, e[0])
            k = steer(hi, J | set(g), e[1])
            new, both = len(set(g + k) - J), len(cheapest_places(halves(w, h), e, lambda p: 1))
            rows.append((len(booth(lo, width(e[0]))) + len(booth(hi, width(e[1]))), 0, both, both, new, len(g + k) - new, *cheapest_pair((lo, hi), e, J),
                         2 * ROOT_COST[name] + JOINT_TABLE + DOUBLING[name] * max(J) + CHAIN * (len(J) - 1)))
        r = mean(rows)
        m = [CHAIN * a + SUM * b for a, b in zip(r[:8:2], r[1:8:2])]
        print(f"{name}  {e[0]:3}, {e[1]:3} {m[0]:11.0f} {m[1]:7.0f} | {m[2]:19.0f} {m[3]:9.0f} | {r[8] + m[0]:21.0f}")


def plain(N=500):
    c, rnd, rows, P, G = CURVES["p384"], random.Random(5), [], 16, 256
    scaled, affine = cost("common/table-16-chain-121"), cost("common/table-16-affine-one-inversion")
    print(f"\n[a]G + [b]P on P-384 with 16 entries for P and 256 for G: multiplications for the table of P and all additions, means over {N} pairs")
    print(f"With the table of P at a common scale ({scaled}), a row of G costs one more on the chain and two more in a column sum.")
    for _ in range(N):
        a, b = rnd.randrange(1, c.n), rnd.randrange(1, c.n)
        sliding, fixed, row = [p for p, _ in booth(b, width(P))], list(range(0, 385, 5)), []
        n = len(booth(a, width(G)))
        row += [len(sliding), n, scaled + CHAIN * len(sliding) + (CHAIN + 1) * n, affine + CHAIN * (len(sliding) + n)]
        for cols, table, on, off in ((sliding, scaled, CHAIN + 1, SUM + 2), (sliding, affine, CHAIN, SUM), (fixed, scaled, CHAIN + 1, SUM + 2)):
            price = lambda p: off if p in cols else on
            g = cheapest_places([a], [G], price)
            row += [len(g), sum(p in cols for p in g), table + CHAIN * len(cols) + sum(map(price, g))]
        rows.append(row)
    r = mean(rows)
    line = lambda what, p, g, s, m, i: print(f"{what:58} {p:5.1f} {g:5.1f} {s:5.1f} {m:6.0f} {i:3} {m + i * INVERSION:7.0f}")
    print(f"{'':58} digits of P, G; sums; multiplications; inversions; total at {INVERSION} each")
    line("separate sliding windows", r[0], r[1], 0, r[2], 0)
    line("column sums, cheapest positions for G", r[0], *r[4:7], 1)
    line("column sums, digits of P at every fifth position", 77, *r[10:13], 1)
    line("affine table of P", r[0], r[1], 0, r[3], 1)
    line("affine table of P, column sums, cheapest positions for G", r[0], *r[7:10], 2)


windows(); fractional(); common_places(); placed(); plain()
