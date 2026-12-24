"""Ranges, windows, the regrouped carry and the constants of proofs/stateless-engine.md.

Run: python3 stateless_gyre_windows.py   (a few seconds)
"""
import sys
from fractions import Fraction
from itertools import product
from math import comb, log2

Q, BETA, G1, G2, Y0, V0, NL, NK = 8380417, 196, 2 ** 19, 261888, 523776, 261880, 1280, 1536
POOL_Y, POOL_W = 1288, 1544
bad = []


def check(name, holds, control=False):
    """holds must be true, and the control, a changed constant or rule, must be false."""
    ok = holds and not control
    print(("ok   " if ok else "FAIL ") + name)
    bad.extend([] if ok else [name])


def setting(seeds):
    """Hidden parts and whole ranges of m and m', the window on v, the margins for hints and the offset of m."""
    if seeds <= 127:
        width = max(9 * j for j in range(1, 114) if 9 * j // 2 * seeds <= 511)
        hid = (-(width // 2), width - 1 - width // 2)
        m, off = (seeds * hid[0], seeds * hid[1]), 511
    else:
        hid = m = (-288, 287)
        off = 288
    if seeds <= 4:
        return dict(hid=hid, m=m, off=off, hid2=(-4, 4), m2=(-4 * seeds, 4 * seeds), win=(-261675, 261675), up=16, down=16)
    return dict(hid=hid, m=m, off=off, hid2=(-9, 8), m2=(-9, 8), win=(-261683, 261682), up=9, down=8)


def fits(s):
    """The four facts on ranges in the proof of Lemma Y3, and the packing of m."""
    lo, hi = 8 * BETA // 8 - Y0, (Q - 8 * BETA - 1) // 8 - Y0
    z = max(-(lo - s["m"][1]), hi - s["m"][0]) < G1 - BETA
    r = max(-(s["win"][0] - s["m2"][1]), s["win"][1] - s["m2"][0]) < G2 - BETA
    inside = 16 * (s["win"][0] + V0) - 15 >= 16 * BETA and 16 * (s["win"][1] + V0) + 15 + 16 * BETA < Q - 255
    hints = s["up"] >= -s["m2"][0] and s["down"] >= s["m2"][1]
    return z and r and inside and hints and 0 <= s["m"][0] + s["off"] and s["m"][1] + s["off"] < 1024


print("Ranges")
every = [setting(n) for n in range(4, 130)]
s4 = setting(4)
check("the facts on ranges hold for each number of seeds from 4 to 129; controls: a sum that reaches -512, Gyre's window or margins at four seeds",
      all(map(fits, every)), fits(dict(s4, m=(-512, 500), off=512)) or fits(dict(s4, win=(-261683, 261682))) or fits(dict(s4, up=9, down=8)))
check("each hidden part of m has a multiple of 9 values", all((s["hid"][1] - s["hid"][0] + 1) % 9 == 0 for s in every))


def decompose(w):
    w %= Q
    low = w % (2 * G2)
    low -= 2 * G2 * (low > G2)
    return (0, low - 1) if w - low == Q - 1 else ((w - low) // (2 * G2), low)


def edges(s):
    """One coefficient at the ends of all ranges: the attempt finds the high bits and the low part of the stock pass."""
    inv, n = pow(16, -1, Q), 0
    lo, hi = s["win"]
    for o, e2, w1, v, m2, u in product((0, -1, -128, -255), (-BETA, 0, BETA), range(16), (lo, lo + 1, 0, hi - 1, hi), range(s["m2"][0], s["m2"][1] + 1), (0, 1, 8, 15)):
        psi2 = 16 * (v + V0) + u - w1
        x = (psi2 + 16 * e2) % Q
        lift = x - Q * (x >= o + Q)
        w = ((x - u) * inv - V0 - m2) % Q
        if lift != psi2 + 16 * e2 or (u - lift) % 16 != w1 or decompose(w)[0] != w1 or decompose(w - e2) != (w1, v - m2) or abs(v - m2) >= G2 - BETA:
            return 0
        for e in (G2 - (v - m2) + 1, -G2 - (v - m2) - 1, G2 - v - s["up"], -G2 - v + s["down"] + 1):
            if decompose(w - e2 + e)[0] != w1 and not (v + s["up"] + e > G2 or v - s["down"] + e <= -G2):
                return 0
        n += 1
    return n


n4, n7 = edges(s4), edges(setting(21))
check("one coefficient at the ends of the ranges: %d cases at four seeds, %d beyond; controls: a window wider by one, a margin of 15" % (n4, n7),
      n4 and n7, edges(dict(s4, win=(-261676, 261675))) or edges(dict(s4, win=(-261675, 261676))) or edges(dict(s4, up=15)) or edges(dict(s4, down=15)))


def carry(d, r, u, less=15):
    """E by rounds 2, 5 and 8 to 13. Each round reads values of earlier rounds only."""
    b, ub, th = [r >> i & 1 for i in range(23)], [u >> i & 1 for i in range(4)], (Q - d) >> 8
    r2 = [ub[i] * b[i] for i in range(4)], [b[2 * j + 10] * b[2 * j + 9] for j in range(7)]
    same, gap = [1 - ub[i] - b[i] + 2 * r2[0][i] for i in range(4)], [b[i] - ub[i] for i in range(4)]
    sg1 = gap[1] + same[1] * gap[0]
    sg2 = gap[2] + same[2] * sg1
    eq, gt = [], []
    for j in range(7):
        hi, lo, both, t = b[2 * j + 10], b[2 * j + 9], r2[1][j], th >> (2 * j + 1) & 3
        is_ = [1 - hi - lo + both, lo - both, hi - both, both]
        eq.append(is_[t])
        gt.append(sum(is_[t + 1:]))
    r9 = eq[0] * (b[8] if th & 1 else 1), eq[4] * eq[3], eq[6] * gt[5], eq[6] * eq[5], same[3] * sg2
    sg3 = gap[3] + r9[4]
    r10 = eq[1] * (gt[0] + r9[0]), sg3 * sg3
    k = 16 * r10[1] - less
    r11 = eq[2] * (gt[1] + r10[0]), r9[3] * k
    r12 = eq[4] * gt[3] + r9[1] * (gt[2] + r11[0])
    r13 = (gt[6] + r9[2]) * k + r11[1] * (gt[4] + r12)
    return u - r % 16 + 8 * (r10[1] + sg3) + 16 * (1 - r10[1]) + r13


def rounds(less=15):
    """D at the ends and with each bit of theta set or clear, and R at each bit's distance from the edge."""
    thetas, n = {0, 1, Q >> 8, (Q >> 8) - 1} | {t for i in range(15) for t in (1 << i, 0x2aaa ^ 1 << i, 0x5555 ^ 1 << i, 0x3fff ^ 1 << i)}, 0
    for th in sorted(t for t in thetas if t <= Q >> 8):
        for d in {Q - 256 * th - j for j in (0, 1, 255)}:
            if not 0 <= d < Q:
                continue
            o = d + 256 * th - Q
            for top in {th, th - 1, th + 1, 0, Q >> 8} | {th ^ 1 << i for i in range(15)}:
                for low, u in product((0, 5, 10, 255), (0, 5, 10, 15)):
                    r = 256 * top + low
                    if not 0 <= r < Q:
                        continue
                    x = (d + r) % Q
                    lift, e = x - Q * (x >= o + Q), carry(d, r, u, less)
                    if not 1 <= e <= 16 or (e - d - u + lift) % 16:
                        return 0
                    n += 1
    return n


def digit(less=15):
    """All values of u, R mod 16 and wrap: the regrouped digit is that of the specification."""
    sign = lambda a: (a > 0) - (a < 0)
    return all(u - r + wrap + 8 * (s * s + s) + 16 * (1 - s * s) * (1 - wrap) == u - r + 8 * (s * s + s) + 16 * (1 - s * s) + (16 * s * s - less) * wrap
               for u, r, wrap in product(range(16), range(16), (0, 1)) for s in [sign(r - u)])


print("The carry")
check("the regrouped digit equals the digit of A.6 in all 512 cases; control: 16 for 15", digit(), digit(16))
n = rounds()
check("E lies in [1, 16] and E - D = u - lift(x) mod 16 in %d cases; control: 16 for 15" % n, n, rounds(16))


def tail(n, p, k):
    """The chance of k or more events among n, exact."""
    return 1 - sum(comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k))


def lg(x): return log2(x.numerator) - log2(x.denominator)


print("Constants")
drop = 1 - Fraction(Q, 2 ** 23) * Fraction(Q - 1, Q)
slots = tail(POOL_Y, drop, POOL_Y - NL + 1) + tail(POOL_W, drop, POOL_W - NK + 1)
most, near_most, void_most = 0, Fraction(0), Fraction(0)
for parties in (4, 7, 10, 13):
    f = (parties - 1) // 3
    seeds, h = comb(parties, f), parties - f
    s = setting(seeds)
    bits = 23 * (POOL_Y + POOL_W) + 4 * POOL_W + 3 + (NK if seeds > 4 else 0) + (6 * NL if seeds > 127 else 0)
    trits = (2 * NK + 3 if seeds > 4 else 0) + (2 * NL if seeds > 127 else 0)
    checks = bits + trits + 2 * (POOL_Y + POOL_W) + 10 * POOL_W, POOL_Y + 2 * POOL_W + trits, 12 * NK + 308
    near = Fraction((s["hid"][1] - s["hid"][0] + 1) ** NL * (s["hid2"][1] - s["hid2"][0] + 1) ** NK, Q ** NK)
    void = slots + Fraction(comb(bits, 4) + comb(trits, 4), Q ** 4)
    most, near_most, void_most = max(most, *checks), max(near_most, near), max(void_most, void)
    print("  N = %d: %d seeds, hidden part of m %s, m in %s, hidden part of m' %s, m' in %s, window %s, margins %d and %d" % (parties, seeds, s["hid"], s["m"], s["hid2"], s["m2"], s["win"], s["up"], s["down"]))
    print("    values under the three checks %s, near 2^%.1f, void under 2^%.2f, hidden keys %d, followed fields in key generation %d" % (checks, lg(near), lg(void), 1 + h * (h + 1) // 2, parties * comb(parties - 1, f)))
check("products at N = 13 add up to the 134,485 of the count of costs", most + POOL_Y + 2 * POOL_W + 5635 + 11 * NK + 308 == 134485, most + POOL_Y + 2 * POOL_W + 5635 + 12 * NK + 308 == 134485)
check("a slot is dropped with chance 2^-10", drop == Fraction(1, 1024))
check("M = %d, and M / q^16 < 2^-351; control: 2^-352" % most, Fraction(most, Q ** 16) < Fraction(1, 2 ** 351), Fraction(most, Q ** 16) < Fraction(1, 2 ** 352))
check("a uniform vector is near with chance under 2^-17000; control: 2^-17200", near_most < Fraction(1, 2 ** 17000), near_most < Fraction(1, 2 ** 17200))
check("an attempt is void with chance under 2^-14; control: 2^-15", void_most < Fraction(1, 2 ** 14), void_most < Fraction(1, 2 ** 15))
sys.exit(bool(bad))
