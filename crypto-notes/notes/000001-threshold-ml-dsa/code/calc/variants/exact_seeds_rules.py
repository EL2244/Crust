"""Yedoma (proofs/yedoma.md), after the message: exact checks of the tables and of what a lie shows. Each rule has a control that drops it.
All checks run on values, with no party and no message. The last one reads one polynomial of s2 and recovers no key.

Run: python3 exact_seeds_rules.py
"""
import numpy as np
from _fips204 import high_bits
Q, G, P = 8380417, 523776, 1021
bad = []
def check(name, ok):
    print(("ok   " if ok else "FAIL ") + name); bad.extend([] if ok else [name])
fail = lambda x, m=P: (x + 196) % m < 393
E = np.arange(-196, 197)

a = np.arange(-512, 513)
check("the test modulo 1,021 is |a + e| <= 196 for all a in [-512, 512] and all e", all((fail(a + e) == (abs(a + e) <= 196)).all() for e in E))
check("control: modulo 701 it is not", not all((fail(a + e, 701) == (abs(a + e) <= 196)).all() for e in E))
spread = lambda zone, m, es=(-196, -40, 0, 40, 196): max(np.ptp([fail(zone + e + d, m).sum() for e in es]) for d in range(m))
check("on the zones [-509, 511] and [-508, 512] each shifted test refuses 393, whatever e is", spread(np.arange(-509, 512), P) == 0 == spread(np.arange(-508, 513), P))
print("     control: on all 1,024 values the count moves with e by up to", spread(np.arange(-512, 512), P), "; on [-392, 392] by", spread(np.arange(-392, 393), P), "(by", spread(np.arange(-392, 393), P, (-40, 40)), "between e = 40 and -40)")

def form(rows):                              # Mark on one-hot vectors A and B of a number n < 1,088 that is not reduced: constant rows, and one product for each of the first other rows
    n = np.arange(34 * 32); A, B = np.eye(34, dtype=int)[n // 32], np.eye(32, dtype=int)[n % 32]
    x = np.arange(-708, 709); wrong = worst = 0      # x = a + e on integers
    for v in range(P):
        T = fail(n + v).reshape(34, 32); full = T.all(1); some = np.flatnonzero(T.any(1) & ~full); worst = max(worst, len(some))
        F = (A @ full + sum(A[:, h] * (B @ T[h]) for h in some[:rows])) % 2
        for name in ((x - v) % P, (x - v) % P + P):      # both names of n, where the second is under 1,088
            live = name < len(n); wrong += (F[name[live]] != (abs(x[live]) <= 196)).sum()
    return wrong, worst
wrong, worst = form(3)
check("the form is |a + e| <= 196 for each reply and both names, with at most %d products" % worst, wrong == 0 and worst <= 3)
check("control: with two products it errs in %d cases" % (w := form(2)[0]), w > 0)

def tv_mod_q(e1, e2):                        # a mask modulo q, tables on the low ten bits, a true reply near 0 and a false one elsewhere
    a = np.arange(-512, 512); t = 0
    for v in range(0, 708, 7):
        cnt = [[fail(((v - (a + e)) % Q) * -1 + v + d, 1024).sum() for d in range(0, 1024, 3)] for e in (e1, e2)]
        t += np.abs(np.array(cnt[0]) - np.array(cnt[1])).max() / 1024
    return t * 7 * 2 / Q
print("     a mask modulo q with no check: a lie moves the verdict by 2^%.1f a slot between e = 40 and -40" % np.log2(tv_mod_q(40, -40)))

def tv_V(lo, hi, W, shift):                  # V = u + m on one place, u on [lo, hi) moved by e or not
    box = lambda e: np.convolve(np.r_[np.zeros(400 + e), np.ones(hi - lo), np.zeros(400 - e)] / (hi - lo), np.ones(W) / W)
    return np.abs(box(shift) - box(-shift)).sum() / 2
print("     V with no check before it: %.3f an attempt between e = 18 and -18" % (1536 * tv_V(0, G, 1024, 18)))
kap = np.arange(G)
check("V after a true pass: u runs over the same 523,383 values for each e", all(((kap + e)[(kap + e >= 197) & (kap + e <= G - 197)][[0, -1]] == [197, G - 197]).all() for e in (-196, -18, 0, 196)))

def count(R, rule):                          # sure and doubtful places against the hint of FIPS 204, near each cut, in all 16 cells
    wrong = 0
    for e1 in (-200704, -16500, -198, -197, -196, -1, 1, 197, 198, 199, 16500, 200704):
        for w1 in range(16):
            cut = e1 if e1 > 0 else G + e1 + (w1 == 0 and rule)
            u = np.clip(np.arange(cut - R - 3, cut + R + 3), 197, G - 197); r0 = G // 2 - u
            true = high_bits(w1 * G + r0 + e1) != w1      # the cell is one value longer at w1 = 0
            hint = lambda x: x < cut if e1 > 0 else x >= cut
            for m in (0, 1, R // 2, R):
                V = u + m; lo, hi = hint(np.maximum(V - R, 197)), hint(np.minimum(V, G - 197))
                wrong += (np.where(lo == hi, lo, hint(V - m)) != true).sum()
    return wrong
check("the count of hints is exact near each cut", count(9 * 1023, True) == 0)
print("     control: with no extra value in cell 0,", count(9 * 1023, False), "wrong hints")
e1 = np.r_[-200704:0, 1:200705]; cuts = [np.where(e1 > 0, e1, G + e1 + (w1 == 0)) for w1 in range(16)]
check("the cut is exact for each value of c t0 up to 200,704 in size, in all cells", all(((high_bits(w1 * G + G // 2 - u + e1) != w1) == np.where(e1 > 0, u < cut, u >= cut)).all() for w1, cut in enumerate(cuts) for u in (np.clip(cut + d, 197, G - 197) for d in (-1, 0))))

def read_key(attempts, checked):             # V on one polynomial of s2: only places near the ends of the range are drawn
    rng = np.random.default_rng(3); s = rng.integers(-4, 5, 256); ext = np.r_[-s, s]; W, Z, score = 1024, 1400, np.zeros(512)
    left = int(attempts * 256 * 2 * Z / G)
    while left > 0:
        n = min(left, 200000); left -= n
        pos = np.argsort(rng.random((n // 50, 256)), 1)[:, :49].repeat(50, 0); n = len(pos)
        sg, i = rng.choice([-1, 1], (n, 49)), rng.integers(0, 256, n)
        idx = 256 + i[:, None] - pos; e = (sg * ext[idx]).sum(1)
        top = rng.random(n) < .5; kap = np.where(top, G - 1 - rng.integers(0, Z, n), rng.integers(0, Z, n)); u = kap + e
        V = u + rng.integers(0, W, n); keep = (u >= 197) & (u <= G - 197) if checked else np.ones(n, bool)
        w = np.where(keep, (V >= G - 197).astype(int) - (V < 197 + W), 0)
        np.add.at(score, idx.ravel(), (sg * w[:, None]).ravel())
    return np.corrcoef(score[256:] - score[:256], s)[0, 1]
a, b = read_key(2 ** 22, False), read_key(2 ** 22, True)
check("V with no check before it correlates with s2 after 2^22 attempts (%.2f), and after true passes it does not (%.2f)" % (a, b), a > .8 and abs(b) < .2)
print("     these attempts are of all kinds, and %.2f of them fail on the low part" % (1 - (1 - 393 / G) ** 1536))
assert not bad
