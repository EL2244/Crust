"""The dealt wrap (ideas/test-opened/dealt-wrap.md): rates, bytes, rounds and store per signature.

Run: python3 dealt_wrap_costs.py

An attempt passes three public tests: (a) the window on the response modulo M, (b) the window on the low part, (c) the count
of hints. A coarse opening sends the top bits of each share in stages. After a stage with b bits the sum is known up to an
error of deviation sqrt(T/12) 2^-b of the ring. A coefficient is cleared if it lies k deviations beyond the refused arc,
refused if it lies that far inside, and sent on to the next stage otherwise. Its chances come from true sums of T shares.
Polynomials open in groups, and the opening stops at the first group that refuses. The controls return two printed figures:
the first row of sealed attempts, and a row of the estimate on the map.
"""
from fractions import Fraction
from functools import cache
from math import comb, exp, log2, sqrt

import numpy as np

Q, BETA, G1, G2 = 8380417, 196, 2**19, 261888
M = next(n for n in range(2**20 - 576, 0, -1) if all(n % d for d in range(2, 1024)))
LANES = 11
KEY = -(-LANES * 20 // 8)                          # one value of F_M^11, in bytes
PA = (1 - 2 * BETA / M) ** 1280
ARC_Z, ARC_W = 2 * BETA / M, 1 - 16 * 523365 / Q
PB = (1 - ARC_W) ** 1536


def kept(up, down, lo, hi, samples=1500):
    """The share of attempts inside the window [lo, hi] with at most 55 counted hints, over sampled t0 and c."""
    r = np.random.default_rng(7)
    e = np.zeros((samples, 6, 256), dtype=np.int64)
    t0 = r.integers(-4095, 4097, e.shape)
    for i in range(samples):
        for j in r.choice(256, 49, replace=False):
            e[i] += r.choice((-1, 1)) * np.concatenate([-t0[i][:, 256 - j:], t0[i][:, :256 - j]], axis=1)
    e = e.reshape(samples, -1)
    pr = (np.clip(hi - (G2 - up - e), 0, None) + np.clip(down - G2 - e - lo + 1, 0, None)) / (hi - lo + 1)
    law = np.zeros((samples, 56))
    law[:, 0] = 1
    for k in range(1536):
        law[:, 1:] = law[:, 1:] * (1 - pr[:, k, None]) + law[:, :-1] * pr[:, k, None]
        law[:, 0] *= 1 - pr[:, k]
    return law.sum(1).mean()


PC = kept(10, 8, -261683, 261681)
P = PA * PB * PC
print(f"M = {M}, factor (2^20/M)^1280 = {(2**20 / M) ** 1280:.3f}, M^{LANES} = 2^{LANES * log2(M):.1f}")
print(f"(a) {PA:.4f}, (b) {PB:.4f}, (c) {PC:.4f}; an attempt signs with {P:.4f}, {1 / P:.2f} attempts")

rng = np.random.default_rng(1)
N = 60000
SH = {T: rng.integers(0, 2**32, (T, N), dtype=np.int64) for T in (2, 3, 17, 67)}
POS, HALF = rng.random(N), np.arange(N) % 2 == 0
ERR = {}


def err(T, b):
    if (T, b) not in ERR:
        ERR[T, b] = ((SH[T] & (2 ** (32 - b) - 1)) - 2 ** (31 - b)).sum(0) / 2**32
    return ERR[T, b]


@cache
def coarse(T, arc, stages, k, exact):
    """Per coefficient: mean bits, chances of a refusal, a wrong refusal and a miss, and the undecided mass before each later stage.
    'exact' ends on the whole value."""
    reach, near = min(0.5, 2 * arc + (k + 6) * sqrt(T / 12) / 2 ** stages[0]), 2 * arc
    u = 2 * POS - 1                                 # half of the sample lies near the arc, and half beyond it
    x = np.where(HALF, u * near, np.sign(u) * (near + np.abs(u) * (reach - near)))
    wt = np.where(HALF, 4 * near, 4 * (reach - near)) / N
    live, refused, bits, left = np.ones(N, bool), np.zeros(N, bool), stages[0], []
    for j, b in enumerate(stages):
        if j:
            left.append(wt[live].sum())
            bits += left[-1] * (b - stages[j - 1])
        last = j == len(stages) - 1
        y = np.abs((x - (0 if last and exact else err(T, b)) + 0.5) % 1 - 0.5)
        m = 0 if last else k * sqrt(T / 12) / 2**b
        refused |= live & (y <= arc / 2 - m)
        live &= (y > arc / 2 - m) & (y <= arc / 2 + m)
    inside = np.abs(x) <= arc / 2
    f, wrong, missed = wt[refused].sum(), wt[refused & ~inside].sum(), wt[inside & ~refused].sum()
    scale = arc / wt[inside].sum()                  # the sample's share of the arc, set to the true one
    return bits, (f - wrong) * scale + wrong, wrong, missed * scale, tuple(left)


def groups(n, per, f, left=()):
    """Polynomials that open, rounds, bitmaps and the chance that none fails, with 'per' of the n polynomials in a group.
    A later stage takes a round, and a bitmap per polynomial, only if some coefficient of the group is undecided."""
    sizes = [min(per, n - i) for i in range(0, n, per)]
    alive, opened, rounds, maps = 1.0, 0.0, 0.0, 0.0
    for s in sizes:
        later = sum(1 - (1 - x) ** (256 * s) for x in left)
        opened, rounds, maps, alive = opened + alive * s, rounds + alive * (1 + later), maps + alive * s * later, alive * (1 - f) ** (256 * s)
    return opened, rounds, maps, alive


def response(T, stages, k, per):
    """Bytes, rounds and request bytes up to the verdict of (a), and the bytes and rounds for the rest on a pass."""
    if not stages:
        opened, ran, _, _ = groups(5, per, ARC_Z)
        return opened * 640, ran, 0, 0, 0, 1.0
    bits, f, wrong, missed, left = coarse(T, ARC_Z, stages + (20,), k, True)
    opened, ran, maps, alive = groups(5, per, f, left)
    return opened * 32 * bits, ran, 32 * maps, 160 * (20 - bits), 1, alive / PA


ASK, OPEN, RQ = 72, 32 + 768 + 64, 65               # received: name and digest; key, high bits, second digest; the message


def form1(T, zs, k, per):
    b, r, got, rest, rr, over = response(T, zs, k, per)
    n = 1 / P
    return (n * (32 + b + PA * over * rest) + KEY, n * (1 + r + PA * over * rr) + 1, n * (RQ + ASK + OPEN + got) + 3200 + 3648, n)


def form2(T, ws, kw, perw, zs, kz, perz):
    bits, f, wrong, missed, left = coarse(T, ARC_W, ws, kw, False)
    opened, ran, maps, alive = groups(6, perw, f, left)
    b, r, got, rest, rr, over = response(T, zs, kz, perz)
    n = 1 / (P * (1 - wrong / (1 - ARC_W)) ** 1536)
    sent = n * (32 + opened * 32 * bits + alive * (b + PA * over * rest + PA * KEY)) + KEY
    rounds = n * (1 + ran + alive * (r + PA * over * rr + PA)) + 1
    return sent, rounds, n * (RQ + ASK + OPEN + 32 * maps + alive * (got + PA * 3200)) + KEY + 3648, n


def best(f, grid):
    return min((f(*g) + (g,) for g in grid), key=lambda row: row[0])


def show(name, row, store):
    print(f"   {name}: sent {row[0] / 1e3:.1f} kB, rounds {row[1]:.1f}, received {row[2] / 1e3:.1f} kB, attempts {row[3]:.2f}, store {row[3] * store / 1e3:.0f} kB" + (f"  {row[4][1:]}" if len(row) > 4 else ""))


S1 = 768 + 3648 + 64 + KEY
S2 = S1 + 1536 * 18 // 8 + 64
KS = (2.0, 2.5, 3.0)
print(f"store per attempt: {S1} B (V beside the high bits), {S2} B (low part first)")
for T in (2, 3, 17, 67):
    print(f"T = {T}")
    show("V beside w1, response whole", form1(T, (), 0, 5), S1)
    show("V beside w1, response by polynomial", form1(T, (), 0, 1), S1)
    zt = best(form1, [(T, (b,), k, 5) for b in range(3, 10) for k in (2.5, 3.0, 3.5)])
    show("V beside w1, top bits first", zt, S1)
    two = [(a, b) for a in range(3, 9) for b in (15, 16, 17, 18)]
    low = best(form2, [(T, w, k, 6, (), 0, 5) for w in two for k in KS])
    show("low part first, two stages, response whole", low, S2)
    w, k = low[4][1:3]
    show("the same, top bits of the response first", form2(T, w, k, 6, zt[4][1], zt[4][2], 5), S2)
    three = [(a, b, c) for a in range(2, 8) for b in range(a + 2, a + 5) for c in (16, 18)]
    show("three stages, all at once", best(form2, [(T, w, k, 6, zt[4][1], zt[4][2], 5) for w in three for k in KS]), S2)
    low3 = best(form2, [(T, w, k, 2, zt[4][1], zt[4][2], 5) for w in three for k in KS])
    show("three stages, two polynomials at a time", low3, S2)
    four = [(a, a + 1, a + 3, a + 5, c) for a in range(1, 6) for c in (16, 18)]
    z2 = [(a, a + 2) for a in range(3, 7)]
    low5 = best(form2, [(T, w, k, 1, z, 3.0, 1) for w in four for k in KS for z in z2])
    show("five stages, one polynomial at a time", low5, S2)
    fine = best(form2, [(T, tuple(range(a, 14)) + (18,), k, 1, tuple(range(b, 13)), 3.0, 1) for a in range(1, 6) for k in KS for b in range(2, 7)])
    show("one bit per stage, one polynomial at a time", fine[:4], S2)


def parallel(m, per_attempt, first_rounds, p_go, go_bytes, go_rounds, p_sign, got, got_go):
    """m attempts in a request share their first rounds; those that go on are taken one at a time until one signs."""
    s = p_go * p_sign
    requests = 1 / (1 - (1 - s) ** m)
    goes = 1 / p_sign
    return (requests * m * per_attempt + goes * go_bytes + KEY, requests * first_rounds + goes * go_rounds + 1,
            requests * (RQ + m * got) + got_go, requests * m)


print("V beside w1, response whole, parallel attempts (any T)")
for m in (1, 4, 8, 12):
    show(f"m = {m}", parallel(m, 3232, 2, P, 0, 0, 1, ASK + OPEN, 6848), S1)
print("the same, with the first round of the next attempts sent beside the responses (any T)")
for r in (1, 2, 3):
    waves = 1 / (1 - (1 - P) ** r)
    show(f"{r} response(s) a round", (r * waves * 3200 + r * (waves + 1) * 32 + KEY, 2 + waves, (waves + 1) * (RQ + r * ASK) + waves * r * OPEN + 6848, r * (waves + 1)), S1)


def more_than(j):
    law = lambda n, p: [comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(j + 1)]
    a, b = law(1280, Fraction(4 * BETA, M)), law(1536, Fraction(12864, Q))
    return 1 - sum(a[i] * b[k] for i in range(j + 1) for k in range(j + 1 - i))


E = log2(397) / 8
print("a filter on slots in front (any T)")
for J in (21, 24, 28, 32):
    att, keyed, blind = 32 + -(-J * E // 1) + 2, 32 + (J * 653 + 257) * E, 32 + (J * (653 + 2816) + 257 + 2816) * E
    go = PA * PB + (1 - PA * PB) / 397
    print(f" J = {J}: overflow 2^{log2(more_than(J)):.2f}; an attempt sends {att:.0f} B; store {(S1 + keyed) / 1e3:.1f} kB, or {(S1 + blind) / 1e3:.1f} with no key at the dealer")
    for m in ((1, 4, 8, 12) if J == 28 else (1,)):
        row = parallel(m, att, 3, go, 3200, 1, P / go, ASK + OPEN + att - 34, 6848)
        show(f"m = {m}", row, S1 + keyed)
        if m in (1, 12):
            print(f"      with no key at the dealer the store is {row[3] * (S1 + blind) / 1e3:.0f} kB")

load = 1792 * 9 * 9 * 23 / 8 + 3200 + 256 * KEY + 27 * KEY
print(f"once per set: store {load / 1e3:.0f} kB (and 4.4 for the low part first); a signer sends {(3680 + 26) / 1e3:.1f} kB and receives {(3680 + 26 + 96) / 1e3:.1f}")
print(f"a second short key, two rows tested: 2^{1280 * log2(9) + 2 * 179 * log2(9 / Q):.0f}; one row: 2^{1280 * log2(9) + 179 * log2(9 / Q):.0f}; "
      f"a void load: {1 - (1 - 8 / Q) ** 1280:.4f}, or {1 - (1 - 8 / Q) ** 2816:.4f} with both parts")
print(f"   with the key at the dealer there is no load, and the store takes {(3200 + 283 * KEY) / 1e3:.1f} kB per set")
for T in (2, 3, 17, 67):
    own = [3232 + KEY, 3232 + 2 * KEY + 4416, 3232 + KEY + (28 * 655 + 257) * E]
    print(f"   T = {T}: the dealer expands " + ", ".join(f"{T * x / P / 1e3:.0f}" for x in own) + f" kB per signature in the three forms; sealed attempts {T * 225714 * 5.14 / 1e6:.1f} MB")
own = 3232 + KEY + (28 * (655 + 2816) + 257 + 2816) * E
per_set = 11 * (1280 + 54 + 256) * 20 / 8 + 3680 + 3200 + 26 + 1792 * 10 * 9 * 23 / 8
print(f"   the filter with no key at the dealer: {17 * own / P / 1e6:.1f} MB at T = 17; loading expands {per_set / 1e6:.2f} MB for each party; t0 takes {1536 * 13 / 8e3:.1f} kB")
print(f"   the store is below that of one number (30.2 kB, and 7.6 per set) from {(load - 7600) / (30200 - S1 / P):.0f} signatures per set on")
print(f"   2^57 attempts are 2^{57 + log2(P):.1f} signatures, and 2^70 are 2^{70 + log2(P):.1f}; factors "
      + ", ".join(f"{exp(2.0 ** (c - e)):.1f}" for c, e in ((36, 36.4), (45, 45.0), (57, 57.3), (70, 70.4))) + " at 21, 24, 28 and 32 slots")
pa, pb = (1 - 2 * 165 / M) ** 1280, (1 - ARC_W + 32 * 31 / Q) ** 1536
p165, go165 = pa * pb * PC, pa * pb + (1 - pa * pb) / 397
print(f"   at a margin of 165: whole responses {(3232 / p165 + KEY) / 1e3:.1f} kB ({1 - (3232 / p165 + KEY) / (3232 / P + KEY):.2f} less); "
      f"the filter {1 - (65 / p165 + 3200 * go165 / p165) / (65 / P + 3200 * (PA * PB + (1 - PA * PB) / 397) / P):.2f} less")

print("V opened ahead by helpers (sketch)")
n = 1 / 0.181
whole = n * (883 + 3680 + 4416)
print(f"   helped Gyre: openings {whole / 1e3:.1f} of 52 kB; without the low part {(52000 - n * 4416) / 1e3:.1f} kB")
print(f"   Nunatak by three helpers: {(6.4 * (1152 + 4416) + 1.7 * 3680) / 1e3:.1f} kB; V ahead, no reuse {6.4 * (1152 + 3680) / 1e3:.1f}, or {6.4 * (64 + 3680) / 1e3:.1f} with seeds for the high bits")
w17 = best(form2, [(17, w, k, 6, (), 0, 5) for w in two for k in KS])
bits = coarse(17, ARC_W, w17[4][1], w17[4][2], False)[0]
print(f"   the same with a coarse low part ({bits:.1f} bits) and V under a lock: {(6.4 * (1152 + 192 * bits) + 1.7 * 3680 + 200) / 1e3:.1f}, or {(6.4 * (64 + 192 * bits) + 1.7 * 3680 + 200) / 1e3:.1f} with seeds for the high bits")

pn = ((2 * (G1 - BETA) - 1) / (2 * G1)) ** 1280 * (16 * (2 * (G2 - BETA) - 1) / Q) ** 1536
row = parallel(1, 81, 3, pn, 3200, 1, 259 / 260, 0, 0)
print(f"control, sealed attempts: {(row[0] - KEY) / 1e3:.1f} kB in {row[1] - 1:.1f} rounds (printed 3.6 and 16.4); at a pass rate of 0.59: {(parallel(1, 81, 3, 0.59, 3200, 1, 259 / 260, 0, 0)[1] - 1):.1f} rounds")
print(f"control, the stock count of hints: {1 - kept(0, 0, -261691, 261691):.4f} over 55 (printed 0.0038); with the bound moved by 2,000: {1 - kept(2000, 2000, -261691, 261691):.4f}")
f_low, f_z = 1 - (0.185 / 0.62) ** (1 / 1536), 1 - 0.62 ** (1 / 1280)
print(f"control, the estimate's stops at 23 bits: {((32 + groups(6, 1, f_low)[0] * 736) / 0.185 + groups(5, 1, f_z)[0] * 736 / 0.62) / 1e3:.1f} kB (printed 20.4); with no stop {((32 + 4416) / 0.185 + 3680 / 0.62) / 1e3:.1f}")
