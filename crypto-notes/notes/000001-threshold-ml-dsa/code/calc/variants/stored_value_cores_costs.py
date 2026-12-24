"""Outside helpers on cores (ideas/test-opened/stored-value-cores.md): bytes, rounds and work per signature.

Run: python3 stored_value_cores_costs.py

The batch is counted on the units of _cores.py, with the masks, joint parts and rates of _plain_cores.py. h + 1 helpers in turn
hold masks and dithers. The hand-off and the staged openings are those of proofs/stored-value-cores.md. Batches have 32 attempts.
The search takes the least sum of a helper's bytes and twice a signer's. The controls cover the batch, with the signers put back among
the preparers, the signer's bytes and the count for leaders. No control covers the hand-off.
"""
import copy
import sys
from functools import cache
from math import ceil, comb, floor, log2, sqrt

import numpy as np

from _cores import E, Q, Engine
from _plain_cores import JOINT, best, element, gap, groups, masks, odd, rates

LOW, RESP, PAIR, SIZE, bad = 4416, 3680, 11 * 23 / 8 + 260 / 8, 32, []
rng, N = np.random.default_rng(1), 40000
SH = {T: rng.integers(0, 2**32, (T, N), dtype=np.int64) for T in (3, 17)}
POS, HALF = rng.random(N), np.arange(N) % 2 == 0


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


@cache
def coarse(T, arc, stages, k):
    """Per coefficient: mean bits, chance of a refusal and of a wrong one, as in stored_value_costs.py."""
    reach, near = min(0.5, 2 * arc + (k + 6) * sqrt(T / 12) / 2 ** stages[0]), 2 * arc
    u = 2 * POS - 1
    x = np.where(HALF, u * near, np.sign(u) * (near + np.abs(u) * (reach - near)))
    wt = np.where(HALF, 4 * near, 4 * (reach - near)) / N
    live, refused, bits = np.ones(N, bool), np.zeros(N, bool), stages[0]
    for j, b in enumerate(stages):
        if j:
            bits += wt[live].sum() * (b - stages[j - 1])
        y = np.abs((x - ((SH[T] & (2 ** (32 - b) - 1)) - 2 ** (31 - b)).sum(0) / 2**32 + 0.5) % 1 - 0.5)
        m = 0 if j == len(stages) - 1 else k * sqrt(T / 12) / 2**b
        refused |= live & (y <= arc / 2 - m)
        live &= (y > arc / 2 - m) & (y <= arc / 2 + m)
    inside = np.abs(x) <= arc / 2
    f, wrong = wt[refused].sum(), wt[refused & ~inside].sum()
    return bits, (f - wrong) * arc / wt[inside].sum() + wrong, wrong


PLAN = {(3, 2): ((4, 18), 2.5), (3, 3): ((3, 6, 18), 2.5), (17, 2): ((6, 18), 2.5), (17, 3): ((4, 7, 18), 2.5)}


def online(T, h, M, p, stages, blocks, at_once=1, ride=False):
    """A signer: sent, received, rounds; attempts, cores and nonces spent. Attempts at once share the rounds on the low part."""
    pw, ph, pz = p
    arc = round(1 - pw ** (1 / 1536), 6)
    bits, f, wrong = coarse(T, arc, *PLAN[T, stages])
    alive, ran = 1.0, 0.0
    for _ in range(blocks):
        ran, alive = ran + alive, alive * (1 - f) ** (1536 / blocks)
    n, seeds = 1 / (pw * ph * pz * (1 - wrong / (1 - arc)) ** 1536), 32 * (h + 1)
    goes, wv = n * alive, 1 / (1 - (1 - 1 / n) ** at_once)
    n = wv * at_once
    sent = n * (seeds + ran / blocks * 192 * bits + (64 + 32 * M) / SIZE) + goes * (seeds + 160 * (23 - bits)) + T * PAIR + seeds
    got = n * (105 + 768 + 64 + ran / blocks * 192 * (stages - 1) + (64 * (M + T) + 600) / SIZE) + RESP + 2 * LOW
    if ride:                                         # step 1 of the next attempt travels with the first stage, at one more attempt
        return sent + seeds + (64 + 32 * M) / SIZE, got + 940, n * ran * stages + goes + 2, n + 1, n * ran / blocks, goes
    return sent, got, wv * (1 + ran * stages) + goes + 1, n, n * ran / blocks, goes


def batch(e, b, bp, b2, digit, m, W, J, W2, J2, made, cores, nonces, among, on=0.0, tags=False):
    """kB sent and received by a preparer, and core-seconds; the lines follow price() of _plain_cores.py."""
    T, (pre, low, mk) = e.f + 1, digit
    c, y, a = e.core(bp, m, "binary", pre), e.nonce(b, m), e.attempt(23, 23, "binary", low, mk)
    (i1, r1), (i2, r2), (o1, k1), (o2, k2), (op, kp), s = odd(W), odd(W2), JOINT[J], JOINT[J2], element(e), 1280 / 1536
    cnt = lambda i: (o1 * s + o2) * op[i] + (k1 * s + k2) * kp[i]
    mine = (i1 * s + i2) * e.wit + (r1 * s + r2) * e.witr
    a.update(signer=(23 + mine) * T / among, every=a["every"] + cnt(0), down=a["down"] + cnt(1) + T * (i1 * s + i2) + (T * mine / e.M * (e.g - 2) if e.g else 0),
             stream=a["stream"] + cnt(2) + T * ((i1 + r1) * s + i2 + r2) * (e.known if e.g is None else e.elt / e.k), leaves=T * ((i1 + r1 + 3) * s + i2 + r2 + 4))
    per = made / SIZE
    fx = e.batch((1536 * (cores * c["rows"] + made * a["rows"]) + 1280 * nonces * y["rows"]) / per, (1536 * (cores * c["leaves"] + made * a["leaves"]) + 1280 * nonces * y["leaves"]) / per)
    rows = SIZE * 1536 * ((o1 + k1) * s + o2 + k2)
    if rows:
        fold = (30 * ceil(log2(rows / e.k) / 4) + 12) * E * (1 if e.k > 1 else (2 * e.f + 1) / e.M) * (1 + (e.tq / (e.M - e.f) if e.g else 0))
        fx["sent"], fx["down"], fx["stream"] = fx["sent"] + fold, fx["down"] + fold, fx["stream"] + 8 * fold * (e.elt if e.g else e.keys)
    fx["sent"] += SIZE * e.tags_ahead("binary") * tags
    e = copy.copy(e)
    e.T = among
    return e.total([(c, cores, 1536), (a, made, 1536), (y, nonces, 1280)], on, fx, per), (y["cut"], c["cut"])


def price(e, T, par, stages, blocks, at_once=1, first=False, ride=False):
    b, bp, b2, digit, m, W, J, W2, J2 = par
    h, M = e.f, e.M
    p = rates(h + 1, h + 1, e.nonce(b, m)["cut"], e.core(bp, m)["cut"], b2, W, J, W2, J2)
    sent, got, rounds, n, cores, non = online(T, h, M, p, stages, blocks, at_once, ride)
    if first:
        n = cores = non = SIZE
    (up, down, work), _ = batch(e, *par, n, cores, non, M)
    release = 160 * ceil(log2(8 * W)) + (ceil(1280 / floor(22.99 / log2(J))) * 23 / 8 if J > 1 else 0)
    hand = ((n * (LOW + 768 + release) + non * RESP) * (h + 1) + n * T * PAIR * (2 * h + 1)) / M + n * (64 + 32 * T) / SIZE
    work += 8 * T * (n * (LOW + 2 * PAIR * T) + non * RESP) * (h + 1) / M / (7.0e9 * 8 / 1.5)
    return up + hand / 1e3, sent / 1e3, got / 1e3, rounds, down, work, hand / 1e3, n, cores, non, (b, bp, b2, m["k"], W, J, W2, J2)


def search(e, T, stages, blocks, bar=65.6, more=None):
    ms = e.matrices()
    ms = sorted(ms, key=lambda m: e.total([(e.core(16, m), 1, 1536)])[0])[:2] + ms[:1]
    cost = lambda x: x[0] + 2 * x[1]
    rough = sorted(masks(e.f + 1, bar), key=lambda w: cost(price(e, T, (19, 17, 15, groups(e, 15)[0], ms[0], *w), stages, blocks)))[:5]
    par = min(((b, bp, b2, d, m, *w) for w in rough for m in ms for b in (17, 18, 19, 20) for bp in range(13, 19) for b2 in range(bp - 3, bp + 1) for d in groups(e, b2)),
              key=lambda x: cost(price(e, T, x, stages, blocks)))
    return price(e, T, par, stages, blocks, **(more or {}))


print("1. Controls")
e = Engine(25, 8, 9, 5, 5)
x = best(e, 1, 65.6, among=17)
b, bp, b2, pre, k, *w = x[8]
m = min((m for m in e.matrices() if m["k"] == k), key=lambda m: e.total([(e.core(16, m), 1, 1536)])[0])
y = batch(e, b, bp, b2, groups(e, b2)[0], m, *w, x[4] + 1, x[5], x[6], 17, 1e3 * x[7], True)[0][0]
check(f"nine sign in turns among 17 of 25, keys of five, one stage: {y:.0f} kB, where nunatak_plain_costs.py prints 224", abs(y / 224 - 1) < 0.01)
y = batch(e, b, bp, b2, groups(e, b2)[0], m, *w, x[4] + 1, x[5], x[4], 17, 1e3 * x[7], True)[0][0]
check(f"control: with no reuse of nonces the figure must differ: {y:.0f}", y > 260)
x = online(17, 2, 0, (0.2624, 0.9963, 0.5956), 2, 1)
y = x[0] - 17 * PAIR - 96 + 190 - 2 * x[3]
check(f"at the rates and releases of three helpers, two stages give {y / 1e3:.1f} kB in {x[2]:.1f} rounds (stored_value_costs.py: 14.2, 22.1)", abs(y / 14.2e3 - 1) < 0.03)



def leaders(M, f, T, b, bp, ur, uy, made, nonces, on, extra=0.0, **tags):
    """Leaders in the units of _cores.py: kB from the busiest party, or the mean if T = M."""
    e = Engine(M, f, f + 1, exact=False)
    c, y = e.core(bp, e.matrices()[0]), e.nonce(b, e.matrices()[0])
    y["show"] -= 2 * (f + 1)
    c["deal"] += f * (24 + ur + uy * 1280 / 1536)
    fx = e.batch(32 * 1536 * c["rows"] * 1.3, 32 * 1536 * 40 * f, **tags)
    fx["sent"] += extra
    e = copy.copy(e)
    e.T = T
    return e.total([(c, made, 1536), (y, nonces, 1280)], on, fx, made / 32)[0]


inside = lambda M, f, b, bp, ur, uy, fy, n, y: leaders(M, f, f + 1, b, bp, ur, uy, n, y, n * (768 + 32 * f + LOW) + y * (RESP + 32 * f) + (uy + fy + 3) * 160 * (f / 2 + 1), (y + 2 * n) * (f + 1) * 1024 / n, key_tags=11)
from _leaders_rows import SPARE, TABLE
x = [inside(M, *a, TABLE[a[0]][0], TABLE[a[0]][3]) for a, Ms in (((2, 19, 15, 4, 4, 5), (5, 8)), ((3, 19, 14, 5, 5, 3), (7, 11)), ((4, 19, 14, 5, 6, 2), (9, 14))) for M in Ms]
want = [v for f in (2, 3, 4) for v in (TABLE[f][1], SPARE[f])]
check(f"leaders who also sign, {[round(v) for v in x]}, lie 0 to 7% above {[round(v) for v in want]} of nunatak_leaders_costs.out", all(1 <= u / v < 1.07 for u, v in zip(x, want)))

ROWS = [("5; 2, seeds", Engine(5, 2, 3)), ("7; 3, seeds", Engine(7, 3, 4)), ("9; 4, seeds", Engine(9, 4, 5)), ("13; 4, seeds", Engine(13, 4, 5)),
        ("13; 4, seeds, packed by 3", Engine(13, 4, 5, None, 3)), ("13; 4, keys of 3, packed", Engine(13, 4, 5, 3, 3)), ("13; 4, pair keys, packed", Engine(13, 4, 5, 2, 3)),
        ("13; 6, seeds", Engine(13, 6, 7)), ("17; 8, seeds", Engine(17, 8, 9)), ("25; 8, seeds, packed by 5", Engine(25, 8, 9, None, 5)), ("25; 8, keys of 5, packed", Engine(25, 8, 9, 5, 5)),
        ("25; 8, keys of 3, packed", Engine(25, 8, 9, 3, 5)), ("25; 8, pair keys, packed", Engine(25, 8, 9, 2, 5)), ("25; 12, keys of 5", Engine(25, 12, 13, 5)),
        ("25; 8, keys of 7, packed", Engine(25, 8, 9, 7, 5)), ("25; 8, keys of 5, not packed", Engine(25, 8, 9, 5)), ("25; 8, pair keys, packed, binary masks with no keys of six", Engine(25, 8, 9, 2, 5, zero=False))]
print("\n2. Helpers; corrupt | T | helper sent / received, of it the hand-off, core-seconds | signer sent / received, rounds | attempts, cores, nonces | b, b', b2, outputs, W, I, W', I'")
for stages, blocks in ((2, 1), (2, 3), (3, 3)):
    print(f" {stages} stages, {blocks} block{'s' * (blocks > 1)}")
    for name, e in ROWS:
        for T in (3, 17):
            x = search(e, T, stages, blocks)
            print(f"   {name} | {T} | {x[0]:.0f} / {x[4]:.0f}, {x[6]:.0f}, {x[5]:.2g} s | {x[1]:.1f} / {x[2]:.0f}, {x[3]:.1f} | {x[7]:.1f}, {x[8]:.1f}, {x[9]:.2f} | {x[10]}", flush=True)
print(" two stages, one block, T = 17: four attempts at once (helper; signer, rounds), eight at once, the first batch of 32 (helper, kB), and the next step 1 beside the first stage")
for name, e in (ROWS[3], ROWS[4], ROWS[6], ROWS[10], ROWS[12], ROWS[13]):
    x, y, z, r = (search(e, 17, 2, 1, more=k) for k in (dict(at_once=4), dict(at_once=8), dict(first=True), dict(ride=True)))
    print(f"   {name}: {x[0]:.0f}; {x[1]:.1f}, {x[3]:.1f} | {y[0]:.0f}; {y[1]:.1f}, {y[3]:.1f} | {z[0]:.0f} | {r[0]:.0f}; {r[1]:.1f}, {r[3]:.1f}", flush=True)
print("\n3. Margins of the priced masks over the key's instance, bits:", {v: round(gap(*v), 1) for v in ((288, 18), (180, 27), (126, 36), (144, 36), (216, 27))})
for name, M, h in (("13; 4", 13, 4), ("25; 8", 25, 8)):
    print(f"   {name}: at 17 of 25 a helper stores {25 * (8096 + 780) / 1e3:.0f} kB of lock keys ({25 * (8096 + 1300) / 1e3:.0f} on unpacked group keys), a holder {(RESP + 25 * 8096 + 8096 + 780) / 1e3:.0f} kB;"
          f" a holder deals {(M - h) * (8096 + 780) / 1e3:.0f} kB once ({(M - h) * (8096 + 1300) / 1e3:.0f} unpacked); all seeds take {comb(M, h) * (M - h - 2) * 32 / M / 1e3:.0f} kB once")
print(f"   keys of five and of seven among 25: {comb(25, 5) * 3 * 32 / 25e3:.0f} and {comb(25, 7) * 5 * 32 / 25e3:.0f} kB sent, {comb(24, 4) * 32 / 1e3:.0f} and {comb(24, 6) * 32 / 1e3:.0f} kept;"
      f" the shares of key generation move at {9 * (3.68 + 8.096 * 25) / 1e3:.1f} MB at 17 of 25")
print("4. Leaders under the same layer, T = 17, all seeds (estimate): helper; signer, rounds")
for M, f, b, bp, W, W2, uy, ur in ((5, 2, 19, 15, 288, 18, 4, 4), (7, 3, 19, 14, 216, 27, 5, 5), (9, 4, 19, 14, 180, 27, 6, 5), (13, 4, 19, 14, 180, 27, 6, 5), (13, 6, 20, 14, 144, 36, 4, 4)):
    lost = 32 * 196 + max(f * 2 ** (23 - bp) - 1, (f + 1) * (16 * W2 - 1) + 1) + max(f, 16)
    p = ((1 - lost / Q) ** 1536, 0.995, (1 - (16 * 196 + max(f * 2 ** (23 - b) - 1, (f + 1) * (8 * W - 1) - 8183) + f) / Q) ** 1280)
    sent, got, rounds, n, cores, non = online(17, f, M, p, 2, 1)
    hand = ((n * (LOW + 768 + 160 * ceil(log2(8 * W))) + non * RESP) * (f + 1) + n * 17 * PAIR * (2 * f + 1)) / M + n * 17
    print(f"   {M}; {f}: {leaders(M, f, M, b, bp, ur, uy, n, non, 0) + hand / 1e3:.0f}; {sent / 1e3:.1f}, {rounds:.1f}")
print("5. Servers that hold the key and sign in turns on the same engine, one stage:", [(n, "%.0f kB, %.1f rounds" % (lambda x: (x[0], x[3]))(best(e, 1, 65.6, among=e.M))) for n, e in (ROWS[3], ROWS[10])])
sys.exit(1 if bad else 0)
