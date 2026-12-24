#!/usr/bin/env python3
"""Numbers of the Gyre signing circuit. Each check has a control that must fail.

Use: python3 circuit.py
"""
import json, math, sys
import numpy as np

Q, G1, G2, BETA, TAU, OMEGA = 8380417, 1 << 19, 261888, 196, 49, 55
L, K = 5 * 256, 6 * 256
CENTRE, SHIFT = Q // 16, 261880
M_LO, M_HI, MP_LO, MP_HI = -288, 287, -9, 8
V_LO, V_HI = -261683, 261682
rng = np.random.default_rng(1)
out = {}

def check(name, ok, control):
    print(("pass" if ok else "FAIL"), name, "| control", ("failed, as it must" if not control else "PASSED"))
    if not ok or control:
        sys.exit(1)

# The coincidences.
check("q = 2^23 - 2^13 + 1 = 32 gamma2 + 1", Q == 2**23 - 2**13 + 1 == 32 * G2 + 1, Q == 32 * G2)
check("gamma1 - floor(q/16) = 512", G1 - CENTRE == 512, G1 - CENTRE == 511)
zmax = max((Q - 8 * BETA - 1) // 8 - CENTRE - M_LO, -(BETA - CENTRE - M_HI))
check("an accepted z stays under gamma1 - beta", zmax < G1 - BETA, zmax + 224 < G1 - BETA)
check("the nonce y - m stays in the stock range", CENTRE + 288 <= G1 - 1, CENTRE + 512 <= G1 - 1)
out["z_max"], out["free_width"] = zmax, 2 * (G1 - BETA - 1 - (CENTRE - BETA)) + 1

# A uniform residue with its bits.
def slot(a, b):
    return all((pow((a + s) * (b + s + z), (Q - 1) // 2, Q) == Q - 1) == (s < 10 or z == 13)
               for s in range(11) for z in range(14))
check("slot test", slot(296, 941781), slot(297, 941781))
classes = lambda a, n: [pow(a + i, (Q - 1) // 2, Q) == 1 for i in range(n)]
check("296 + i changes class at 10 alone, 941781 + k at 23 alone",
      classes(296, 11) == [True] * 10 + [False] and classes(941781, 24) == [False] * 23 + [True],
      classes(941780, 24) == [False] * 23 + [True])
out["slot_lost"] = 1 - Q / 2**23

# Trits: (w - w^2)/sqrt(-3) over the cube roots of unity.
roots = [w for w in (pow(10, (Q - 1) // 3 * i, Q) for i in range(3))]
trit = lambda r: sorted(((w - w * w) * pow(r, -1, Q) + 1) % Q - 1 for w in roots)
check("trits", trit(1898495) == [-1, 0, 1], trit(1898496) == [-1, 0, 1])
nine = lambda k, c: sorted(3 * a + b + 9 * u - c for a in (-1, 0, 1) for b in (-1, 0, 1) for u in range(k))
check("masks are uniform", nine(64, 284) == list(range(M_LO, M_HI + 1)) and nine(2, 5) == list(range(MP_LO, MP_HI + 1)),
      nine(64, 283) == list(range(M_LO, M_HI + 1)))

# Rounding as a carry, on every value w of a coefficient of A(y - m).
def decompose(r):
    r0 = r % (2 * G2)
    r0 = np.where(r0 > G2, r0 - 2 * G2, r0)
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * G2)), np.where(top, r0 - 1, r0)

def rounding(lo, hi, cell_bits, edge):
    w = np.arange(Q, dtype=np.int64)
    e = rng.choice([-BETA, BETA], Q) if edge else rng.integers(-BETA, BETA + 1, Q)
    mp = rng.choice([MP_LO, MP_HI], Q) if edge else rng.integers(MP_LO, MP_HI + 1, Q)
    u, r = rng.integers(0, 16, Q), rng.integers(0, Q, Q)
    x = (16 * (w + mp + SHIFT) + u) % Q
    d = (x - r) % Q
    wrap = (r >> cell_bits) >= ((Q - d) >> cell_bits)
    digit = (u - r % 16 + wrap - 1) % 16 + 1
    w1 = (digit - d) % 16
    psi2 = (x - 16 * e) % Q
    v = (psi2 + w1) // 16 - SHIFT
    ok = (lo <= v) & (v <= hi)
    h0, _ = decompose(w)
    h1, l1 = decompose((w - e) % Q)
    good = (w1 == h0) & (w1 == h1) & (l1 == v - mp) & (np.abs(l1) < G2 - BETA)
    return bool(good[ok].all())
check("accepted coefficients round as the standard does",
      all(rounding(V_LO, V_HI, 8, edge) for edge in (False, True, True, True)), rounding(V_LO - 1, V_HI + 1, 8, True))
check("eight low bits of R may be ignored", rounding(V_LO, V_HI, 8, True), rounding(V_LO, V_HI, 9, True))

# Acceptance.
p_psi = (1 - 16 * BETA / Q) ** L
p_v = (16 * (V_HI - V_LO + 1) / Q) ** K
stock_z, stock_r = ((2 * (G1 - BETA) - 1) / 2**20) ** L, (16 * (2 * (G2 - BETA) - 1) / Q) ** K
def hint_rate(lo, hi, up, down, keys=200, draws=500):
    good = 0
    for _ in range(keys):
        t = rng.integers(0, Q, (6, 256))
        t0 = t % 8192
        t0 = np.where(t0 > 4096, t0 - 8192, t0)
        ext = np.concatenate([-t0, t0], axis=1)
        for _ in range(draws):
            pos, sign = rng.choice(256, TAU, replace=False), rng.choice([-1, 1], TAU)
            ct0 = sum(s * ext[:, 256 - p:512 - p] for p, s in zip(pos, sign)).ravel()
            v = rng.integers(lo, hi + 1, K)
            good += np.count_nonzero((v + up + ct0 > G2) | (v - down + ct0 <= -G2)) <= OMEGA
    return good / (keys * draws)
h = hint_rate(V_LO, V_HI, 9, 8)
out.update(p_psi=p_psi, p_v=p_v, windows=p_psi * p_v, hints=h, accept=p_psi * p_v * h, stock_norms=stock_z * stock_r,
           stock_z=stock_z, stock_r=stock_r, cost_of_m_prime=1 - p_v / stock_r, near_an_end=L * 16 * BETA / Q,
           kappa=(2**23 / Q) ** L)

# How often a stock signature fits fresh masks, and its distance from an accepted attempt (hints aside).
def weights(bound, lo, hi, top, m_lo, m_hi):
    z = np.arange(-bound, bound + 1)
    inside = np.clip(np.minimum(hi - 1, z + m_hi) - np.maximum(lo, z + m_lo) + 1, 0, None)
    return (inside + top * ((z + m_lo <= hi) & (hi <= z + m_hi))) / (m_hi - m_lo + 1)
wz = weights(G1 - BETA - 1, BETA - CENTRE, (Q - 8 * BETA - 1) // 8 - CENTRE, 1 / 8, M_LO, M_HI)
wr = weights(G2 - BETA - 1, V_LO, V_HI, 1, MP_LO, MP_HI)
fits = wz.mean() ** L * wr.mean() ** K
check("fit rate = windows / (kappa x stock norm tests)", abs(fits * out["kappa"] * out["stock_norms"] / out["windows"] - 1) < 1e-9,
      abs(fits * out["stock_norms"] / out["windows"] - 1) < 1e-9)
def sample(w, n, runs=400000):
    edge = w[w < 1]
    count = rng.binomial(n, len(edge) / len(w), runs)
    logs = np.log(np.maximum(rng.choice(edge, count.sum()), 1e-300))
    return np.exp(np.bincount(np.repeat(np.arange(runs), count), logs, runs))
distance = lambda a, b: float(np.maximum(1 - sample(a, L) * sample(b, K) / (a.mean() ** L * b.mean() ** K), 0).mean())
out.update(fits=fits, distance=distance(wz, wr), calls=out["kappa"] * out["stock_norms"])
# The same for masks of 512 and 16 values.
out["distance_512_16"] = distance(weights(G1 - BETA - 1, BETA - CENTRE, (Q - 8 * BETA - 1) // 8 - CENTRE, 1 / 8, -256, 255),
                                  weights(G2 - BETA - 1, -261684, 261682, 1, -8, 7))

# Entropy alone: the cheapest split of the sample's bits between m and m', beside masks that cost nothing.
bits = K * math.log2(Q)
def loss(bits_m):
    wide, rest = 2**bits_m, 2 ** ((bits - L * bits_m) / K)
    return (L * math.log2(1 - max(0, wide - out["free_width"]) / (Q / 8 - 2 * BETA))
            + K * math.log2(1 - rest / (2 * (G2 - BETA) - 1)))
best = max((10 + i / 100 for i in range(600)), key=loss)
out.update(bits_of_w=bits, wide_m=best, wide_m_prime=(bits - L * best) / K, log2_loss_wide=loss(best), log2_loss_free_m=loss(10))
out.update(arc=16 * BETA / Q, room_at_the_ends=Q - 32 * BETA - 16 * (V_HI - V_LO + 1))

# Products of one attempt.
parts = {"bits of xi": 23 * L, "bits of R": 23 * K, "range tests": 3 * (L + K + 14), "masks": 10 * L + 5 * K,
         "digits u": 4 * K, "carry": 24 * K, "spares": 23 * 14 + 3 + 2 * 3}
out["products"], out["total"] = parts, sum(parts.values())
check("137,077 products", out["total"] == 137077, out["total"] == 134255)
# The unfiltered circuit: masks of 5 and 7 bits, and a carry of 12 products, on the top five bits alone.
out["unfiltered"] = 23 * (L + K) + 3 * (L + K + 14) + 5 * L + 7 * K + 4 * K + 12 * K + 23 * 14 + 3
out["random_share"] = 1 - parts["carry"] / out["total"]
out["per_signature"] = out["total"] / out["accept"]
short = lambda v: float(f"{v:.4g}") if isinstance(v, float) and v < 1000 else round(v) if isinstance(v, float) else v
print(json.dumps({k: short(v) for k, v in out.items()}, indent=1))
