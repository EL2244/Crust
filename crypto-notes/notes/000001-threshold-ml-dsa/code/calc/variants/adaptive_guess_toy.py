"""The move of proofs/pingo-adaptive.md, section 9: one hash call with one guess of the challenge for each active signer.

Run: python3 adaptive_guess_toy.py   (about a minute)

Sizes of ML-DSA-65 and of the stock row for 5 of 5, with three active signers and two falls. The set of challenges is cut to 64, and the
verifier makes the tests of FIPS 204 with a hash onto this set. The key is dealt, and nonces are rounded normal vectors with no test on scores.
The forger sees the cells and the summed responses of three releases. After a hit it reads the nonces of two signers, and each hit counts as a run of its own.
Controls: veils before the cut, and the wrong two victims.
"""
import hashlib
import importlib
import sys
from pathlib import Path

import numpy as np
from scipy.special import ndtr

sys.path.append(str(Path(__file__).absolute().parent.parent / "rime"))
globals().update({k: getattr(importlib.import_module("_mldsa"), k) for k in "Q SETS ZETAS centred columns decompose mat_vec power2round times use_hint".split()})
turn = importlib.import_module("_steer").turn

ps, rng, M = SETS[65], np.random.default_rng(7), 64
S1, S2, WIDE, G2 = 107500 / 3**0.5, (21750**2 / 3 - 5592406)**0.5, 21750, SETS[65].gamma2
A, s = rng.integers(0, Q, (6, 5, 256)), rng.integers(-4, 5, (10, 2816)).sum(0)
image = lambda x: mat_vec(A, x, ZETAS)
t1, t0 = power2round((image(s[:1280]) + s[1280:]) % Q)
C = np.zeros((M, 256), np.int64)
for c in C:
    c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49)
H = lambda mu, w1: int.from_bytes(hashlib.shake_256(mu + w1.astype(np.uint8).tobytes()).digest(8), "little") % M
col, unit = columns(A), np.eye(256, dtype=np.int64)[0]


def verify(mu, i, z, h):
    return abs(z).max() < ps.gamma1 - ps.beta and h.sum() <= ps.omega and H(mu, use_hint(ps, h, (image(z) - times(C[i], t1 << 13)) % Q)) == i


def world(veils):
    """Three releases, and the high bits of the sum of the cells of signer r in release r, steered for few hints."""
    seen = []
    for r in range(3):
        y = [np.concatenate([np.rint(rng.normal(0, S1, 1280)), np.rint(rng.normal(0, S2, 1536))]).astype(np.int64) for _ in range(3)]
        v = {k: rng.integers(0, Q, 1536) if veils else 0 for k in ((0, 1), (0, 2), (1, 2))}
        pad = lambda i: sum((1 if a == i else -1) * x for (a, b), x in v.items() if i in (a, b))
        seen.append((y, [((image(a[:1280]) + a[1280:] + pad(i)) % Q) // 8184 for i, a in enumerate(y)], sum(a[:1280] for a in y) + times(C[r], s[:1280])))
    w, ct, best = (8184 * sum(seen[r][1][r] for r in range(3)) + 3 * 4092) % Q, [times(C[r], t0) for r in range(3)], None
    for a in range(6):
        for e in range(512):
            x = (w + turn(col[1], a) + turn(col[0], e)) % Q
            w1 = ((x + sum(ct) // 3 + G2) // (2 * G2)) % 16
            cost = sum(ndtr((abs(centred(x + c - 2 * G2 * w1)) - G2) / WIDE).sum() for c in ct)
            if best is None or cost < best[0]:
                best = cost, a, e, w1
    offset = np.zeros(1280, np.int64)
    offset[:256], offset[256:512] = turn(unit, best[2]), turn(unit, best[1])
    return seen, offset, best[3]


found = []
for mode in ("cells as specified", "control, veils before the cut", "control, the wrong two signers fall"):
    hits = wins = calls = 0
    for k in range(12):
        seen, offset, w1 = world("veils" in mode)
        for n in range(160):
            mu = hashlib.shake_256(b"%d %d" % (k, n) + mode.encode()).digest(64)
            calls, i = calls + 1, H(mu, w1)
            if i < 3:
                keep = (i + 1) % 3 if "wrong" in mode else i
                z = offset + seen[keep][2] + sum(seen[j][0][j][:1280] - seen[keep][0][j][:1280] for j in range(3) if j != keep)
                hits, wins = hits + 1, wins + bool(verify(mu, i, z, decompose(ps, (image(z) - times(C[i], t1 << 13)) % Q)[0] != w1))
    found.append(wins)
    print(f"{mode}: {calls} calls, {hits} hits, {wins} forgeries; one guess gives {calls // M}", flush=True)
assert found[0] > 2 * 1920 // M and found[1:] == [0, 0]
