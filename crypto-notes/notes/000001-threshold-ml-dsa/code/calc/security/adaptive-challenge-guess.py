"""One hash call, several guesses of the challenge: Rime (one guess for each piece), Nilas (one for each signer) and range keys (one for each dealer).

Run: python3 adaptive-challenge-guess.py

The key is a sum of short parts s_u with public images t_u. The forger places a guess c_u on each part, and hashes a message that
nobody approved with w = A y - sum_u c_u t_u. If the challenge is c_K, it reads all parts but K and answers
z = y + sum_{u != K} (c - c_u) s_u. The static forger fixes K ahead and has one guess. The control reads the part with the right
guess and leaves another unread, and must fail.
Real: the sizes of ML-DSA-65, the widths of the parts, and the verifier of FIPS 204 on bytes. Cut: SampleInBall reads six bits of
its input, for the forger and for the verifier, so there are 64 challenges and hits can be counted. No protocol runs: the images
are given, and a fall shows the first half of a part. In range keys this takes a fall that shows history, since a dealer erases its lots.
"""
from math import comb, log2

import numpy as np

import _mldsa65 as M
from _mldsa65 import GAMMA1, K, L, N, Q, TAU

CUT, rng, whole = 64, np.random.default_rng(2), M.sample_in_ball
TABLE = [whole(bytes([u])) for u in range(CUT)]
M.sample_in_ball = lambda ct: TABLE[ct[0] % CUT]


def run(name, parts, draw, calls):
    s1, s2 = draw((parts, L, N), 0), draw((parts, K, N), 1)
    key = M.Key(rng, s1.sum(0), s2.sum(0))
    images = (M.apply(key.A, s1) + s2) % Q
    print(f"{name}: {parts} parts, {calls} calls; expected hits: static {calls / CUT:.0f}, adaptive {calls * parts / CUT:.0f}")
    for mode in ("static", "adaptive", "control, the wrong part stays unread"):
        guess = {u: TABLE[u] for u in range(1 if mode == "static" else parts)}
        shift = sum(M.mul(c, images[u]) for u, c in guess.items()) % Q
        hits = wins = 0
        for n in range(calls):
            message, y = f"never approved {mode} {n}".encode(), rng.integers(-GAMMA1 // 2, GAMMA1 // 2, (L, N))
            w1 = M.high(M.apply(key.A, y) - shift)
            ct, c = M.challenge(M.message_hash(key.pk, message), w1)
            if ct[0] % CUT not in guess:
                continue
            unread = (ct[0] % CUT + mode.startswith("control")) % parts
            z = y + sum(M.zmul(c - guess.get(u, 0), s1[u]) for u in range(parts) if u != unread)
            sig = M.finish(key.A, key.t1, w1, ct, c, z)
            hits, wins = hits + 1, wins + (sig is not None and M.verify(key.pk, message, sig))
        print(f"  {mode}: {hits} hits, {wins} forgeries")


uniform = lambda shape, part: rng.integers(-4, 5, shape)
normal = lambda *widths: lambda shape, part: np.rint(rng.normal(0, widths[part], shape)).astype(np.int64)
run("Rime, 3 of 5", comb(5, 2), uniform, 1280)
run("Rime, 2 of 3", comb(3, 1), uniform, 2560)
run("Nilas, 17 signers", 17, normal(90.5, 52.8), 1280)
run("range keys with history, 25 parties", 9, normal(90.5, 65.3), 1280)
print(f"challenges of ML-DSA-65: 2^{log2(comb(N, TAU)) + TAU:.1f}")
