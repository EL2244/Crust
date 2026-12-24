"""Rime on a ramp under copies and repeats: from the rests of single signers to the key (security/randomness-joint-test.md).

Run: python3 randomness-ramp-key.py   (about a minute)
The aim is an error of 0.1 in the second part of the key, at which rounding is right. All counts are for least squares.
Part 1 takes the model of accept bits in part 3 of randomness-ramp-copy.py, with the pass rate that part 1 there prints
and a slope of the same size. Part 2 joins the readings of part 1 there: readings with weights w_i and deviations s_i
for one release reach the error e in (sum of w_i s_i)^2 / e^2 releases, shared out in proportion to w_i s_i.
"""
from itertools import combinations
from math import log2, sqrt

import numpy as np

AIM, TAU, rng = 0.1, 49, np.random.default_rng(7)
T, N, V, K, p = 7, 10, 66.5e6, 6, 0.7794
piece, noise, beta = (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813)
C, hit, S0 = {0, 1, 2}, 3, tuple(range(7))
holders, groups = list(combinations(range(N), 4)), list(combinations(range(N), 3))
cn = lambda *shape: (rng.standard_normal(shape) + 1j * rng.standard_normal(shape)) * sqrt(128)  # roots of standard normal coefficients


def weights(S):
    """The weights of pieces and noises in the rest of the hit signer for the signer set S."""
    b = {G: beta[len(set(G) & set(S)) - 1] / 2**20 for G in groups if hit in G}
    return np.array([(1 / len(set(U) & set(S)) - sum(x for G, x in b.items() if set(G) <= set(U))) if hit in U else 0 for U in holders]
                    + [-b.get(G, 0) for G in groups])


sets = [S for S in combinations(range(N), T) if hit in S]
M = np.array([weights(S) for S in sets])
hidden = np.array([hit in X and not set(X) & C for X in holders + groups])
U = np.linalg.svd(M[:, hidden])[0]
span, free = U[:, :hidden.sum()], U[:, hidden.sum():]
share = np.array([1 / len(set(X) & set(S0)) if hit in X else 0 for X in holders] + [0] * len(groups))[hidden]
READ = {"all rests": np.eye(len(sets)), "the rest in one set": np.eye(len(sets))[[sets.index(S0)]],
        "the share in one set": (share @ np.linalg.pinv(M[:, hidden]))[None]}  # the hidden part of a share, as a sum of rests
SD = np.sqrt(np.array([[piece[l > 4]] * len(holders) + [noise[l > 4]] * len(groups) for l in range(11)]) / 2**20)
SIGMA = np.sqrt(np.repeat([32 * V, V], [5, 6]))


def errors(snaps, m, keys=8):
    """Errors in the second part after m bits for each nonce and set, in the mean over keys."""
    out = {k: 0.0 for k in READ}
    for _ in range(keys):
        draws = cn(11, SD.shape[1], 128) * SD[:, :, None]
        truth, known = (np.einsum("sd,ldz->zsl", M[:, x], draws[:, x]) / SIGMA for x in (slice(None), ~hidden))
        y = cn(128, 11, snaps * K)
        h = truth @ y.conj() + cn(128, len(sets), snaps * K) * sqrt(256 * (1 - p) / p / (TAU * m))
        guess = np.linalg.pinv(free.T @ known) @ (free.T @ h)
        miss = (known + span @ span.T @ (h - known @ guess) @ np.linalg.pinv(guess) - truth)[:, :, 5:]
        for k, r in READ.items():
            out[k] += (abs(r @ miss)**2).mean() * V / 256 / keys
    return {k: sqrt(v) for k, v in out.items()}


print("1. accept bits, 7 of 10 with three corrupt, four snapshots of each of the four honest signers of a set")
base, far = errors(4, 2**23), errors(4, 2**33)
print("   errors at 2^31.4 resumptions: " + ", ".join(f"{k} {v:.2f}" for k, v in base.items()))
assert round(base["all rests"], 2) == 0.11  # as randomness-ramp-copy.py prints
for name, k in (("given the estimates", "the rest in one set"), ("without them", "the share in one set")):
    more = 10 + 2 * log2(2 * far[k] / AIM)  # four independent errors add up; an error falls with the root of the count
    at, under = (2 * errors(4, 2**(23 + more + d))[k] for d in (0, -2))
    print(f"   {name}: 2^{more:.1f} times more for each signer, where the sum lies within {at:.2f}; control, a quarter of the count: {under:.2f}")
    assert abs(at - AIM) < 0.01 and under > 1.8 * AIM
    many = next(x / 10 for x in range(round(10 * more) - 12, 120) if 2 * errors(16, 2**(21 + x / 10), 2)[k] <= AIM)
    print(f"      from sixteen snapshots: 2^{many:.1f} times more")

print("2. reused nonces, log2 of releases for the key with h = T - f honest signers: one reused nonce at a time; all but one")
print("   a reading shows the part that the estimates predict and the rests over reused nonces; ordinary sessions show the first alone")
for T_, N_, f, V_, bits in ((7, 10, 3, 66.5e6, 10), (9, 13, 4, 55.5e6, 10), (13, 19, 6, 41.6e6, 11), (17, 25, 8, 33.2e6, 11)):
    h, unit = T_ - f, log2((V_ + 4**(23 - bits) / 12) / (TAU * AIM**2))
    need = lambda *x: unit + 2 * log2(sum(x))
    print(f"   {T_} of {N_}: {need(h * sqrt(h - 1), (h - 1) * sqrt(h)):.1f}; {need(h / (h - 1), sqrt(h) / (h - 1)):.1f}"
          f" | given the estimates {need(h * sqrt(h - 1)):.1f}; {need(h / (h - 1)):.1f} | one reading {need(sqrt(h - 1)):.1f}; {need(1):.1f}")
