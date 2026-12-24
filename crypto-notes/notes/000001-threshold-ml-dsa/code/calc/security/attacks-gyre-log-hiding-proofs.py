"""Gyre on a log: what proofs, checks and both runs show of a secret, with a mask, pad or zero removed.

Run: python3 attacks-gyre-log-hiding-proofs.py
The steps are those of boxes P, K and M of specs/gyre-async.md over F_5, with K = F_5, three members, f = 1 and member 1
corrupt. A shared value is its value at 0 and its point at member 1. Each line counts the views exactly, over all free
values, for several secrets with the same opened values and the same points at member 1. A fixed function stands for
the hash. Under the rules all secrets give one law of the view, and with the named part removed the laws differ.
"""
import sys

import numpy as np

P = 5
inverse = lambda a: pow(int(a) % P, P - 2, P)
point = lambda value, h: (value[0] + (value[1] - value[0]) * h) % P
grid = lambda k: [g.ravel() for g in np.meshgrid(*[np.arange(P)] * k, indexing="ij")]
MASK_POINTS = [2, 3, 1, 4, 0, 2]  # the points of the masks of a proof at member 1


def challenge(tag, *inputs, not_one=False):
    s = np.full(np.broadcast(*inputs, np.zeros(1)).shape, tag, dtype=np.int64)
    for x in inputs:
        s = (s * 1000003 + np.asarray(x, dtype=np.int64) * 7919 + 12345) % 2147483647
        s = (s * s + 17) % 2147483647
    return np.where(s % (P - 1) >= 1, s % (P - 1) + 1, 0) if not_one else s % P


def quadratic(v0, v1, v2, z):
    return (v0 * (z - 1) * (z - 2) * inverse(2) - v1 * z * (z - 2) + v2 * z * (z - 1) * inverse(2)) % P


def law(view):
    """The views and how often each comes."""
    key = np.zeros(np.broadcast(*view).shape, dtype=np.int64)
    for value in view:
        key = key * P + np.asarray(value) % P
    values, counts = np.unique(key, return_counts=True)
    return values.tobytes(), counts.tobytes()


def proof(place, x, y, w, S0, masks, state, shown=None, allow_one=False, bare=None):
    """P1 to P3 on two claims: the four masked values, and the values of the ends at 0."""
    here, zero = (lambda s: point(s, place)), (lambda s: s[0])
    M = [(0, 0) if k == bare else mask for k, mask in enumerate(zip(masks, MASK_POINTS))]
    F = lambda Z, at: ((1 - Z) * w[0] * at(x[0]) + Z * w[1] * at(x[1])) % P
    G = lambda Z, at: ((1 - Z) * at(y[0]) + Z * at(y[1])) % P
    m0, m2 = shown[:2] if shown else [(F(Z, here) * G(Z, here) - here(M[Z // 2])) % P for Z in (0, 2)]
    r = challenge(1, state, m0, m2)
    g = lambda Z: (here(M[2]) + Z * (F(r, here) - here(M[2]))) * (here(M[3]) + Z * (G(r, here) - here(M[3])))
    n0, n2 = shown[2:] if shown else [(g(Z) - here(M[4 + Z // 2])) % P for Z in (0, 2)]
    zeta = challenge(2, state, m0, m2, n0, n2, not_one=not allow_one)
    S1 = quadratic(m0 + M[0][0], S0[0] - m0 - M[0][0], m2 + M[1][0], r)
    ends = [M[2][0] + zeta * (F(r, zero) - M[2][0]), M[3][0] + zeta * (G(r, zero) - M[3][0])]
    return [m0, m2, n0, n2] + ends + [quadratic(n0 + M[4][0], S1, n2 + M[5][0], zeta)]


# Each secret has a square x0 x0 = 4 that opens whole and a product x1 y1 - l = 4.
secret = lambda x0, x1, y1: dict(x=[(x0, 3), (x1, 1)], y=[(x0, 3), (y1, 4)], l=[(0, 0), ((x1 * y1 - 4) % P, 2)])
SECRETS = [secret(2, 1, 3), secret(3, 1, 3), secret(2, 0, 1), secret(3, 4, 4)]
local = lambda s, v, h: (point(s["x"][v], h) * point(s["y"][v], h) - point(s["l"][v], h)) % P


def dealer(r, **removed):
    """D5: the claim r (r - 1) = 0 on a bit r of an opening, and a claim 0 times 0 = z that holds."""
    return law(proof(0, [(r, 2), (0, 0)], [((r - 1) % P, 1), (0, 0)], [1, 3], (0, 0), grid(6), 7, **removed))


def checks(s, nu=True, bare=None):
    """K5 and K6: the checks of members 2 and 3 with their proofs."""
    out, w = [], [1, 3]
    for value in range(P):
        n = (value, 4) if nu else (0, 0)
        U = {j: (sum(w[v] * local(s, v, j) for v in (0, 1)) + j * point(n, j)) % P for j in (2, 3)}
        S0 = lambda j: tuple(U[j] + sum(w[v] * s["l"][v][k] for v in (0, 1)) - j * n[k] for k in (0, 1))
        out.append((U[2], U[3], [law(proof(j, s["x"], s["y"], w, S0(j), grid(6), 100 * j + U[j], bare=bare)) for j in (2, 3)]))
    return sorted(out)


def vectors(s, zeros=True, one_phi=False):
    """M1 and M2: one column, the corrupt king, and the provers 2 and 3."""
    out = []
    for value in range(P):
        z, seen = (value, 1) if zeros else (0, 0), []
        for j in (2, 3):
            v, free = [local(s, 0, j), (local(s, 1, j) + j * point(z, j)) % P], grid(8)
            phi = [(free[6], 2), (free[6], 2) if one_phi else (free[7], 3)]
            sent, last = sum(v) % P, (point(phi[0], j) + point(phi[1], j)) % P
            w = challenge(3, j, sent, last)
            U = [(point(phi[g], j) + w * v[g]) % P for g in (0, 1)]
            upsilon = challenge(4, j, sent, last, *U)
            S0 = tuple(U[0] - phi[0][k] + w * s["l"][0][k] + upsilon * (U[1] - phi[1][k] + w * (s["l"][1][k] - j * z[k])) for k in (0, 1))
            state = (((j * P + sent) * P + last) * P + U[0]) * P + U[1]
            seen.append((sent, law([last] + U + proof(j, s["x"], s["y"], [w, w * upsilon % P], S0, free[:6], state))))
        out.append(seen)
    return sorted(out)


def corrupt_prover(s, twice=False):
    """P4: the ends of one held proof of member 1, or of two on one set of masks."""
    ends = lambda shown: proof(1, s["x"], s["y"], [1, 3], (2 + s["l"][1][0], 0), grid(6), 11, shown=shown)[4:]
    return law(ends([1, 2, 3, 4]) + (ends([0, 4, 1, 1]) if twice else []))


def both_runs(s, pads=True, one_value=False):
    """K1, K5 and M1 for one step: parts, checks and vectors of members 2 and 3 at member 1, here the king of both values."""
    a, b, nu, z = grid(4)
    weight, view = {2: 3 * inverse(-1), 3: 2 * inverse(2)}, []
    for v, pad in ((0, a * pads), (1, b * pads)):
        view += [weight[2] * local(s, v, 2) + pad, weight[3] * local(s, v, 3) - pad]
    for j in (2, 3):
        view += [local(s, 0, j) + 3 * local(s, 1, j) + j * point((nu, 4), j),
                 local(s, 0, j) + local(s, 1, j) + j * point((nu if one_value else z, 4), j)]
    return law(view)


def line(text, view, secrets, hidden, **removed):
    laws = [view(s, **removed) for s in secrets]
    one = all(x == laws[0] for x in laws)
    print(f"{'rules  ' if hidden else 'removed'} | {text} | {'one law' if one else 'the laws differ'}", flush=True)
    if one != hidden:
        sys.exit("unexpected result: " + text)


BITS, MASKS = (0, 1), ("of g_1(0)", "of g_1(2)", "F bar", "G bar", "of g(0)", "of g(2)")
line("proof of a dealer", dealer, BITS, True)
line("proof of a dealer, last challenge 1 allowed (P2)", dealer, BITS, False, allow_one=True)
for k in range(2, 6):  # g_1(0) and g_1(2) are 0 on these two claims
    line(f"proof of a dealer with no mask {MASKS[k]} (P2)", dealer, BITS, False, bare=k)
line("checks", checks, SECRETS, True)
line("checks with no nu (K5)", checks, SECRETS, False, nu=False)
for k in range(6):
    line(f"checks whose proofs have no mask {MASKS[k]} (P1, P2)", checks, SECRETS, False, bare=k)
line("vectors", vectors, SECRETS, True)
line("vectors with no zeros (M1)", vectors, SECRETS, False, zeros=False)
line("vectors with one phi for both values of g (M1)", vectors, SECRETS, False, one_phi=True)
line("ends of a corrupt prover", corrupt_prover, SECRETS, True)
line("ends of two proofs on one set of masks (P4)", corrupt_prover, SECRETS, False, twice=True)
line("both runs", both_runs, SECRETS, True)
line("both runs with no pads (K2)", both_runs, SECRETS, False, pads=False)
line("both runs with one value for nu and the zero (K8)", both_runs, SECRETS, False, one_value=True)
