"""Band opening (proofs/band-opening.md, "A release on false values gives the key"): from refused responses, from sides under a false D and from a sum opened ahead to the whole key.

Run:  python3 band_opening_key.py   (about twelve minutes, with four workers)

Attempts run in the clear at the size of ML-DSA-65, with A from ExpandA, w = A y, the rounding of A.6 and the tests of A.9 in specs/gyre.md, and c from SHAKE256 on mu and w1. No parties run, and stops at the cap are left out.
The reader gets what band_opening_inputs.py shows to open on parties: A z - c t, psi', w1, D and c. It gets these on each attempt if all of m opens on false bands, and else on accepted attempts.
A z - c t is formed as w - c s2. Each place near an end or an edge bounds a coefficient of c s2. A linear program for each polynomial looks for the point that meets all bounds with the most room, and five polynomials give s1.
For a second D and a false t the bounds are counted, and no program runs. The counts of attempts suffice on one key and one message, and are no least counts.
The last part supposes that y + m opens ahead ("Can the band be found ahead?"). The reader sets it beside the z of each accepted attempt, and places near an end of [0, W) bound c s1.
"""
import sys
from multiprocessing import Pool

import scipy.sparse as sparse
from scipy.optimize import linprog

from _band_opening_parties import *

rng = np.random.default_rng(1)
RHO, S1, S2 = rng.bytes(32), rng.integers(-4, 5, N1), rng.integers(-4, 5, N2)
A = matrix(RHO)
T = (times(A, S1) + S2) % Q
MU, TURN, SIZE = mu_of(RHO, T, b"message"), np.arange(256)[:, None] - np.arange(256), 1024
def ring(p): return p[TURN % 256] * np.where(TURN >= 0, 1, -1)      # row n gives coefficient n of p times a polynomial
def turns(v): return np.vstack([ring(p) for p in v.reshape(-1, 256)]).T.astype(float)
LONG = np.block([[ring(centre(p)) for p in row] for row in back(A.ravel()).reshape(6, 5, 256)]).T.astype(float)      # sums stay under 2^53
SHIFT = rng.integers(0, Q, N2)
BY_S1, BY_S2, BY_T0, BY_SHIFT, BY_TOLD = turns(S1), turns(S2), turns(power2round(T)[1]), turns(centre(SHIFT)), turns(power2round((T + SHIFT) % Q)[1])


def attempts(job):
    """The bounds of SIZE attempts, as rows (place, sign, room, c) for sign * (c s) <= room. how names what is false or open."""
    how, seed = job
    g = np.random.default_rng([seed, how == "D"])
    xi, u, R, m2 = g.integers(0, Q, (SIZE, N1)), g.integers(0, 16, (SIZE, N2)), g.integers(0, Q, (SIZE, N2)), g.integers(0, WIDE["W2"], (SIZE, N2))
    w = ((xi // 8 - Y0).astype(float) @ LONG).astype(np.int64) % Q
    x = (16 * (w + V0) + u) % Q
    opened = (x - R) % Q
    d = (opened + Q // 2) % Q if how == "D" else opened
    edge = 256 * ((Q - (np.ones_like(d) if how == "two" else d)) >> 8)
    w1, o = (u - R + (R >= edge) - d) % 16, offset(d)
    c = np.array([sample_in_ball(hashlib.shake_256(MU + b.tobytes()).digest(48)) for b in (w1[:, 0::2] + 16 * w1[:, 1::2]).astype(np.uint8)])
    cs2, moved = (c @ BY_S2).astype(np.int64), 16 * (c @ BY_SHIFT).astype(np.int64) if how == "t" else 0
    if how != "band":
        v = judge((x - 16 * cs2 - moved) % Q, o, w1, (c @ (BY_TOLD if how == "t" else BY_T0)).astype(np.int64))
        go = v.all(1) & ((v == 2).sum(1) <= OMEGA) & inside((xi + 8 * (c @ BY_S1).astype(np.int64)) % Q).all(1)
        xi, w, x, m2, opened, d, edge, w1, o, c, cs2 = (a[go] for a in (xi, w, x, m2, opened, d, edge, w1, o, c, cs2))
    image, psi = (w - cs2) % Q, (x - 16 * cs2 + 16 * m2) % Q      # under a false t, psi' with 16 c (told t - t) added back
    if how == "ahead":
        shown, z = xi // 8 - Y0 + g.integers(0, WIDE["W"], xi.shape), (xi + 8 * (c @ BY_S1).astype(np.int64)) % Q // 8 - Y0
    u = (psi - 16 * (image + V0)) % Q % 16      # from here on the reader
    if how == "ahead":
        found = [(shown - z < 40, -1, shown - z), (shown - z >= WIDE["W"] - 40, 1, WIDE["W"] - 1 - shown + z)]
    elif how == "band":
        b = 16 * (centre(image - 2 * G2 * w1) + V0) + u - w1 - o
        found = [(b < 16 * 13, -1, b // 16), (Q - 1 - b < 16 * 13, 1, (Q - 1 - b) // 16)]
    else:
        b = (16 * (image + V0) + u - opened) % Q
        a0 = centre(b - edge)
        above, near = (a0 >= 0) + (b - u + d + w1 - (b >= edge) + 8) % 16 == 9, np.abs(a0) < 16 * (70 + BETA * (how == "none"))
        found = [(near & above, -1, a0 // 16), (near & ~above, 1, (-a0 - 1) // 16)]
    rows = [(at, np.full(len(at), sign), room[k, at], c[k].astype(np.int8)) for hit, sign, room in found for k, at in [np.nonzero(hit)]]
    return len(c), *(np.concatenate(part) for part in zip(*rows))


def program(job):
    at, sign, room, c = job
    turn = TURN[at % 256]
    M = sparse.csr_matrix(sign[:, None] * np.take_along_axis(c, turn % 256, 1) * np.where(turn >= 0, 1.0, -1.0))
    x = linprog(np.r_[np.zeros(256), -1], A_ub=sparse.hstack([M, np.ones((len(at), 1))]).tocsr(), b_ub=room + 0.5, bounds=[(-4.4, 4.4)] * 256 + [(None, None)], method="highs-ipm").x[:256]
    return np.rint(x).astype(np.int64)


def key(pool, got, parts=range(6)):
    """The polynomials that the programs give. From six of s2, also a short s1 that fits five of them, if there is one."""
    at, *rest = (np.concatenate(part) for part in list(zip(*got))[1:])
    s2 = np.array(pool.map(program, [tuple(a[at // 256 == i] for a in (at, *rest)) for i in parts], 1))
    for out in parts if len(parts) == 6 else ():
        five = [i for i in parts if i != out]
        s1 = centre(back(solve(A[five].transpose(2, 0, 1), fwd(T - s2.ravel()).reshape(6, 256)[five].T).T.ravel()))
        if np.abs(s1).max() <= 4:
            return len(at), s2.ravel(), s1
    return len(at), s2.ravel(), None


def false(got): return sum(int((sign * (c @ BY_S2)[np.arange(len(at)), at] > room).sum()) for _, at, sign, room, c in got)      # the judge's count
good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    with Pool(4) as pool:
        def run(how, batches): return pool.map(attempts, [(how, i) for i in range(batches)], 8)
        for how, name, many, few in (("band", "false bands", 20, 16), ("D", "a false D", 21, 17), ("none", "control, all rules, on the places next to the margin", 21, None)):
            got = run(how, 2 ** many // SIZE)
            for log in (many, few) if few else (many,):
                part = got[:2 ** log // SIZE]
                bounds, s2, s1 = key(pool, part)
                won = s1 is not None and np.array_equal(s1, S1)
                check("%s, 2^%d attempts: %d read, %d bounds, %d false, %d of the 1536 coefficients of s2 missed, and %s" % (name, log, sum(x[0] for x in part), bounds, false(part), np.count_nonzero(s2 != S2), "the key shows" if won else "no key"),
                      won == (log == many and how != "none") and bounds > 5000 and not false(part))
        for how, name in (("D", "a false D"), ("two", "the rounding on another D"), ("t", "a false t"), ("none", "control, all rules")):
            got = run(how, 32)
            crossed = sum(int((x[3] < 0).sum()) for x in got)
            check("%s, 2^15 attempts: %d accepted, %d bounds, %d false, and %d places carried over the edge" % (name, sum(x[0] for x in got), sum(len(x[1]) for x in got), false(got), crossed), not false(got) and (crossed > 100) == (how != "none"))
        got = run("ahead", 176)
        for part in (got, got[:22]):
            bounds, s1, _ = key(pool, part, range(5))
            check("y + m opened ahead, %d signatures: %d bounds on c s1, and %d of the 1280 coefficients of s1 missed" % (sum(x[0] for x in part), bounds, np.count_nonzero(s1 != S1)), np.array_equal(s1, S1) == (part is got))
    sys.exit(0 if all(good) else 1)
