"""Band opening (proofs/band-opening.md, "Can the band be found ahead?"): what shows if y + m opens before the message.

Run: python3 attacks-band-opening-ahead.py   (about a minute)

Part 1 runs the parties of variants/band_opening_inputs.py at full size, all four honest. The ideal box of steps 1 and 2 also opens y + m, and an observer sets it beside psi of step 4, or beside z of a signature.
Part 2 gives the observer what signatures alone would show. It runs no attempt, and samples m - c s1 for uniform masks of 15 bits and challenges that SampleInBall gives on a counter, as for a random hash.
Each value near an end of [0, W) bounds a coefficient of c s1, and a linear program for each polynomial looks for the point that meets all bounds with the most room. Only the judge reads the key.
"""
import importlib
import sys
from multiprocessing import Pool
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need it)
import numpy as np
import scipy.sparse as sparse
from scipy.optimize import linprog

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("band_opening_inputs")).items() if not k.startswith("_")})
W = WIDE["W"]


def ahead(n, a):
    at = n.box.att[a]
    return at["y"] + (at["rest"] + TOP * (at["a"] < HALF))[:N1]


def beside(seed, own):
    """One attempt up to step 4. As a control the observer holds the value of another attempt."""
    n = World(seed).seat(4, 1, ())
    n.batch(), n.approve(b"m")
    a, b = n.prepare(), n.prepare()
    shown, v = ahead(n, a if own else b), n.finish(a, b"m", upto=4)
    d = np.array([(v["psi"][:N1] + k * Q) // 8 - Y0 - shown for k in (-1, 0, 1)])
    return n.key(over(d[abs(d).argmin(0), np.arange(N1)] % Q, v["c"]))


def signed(seed):
    """For each signature of 40 attempts: y + m less its z is m - c s1."""
    n, out = World(seed).seat(4, 1, ()), []

    def one(msg):
        v = n.finish(a := n.prepare(), msg)
        if "m" in v:
            sig = give(n, v)["sig"]
            z = G1 - np.unpackbits(np.frombuffer(sig[48:3248], np.uint8), bitorder="little").reshape(-1, 20).astype(np.int64) @ (1 << np.arange(20))
            out.append(stock(n.rho, n.t, msg, sig) and np.array_equal(ahead(n, a) - z, v["m"] - centre(by(v["c"], n.s1))))
    loop(n, 40, one)
    return out


TURN = np.arange(256)[:, None] - np.arange(256)
def ring(c): return c[..., TURN % 256] * np.where(TURN >= 0, 1, -1)      # row n gives coefficient n of c times a polynomial


def edges(job, reach=40):
    """The wrong coefficients of one polynomial after the values of 2^log signatures. fixed leaves the key out of the values, so that the edges stay in place."""
    log, part, fixed = job
    s = np.random.default_rng(0).integers(-4, 5, N1)[256 * part:256 * part + 256]
    rng, turn, rows, b = np.random.default_rng([log, part]), ring(s).T.astype(np.float32), [], []
    for i in range(0, 2 ** log, 1024):
        c = np.array([sample_in_ball(b"%d" % j) for j in range(i, i + 1024)])
        v = rng.integers(0, W, (1024, 256)) - (0 if fixed else (c.astype(np.float32) @ turn).astype(np.int64))
        for near, sign, room in ((v < reach, -1, v), (v >= W - reach, 1, W - 1 - v)):      # 0 <= v + (c s) <= W - 1
            k, at = np.nonzero(near)
            rows.append(sparse.csr_matrix(sign * c[k[:, None], TURN[at] % 256] * np.where(TURN[at] >= 0, 1.0, -1.0)))
            b.append(room[near] + 0.5)
    A, b = sparse.vstack(rows), np.concatenate(b)
    x = linprog(np.r_[np.zeros(256), -1], A_ub=sparse.hstack([A, np.ones((len(b), 1))]).tocsr(), b_ub=b, bounds=[(-4.4, 4.4)] * 256 + [(None, None)], method="highs-ipm").x[:256]
    return len(b), int(np.count_nonzero(np.rint(x) != s))


if __name__ == "__main__":
    won, other = ([beside(i, own) for i in range(10)] for own in (True, False))
    check("beside step 4, one attempt gives the key: %d of 10; control, the value of another attempt: %d" % (sum(won), sum(other)), all(won) and not any(other))
    seen = signed(1)
    check("beside a signature that OpenSSL accepts, y + m less z is m - c s1: %d of %d" % (sum(seen), len(seen)), all(seen) and len(seen) > 3)
    with Pool(4) as pool:
        many, fewer, few = (pool.map(edges, [(log, part, False) for part in range(5)]) for log in (15, 13, 12))
        fixed = pool.apply(edges, [(15, 0, True)])
    wrong = lambda got: sum(x for _, x in got)
    check("values sampled as 2^15 signatures would show them: %d bounds within 40 of an end, and the program misses %d of the 1280 coefficients of s1" % (sum(x for x, _ in many), wrong(many)), wrong(many) == 0)
    check("it misses %d at 2^13 and %d at 2^12" % (wrong(fewer), wrong(few)), 64 < wrong(fewer) < wrong(few))
    check("control, values whose edges stay in place, at 2^15: it misses over 128 of the 256 coefficients of one polynomial", fixed[1] > 128)
    sys.exit(0 if all(good) else 1)
