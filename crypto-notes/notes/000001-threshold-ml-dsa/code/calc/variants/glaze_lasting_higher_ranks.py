#!/usr/bin/env python3
"""Bytes at higher ranks of the engine key, and the count on late draws, for proofs/glaze-lasting-adaptive.md and proofs/glaze-lasting-samples-adaptive.md.
Run: python3 glaze_lasting_higher_ranks.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

kB or MB sent; received by one party. Logarithms are base 2. No lattice instance is priced here.
Controls: the counts return the first signature and the set-up at the specified rank, and the bound on the mass of a direction is tried in three dimensions.
"""
import mpmath as mp

from lasting_samples_prices import *

failed = []
cell = lambda x: "%.0f; %.0f (%.1f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4])
mb = lambda x: "%.1f; %.1f" % (x[0] / 1e6, x[1] / 1e6)
first = lambda no, **k: best(no, "late", merged=True, rows=("late 256",), **k)
form = lambda rank: setup.Form(degree=256, rank=rank, bits=132, **setup.LATE)


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def direction(cosine, scale=4096, side=1.01):
    """A lower bound on the min-entropy of a rounded direction, given its cosine with one fixed vector. The directions with this cosine form a sphere of dimension 255.
    Its part in a cube has at most the area of the boundary of the cube's section, 514 faces of at most sqrt(2) side^255 each."""
    rho = scale * sqrt(1 - cosine ** 2)
    return float(mp.log(2 * mp.pi ** 128 / mp.gamma(128), 2)) + 255 * log2(rho / side) - log2(514 * sqrt(2))


if __name__ == "__main__":
    seen = cell(first(142, toss=True)), mb(setup.total(form(32)))
    check(seen[0].startswith("217; 503") and seen[1] == "37.4; 24.3" and not cell(first(142)).startswith("217"),
          "control: on row 142 at rank 32 a first tossed signature takes %s and a set-up %s MB, and the plain proof takes other bytes" % seen)

    print("1. A first signature, chance 0.99: row | plain | tossed")
    for no in (142, 149, 147, 211):
        print("%d %s | %s | %s" % (no, by[no].name, cell(first(no)), cell(first(no, toss=True))))

    print("2. A set-up at 17 of 25: rank | MB | store, MB")
    for k in range(32, 38):
        print("%d | %s | %.1f" % (k, mb(setup.total(form(k))), setup.store(form(k)) / 1e6))

    print("3. Late draws on samples: own rank | log2 of the values of the sampler | least number of proofs from which the test fails | log2 of the chance that it passes then")
    low, tail = direction(0.8), float(mp.log(mp.betainc(128, mp.mpf(1) / 2, 0, 1 - mp.mpf("0.64"), regularized=True), 2))
    for k in (39, 42, 43):
        count = k * 256 * log2(311)
        n = ceil((count + 128) / low)
        print("%d | %.0f | %d | %.1f" % (k, count, n, log2(2.0 ** (count - n * low) + n * 2.0 ** tail)))
    rng = np.random.default_rng(1)
    e = rng.normal(size=(400000, 2))
    tiny = np.rint(40 * np.c_[np.full(400000, 0.6), 0.8 * e / np.linalg.norm(e, axis=1)[:, None]] @ np.linalg.qr(rng.normal(size=(3, 3)))[0])
    top = np.unique(tiny, axis=0, return_counts=True)[1].max() / 400000
    check(low > 2360 and tail < -192, "a direction has %.0f bits given a cosine of 0.8, which a uniform direction passes in size with chance 2^%.1f" % (low, tail))
    check(1 / (2 * math.pi * 32) < top < 6 * sqrt(2) / (2 * math.pi * 32), "control: in three dimensions the largest mass %.4f lies under the like bound %.4f" % (top, 6 * sqrt(2) / (2 * math.pi * 32)))
    print("FAILED: %d" % len(failed) if failed else "all checks hold")
    sys.exit(int(bool(failed)))
