"""Module-BKZ on the four sets, by the prediction of Ducas, Engelberts and de Perthuis (ePrint 2025/1904).

Run: python3 module_bkz.py
The paper predicts the slope of a reduced basis and gives no cost of an attack. Here a module block takes the place of
the plain block of the same slope, at the flatter end of the prediction, in the dual hybrid (dual_quantum.py) and in the
primal attack. Over a subfield of degree d, blocks and dimensions are multiples of d (section 1.2). The number of SVP
calls, dimensions for free and the cost of a sieve stay as in plain BKZ, since the paper leaves open what modules save
there (appendix C, open questions 1 to 3). The rows d = 1 are the baseline. Costs are log2 of gates.
The formulas take secret and error of deviation 1, as eta = 2 gives.
"""
from math import e, log, log2, pi

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammaln

import _mbkz as mbkz
import dual_quantum as dual
from _lattice import MODELS, SIEVE_OUTPUT, add, log_delta, lwe

free = lambda b: b * log(4 / 3) / np.log(b / (2 * pi * e))


class Module:
    """A model of _lattice.py whose reduction pays for the module block."""

    def __init__(self, model, block):
        self.m, self.block = model, block

    def run(self, b, d):
        calls = self.m.LOOP + np.log2(d - self.block)
        sieve = np.floor(self.block - np.floor(free(self.block)) + calls / self.m.a)
        return self.m.LOOP + self.m.b + add(calls + self.m.a * (self.block - free(self.block)), self.m.a * sieve), sieve


def multiples(d, low, high):
    return np.arange(-(-low // d) * d, high + 1, d)


def blocks(d, centre):
    return [(block, mbkz.plain(2 * d, block) if d > 1 else block) for block in multiples(d, centre - 24, centre + 24 + 2 * d)]


def dual_hybrid(n, q, model, d, centre):
    m, best = np.array([[n]]), (np.inf,)
    p, guessed = (x.ravel() for x in np.meshgrid(np.arange(3, 6), np.arange(0, 41, 5)))
    for k in multiples(-(-5 // d) * d, 64, 128):
        search = dual.guessing(1.0, False, p, guessed, k - guessed)
        for block, b in blocks(d, centre):
            eq, run, output = dual.lattice(n, q, 1.0, Module(model, block), b, m, k)
            if run.min() < best[0]:
                best = min(best, (dual.total(False, eq, run, output, *search).min(), int(block), output.max()))
    return best


def primal(n, q, model, d, centre):
    """Reduction, then one SVP call in the least last block whose Gaussian heuristic exceeds the projected error
    (ePrint 2019/089, section 6.4)."""
    size, k, best = n + multiples(max(d, 8), 5 * n // 6, n)[:, None], np.arange(centre - 80, centre + 140), (np.inf,)
    ball = ((k + 1) / 2 * log(pi) - gammaln((k + 1) / 2 + 1)) / log(2)
    svp = lambda s: 2 * model.LOOP + model.b + model.a * (s - free(s))
    for block, b in blocks(d, centre):
        seen = (k * (size - n) / size * log2(q) - (size - k) * k * log_delta(b) - ball) / (k + 1) >= np.log2(k + 1) / 2
        last = np.where(seen.any(axis=1), k[seen.argmax(axis=1)], 10 ** 4)
        c = add(svp(block) + np.log2(size[:, 0] - block), svp(last + 1))
        best = min(best, (c.min(), int(block), SIEVE_OUTPUT * (last[c.argmin()] - free(last[c.argmin()]))))
    return best


if __name__ == "__main__":
    match = lambda beta, d, gap: brentq(lambda b: (mbkz.lgh(b) + gap(b)) / (b - d) - mbkz.lgh(beta) / (beta - 1), beta, 2 * beta) - beta
    print("control: beta_eq - beta for conductor 16 at beta = 400 is %.1f to %.1f by section 4.6," % tuple(x - 400 for x in mbkz.matching(16, 400)),
          "and %.1f to %.1f with 32 roots of unity in place of 16" % tuple(match(400, 8, lambda b: log(16) / b + t * mbkz.terms(16, b)[3]) for t in (1, 0)),
          "(footnote 6: 11.2 to 12.6)")
    print("control: for conductor 3 at beta = 380 it is %.1f (section 1.2: a gain of 20)" % (mbkz.matching(3, 380)[0] - 380))
    print("beta_eq - beta over the cyclotomic subfield of degree d, at the flatter and the steeper end")
    for beta, top in ((763, 8), (792, 9)):
        print("  beta %d:" % beta, "; ".join("d %d: %.1f, %.1f" % (2 ** i, *(x - beta for x in mbkz.matching(2 ** (i + 1), beta))) for i in range(1, top + 1)))
    # a subfield of degree d that is not cyclotomic has discriminant d^d 2^(d-1), up to sign
    print("the other subfields have t2 = (d - 1) ln 2 / (2 d); over Q(sqrt(-2)) at beta 763: %.0f" % match(763, 2, lambda b: log(2) / 4))
    print("set    sieve       d | dual hybrid, block | primal, block (the three sets with a 48-bit modulus share their rows)")
    for name in ("P192T", "V192"):
        n, samples, q, eta = lwe(name)
        assert eta == 2 and samples >= n
        for model, label in (("CC", "classical"), ("G", "quantum")):
            for d in (1, 2, 4, 8, 16, 32):
                rows = [f(n, q, MODELS[model], d, centre) for f, centre in ((dual_hybrid, 763 if n < 3000 else 792), (primal, 780 if n < 3000 else 804))]
                print("%-6s %-9s %3d |" % (name, label, d), " | ".join("%6.1f, %d" % x[:2] for x in rows), flush=True)
