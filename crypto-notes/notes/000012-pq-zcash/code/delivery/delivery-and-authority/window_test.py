"""Error bounds of the committee's window test (Appendix B.4)."""
from math import exp, log, log2, sqrt

q, w, tests = 3329, 12, 45
delta = 2 ** (w - 3) - 2 ** (w - 7)


def norm_tail(coefficients, room):
    """log2 of a Chernoff bound on the chance that the squares sum to more than room.

    A centered binomial coefficient with eta = 2 has square 0, 1 or 4,
    in 6, 8 and 2 cases of 16.
    """
    def exponent(t):
        moment = (6 + 8 * exp(t) + 2 * exp(4 * t)) / 16
        return coefficients * log(moment) - t * (room + 1)
    return min(exponent(i / 10000) for i in range(1, 10000)) / log(2)


# The tested vector holds short polynomials and 256 message bits, which we
# take to be all ones. The seed's ciphertext has r, e1 and e2 (4 + 4 + 1
# polynomials). The token has these and the pad's r' and e' (4 + 5).
rejects, accepts = [], []
for name, polynomials, N in (("seed", 9, 3601), ("token", 18, 6301)):
    reject = tests * 2 * exp(-2 * delta ** 2 / N)
    accept = 1 / 4 + 1 / q + 2 ** (1 - w) * (0.63 * sqrt(N) + 2 ** (w - 7))
    print(f"{name}: w = {w}, {tests} tests, N = {N}")
    print(f"  a true statement fails one of the tests: 2^{log2(reject):.1f}")
    print(f"  a false statement passes one test: {accept:.4f}")
    print(f"  a false statement passes all: 2^{tests * log2(accept):.1f}")
    print(f"  squared norm + 1 exceeds N: 2^{norm_tail(polynomials * 256, N - 1 - 256):.1f}")
    rejects.append(reject)
    accepts.append(accept ** tests)

cells = 16376 * 1152 * 365  # a year of full blocks
print(f"a year of full blocks, 2^{log2(cells):.1f} cells: a wrong pass 2^{log2(cells * sum(accepts)):.1f}, "
      f"a wrong rejection 2^{log2(cells * sum(rejects)):.1f}")
