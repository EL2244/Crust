"""The width at which the lower bounds of free-wiring-price begin to say something.

The loss that a ladder with parameters v, m, k forces is taken as 1 / leak, where

    leak = 3 (4 y^2)^m + 2 M e,   y = W^(-1/4),   e = 40 y^(k+1),   W = 2^v,

is the bound on the probability that one answer shows a witness or a fault.
Constant factors, the number of calls and the terms ow and euf are left out,
which can only favor the bound.
"""

from math import log2

BITS = 2**13  # the length of a proof, or of a proof and the parameters


def allowed(v, m, k):
    """The ladder's own condition, and the length condition of F1 and F2."""
    quarter = 2 ** (v / 4)
    return m * (k + 2) < quarter and 6 * k * k * (BITS + 50 * v + k * v + 2) <= quarter


def log_loss(v, m, k):
    W = 2**v
    M = m * (k + 2) * W * (W - 1) + W
    a = log2(3) + m * (2 - v / 2)
    b = log2(80 * M) - (k + 1) * v / 4
    return -max(a, b) - log2(1 + 2 ** -abs(a - b))


def says_something(v):
    """Some admissible ladder of width 2^v has leak below 1."""
    return any(allowed(v, m, k) and log_loss(v, m, k) > 0 for m in range(1, 130) for k in range(1, 260))


v = next(v for v in range(12, 400, 2) if says_something(v))
loss, m, k = max((log_loss(v, m, k), m, k) for m in range(1, 130) for k in range(1, 260) if allowed(v, m, k))
print(f"Proof and parameters of {BITS} bits in all.")
print(f"The leak first falls below 1 at v = {v}. The best ladder there has m = {m}, k = {k} and leak 2^-{loss:.1f}.")
print(f"Theorem F2 then has w = 2^{13 * v} messages per level.")
