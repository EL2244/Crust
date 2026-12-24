"""Sum the leading terms of the ideal-model bounds over n heuristic steps (Appendix C)."""
from math import floor, log2, sqrt

p = 2.0**-256
eps = (1 + 2.0**-18) * 2.0**-132   # Lemma 5 of Appendix A


def bits(x):                       # rounded down
    return floor(10 * log2(x)) / 10


def classical(n, alpha):
    """Solve n (C eps + alpha C^2 p / 2) + C^2 p / 2 = 1 for C."""
    a, b = (n * alpha + 1) * p / 2, n * eps
    return bits((sqrt(b * b + 4 * a) - b) / (2 * a))


def quantum(n):
    """Solve n (2T)^2 eps = 1 for T."""
    return bits(1 / (2 * sqrt(n * eps)))


print("steps  classical (alpha = 3)  classical (alpha = 3/2)  quantum")
for n in (1, 2, 4, 8, 9, 19):
    print(f"{n:5}  {classical(n, 3):21}  {classical(n, 1.5):23}  {quantum(n):7}")
