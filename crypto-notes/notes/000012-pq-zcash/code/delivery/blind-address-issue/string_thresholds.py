# lg of the least t at which the two-token bounds for unlinkable strings are positive, and at half strength (alpha = 1,
# kappa = P = 0, best M)
import math


def best(f, t, l, T):
    b = -9
    for e in range(0, 60 * 8):
        M = 2 ** (e / 8)
        tv = math.sqrt(math.log(2) * l * M * T / (2 * t))
        b = max(b, f(M, tv))
    return b


def least(f, l, T, target):
    lo, hi = 0, 90
    for _ in range(40):
        mid = (lo + hi) / 2
        if best(f, 2**mid, l, T) > target:
            hi = mid
        else:
            lo = mid
    return round(hi, 1)


for l in (128, 256):
    for T, r in ((1, 64), (16, 64), (256, 8), (256, 64), (4096, 8)):
        row = []
        for de in (0, 0.5):
            f1 = lambda M, tv: (max(0, 1 - de - 2 * tv) ** 2 / r - T / (M + 1)) * r
            f2 = lambda M, tv: max(0, 1 - de - 2 * tv - r * (1 + math.log(T * M)) / M) ** 2
            row += [
                least(f2, l, T, 1e-9),
                least(f2, l, T, 0.5 * (1 - de) ** 2),
                least(f1, l, T, 1e-9),
                least(f1, l, T, 0.5 * (1 - de) ** 2),
            ]
        print(
            "l",
            l,
            "T",
            T,
            "r",
            r,
            "delta 0: rate 1/(rT)",
            row[0:2],
            "rate 1/r",
            row[2:4],
            "| delta 1/2:",
            row[4:6],
            row[6:8],
        )
