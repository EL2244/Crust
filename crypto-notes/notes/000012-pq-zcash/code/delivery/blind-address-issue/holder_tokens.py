# Tokens of one address that the holder bound needs (alpha = 1, P = 0, B0 large): least B + m with 1 - T/t - 2r/(B+1) -
# root >= target
import math


def need(s, l, q, r, Tt, target):
    best = None
    for B in range(0, 4000):
        left = 1 - Tt - 2 * r / (B + 1) - target
        if left <= 0:
            continue
        b = s + l * r + l * q * B
        m = 2 * math.log(2) * b / left**2
        if best is None or B + m < best:
            best = B + m
    return round(math.log2(best), 1)


for s, l, q, r in ((128, 256, 1, 0), (128, 256, 1, 1), (128, 256, 1, 8), (256, 256, 2, 2)):
    print(
        "s",
        s,
        "l",
        l,
        "q",
        q,
        "r",
        r,
        "lg tokens: positive (t>>T)",
        need(s, l, q, r, 0, 1e-9),
        "adv 1/4 at t=4T",
        need(s, l, q, r, 0.25, 0.25),
    )
G = 4096
for t in (G // 4, G, 4 * G):
    print("class keys G=2^12 t", t, "eps", round(1 - (1 - 1 / G) ** t, 3), "bound", round(1 - G / (t + 1), 3))
for t, e in ((64, 20), (1024, 70)):
    v = round(t / math.log(2))
    print("columns t", t, "c", e, "v", v, "values", e * v, "eps 2^", round(e * math.log2(1 - (1 - 1 / v) ** t), 1))
t, B, m, T, B0 = 2**14, 11, 2**15.3, 2**12, 200
print(
    "tester calls at t = 2^14, T = 2^12, B0 = 200 (loss .01): 2^",
    round(math.log2(t * (B + m + 1) * (2 + B0 * T + t)), 1),
)
print("tokens at B0 = 200 (target 1/4 + 2/201):", need(128, 256, 1, 1, 0.25, 0.25 + 2 / 201))
# Theorem 8: the testers query a table of 2^(4 lambda_0) points, with 2^lambda_0 above Q_0^2 and Q_0 about T^4.
print("lg queries in Theorem 8 at T = 2^12, at least:", round(4 * 2 * 4 * math.log2(T)))
