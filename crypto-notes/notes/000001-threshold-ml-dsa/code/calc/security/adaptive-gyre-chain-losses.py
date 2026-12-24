# Binomial factors, counts of runs and soundness rates of the group key on a chain, N = 3f + 1.
# The gaps between the hiding of a commitment and the key are estimates (inputs): 52 bits for Gyre on a log, 106 for Com.
# Run: python3 adaptive-gyre-chain-losses.py
from math import ceil, comb, factorial, log, log2
P = 16476570255361; q = 8380417
lP6 = 6 * log2(P)
def add(*xs): return log2(sum(2.0 ** (x + 200) for x in xs)) - 200
rate = -244.1  # one set of points in the field of P^6 elements, as the static theorem's figures give it
def tests(s2, s1):  # the test modulo P, the same degree in the field of q^12 elements, and the test on 2,944 values
    kd = log2(s2) + rate; kq = kd + lP6 - 12 * log2(q); kt = log2(s1 * 2944) - lP6; return kd, kq, kt, add(kd, kq, kt)
def st(n):
    f = (n - 1) // 3; return tests(comb(n - f, f + 2), comb(n - f, f + 1))
def ad(n):
    f = (n - 1) // 3; return tests(comb(n - 1, f + 2), comb(n - 1, f + 1))
assert [round(st(n)[3]) for n in (25, 37)] == [-230, -222]
r = lambda t: [ceil(x * 10 - 1e-9) / 10 for x in t]
print("control, static error of tests (the static theorem prints about -230 at 25 and -222 at 37):", [r(st(n)) for n in (4, 25, 37)])
print("failing control, a rate from the degree 4,860 alone:", [round(st(n)[0] - rate + log2(4860) - lP6, 1) for n in (25, 37)])
print("adaptive error of tests:", {n: r(ad(n)) for n in (4, 25, 37, 100)}, "static at 100", r(st(100)))
loss = lambda x, h: round(log2(1 + 2.0 ** (x - h)), 2) if x - h < 60 else round(x - h, 1)
print("bits lost on hiding at 2^30 resharings (and 2^15): sparse, gap 52 | engine, gap 106 | robust, fixed and disjoint committees, gap 106")
for n in (4, 25, 37, 100):
    f = (n - 1) // 3; B = log2(comb(n, f)); S = log2(comb(n - f, f)); steps = log2(2 ** 11 * n * (n + 1))
    print(n, f, [loss(1 + S + log2(f + 1) + E, 52) for E in (30, 15)], "|", [loss(1 + S + log2(2 * (f + 1)) + E, 106) for E in (30, 15)], "|",
          [loss(1 + B + steps + E, 106) for E in (30, 15)], [loss(1 + 2 * B + steps + E, 106) for E in (30, 15)])
print("log2 of factors on hiding: robust, an epoch, fixed and disjoint committees | engine, a resharing | union of the check in key generation at R = 2^16")
for n in (25, 37, 100):
    f = (n - 1) // 3
    print(n, [round(1 + k * log2(comb(n, f)) + log2(2 ** 11 * n * (n + 1)), 1) for k in (1, 2)], "|", round(log2(4 * (f + 1) * comb(n - f, f)), 1), "|", 2 * f - 137 + 16)
print("the same at gap 126, robust:", [(n, loss(1 + k * log2(comb(n, (n - 1) // 3)) + log2(2 ** 11 * n * (n + 1)) + 30, 126)) for n in (37, 100) for k in (1, 2)])
print("key generation: log2 binom(2f+1, f) | unchanged at R = 2^16, 2(f+2)^2 | erased at the same R, weights 2^-15.4 and 2^-13.6 | hiding factor when erased, R = 2^16 | tied, sum over sizes")
for n in (4, 25, 37, 100):
    f = (n - 1) // 3; G = log2(comb(2 * f + 1, f)); R = (2 ** 16, 2 * (f + 2) ** 2)
    print(n, f, round(G, 1), "|", [round(min(G, log2(1.02 * x)), 1) for x in R], "|", [round(min(G, log2(1 + x * (f + 1) * 2 ** -e)), 2) for e in (15.4, 13.6) for x in R], "|",
          round(16 + f + G + log2(8 * (2 * f + 1)), 1), "|", round(log2(sum(comb(n, j) for j in range(f + 1))), 1))
print("the static factor at R = 2^16 and 2^20, bits:", [round(x * log2(1 + 2 ** -18.4), 1) for x in (2 ** 16, 2 ** 20)])
print("after the signed round, log2 of the sets of 2f + 1, of which one has no cheater:", [(n, round(log2(comb(n, (n - 1) // 3)), 1)) for n in (4, 7, 13, 19, 22, 25, 37)])
def whole(f, stop):  # all f + 1 erased masks, R = 2^16: bits on the core when a sum near an end has chance 2^stop
    d = min(1, 2 ** ((stop - 16 - log2(5632 * comb(2 * f + 1, f) / factorial(f + 1))) / (f + 1)))
    return round(47616 * f / (d * 2 ** 34 - 30) / log(2), 2)
print("erased, all masks, stop at 2^-80:", [(3 * f + 1, whole(f, -80)) for f in (5, 6, 7, 8, 12, 33)],
      " hiding factor at 37:", round(16 + 12 + log2(comb(25, 12) * 4 * (13 ** 2 + 25)), 1))
print("starts for progress, f + 1 fixed coordinators and all N in turn:", [(3 * f + 1, (f + 1) ** 2, 3 * f * f + 2 * f + 1) for f in (1, 8, 12)])
print("robust, hiding, if the revealed set joins the split, fixed and disjoint:",
      [(n, [loss(1 + k * log2(comb(n, f)) + log2(comb(n - f, f) * 2 ** 11 * n * (n + 1)) + 30, 106) for k in (1, 2)]) for n, f in ((25, 8), (37, 12))])
def tracked(N, T, n, G, static=False):  # tracked Moulin, log2 of the terms with no query count, n signers and G key generations
    Qs = 97 * 2 ** 58; Qr = Qs / 30 + N * 2 ** 40; bad = Qr * 2 ** -125.6 + G * 2 ** -126; m = 1 if static else n
    out = m * bad + N * G * 2 ** -100.3 + (0 if static else N * G * 2 ** -98)
    ideal = (2 ** (0.014 * m / log(2)) * (3 * Qs / P ** 3 + 2 ** -132 + G * 2 ** -200)) ** (8191 / 8192)
    inn = Qr * (2 ** -127 + P ** -3) + N * G * 2 ** -126
    return round(log2(out + (1 if static else N / (N - T + 1)) * (2 ** (0.09 * m / log(2)) * (1 + 2 ** -18.4) ** G * (ideal + m * inn)) ** (511 / 512)), 1)
assert [tracked(128, 128, 128, G, True) for G in (1, 2 ** 20)] == [-64.3, -60.5]  # control: the static theorem's figures
print("tracked Moulin, T, N, signers: terms with no query count, static and adaptive | log2 of factors on e_in, on hiding, and of the count of sets and steps")
for T, N, n in ((17, 25, 17), (67, 100, 67), (17, 25, 25), (67, 100, 100), (65, 128, 65), (128, 128, 128)):
    g = log2(N / (N - T + 1)); h = log2(4 * (N - T + 1) * comb(N - 1, T - 1))
    print(T, N, n, tracked(N, T, n, 1, True), tracked(N, T, n, 1), "|", round(g + 0.09 * (n - 1) / log(2) + log2(n), 1), round(g + h + 0.09 * n / log(2), 1), round(h, 1))
print("the adaptive sum at N = T = 128 and 2^20 key generations:", tracked(128, 128, 128, 2 ** 20))
print("if each party pays the samplers' part 1.06/1.04 of the constant at N = 25, bits:", round(24 * log2(1.06 / 1.04), 1),
      " error of simulation under the split, log2:", [round(-254 + log2(comb(n - 1, t - 1)), 1) for t, n in ((17, 25), (67, 100))])
