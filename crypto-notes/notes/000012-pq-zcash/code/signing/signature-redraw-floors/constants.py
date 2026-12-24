# numerical constants in the proof of Corollary 7 (the lower bound on verifier queries), evaluated on grids
import math


def ystar(z, eta=1):
    y = 3.0
    for _ in range(200):
        y = math.log(8.5 * z * y / eta)
    return y


print('ystar(1)', ystar(1), 'Lam* min', ystar(1) * math.sqrt(0.5))
for z in [2e6, 3e6, 3.1e6, 4e6, 1e8]:
    print(z, 2 * (8.5 * z * ystar(z)) ** (1 / math.sqrt(2)) / z)
# check t0 conditions and t bound over grid
worst = 0
worst2 = 0
for v in list(range(1, 200)) + [500, 1000, 10**4, 10**6]:
    for mult in [1, 1.5, 2, 3, 10, 100, 1e4, 1e8]:
        q = v * mult
        for eta in [1, 0.5, 0.1, 1e-3]:
            z = q / math.sqrt(v)
            ys = ystar(z, eta)
            Ls = ys * math.sqrt(v / 2)
            J = math.ceil(Ls / math.log(2))
            Lam = J * math.log(2)
            y = math.log(12 * q * Lam / (eta * v))
            h = v * y * y / (2 * Lam)
            R = max(v * y, h + 2)
            assert h <= Ls + 1e-9
            worst = max(worst, 4 * R * R / (J * J) / v)
            for d in [0.9, 0.5, 0.1, 1e-6]:
                L = math.log(1 / d)
                t0 = math.ceil(max(1, 11.5 * v * L / eta**2))
                assert t0 >= 4 * R * R * L / (J * eta) ** 2 and t0 >= 3 * L / (J * eta)
                lnN = math.log(t0) + Lam
                a = math.exp(lnN - Ls) * v + q * (math.exp(-Ls) + 22 * L * math.exp(h - Ls) / eta)
                worst2 = max(worst2, a / ((v * v + q) * (1 + L) / eta**2))
print('grid maxima', worst, worst2)
assert worst <= 11.5 and worst2 <= 24
# universal c: sup over q>=2v of ln( t / (q^2 C(q,k)) )
best = (-1e9,)
for sv in list(range(1, 60)) + list(range(60, 4000, 7)):
    for v in [sv * sv, (sv + 1) ** 2 - 1]:
        for mult in [2, 2.2, 2.5, 3, 4, 6, 10, 30, 100, 1e3, 1e5]:
            q = int(v * mult)
            k = math.isqrt(v)
            z = q / math.sqrt(v)
            lt = math.log(24 * 2.1 * (v * v + q)) + ystar(z) * math.sqrt(v / 2)
            lc = 2 * math.log(q) + math.lgamma(q + 1) - math.lgamma(k + 1) - math.lgamma(q - k + 1)
            if lt - lc > best[0]:
                best = (lt - lc, v, q)
print('ln of the constant, v, q', best)
