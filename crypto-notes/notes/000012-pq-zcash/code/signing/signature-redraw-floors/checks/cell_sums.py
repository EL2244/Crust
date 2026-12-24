# per-cell weighted sums of the total-calls bounds (exact law of first and second reading)
import math

w = [0, 0, 0, 0]
for phi in (1, 0.7, 0.3, 0.1, 0.03):
    for fr in (1, 0.05):
        pv = phi * fr
        for th in (1, 0.9, 0.5, 0.1, 0.02):
            ps = math.log(1 / th)
            N = int(min(4000, 12 / phi / th + 50))
            a = b = c = 0
            for i in range(1, min(N, int(12 / phi) + 2)):
                pi = phi * (1 - phi) ** (i - 1)
                if pi == 0:
                    break
                s2 = s3 = 1
                for n in range(i + 1, N + 1):
                    wt = pi / (n * (n - 1))
                    chi = min(1, th * n / i)
                    s2 *= 1 - phi
                    s3 *= 1 - pv
                    a += wt * (1 - s2)
                    c += wt * (1 - s2) * math.log(1 + chi)
                    if chi < 1:
                        b += wt * (1 - s3) * -math.log(chi)
            c += math.log(2) / N
            w[0] = max(w[0], a / phi)
            w[2] = max(w[2], c / (th * phi * (ps + 2) ** 2 / 2))
            if ps > 0:
                w[1] = max(w[1], b / (pv * ps * ps / 2))
for th in (1, 0.9, 0.5, 0.1, 0.01, 0.001):
    for n in list(range(2, 300)) + [5000]:
        w[3] = max(w[3], sum(min(1, th * n / i) for i in range(1, n + 1)) / (n * th * (1 + math.log(1 / th))))
print('max ratios: shared, shown, core, B:', w, flush=True)
# constant of the total-calls bound at Q=2^lambda, N=2^(a*lambda), in units of ln 2
ct = lambda a: a * (1 - a) / (1 + 2 * a)
print(
    'constant of the total-calls bound at a=1/2:',
    ct(0.5),
    '; largest on a grid, a:',
    max((ct(i / 1000), i / 1000) for i in range(1000)),
)
assert max(w) <= 1 + 1e-9
