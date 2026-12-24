# checks the inequality J >= t((Y/Y0)^(1/t) - 1) from the proof of Theorem 4, on random convex M
import random

random.seed(1)
worst = 9
for it in range(4000):
    k = random.randint(1, 8)
    ms = [random.random() * random.choice([0.2, 1, 2]) + 1e-3 for _ in range(k)]
    sl = []
    v = 1
    for _ in range(k):
        v *= 1 + random.random() * random.choice([0, 0.5, 3, 30])
        sl.append(v)
    t = sum(ms)
    if t < 1:
        continue

    def M(s):
        if s > t + 1e-12:
            return float('inf')
        r = 0
        for m, q in zip(ms, sl):
            u = min(m, s)
            r += u * q
            s -= u
        return r

    s0 = M(1) * (1 + random.random() * random.choice([0, 1, 10]))
    Y = s0 * (1 + random.random() * random.choice([1, 30, 1e4]))
    J = 0
    cum = 0
    prev = 1
    for m, q in list(zip(ms, sl)) + [(0, float('inf'))]:
        J += (prev - 1 / q) * max(0, min(Y, M(cum + 1) - M(cum)) - s0)
        prev = 1 / q
        cum += m
    worst = min(worst, J / (t * ((Y / s0) ** (1 / t) - 1)))
print('least ratio J/bound', round(worst, 4))
