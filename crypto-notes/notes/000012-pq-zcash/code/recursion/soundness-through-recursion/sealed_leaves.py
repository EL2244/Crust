# Lemma 7: log2 of the bound gamma on the distance between the real and ideal provers, and a toy test of the chi-square
# count behind it.
from math import log2
import random

for na in (1, 4):
    print("gamma", na, 0.5 * (log2(na * 48 * 2**12) + 256 - 512 - 1))
# toy: M=GF(2)^3, salts GF(2)^4 (Hankel key), random digest functions, exact average chi^2 <= 2^sigma/|salts|
random.seed(1)
w, e = 3, 4
worst = 0
for sg in (1, 2, 3):
    for tr in range(20):
        H = {
            (s, y): (random.randrange(2**sg) if tr % 2 else (y ^ s) % (2**sg)) for s in range(2**e) for y in range(2**w)
        }
        p = [sum(v == d for v in H.values()) / len(H) for d in range(2**sg)]
        tot = 0
        for k in range(2 ** (w + e - 1)):
            T = lambda s: sum((bin((k >> i) & s).count('1') & 1) << i for i in range(w))
            for u in range(2**w):
                c = [0] * 2**sg
                for s in range(2**e):
                    c[H[(s, u ^ T(s))]] += 1 / 2**e
                tot += sum((c[d] - p[d]) ** 2 / p[d] for d in range(2**sg) if p[d])
        worst = max(worst, tot / 2 ** (w + e - 1) / 2**w / (2**sg / 2**e))
print("max ratio chi2/bound", worst)
