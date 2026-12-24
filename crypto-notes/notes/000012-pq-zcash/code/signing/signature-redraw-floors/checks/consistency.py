# the finite total-calls forgers against the error bound of the tree scheme; they must never beat it
from math import log, exp, ceil


def lse(*a):
    m = max(a)
    return m + log(sum(exp(x - m) for x in a))


worst = (-1e9,)
for lb in (1, 2, 3, 4, 6, 8, 12, 16, 24):
    b = 2**lb
    for k in (2, 4, 8, 16, 32, 64, 128, 256, 1024):
        for L in (2, 3, 5, 9, 17, 33, 65, 129, 513):
            for L0 in sorted({1, max(1, L // 8), max(1, L // 2)}):
                r0 = ceil((L + k) / L0)
                if r0 >= b:
                    continue
                v = L * (k + 1)
                qG = 2 * k * b * b
                q = L * (2 * k * b * b + 1) + 2 + v
                lQ = (L - L0) * lb * log(2)
                le = log(2) + k * log(r0 / b)
                for fr in (1, 0.9, 0.7, 0.5, 0.3, 0.1):
                    lN = lQ * fr
                    for n0 in (1, 4, max(1, qG // v)):
                        La = lN - log(n0)
                        if La <= 0.7:
                            continue
                        ld = log(q) + lN + 0.7
                        c = (q + qG / n0) / La
                        for g1 in (1, ld / 10, ld / 3, ld, 3 * ld, 10 * ld):
                            hs = [(1 + c + (3 * c * ld + 3) / g1) * log(2)]
                            for th in (1, 0.3, v / q, v / q / log(2.72 * q / v), v / q / 30):
                                p = log(1 / th)
                                hs.append(
                                    log(2)
                                    + (v * p * p + th * q * (p + 2) ** 2 + 2 * qG / n0) / (2 * La)
                                    + 3 * th * (1 + p) * (1 + c * ld) / g1
                                )
                            h = min(hs)
                            lt = lse(lN + log(v), log(4 * q * q * (h + 1)) + lN + g1, log(2 * q) + h + 1)
                            # >0 would contradict the bound of the tree scheme
                            gap = log(0.38 / (h + 1)) - lse(lt + le, -(k + 1) * log(b))
                            ratio = -le / (lt + log((h + 1) / 0.38))
                            if ratio > worst[0]:
                                worst = (ratio, gap, lb, k, L, L0, fr)
                            assert gap < 0, (lb, k, L, L0)
print('no contradiction on the grid')
print(
    'closest case: proved bits / bits spent by the forger %.4f, ln(success / error bound) %.1f, at log2 b=%d, k=%d, L=%d, L0=%d, log N / log Q=%g'
    % worst
)
