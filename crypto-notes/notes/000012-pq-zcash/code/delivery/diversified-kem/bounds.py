# evaluates the statistical terms of Theorems 3, 5(c) and 6 (Section 4 and Appendix D) and the constants in the proofs, as base-2 logarithms
from mpmath import mp, mpf, sqrt, log, exp, pi, binomial
mp.prec = 600
lg = lambda x: float(log(x, 2))
P = lambda e: mpf(2) ** e
p, p1, eps, nu, m = P(-256), P(-247), P(-190), 8, 1

def end(f):  # log2 of the number of queries at which f reaches 1
    lo, hi = mpf(0), mpf(256)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(P(mid)) < 1 else (lo, mid)
    return float(lo)

def classical(N, Q, Dstar, delta):  # failure, guesses, samplers; n_W = D = D_1 = n_C = N, Q_T = N^2
    return (Q + N) * Dstar * delta, (Q + N) * m * p1 + ((Q + N) * N + N * N + 2 * (Q + N) * nu) * p, 3 * N * eps

def quantum(N, Q, Dstar, delta, nS, lists):  # Q queries to one stream count twice, in number and in depth
    Q = d = 2 * Q
    return (2 * sqrt((2 * d + 1) * 8 * Q * m * p1) + 4 * sqrt((d + 1) * Q * N * p) + ((sqrt(nS + N) + sqrt(32 * (2 * d + 1) * Q)) ** 2 + 2) * Dstar * delta
            + (0 if lists else 3 * N * sqrt(Q * p)) + (2 * N * N + 2 * N * nu) * p + (nS + N) * m * p1 + 4 * N * eps + P(-300))

for k in 64, 40:
    N = P(k)
    print('counts 2^%d' % k)
    for name, Ds in ('fixed owners', N), ('adaptive owners', N * N):
        a, b = classical(N, 0, Ds, P(-255)), classical(N, 1, 0, 0)
        print('  Theorem 3, %s: failure floor %.2f, per query %.2f; guesses floor %.2f, per query %.2f; samplers %.2f; twice the sum: floor %.2f, per query %.2f'
              % (name, lg(a[0]), lg(Ds * P(-255)), lg(a[1]), lg(m * p1 + (N + 2 * nu) * p), lg(a[2]), lg(2 * sum(a)), lg(2 * (Ds * P(-255) + m * p1 + (N + 2 * nu) * p))))
    print('  repeats of drawn indices %.2f; lattice factor %.2f, or %.2f at five samples' % (lg(N * N * P(-128)), lg(2 * N), lg(N + N * N)))
    for dn, delta in ('2^-255', P(-255)), ('2^-448', P(-448)):
        print('  delta %s, ends of Theorem 5(c): one key %.2f, every key %.2f, chosen keys %.2f' % (dn, end(lambda Q: Q * Q * delta / 2 + Q * P(-255)),
              end(lambda Q: N * (Q * Q * delta / 2 + Q * P(-255))), end(lambda Q: (Q + 1) ** 3 * delta / 6 + Q * Q * P(-255))))
        print('  delta %s, ends of Theorem 6: fixed owners %.2f, adaptive owners %.2f' % (dn, end(lambda Q: quantum(N, Q, N, delta, N, 0)), end(lambda Q: quantum(N, Q, N * N, delta, N, 0))))
    print('  floors of Theorem 6: fixed %.2f, adaptive %.2f; with a new pair at every call: fixed %.2f, adaptive %.2f; term without fixed lists %.2f + log sqrt(Q_1)'
          % tuple(lg(x) for x in (quantum(N, 0, N, P(-255), N, 0), quantum(N, 0, N * N, P(-255), N, 0), quantum(N, 0, N, P(-255), N * N, 0), quantum(N, 0, N * N, P(-255), N * N, 0), 3 * N * sqrt(p))))

print('index cap: repeats %.2f at k = 40, D = 2^64; %.2f for 1000 draws' % (lg(P(64 + 40 - 128)), lg(mpf(1000) ** 2 / P(41))))
print('Lemma 1: differences %.2f; no short product except %.2f; two points %d' % (1024 * lg(289), 385 + 1024 * lg(289) - 10240, 2 * (1152 + 129) - 3400))
for bits, pad, tiny in (128, 1070, 800), (256, 943, 600):  # the union bounds, by the length of the index; all counts 2^128, a query counting twice
    points, choices, d = 247 + 256 + bits + 256 + 256, 247 + 256 + bits + 128 + 1, P(129)
    print('index of %d bits: points %d; no short product except %.2f; two points %d; pad %d: two candidates %d, padding %.2f; tiny %d under a root %.2f'
          % (bits, points, bits + 257 + 1024 * lg(289) - 10240, 2 * (points + 129) - 3400, -pad, 2 * choices - 3400 + pad,
             lg(((sqrt(P(129)) + sqrt(32 * (2 * d + 1) * d)) ** 2 + 2) * P(-pad)), -tiny, lg(2 * sqrt((2 * d + 1) * P(-tiny)))))
print('Theorem 2: offset %.3f, four offsets %.3f; normal forms %d' % (lg((2 * (1024 * 31 + 16 * 72) + 1) / mpf(2)), lg(2 * (2 * (1024 * 31 + 16 * 72) + 1)), 8 * binomial(255, 3)))
s2 = 2048 * (1 + 2 ** 8 + 2 ** 16 + 2 ** 24)
g1, g2 = 200 * 256 * 676, 200 * 256 * 16
print('Theorem 7: bad keys %.2f; hint bounds %.2f, %.2f; surplus %.2f, %.2f; sums of inverses %.5f, %.5f against %.5f; extra variance %.2f'
      % (lg(256 * mpf(50) ** 4 * exp(-196)), lg(2 * g1), lg(2 * g2), 1 / (1 / mpf(36) + 2 * g1 / s2) - 16, 1 / (1 / mpf(800) + 2 * g2 / s2) - 676,
         1 / 16 + 1 / 17.4, 1 / 676 + 1 / 92, 1 / 8.3, lg(36 * g1 + 800 * g2)))
e = lambda lam: mpf('2.1') * exp(-2 * pi ** 2 * lam)
print('Lemma 8: distance %.2f at 8.3 and 2304; Wide %.2f' % (lg(((1 + e(mpf('8.3'))) / (1 - e(mpf('8.3')))) ** 2304 - 1), lg(((1 + e(mpf(2048) / 257)) / (1 - e(mpf(2048) / 257))) ** (3 * 1280) - 1)))
