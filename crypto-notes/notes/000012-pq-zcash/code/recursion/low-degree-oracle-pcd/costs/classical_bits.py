# Classical bits for an ideal oracle at the prototype's parameters (Sections 1 to 3 of the page).
from math import log, log2, sqrt

eta, eps = 2.0 ** -256, 2.0 ** -128
N = 2.0 ** 40          # simulated or honest proofs, and keys
q_prover = 2.0 ** 23.5  # queries.out
u = 2.0 ** 22.84        # round_errors.out
items = 521            # degree bound of the list polynomial


def bits(f, error=1.0):
    """log2 of the T at which f(T) reaches the error"""
    lo, hi = 0, 200
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0 ** mid) < error else (lo, mid)
    return round(lo, 2)


def kappa(T, n=N):   # Theorem 4
    return T * eps + T * ((T + 1) / 2 + u + n * (u + 2)) * eta


def hiding(T):       # Theorem 5
    return N * (T + N * q_prover) * 2 * eta


print('extraction: error 1 at 2^%.2f, 1/2 at 2^%.2f; simulated proofs cost T/2^%.1f'
      % (bits(kappa), bits(kappa, .5), -log2(N * (u + 2) * eta)))
print('  all bit planes at a point as one query: %.2f' % (bits(kappa) - 7))
print('supply integrity: %.2f' % bits(lambda T: T * eps + T * (T + u + items + 2) * eta))
print('spend authority: %.2f' % bits(lambda T: kappa(T) + T * (T + items + 1) * eta + 2 * T * N * eta + hiding(T)))
print('privacy at gap 1/2: %.2f' % bits(lambda T: kappa(T) + hiding(T) + 2 * N * T * eta, .5))
print('zero knowledge: T*/2^%.1f' % -log2(2 * N * eta))
print('queries of 2^40 honest provers cost 2^%.1f' % log2(N * q_prover * eps))
print('Lemma 7: added term 2^%.1f' % log2(2.0 ** 42 * (2048 + 2 * 1312 ** 2 + 1312) * 2.0 ** -256))
for c in (11, 2):
    points = (128 - c) / 3
    print('cubic reduction, constant 2^%d: 2^%.1f points off the cube, 2^%.1f merges' % (c, points, points - 22.45))
print('slack: degree', 1312 + 127 + 23)
print('cap on grinding: sqrt(2 * 178) = %.2f, e^-178 = 2^%.1f, excess at 2^30 proofs %.3f%%'
      % (sqrt(356), -178 / log(2), 100 * (19 * 2 ** 15 + 178) / 2 ** 30))
print('single curve: degree %d; two stages: %d coefficients; Z: %d bytes' % (2802 * 2048, 227328 + 55328, 1312 * 16))
