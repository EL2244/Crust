# Least integer x with bound < baseline (T or sqrt T, per unit s) for all lgT >= x in the range searched (below 1500;
# 7000 for BU against sqrt T); best lam, top job l-1, l = ceil(lgT/lam).
# Bounds with constants 1: A = IVC for honest chains; BP, BV, BU = proof, verifier, update of unique IVC; v = verifier
# queries of unique IVC, in every row; count = the explicit count at that base and l: 4lLR for A, v_0 for the others.
from math import log2, ceil


def clg(x):
    return (x - 1).bit_length()


def rounds(k, lam, J):
    dl = (2 * J * J + 2) * ceil(log2(log2(4 * k))) + clg(J * lam) + 5
    return lambda j: 2 * 4**j * (J * J + 2) * (j * lam + 2) + dl * (j * lam + 1)


def count(k, lam, l, key):
    L, R = 1 << lam, rounds(k, lam, l)(l)
    return log2(4 * l * L * R if key == 'A' else 2 * l * R * (2 * L + 1 + l * (2 * (R + 1) * L + 1)))


def c(k, lam, J):
    L = 1 << lam
    e = k * L + 4 * k * k * J
    a = lam * (-(-2 * clg((e + 1) ** 2) // lam))
    R = rounds(k, lam, J)
    w = a + log2(L + 1)
    r = log2(R(J))
    om = sum(log2(R(j) + 1) for j in range(1, J + 1))
    g = log2(J)
    return dict(
        A=g + lam + 2 * r + w,
        BP=2 * g + lam + 2 * r + w,
        BV=2 * g + lam + 3 * r + w,
        BU=om + 2 * g + lam + 3 * r + w,
        v=2 * g + lam + 2 * r,
    )


# An error bound with q <= count: count * 2^-k (classical), at least 32 count^2 2^-k (quantum); bits left, 0 if void.
print('k, bound, exponent of the baseline, least lgT, (lg bound, lg v), lam, lg count, bits left: classical, quantum')
for k in (128, 512, 1024):
    memo = {}

    def best(x, key):
        b = (1e9, 0, 0)
        for lam in range(1, 420):
            J = -(-x // lam) - 1
            if 1 <= J <= 70:
                if (lam, J) not in memo:
                    memo[lam, J] = c(k, lam, J)
                b = min(b, (memo[lam, J][key], round(memo[lam, J]['v']), lam))
        return b

    for key, hi in (('A', 1500), ('BP', 1500), ('BV', 1500), ('BU', 7000)):
        for fr in (1, 0.5):
            H = hi if fr < 1 else 1500
            bad = max(x for x in range(50, H) if best(x, key)[0] >= fr * x)
            cost, v, lam = best(bad + 1, key)
            n = count(k, lam, -(-(bad + 1) // lam), key)
            left = [round(max(0, x), 1) for x in (k - n, k - 2 * n - 5)]
            print(k, key, fr, bad + 1, (round(cost, 1), v), lam, round(n, 1), *left)
print(
    'least k with 32 v_0^2 2^-k < 1 at the last row:',
    next(k for k in range(6, 2000) if k > 2 * count(k, lam, -(-(bad + 1) // lam), key) + 5),
)
# mergeable sums of degree d in each bit: least lgT with node cost below T|f|, and the depth l
for d in (1, 2, 3):
    ok = []
    for l in range(1, 9):
        for lg in range(1, 60):
            D = d * 2**lg * lg
            if lg + log2(D) + l * log2(max(128, 2 * D / 2**lg)) < l * lg:
                ok.append((l * lg, l))
                break
    print('mergeable sums, degree', d, min(ok))
# the barriers at sample sizes: Theorem E(i) for a ledger (Section 11), Proposition 3 (Appendix B)
for v in (32, 1800):
    n = 2 * v * 81000 / 300
    print('v =', v, '| payments', round(n), '| blocks of 910:', round(n / 910))
print('lg K^2 m^2 at K = 3600, m = 2^30:', round(2 * log2(3600 * 2**30), 1))
p, K = 2**20, 2**18
print('lg Mt = lg KMp at M = 25p, t = Kp, p = 2^20, K = 2^18:', round(log2(25 * p * K * p), 1))
