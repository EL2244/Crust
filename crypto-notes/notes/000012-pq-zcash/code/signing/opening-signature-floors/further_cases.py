# The figures of section F that lie outside its tables: steering rounds under condition (1'), a quantum claim of
# T^2 / 2^128, the closed form of Corollary 2, and the subset scheme at other lengths. A search in double precision picks
# the parameters, and each positive length is then checked against the conditions of its theorem in 200-bit interval
# arithmetic. Corollary 2 needs no search, and is evaluated in intervals.
from math import ceil, comb, floor, log, log2 as L
from mpmath import iv

iv.prec = 200
I = iv.mpf
lg = lambda x: iv.log(I(x)) / iv.log(2)
p2 = lambda x: iv.exp(I(x) * iv.log(2))
down = lambda x: floor(x * 1000) / 1000


def le(a, b):
    assert I(a).b <= I(b).a


def longest(J, a, q, D, Lam):
    """The longest mu that condition (1) allows for D = 0, or condition (1') for D >= 1."""
    if D == 0:
        return (J + 1) * a - L(comb(q, J + 1)) - 3
    return ((J + 1) * a - D * Lam) / (D + 1) - L(comb(q, J + 1)) - 4


def condition(mu, J, a, q, D, Lam):
    if D == 0:
        le(mu + lg(comb(q, J + 1)) + 3, (J + 1) * a)
    else:
        le((D + 1) * (mu + lg(comb(q, J + 1)) + 4) + D * Lam, (J + 1) * a)


def opening(logN, D, power):
    """Theorem 1 for the first row of the table, against the claim adv(T) < T^power / 2^128."""
    N, q, k, alpha, omega = 2**logN, 1024, 255 * 2**13, 256, 256
    z = 2 * N + 2 * q
    best = (-1e9,)
    blocks = [1] if D else [1] + sorted({int(2 ** (i / 24)) for i in range(24, 24 * 26)})
    for t in range(60):
        T = int(2 ** ((128 - 2.3001 - t * 0.05) / power))
        need = T**power / 2**128
        for J in range(1, 40):
            for b in blocks + ([] if D else [N // 16 // J]):
                M = J * b
                if b > 1 and 16 * M > N:
                    continue
                Lam = J * L(N / b)
                if Lam > 128:
                    continue
                K = ceil(need * 64 / 7 * 2**Lam * (1 + 1e-9))
                rest = T - N - M - (K + 2) * z
                if K > 2 ** (Lam + 2) or rest <= 0:
                    continue
                a = down(L(rest / ((0.7 * Lam + 6) * N)))
                if L(z) - a > -1:
                    continue
                if D:  # second form of (3), with mu' = (D + 1)(mu + 2 Lambda + 5)
                    cap = (k - alpha - J * L(2 * q) - 4 * Lam - 25) / (D + 1) - 2 * Lam - 5
                else:  # first form
                    cap = (k - alpha - 3 * Lam - L(K) - 18) / M - L(q) - 6
                best = max(best, (floor(min(longest(J, a, q, D, Lam), cap)) - omega, J, M, a, K, T))
    beta, J, M, a, K, T = best
    if beta <= 0:
        return 'vacuous'
    A, Lam, mu = I(str(a)), J * lg(I(N) * J / M), beta + omega
    le(K, 4 * p2(Lam))
    le(z * p2(-A), 0.5)
    condition(mu, J, A, q, D, Lam)
    le(I(2) ** -242, p2(-Lam - 5))
    if D:
        le(alpha + (D + 1) * (mu + 2 * Lam + 5) + J * lg(2 * q) + 4 * Lam + 25, k)
    else:
        le(alpha + M * (mu + lg(q) + 6) + 3 * Lam + lg(K) + 18, k)
    le(N + M + (K + 2) * z + (I('0.7') * Lam + 6) * N * p2(A), T)
    le(I(T) ** power / 2**128, I(13) / 64)
    le(I(T) ** power / 2**128, I(7) / 64 * K / p2(Lam))
    return f'beta={beta} J={J} M={M} a={a} logK={L(K):.2f} logT={L(T):.2f}'


def closed_form(logN, D):
    """The longest mu = beta + omega that Corollary 2 rules out for the first row of the table, over all T and delta."""
    N, q, k, alpha = 2**logN, 1024, 255 * 2**13, 256
    z = 2 * N + 2 * q

    def bound(T, J):  # for given J* the bound is best at the least Lambda*, which a larger delta gives
        S = J * lg(N + 1)
        A = (lg(I(T) / (N * q)) - lg(I('0.7') * S + 7) - 1) * (J + 1) - 3
        le(I(2) ** -242, p2(-S - 5))
        le(4 * N * z * (I('0.7') * S + 7), T)
        le(alpha + (D + 1) * (A + 2 * S + 5) + 6 * S + 25, k)
        return A / (D + 1) - 2 * S - lg(q) - 4 if D else A

    top = max(J for J in range(40) if (N + 1) ** J * z <= 2**123)  # T / (32 z eps) = 2^123 / z
    mu = max(floor(bound(3 * 2**124 - 1, J).a) for J in range(top + 1))
    assert all(bound(3 * 2**124, J).b < mu + 1 for J in range(top + 1))  # eps < 3/16, and the bound grows with T
    return f'mu={mu} ' + (f'beta={mu - 256}' if mu > 256 else 'vacuous')


def signature(bits, q, D, power):
    """Theorem 5 at N = 2^10, against the claim adv(T) < T^power / 2^128."""
    N = 2**10
    z, T = 2 * N + 2 * q, int((0.66 * 2**128) ** (1 / power) * (1 - 1e-9))
    best = (0,)
    for J in range(q):
        rest = (T - q) / sum(comb(q, j) for j in range(J + 1)) - 2 - 32 * N**J * z
        if 8 + 10 * J > bits or rest <= 0:
            break
        a = down(L(rest / ((J * log(N) + 5) * N)))
        best = max(best, (floor(longest(J, a, q, D, 10 * J)), J, a))
    beta, J, a = best
    A = I(str(a))
    le(z * p2(-A), 0.5)
    condition(beta, J, A, q, D, 10 * J)
    le(q + sum(comb(q, j) for j in range(J + 1)) * ((J * iv.log(N) + 5) * N * p2(A) + 2 + 32 * N**J * z), T)
    assert 100 * T**power <= 66 * 2**128
    return f'beta={beta} J={J} a={a}'


for D in (1, 2):
    print(f'polynomial, D={D}:', [(n, opening(n, D, 1)) for n in (13, 16, 18, 20, 24)])
for D in (0, 1, 2):
    print(f'polynomial, Corollary 2, D={D}:', [(n, closed_form(n, D)) for n in (13, 16, 18, 20, 24)])
print('polynomial, claim T^2/2^128:', [(n, opening(n, 0, 2)) for n in (13, 16)])
print('signature, 88 bits, q=32, claim T^2/2^128:', signature(88, 32, 0, 2))
for D in (1, 2):
    print(f'signature, 88 bits, q=32, D={D}:', signature(88, 32, D, 1))
for index, message, extra in ((88, 88, 0), (256, 256, 0), (133, 256, 1)):
    d = min(s for s in range(1, 500) if comb(1024, s) >= 2**index)
    print(
        f'subset scheme, index of {index} bits: {d} secrets, {130 * d} bits;',
        f'bound for {message}-bit messages at q={d + extra}:',
        signature(message, d + extra, 0, 1),
    )
print('subset scheme, key of 1024 images of 131 bits:', 1024 * 131 // 8, 'bytes')
