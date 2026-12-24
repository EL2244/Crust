# Evaluates the bounds and byte counts of Appendix B. "Base" refers to notes/keys/stock-verifier-key-shift.md.
# Every bound is computed in 192-bit interval arithmetic (Arb), and every minimum or maximum keeps an upper endpoint.
# Bounds are printed as log2, rounded up to one decimal.
# Usage: python3 bounds.py P > bounds-P.out, where P (2, 4 or 8) is the highest moment read from moments.out.
import sys
from functools import lru_cache
from math import ceil, comb, log, log2
from pathlib import Path

from flint import arb, ctx, fmpz

ctx.prec = 192
cache = lru_cache(None)

n, q = 512, 12439554041857
tau, eta_planted, M, T, J = 44, 2, 9728, 428544, 9
gamma2, E0 = (q - 1) // (2 * M), q // T // 2
Delta, TRIALS, DIGEST_BITS, KEYS_LOG = 2 * E0, 64, 512, 64

#        name      k  l  eta  B          g      Z              omega  candidates for d1, d0, d2
SETS = [('set I', 5, 5, 2, 5 * 2**17, 2**23, 9 * 2**21 - 1, 120, (1, 2, 3, 4), (1, 2, 3), (20, 30, 40, 50, 60)),
        ('set II', 6, 5, 2, 2**23, 2**27, 2**28 - 1, 140, (1, 2, 3), (1, 2), (30, 40, 50, 60)),
        ('set III', 8, 7, 7, 2**22, 2**26, 2**27 - 1, 180, (1, 2, 3), (1, 2), (30, 40, 50))]

HIGHEST = int(sys.argv[1]) if len(sys.argv) > 1 else 8
counts = (line.split() for line in open(Path(__file__).with_name('moments.out')))
moment = {int(name[1:]): arb(int(v)) / 2**int(name[1:]) for name, v in counts if int(name[1:]) <= HIGHEST}

Q, PI, E, TWO = arb(q), arb.pi(), arb(1).exp(), arb(2)
dec = lambda x: arb(str(x))
big = lambda x: arb(fmpz(x))
least = lambda xs: min(x.upper() for x in xs)
most = lambda xs: max(x.upper() for x in xs)
total = lambda xs: sum(xs, arb(0))
lg = lambda x: float((x.log() / TWO.log()).upper())
show = lambda x: f'{ceil(10 * lg(x)) / 10:.1f}'
qpow = lambda d: Q**d if d >= 0 else 1 / Q**(-d)
C = lambda d: big(comb(n, d))
mu2 = cache(lambda d: (-2 * d * Q.log() / n).exp())
entropy = lambda u: (2 * PI * E * (u + arb(1) / 12)).sqrt()
BALL = 2 * (-(PI**(n // 2) / arb.fac_ui(n // 2)).log() / n).exp()
CHALLENGES = comb(n, tau) * 2**tau


def cnt(d, theta):
    """Base Lemma 4(iii): codewords on d slots whose cosines, on any set of coordinates, sum to more than theta."""
    return least([qpow(d)] + [qpow(d) * v / theta**j for j, v in moment.items()])


@cache
def cs(d, w):
    """Base Lemma 5(a): the sum of the w-th powers of the cosine products."""
    last = (-w * PI * PI * mu2(d) / 2).exp()
    bounds = [qpow(d) * last]
    for top in range(200, n, 12) if d <= 8 else ():
        k, s = qpow(d), arb(0)
        for theta in [t for t in (150, 250, 330, 400, 450, 480) if t < top] + [top]:
            s += k * ((1 + arb(theta) / n) / 2).sqrt()**(w * n)
            k = cnt(d, arb(theta))
        bounds.append(s + k * last)
    return least(bounds)


# Lemma 3, and Mo of base Lemma 5(c).
dl = lambda d: (-J * PI * PI * mu2(d) / 2).exp()
kappa = cache(lambda d: most(cs(x, J) / qpow(x) for x in range(1, d + 1)))
Mo = cache(lambda z: 1 + total(comb(z, x) * qpow(x) * kappa(x) for x in range(1, z + 1)))


@cache
def xi(d, N, G, nu, a=0, b=0):
    """Base Lemma 6, for a body of type (a, b)."""
    if d == 0:
        return arb(1)
    bounds = []
    if d <= 60:
        w0 = 2 * d * log(q) / (9.8696 * float(mu2(d)))
        scale = (.3, .4, .5, .6, .7, .8, .9, 1, 1.1, 1.3, 1.6, 2) if d <= 8 else (1.01, 1.05, 1.2)
        for w in {max(1, ceil(w0 * f)) for f in scale}:
            bounds.append((1 + arb(w) / N)**n * (1 + arb(tau * w) / G)**(n * nu) * (1 + cs(d, w))
                          * entropy(arb(w) / 4)**a * entropy(arb(tau * w) / 4)**b)
    if a == b == 0:
        for theta in map(dec, (.1, .5, 1) if nu else (1,)):
            for f in map(dec, (.002, .05, .5, .9)):
                p = BALL * (1 + nu * theta).sqrt() / mu2(d).sqrt() * ((2 * n * (1 + nu) / f).log() / 6).sqrt()
                bounds.append((1 + 2 * p / N)**n * (1 + 2 * p * (tau / theta).sqrt() / G)**(n * nu) / (1 - f))
    return least(bounds)


@cache
def lam(d, N, G, nu):
    """Base Lemma 8, to depth 3."""
    memo = {}

    def F(a, b, m):
        key = (a, b, m.str(80))
        if key not in memo:
            stop = lambda k: (k * xi(d, N, G, nu, a, b)).sqrt()
            step = lambda k: F(a + 1, b, k) * 2 / N + (F(a, b + 1, k) * 2 * tau / G if nu else 0)
            bounds, mJ = [stop(m)], n - a - tau * b
            for ys in ((.5,), (.5, .9), (.5, .9, .98)) if a + b < 3 else ():
                k, s = m, arb(0)
                for y in map(dec, ys):
                    s += step(k) / (1 - y)
                    k = least([m, cnt(d, y * mJ)])
                last = [stop(k)] + ([7 * n * step(k) / (80 * mu2(d))] if a == b == 0 else [])
                bounds.append(s + least(last))
            memo[key] = least(bounds)
        return memo[key]
    return F(0, 0, qpow(d).upper()) if d else arb(0)


@cache
def Mx(N):
    """Base Lemma 7, as a list indexed by d."""
    out, best = [], arb(1)
    for d in range(n):
        best = least([best, xi(d, N, 1, 0) / qpow(d)])
        out.append(least([best, (arb(1) / N + arb(n).sqrt() * mu2(d).sqrt())**n]))
    return out


class Theorem5:
    """The masking theorem of the base page, for one of the three distances."""

    def __init__(s, k, l, T, N1, N2, nu=0, G1=1, G2=1, pX=arb(1), LA=arb(1)):
        s.k, s.l, s.T, s.N1, s.N2, s.nu, s.pX, s.LA = k, l, T, N1, N2, nu, pX, LA
        s.K, s.L = (N1, G1, nu), (N2, G2, nu)
        s.phat = (arb(T * N2) / q)**(k * n) * pX

    @cache
    def low(s, d1):
        k, l, out = s.k, s.l, arb(0)
        for d in range(1, d1 + 1):
            lL = lam(d, *s.L)
            inner = total(comb(k, j) * lL**j for j in range(1, k + 1)) + s.nu * total(
                comb(d, x) * comb(k, j) * lL**j * (1 + lam(d - x, *s.L))**(k - j) * qpow(x) * kappa(x) * dl(x)**(j - 1)
                for x in range(1, d + 1) for j in range(1, k + 1))
            out += C(d) * qpow(-l * d) * (1 + lam(d, *s.K))**l * inner
        return out

    @cache
    def cut(s, d1, d0):
        return total(C(z) * xi(z, *s.K)**s.l * qpow(-(s.l - s.nu) * z) * (1 / s.phat + 1 + total(
            C(d) * (xi(d, *s.L) * Mo(min(z, d))).sqrt()**s.k for d in range(1, d1 + 1)))
            for z in range(d0 + 1, max(d1, d0 + 1) + 1))

    @cache
    def pair(s, b, z):
        k, l, nu = s.k, s.l, s.nu
        return C(z) * (xi(b + z, *s.K)**l * (xi(b + z, *s.L) * Mo(z))**k * qpow(-(l - nu) * z - (l - nu - 1) * b)).sqrt()

    @cache
    def mid(s, d1, d0, d2):
        return total(C(b) * total(s.pair(b, z) for z in range(d0 + 1) if d1 < b + z <= d2)**2
                     for b in range(d2 + 1)) / s.pX

    @cache
    def top(s, d2):
        k, l, N1, N3 = s.k, s.l, s.N1, 2 * s.N2 - 1
        pi2 = C(d2 + 1) * qpow((s.nu + 1) * (d2 + 1)) * Mx(N1)[d2 + 1]**l
        Xi = xi(d2, *s.L)**k * total(C(d) * 2**d for d in range(d2 + 1))
        dmax = max(d for d in range(n) if q**(2 * d) <= (n * (N1 - 1)**2)**n)
        collide = total(least([pi2, C(d) * Mx(N1)[d]**l]) * (Mx(N3)[d] * arb(N3)**n * qpow(d - n))**k
                        for d in range(dmax + 1))
        return arb(s.T)**(k * n) * s.LA / s.phat**2 * (1 / arb(N1)**(l * n) + collide + 3 * pi2 * Xi * Xi * (arb(s.N2) / q)**(k * n))

    def best(s, first, rest, D1, D0, D2):
        """The least bound, with exceptional fractions 2^-first for low and 2^-rest for each other part."""
        f = TWO**(KEYS_LOG + rest)
        bound = lambda d1, d0, d2: (s.low(d1) * TWO**first + f * s.cut(d1, d0)
                                    + (f * s.mid(d1, d0, d2)).sqrt() + (f * s.top(d2)).sqrt())
        d = min(((d1, d0, d2) for d1 in D1 for d0 in D0 for d2 in D2), key=lambda d: bound(*d).upper())
        return bound(*d), d


def check_conditions(k, l, eta, B, g, Z):
    """The conditions of Appendix A.1 and of Lemma 1."""
    beta = tau * eta
    assert fmpz(q).is_prime() and q % (2 * n) == 1 and q - 1 == 2 * gamma2 * M and M >= 3 and k >= 2
    assert M % 2**J == 0 and T % 2**J == 0 and g & (g - 1) == 0
    assert Delta * T <= q and tau * E0 < gamma2 and beta < min(g, gamma2) and 2 * (gamma2 + tau * E0) < q
    assert 2 * g < q and 4 * Z < q and max(2 * B, 4 * E0, 4 * gamma2) <= q
    assert TRIALS * l <= 2**16 and 2**DIGEST_BITS >= 2**64 * CHALLENGES


def unlinkability(k, l, eta, B, g, Z, omega, D1, D0, D2):
    beta = tau * eta
    G1, G2 = 2 * (g - beta) - 1, 2 * (gamma2 - beta) - 1
    pU, pX, pz = (arb(T * Delta) / q)**(k * n), (arb(M * G2) / q)**(k * n), (arb(G1) / (2 * g))**(l * n)
    LA = (arb(2 * Z + 1) / G1)**(l * n) * big(sum(comb(k * n, i) for i in range(omega + 1)))
    chi = ((1 / arb(2 * g))**l + (arb(4 * gamma2 + 1) / q)**k)**n
    shift, key = l * n * log2(2 * B), k * n * log2(T)
    print(f'  entropy in bits: shift {shift:.0f}, shifted key {key:.0f}, signature (log2 LA) {lg(LA):.0f}, '
          f'spare {shift - key - lg(LA):.0f}')
    print(f'  a try passes with probability {float(pU):.5f} and a trial with {float(pX * pz):.5f}; '
          f'all {TRIALS} trials fail {show((1 - pX * pz)**TRIALS)}; chi {show(chi)}; '
          f"z' vanishes in a slot {show(n / arb(2 * g)**l)}")
    # Half of the exceptional fraction 2^-20 goes to the low part of e1, 2^-25 to each of the other
    # eleven parts, and 2^-100 to chi.
    parts = {'e1': (Theorem5(k, l, T, 2 * B, Delta, 1, G1, G2, pX, LA), 21),
             'eU': (Theorem5(k, l, T, 2 * B, Delta), 25), 'eX': (Theorem5(k, l, M, G1, G2), 25)}
    e = {}
    for name, (t, first) in parts.items():
        e[name], (d1, d0, d2) = t.best(first, 25, D1, D0, D2)
        print(f'  {name}: d1, d0, d2 = {d1}, {d0}, {d2}; low {show(t.low(d1))}, cut {show(t.cut(d1, d0))}, '
              f'mid {show(t.mid(d1, d0, d2))}, top {show(t.top(d2))}; bound {show(e[name])}')
    eH = 7 * TWO**KEYS_LOG * (TWO**(DIGEST_BITS + 100) * chi).sqrt() / (pU * pX * pz)
    eps = 2 * e['e1'] + 2 * e['eU'] + 3 * e['eX'] + eH
    stated = ceil(lg(eps))
    print(f'  eH {show(eH)}; linking bound {show(eps)}, stated as {stated}; '
          f'13 qF 2^-256 passes it at log2 qF = {256 + stated - log2(13):.1f}')
    return chi


def forgery(k, l, eta, B, Z, chi):
    beta, s = tau * eta, eta_planted
    z1, z2 = Z + tau * B + beta, 2 * gamma2 + 1 + tau * E0 + beta
    scale, pairs = 4 * (E * (k + l + 1)).sqrt() / q, big(CHALLENGES)**2
    # Lemma 1. ell(v) is the length for a planted secret whose coefficients have mean square v.
    ell = lambda v: (v * n * ((k - 1) * z2**2 + l * z1**2) + z2**2 + arb(tau) / 4).sqrt()
    typical, longest = arb(s * (s + 1)) / 3, arb(s * s)
    phi = lambda u: total((u * i * i).exp() for i in range(-s, s + 1)) / (2 * s + 1)
    p = lambda la: (pairs * scale**n * (n / (2 * E * la))**(n // 2) * (la * (z2**2 + arb(tau) / 4)).exp()
                    * phi(la * z2**2)**((k - 1) * n) * phi(la * z1**2)**(l * n))
    centre = n // 2 / ell(typical).mid()**2
    print(f'  z1 {z1} (2^{log2(z1):.1f}), z2 {z2} (2^{log2(z2):.1f}), q / z2 = 2^{log2(q / z2):.1f}, '
          f'z1 z2 = 2^{log2(z1 * z2):.1f}')
    print(f'  binding: fraction {float(scale * ell(typical)):.3f} for a typical secret; bound for the longest secret '
          f'{show(pairs * (scale * ell(longest))**n)}; p {show(least(p(centre * f / 100) for f in range(80, 101, 2)))}')
    # Lemma 2.
    X = big(n * (k * (4 * gamma2 + 2)**2 + l * (2 * Z)**2)).sqrt()
    b0 = s * X * (2 * (TWO**65 * n).log()).sqrt()
    d = max(d for d in range(n + 1) if q**(2 * d) <= (n * 4 * Z * Z)**n)
    assert 2 * b0 + 1 < q and d < n
    print(f'  kernel vectors: (2 b0 + 1) / q = {float((2 * b0 + 1) / q):.3f}, d = {d}, delta2 {show(((2 * b0 + 1) / q)**(n - d))}')
    # Base Lemma 1 with three outcomes, at R0 = Q = 2^256.
    print(f'  simulation error eps_prog at Q = 2^256: {show((dec(1.5) + 2 * arb(3).sqrt()) * TWO**512 * chi.sqrt().sqrt())}')


def sizes(k, l, g, Z, omega):
    radix = lambda x: ((x - 1).bit_length() + 7) // 8
    bits = lambda count, values: count * n * (values - 1).bit_length() // 8
    key, resp, hints = k * radix(T**n), l * radix((2 * Z + 1)**n), radix(sum(comb(k * n, i) for i in range(omega + 1)))
    digest = DIGEST_BITS // 8
    print(f'  bytes: key {key}, response {resp}, hints {hints}, digest {digest}, total {key + resp + hints + digest}; '
          f'at whole bits {bits(k, T) + bits(l, 2 * Z + 1) + hints + digest}; '
          f'reply {bits(l, 2 * g) + digest}; export {bits(k, q)}')


print(f'moments up to {HIGHEST}; log2 q = {log2(q):.2f}, gamma2 = {gamma2}, E0 = {E0}, log2 |T| = {log2(T):.2f}')
print(f'log2 |B_tau| = {log2(CHALLENGES):.2f} at tau = {tau}, {log2(comb(n, tau - 1)) + tau - 1:.2f} at tau = {tau - 1}')
reach = lambda factor: log2(((CHALLENGES / factor)**.5 - 1) / 2**.5)
print(f'log2 Q at which a term reaches 1: search {reach(16):.1f}; search with adaptive corruption of 2^30 keys '
      f'{reach(4 * 2**30):.1f}; 2^30 seeds of 256 bits {(256 - 30 - log2(17)) / 2:.1f}')
# The fraction of Lemma 1 for the base scheme: n = 256, (k, l) = (8, 7), q = 8380417.
print(f'binding fraction at ML-DSA-87: '
      f'{float(4 * (E * 16).sqrt() / 8380417 * arb(2 * 256 * 7 * (731527**2 + 769537**2) + 769537**2 + 15).sqrt()):.0f}')
for name, k, l, eta, B, g, Z, omega, *grid in SETS:
    check_conditions(k, l, eta, B, g, Z)
    print(name)
    chi = unlinkability(k, l, eta, B, g, Z, omega, *grid)
    forgery(k, l, eta, B, Z, chi)
    sizes(k, l, g, Z, omega)
