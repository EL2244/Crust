# Checks every entry of the tables in section F against the conditions of its theorem, in integer and 200-bit interval
# arithmetic. The parameters come from the searches (openings.json, unions.json, advice.json); nothing else is taken
# from them.
# A comparison holds only if the two intervals are ordered; any failure stops the program.
import json, math
from fractions import Fraction
from functools import lru_cache
from math import comb, factorial
from multiprocessing import Pool
from mpmath import iv, mp
import inequalities

iv.prec = mp.prec = 200
I = iv.mpf
LN2 = iv.log(2)
n = 8191  # capacity of a set
lg = lambda x: iv.log(I(x)) / LN2
p2 = lambda x: iv.exp(I(x) * LN2)
frac = lambda f: I(f.numerator) / f.denominator
imax = lambda a, b: I([max(a.a, b.a), max(a.b, b.b)])
imin = lambda a, b: I([min(a.a, b.a), min(a.b, b.b)])
show = lambda x, d=2: '%.*f' % (d, float(I(x).mid))


def le(a, b, what):
    if not I(a).b <= I(b).a:
        raise AssertionError(what)


def allowed(T, security, birthday):
    """The advantage that a secure scheme may concede to T queries."""
    return I(T) / 2**security + (I(T) ** 2 / 2**birthday if birthday else 0)


# ---------- Theorem 1


def opening(e):
    N, q, J, M, K, T, a = 2 ** e['logN'], e['q'], e['J'], e['M'], e['K'], e['T'], I(e['a'])
    omega, z = e['omega'], 2 * N + 2 * q
    if e['object'] == 'vector':  # 2^20 bits, balls of radius 2^18, omega positions
        alpha, k, delta = 256, (1 - (I(2) - I(3) / 4 * lg(3))) * 2**20, (I(3) / 4) ** omega
    elif e['object'] == 'set':  # 2^254 <= |F| <= 2^255
        alpha, k, delta = 256, n * lg(2**254 - n) - lg(factorial(n)), I(n) / 2**254
        assert omega == 255
    else:  # degree below 2^13, 2^(omega-1) <= |F| <= 2^omega
        alpha, k, delta = omega, I((omega - 1) * 2**13), I(2**13) / 2 ** (omega - 1)
    assert (
        1 <= q <= N and 1 <= J < q and M % J == 0 and (M == J or 16 * M <= N) and K >= 1 and (K == 1 or not e['once'])
    )
    two_lam = Fraction(N * J, M) ** J
    Lam = lg(frac(two_lam))
    mu = e['beta'] + omega + e['steering'] * lg(3)
    assert K <= 4 * two_lam
    le(z * p2(-a), I(1) / 2, 'closure')
    le(mu + lg(comb(q, J + 1)) + 3, (J + 1) * a, '(1)')
    le(delta, 1 / (32 * frac(two_lam)), '(2)')
    le(alpha + M * (mu + lg(q) + 6) + 3 * Lam + lg(K) + 18, k, '(3)')
    le(N + M + (K + 2) * z + (I('0.7') * Lam + 6) * N * p2(a), T, 'queries')
    le(allowed(T, 128, 256 * e['birthday']), imin(I(13) / 64, I(7) / 64 * K / frac(two_lam)), 'advantage')
    free = next(s for s in range(1, 400) if (delta + I((K + 1) * z) / 2**s).b <= (1 / (32 * frac(two_lam))).a)
    return (
        f"{e['object']} q={q} q'={e['steering']} birthday={e['birthday']} once={e['once']} logN={e['logN']}: beta={e['beta']} "
        f"omega={omega} J={J} M={M} a={e['a']} Lambda={show(Lam)} logK={show(lg(K))} logT={show(lg(T))} "
        f"(J+1)a={show((J + 1) * a)} log C(q,J+1)+3={show(lg(comb(q, J + 1)) + 3)} free bits for remark (iii)={free}"
    )


# ---------- Theorem 5


def signature(e):
    N, q, J, a = 2 ** e['logN'], e['q'], e['J'], I(e['a'])
    z, T = 2 * N + 2 * q, 66 * 2**128 // 100
    assert N >= 16 and 2 ** e['message'] >= 2**8 * N**J and 0 <= J < q
    le(z * p2(-a), I(1) / 2, 'closure')
    le(e['beta'] + lg(comb(q, J + 1)) + 3, (J + 1) * a, '(1)')
    le(q + sum(comb(q, j) for j in range(J + 1)) * ((J * iv.log(N) + 5) * N * p2(a) + 2 + 32 * N**J * z), T, 'queries')
    assert Fraction(T, 2**128) <= Fraction(66, 100)
    return f"signature q={q} message={e['message']}: beta={e['beta']} J={J} a={e['a']}"


# ---------- pools: sizes, entropy, dilution


def tail(O, p, s, step):
    """Upper bound on P(Bin(O,p) <= s) for step = -1, or on P(Bin(O,p) >= s) for step = +1, with s beyond the mean."""
    term = iv.exp(iv.log(I(comb(O, s))) + s * iv.log(p) + (O - s) * iv.log(1 - p))
    total = I(0)
    for _ in range(400):
        total += term
        ratio = s * (1 - p) / ((O - s + 1) * p) if step < 0 else (O - s) * p / ((s + 1) * (1 - p))
        term *= ratio
        s += step
    le(ratio, I('0.999'), 'tail ratio')  # the ratios only fall further out
    return I([0, (total + term / (1 - ratio)).b])


def entropy(p, O, lo, hi):
    """-log of the sum of p^s (1-p)^(O-s) over lo <= s <= hi."""
    r = p / (1 - p)
    if r.a <= 1 <= r.b:
        return -(lg(hi - lo + 1) + imax(lo * lg(r), hi * lg(r)) + O * lg(1 - p))
    return -(O * lg(1 - p) + lg((p2(lo * lg(r)) - p2((hi + 1) * lg(r))) / (1 - r)))


def dilution(N, R, theta):
    theta = I(theta)
    return N * iv.exp(theta * (iv.log(theta / R) - 1))


eps_R = lambda N, R: iv.exp(I(-10)) + 787 * N / iv.sqrt(I(R))


@lru_cache(None)
def hc(mode, log_inv_beta, xi, theta, share):
    """Condition (HC) for (alpha, beta) in mode 1, or (alpha, 1 - alpha) in mode 2, with alpha = share * beta."""
    assert float(log_inv_beta) == Fraction(log_inv_beta) and Fraction(xi) + Fraction(theta) <= 1
    assert inequalities.prove(mode, float(log_inv_beta), theta, xi, share).startswith('ok'), '(HC)'


# ---------- Theorem 6


def weight(i, a):
    """omega_a and its derivative."""
    t = p2(-i)
    return lg(a * t + 1 - a) / a + i, (1 - a) * (1 - t) / (a * t + 1 - a)


def least(zeta, j, c, a, sigma):
    """Lower bound on the minimum of G(i) = zeta 2^(-ji) + c omega_a(i) over [0, sigma]. G is convex, so it lies above
    its tangent at any point. The point comes from bisection in floating point and needs no trust."""
    lz, af = float(iv.log(zeta * j * LN2).mid), float(a.mid)
    lc = float(iv.log(c).mid) if c.a > 0 else -math.inf
    lo, hi = 0.0, float(sigma)
    for _ in range(70):
        i = (lo + hi) / 2
        t = 2.0**-i
        if lz - j * i * math.log(2) > lc + math.log((1 - af) * -math.expm1(-i * math.log(2)) / (af * t + 1 - af)):
            lo = i
        else:
            hi = i
    i = I(hi)
    w, dw = weight(i, a)
    first = zeta * p2(-j * i)
    return first + c * w + (c * dw - j * LN2 * first) * (I([0, sigma]) - i)


def value_array(q, m, B, sigma, Lam, zeta, a):
    """v(0, q) for an array whose entries are exact numbers, each the lower end of an enclosure of its bound."""
    low = lambda x: I(max(x.a, 0))
    v = [low(zeta[m] / I(2) ** (j * sigma)) for j in range(q + 1)]
    for t in range(m - 1, -1, -1):
        u = [low(zeta[t] + v[0])]
        for j in range(1, q + 1):
            f = imax(I(0), Lam + lg(v[j - 1]) + lg(m * q) + 10)
            gap = imax(I(0), v[j - 1] - v[j])
            # with I = j i, the right side is v[j] + min(G(i), zeta 2^(-ji) + gap)
            u.append(low(imin(u[-1], v[j] + imin(least(zeta[t], j, gap * j / (B[t] + f / a[t]), a[t], sigma), gap))))
        v = u
    return v[q]


def overshoot(c, last, x):
    """Upper bound on P(sum c_t e_t + last * U > x). The sum of exponentials is the time that a chain takes to pass m
    states; at the ticks of a Poisson clock of rate mu it leaves state t with probability 1/(mu c_t)."""
    le(last, x, 'last phase')
    mu = I(math.ceil(1 / min(float(ct.a) for ct in c)) + 1)
    move = [1 / (mu * ct) for ct in c]
    l1, l2 = mu * (x - last), mu * x
    # Poisson masses and distribution functions
    p1, p2_ = iv.exp(-l1), iv.exp(-l2)
    F1, F2 = p1, p2_
    mass = [I(1)] + [I(0)] * (len(c) - 1)
    total = I(0)
    for k in range(int(float(l2.b) + 10 * math.sqrt(float(l2.b)) + 30)):
        # integral over [x - last, x] of P(k ticks) times P(not out after k ticks)
        total += sum(mass) * (F1 - F2) / mu
        rest = 1 - F2
        mass = [mass[t] * (1 - move[t]) + (mass[t - 1] * move[t - 1] if t else 0) for t in range(len(c))]
        p1 *= l1 / (k + 1)
        p2_ *= l2 / (k + 1)
        F1 += p1
        F2 += p2_
    return total / last + rest


@lru_cache(None)
def setting(s, ell, b, sigma):
    s = json.loads(s)
    m = s['m']
    exact = list(map(Fraction, s['zeta']))
    zeta = list(map(frac, exact))
    a = list(map(I, s['a']))
    Lam = I(s['Lambda'])
    assert len(exact) == m + 1 and len(a) == m and min(exact) > 0 and sum(exact) == 1 and 0 <= s['s'] <= b and m >= 1
    assert all(0 < Fraction(x) < 1 for x in s['a']) and Fraction(s['Lambda']) <= 128
    K = frac(s['last'] / exact[m])
    le(2**60, K, 'K')
    B = [I(ell)]
    for t in range(m):
        B.append(B[t] + b - s['s'] + I('0.006') + imin(I(0), lg(sigma / B[t])))
        le(B[t] + 8, B[t + 1], 'budget step')
    return (
        K,
        B[m],
        value_array(s['q'], m, B, sigma, Lam, zeta, a),
        overshoot([x + I(2) ** -60 for x in zeta[:m]], zeta[m], I(s['x'])),
    )


def union(e):
    N, O, T, R, dis = 2 ** e['logN'], e['O'], e['T'], e['R'], e['disjoint']
    beta = p2(-I(e['log_inv_beta']))
    alpha = beta / 2
    tau = I(e['tau'])
    s0, s1, g0 = e['half_min'], e['half_max'], e['union_min']
    # typical: s0 <= |S_1|, |S_2| <= s1 and g0 <= |G| <= n
    eps_s = tail(O, beta, n + 1, 1) + 2 * tail(O, alpha, s0 - 1, -1)
    if g0 > 2 * s0:
        eps_s += tail(O, beta, g0 - 1, -1)
    if s1 < n:
        eps_s += 2 * tail(O, alpha, s1 + 1, 1)
    hc(1, e['log_inv_beta'], *e['hc'], '0.5')
    g = dilution(N, R, e['hc'][1])
    g2 = I(0)
    if not dis:
        hc(2, e['log_inv_beta'], *e['hc_halves'], '0.5')
        g2 = dilution(N, R, e['hc_halves'][1])
    p0 = 1 - 2 * g - g2 - eps_s - 3 * eps_R(N, R)
    le(I('0.1'), p0, 'p0')
    p0 = I(p0.a)
    half = entropy(alpha / (1 - alpha), O - s1, s0, s1) if dis else entropy(alpha, O, s0, s1)
    ks = [half, half, entropy(beta, O, g0, n)]
    zs = [(2 if dis and i < 2 else 3) * N + e['qPV'] for i in range(3)]
    total = I(1)
    info = []
    for s, k, z in zip(e['settings'], ks, zs):
        K, Bm, v0, over = setting(json.dumps(s), e['ell'], e['b'], e['sigma'])
        Lam = I(s['Lambda'])
        le(p2(-Lam), v0, 'v0')
        le(Bm, k - lg(K / v0) - 12, 'entropy')
        le(s['m'] * N**2 * p2(s['s'] - e['b'] + Lam), I(2) ** -20, 'injective')
        le(R * N + I(s['x']) * K * z + s['m'] * 2 ** s['s'] + 2**17 * N * z, T, 'queries')
        le(over, tau, 'retries')
        total += I('1.001') / (p0 * K * v0)
        info.append(
            f"(q={s['q']} s={s['s']} m={s['m']} k={math.floor(float(k.a))} log1/v0={show(-lg(v0))} logK={show(lg(K))})"
        )
    assert e['calls'] == sum(s['q'] for s in e['settings']) + 3
    adv = (1 - tau - (I(e['gamma']) + I('0.004')) / p0) / total
    need = allowed(T, e['security'], 384 if min(e['ell'], e['sigma']) >= 384 else 256)
    le(need, adv, 'advantage')
    return (
        f"{e['row']} logN={e['logN']}: calls={e['calls']} ell={e['ell']} b={e['b']} sigma={e['sigma']} security={e['security']} "
        f"gamma={e['gamma']} qP+qV={e['qPV']} O={O} log1/beta={e['log_inv_beta']} (xi,theta)={tuple(e['hc'])},"
        f"{'-' if dis else tuple(e['hc_halves'])} logT={show(lg(T), 1)} log(RN/T)={show(lg(I(R) * N / T), 1)} tau={e['tau']} "
        f"p0={show(p0, 4)} adv>={show(adv.a, 4)} allowed={show(need, 4)} " + ' '.join(info)
    )


# ---------- Theorem 7


@lru_cache(None)
def flags(x0, vartheta):
    assert inequalities.flag(x0, vartheta).startswith('ok'), '(F)'


def advice(e):
    N, q, J, O, K, R, T, eta = 2 ** e['logN'], e['q'], e['J'], e['O'], e['K'], e['R'], e['T'], e['eta']
    m, a, Lam, f, d, vt = (I(e[x]) for x in ('m', 'a', 'Lambda', 'f', 'd', 'vartheta'))
    z, gamma = 2 * N + q, I('0.003')
    beta = p2(-I(e['log_inv_beta']))
    alpha = I('0.35') * beta
    s0, v1 = e['hidden_min'], e['other_max']
    if e['flags']:
        flags(e['x0'], e['vartheta'])
        x0 = Fraction(e['x0'])
        G = lambda j: (
            lg(q)
            if j == 1
            else lg(frac(sum(comb(i - 1, j - 2) * (q - i) * x0 ** (i - j + 1) for i in range(j - 1, q))))
        )
    else:  # no steering calls: no flags, and any vartheta below 1
        G = lambda j: lg(comb(q, j))
    # typical: |S| >= s0, |V| <= v1 and |G| <= n
    eps_s = tail(O, beta, n + 1, 1) + tail(O, alpha, s0 - 1, -1) + tail(O, beta - alpha, v1 + 1, 1)
    hc(1, e['log_inv_beta'], *e['hc'], '0.35')
    p0 = 1 - dilution(N, R, e['hc'][1]) - eps_s - eps_R(N, R)
    le(I('0.1'), p0, 'p0')
    p0 = I(p0.a)
    k = entropy(alpha / (1 - beta + alpha), O - v1, s0, n)
    assert 1 <= J < q and K >= 100 and 0 < Fraction(e['vartheta']) < 1 and 0 < Fraction(e['m']) <= N
    le(1024 * z, p2(a), 'closure')
    le(lg(50 * iv.exp(m / N) * (J + 1) / p0), f, 'f')
    top = G(1)
    for j in range(2, J + 1):
        top = imax(top, G(j))
    E = eta + f + top
    f1 = Lam + lg(200 / p0)
    le(eta + f + G(J + 1), (J + 1) * a, '(i)')
    for j in range(1, J + 1):
        le(lg(factorial(J) // factorial(J - j)) + j * lg(1 + N / m * (E / (j * a)) ** 2), Lam, '(ii)')
    le(e['ell'] + E + m * (a + I('1.46')) + d * a * iv.sqrt(m) + f1 / vt, k - f1 - lg(K), '(iii)')
    le(R * N + K * z + (Lam * LN2 + iv.log(50 / p0) + 2) * N * p2(a), T, '(iv)')
    adv = (I('0.945') - 1 / (1 + d * d) - gamma / p0) / (1 + I('1.001') * p2(Lam) / (p0 * K))
    need = allowed(T, 128, 256 * e['birthday'])
    le(need, adv, 'advantage')
    return (
        f"ell={e['ell']} q={q} steering={'any' if e['flags'] else 'none'} birthday={e['birthday']} logN={e['logN']}: eta={eta} "
        f"J={J} m={e['m']} a={e['a']} Lambda={e['Lambda']} logK={show(lg(K))} logT={show(lg(T), 1)} k={math.floor(float(k.a))} "
        f"p0={show(p0, 4)} adv>={show(adv.a, 4)} allowed={show(need, 4)}"
    )


def run(job):
    check, e = job
    return globals()[check](e)


if __name__ == '__main__':
    load = lambda name: json.load(open(name))
    groups = [
        ('Theorem 1', [('opening', e) for e in load('openings.json') if e['kind'] == 'opening']),
        ('Theorem 5', [('signature', e) for e in load('openings.json') if e['kind'] == 'signature']),
        ('Theorem 6', [('union', e) for e in load('unions.json')]),
        ('Theorem 7', [('advice', e) for e in load('advice.json')]),
    ]
    with Pool() as pool:
        for name, jobs in groups:
            print(name)
            for line in pool.imap(run, jobs):
                print(' ', line, flush=True)
    print('all', sum(len(jobs) for _, jobs in groups), 'entries meet the conditions of their theorems')
