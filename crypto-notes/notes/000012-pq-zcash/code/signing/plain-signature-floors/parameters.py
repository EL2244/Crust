# Evaluates the constants in the asymptotic lower bounds (Section 7 of the page). Natural logarithms throughout.
# Case A is Theorem 1 (verifier queries) and case B is Theorem 2 (length); parts 1 and 2 are their parts (i) and (ii).
import math, itertools, pathlib, re

ln = math.log


def lse(*a):
    m = max(a)
    return m + ln(sum(math.exp(x - m) for x in a))


def l1p(x):  # ln(1+e^x)
    return x + math.log1p(math.exp(-x)) if x > 0 else math.log1p(math.exp(x))


def check(case, q, v, lnqG1, eta, lnd, part, Lam=None, k=None, J=None, gam=None):
    # lnqG1 = ln(1+qG), lnd = ln(1/delta)
    if case == 'A':
        k = math.ceil(4 / eta * (v * ln(1 + q / v) / Lam + 1))
        kap = k
        E = 0
        g = eta / 2
        p0 = 0.5
        span = Lam
        lnP = ln(q * k / eta * (Lam + lnqG1 + lnd))
    else:
        kap = E = 2 * k
        g = eta / (2 * J)
        p0 = 1 / (2 * J)
        Del = 1 + math.ceil(64 * q * J / eta)
        span = J * ln(Del)
        lnP = ln(q * k * J / eta * (gam + lnqG1 + lnd))
    lxi = lnd + ln(40 / p0)
    zeta = p0 * g / (800 * kap)
    h = v + kap * ln(v * kap + 1) + 1
    lG = kap * ln(v * kap + 1)
    B = 10.0
    for it in range(200):
        Bp = 0 if case == 'A' else gam + 6 * kap * B
        S1 = math.ceil(8 * kap * v * (2 + Bp + 6 * kap * B) / zeta)
        S = (E + 1) * S1
        M = math.ceil(10 * (S * kap + v * kap * kap) * (ln(S) + 3 * B) / (g * p0))
        lGam = ln(v * (S + 1) / zeta) + ln(3 + S * h / zeta**2)
        lth0 = ln(4 * q / zeta) + lGam
        lD = ln(2 * kap * kap) + lth0
        lz = ln(2 * q * M / g) + lGam
        lz1 = ln(S) + ln(M) + ln(kap) + lD
        Xi = l1p(lz) + l1p(lz1) + ln(3 * M * kap**4) + 1
        leps = 2 * kap * Xi + 8 * kap + 12 - ln(g)
        lK = lse(ln(2 * lxi) + leps, 0) if part == 1 else 0
        lt0 = lse(max(lnqG1, lK, ln(16 * M / g) + lGam + ln(lxi - ln(zeta))), 0)
        lt1 = lse(lt0 + span, 0)
        need = ln(q * kap / zeta) + lt1
        if need <= B:
            break
        B = need * 1.0001
    else:
        return None
    ok = True
    worst = 0
    global mint0
    mint0 = min(mint0, lt0)
    for lt in (lt0, lt1):
        lnn = lt - lGam
        ln0 = lnn - ln(M)
        lth = lth0
        if case == 'B':
            lpsi = (kap + 1) * ln(8) + kap * ln(v * kap)
            lth1 = ln(4 * v * v) + lt1 + lpsi + kap * ln(kap) - ln(zeta) + gam * ln(2) + ln(v)
            ok &= lth1 <= Bp
            lth = max(lth0, lth1)
        lnbar = lse(ln(kap) + lse(ln(4) + lnn, 0), 0)
        le3 = ln(8) + kap * lnbar + lth
        lrho = max(ln(4) + kap * ln(v * kap), lnn)
        ok &= lrho + le3 <= Bp + 6 * kap * B
        ok &= lnn >= 0 and lnn >= ln(2 * ln(1 / zeta)) and ln(g) + ln0 >= ln(8 + 8 * lxi)
        ok &= l1p(ln(S) + 2 * lse(ln(2 * kap) + lnn, 0)) <= ln(S) + 3 * B
        ok &= (v + kap) <= zeta * S1 and (6 * kap + 10) * zeta <= p0 * g / 80 + 1e-18 and lK <= lt0
        b = ln(32 * v * v / zeta) + 2 * ln(S1) + lG
        le2 = 2 * b + lth + ln(8 * kap + 8)
        lL = ln(2 * kap * v / zeta) + kap * ln(8 * v * kap) + lG + le2
        le4 = lL + kap * ln(v + 1) - ln(zeta)
        cap = ln(3 * q * q) + lt + 2 * lxi + (lK if part == 1 else 2 * leps)
        calls = lse(
            lt + ln(v),
            lt + kap * ln(v + 1) + lse(ln(v + kap), ln(S * v) + kap * ln(2) + le4),
            ln(S * v) + lnn + le4,
            cap,
            lK + ln(q),
        )
        worst = max(worst, calls)
    lR = ln(math.ceil(4 / p0 * (ln(8) + lnd)))
    base = lnqG1 + span
    if part == 1:
        sig = ln(2) + lt1 + 2 * lR
        calls = worst + 2 * lR
        msg = sig + lK + 2 * lR + ln(8)
        c = max((sig - base) / (k * lnP), (msg - base) / (k * lnP))
        c = max(
            c,
            (
                (calls - 2 * lnd - base) / (k * lnP)
                if case == 'A'
                else (calls - 2 * lnd - 2 * base - gam * ln(2)) / (2 * k * lnP)
            ),
        )
        ok &= 0.75 * p0 - zeta - 4 * p0 / 20 >= p0 / 2
        suc = 0
    else:
        sig = ln(2) + lt1
        c0 = (sig - base) / lnP
        suc = leps - ln(0.5 * (0.75 * p0 - zeta) - 2 * p0 / 40) + ln(2)
        c = max(c0, suc / (k * lnP), (worst - 2 * lnd - (sig if case == 'A' else 2 * sig + gam * ln(2))) / (k * lnP))
    return ok, c, lt0, lse(sig, worst) + suc + lnd  # last two: ln t0; part 2: ln(queries/success)


mint0 = 1e99
n = 0
bad = 0
cm = {'A': 0, 'B': 0}
for q, vf, lq, eta, lnd, part in itertools.product(
    [2, 16, 1e3, 1e6, 1e12], [0, 0.5, 1], [0, 5, 500], [1, 0.25, 1e-3], [ln(2), 10, 1e6], [1, 2]
):
    q = int(q)
    v = max(2, int(q**vf))
    for Lam in [1, 30, 1e4]:
        r = check('A', q, v, lq, eta, lnd, part, Lam=Lam)
        n += 1
        if not r or not r[0]:
            bad += 1
            print('BAD A', q, v, lq, eta, lnd, part, Lam, r)
        else:
            cm['A'] = max(cm['A'], r[1])
    for k, J, gam in [(2, 1, 1), (2, 50, 100), (40, 1, 1000), (40, 50, 1)]:
        r = check('B', q, v, lq, eta, lnd, part, k=k, J=J, gam=gam)
        n += 1
        if not r or not r[0]:
            bad += 1
            print('BAD B', q, v, lq, eta, lnd, part, k, J, gam, r)
        else:
            cm['B'] = max(cm['B'], r[1])
print('settings', n, 'bad', bad, 'max c', cm, 'min log2 t0', round(mint0 / ln(2), 1))
assert bad == 0
# exponent of q for the constant-success forger at q = lam^kappa, v = lam^2, best Lam
for lam, kp in [(1e3, 3), (1e6, 3), (1e6, 6)]:
    q = int(lam**kp)
    v = int(lam**2)
    best = None
    for a in [5, 10, 20, 40, 80, 160]:
        Lam = a * math.sqrt(v) * ln(q)
        r = check('A', q, v, ln(q), 1, ln(4), 1, Lam=Lam)
        assert r and r[0]
        k = math.ceil(4 * (v * ln(1 + q / v) / Lam + 1))
        lnP = ln(q * k * (Lam + ln(q) + ln(4)))
        e = (ln(q) + Lam + r[1] * k * lnP) / (math.sqrt(v) * ln(q))
        best = min(best, e) if best else e
    print('lam', lam, 'q=lam^', kp, 'ln T/(sqrt v ln q) <=', round(best, 1))
# v = 10^4, e^Lam = q^564, eta = 1, delta = 1/4, qG = q: exponent of q in the largest count of the constant-success
# forger
for e10 in [30, 100, 150]:
    q = 10**e10
    v = 10**4
    Lam = 564 * ln(q)
    r = check('A', q, v, ln(q), 1, ln(4), 1, Lam=Lam)
    k = math.ceil(4 * (v * ln(1 + q / v) / Lam + 1))
    lnP = ln(q * k) + ln(Lam + ln(q) + ln(4))
    assert r[0]
    print('q=10^%d' % e10, 'ok', r[0], 'k', k, 'exponent', round((ln(q) + Lam + r[1] * k * lnP + 2 * ln(4)) / ln(q), 1))
# eta = delta = 1/4, part 2: the lower bound is vacuous for fewer than t0 signatures, or for lambda below
# log2(queries/success)
QV = [(2, 2), (3, 2), (3, 3), (16, 2), (16, 16), (1000, 2), (1000, 31)]
for case, P in (
    ('A', [dict(Lam=1.05**i) for i in range(190)]),
    ('B', [dict(k=k, J=J, gam=x) for k in (2, 3, 8) for J in (1, 2, 8) for x in (1, 8, 100)]),
):
    R = [check(case, q, v, 0, 0.25, ln(4), 2, **p) for q, v in QV for p in P]
    assert all(r[0] for r in R)
    print(
        'case',
        case,
        'ok',
        all(r[0] for r in R),
        'least log2 t0',
        round(min(r[2] for r in R) / ln(2), 1),
        'least log2(queries/success)',
        round(min(r[3] for r in R) / ln(2)),
    )


# q = lam^4, v = lam/log q, qG = 0, part 2 of case A: the least lambda, and separately the least number of signatures,
# at which the forger contradicts level lambda. Grids of 2% in lambda and 1% in Lam.
def excludes(lam, eta, lnd):
    # log2 of the signatures at the least Lam on the grid that contradicts the level, or None
    q = int(lam) ** 4
    v = int(lam / math.log2(q))
    Lam = 5000.0
    while Lam < lam * ln(2):
        r = check('A', q, v, 0, eta, lnd, 2, Lam=Lam)
        if r and r[0] and r[3] < lam * ln(2):
            return (ln(2) + lse(r[2] + Lam, 0)) / ln(2)
        Lam *= 1.01


for eta, lnd in ((1, ln(2)), (0.25, ln(4))):
    R = [(lam, excludes(lam, eta, lnd)) for lam in (5e4 * 1.02**i for i in range(0, 350))]
    R = [(lam, s) for lam, s in R if s]
    print(
        'q=lam^4, v=lam/log q, eta',
        eta,
        'delta',
        round(math.exp(-lnd), 2),
        'least lam %.3g' % R[0][0],
        'least log2 Q %.3g' % min(s for lam, s in R),
        'at lam %.2g' % min(R, key=lambda x: x[1])[0],
    )


# The constants that the Lean proofs supply, read from the proofs, and the sizes at which the Lean statements start.
LEAN = pathlib.Path(__file__).resolve().parents[3] / 'lean/signing/plain-signature-floors/SignatureFloors'


def witness(module, theorem, c=0, pattern='refine ⟨(.*?),'):
    # the first constant in the proof, given the constant c of the theorem that the proof rests on
    text = (LEAN / (module + '.lean')).read_text(encoding='utf-8')
    term = re.search(r'theorem %s\b.*?%s' % (theorem, pattern), text, re.S).group(1)
    assert re.fullmatch(r'[0-9c +*^()]+', term)
    return eval(term.replace('^', '**'), {'c': c, 'c0': c})


def least(holds):
    lo, hi = 4.0, 1e30
    for _ in range(200):
        mid = math.sqrt(lo * hi)
        lo, hi = (lo, mid) if holds(mid) else (mid, hi)
    return hi


small = witness('WorldForgerAssembly', 'forger_bound_small_msg')
a = witness('BinomialFloorProof', 'binomial_floor', small, 'a = (.*?) :=')
print('Lean, (a): c = %d, c^2 = %.3g' % (a, a**2))
single = witness('JointBoundForgers', 'forger_bound_single_all')
length = witness('PolyLengthForger', 'length_floor_of')
repeated = witness('GoodWorldLengthForger', 'length_floor_repeated_of')
print('Lean, Theorems 1(i), 1(ii), 2(i), 2(ii): c =', small, single, repeated, length)
print('Lean, Corollary 3: c =', witness('JointBinomialFloor', 'perfectForgerCost', small))
joint = witness('LengthFloorJoint', 'length_floor_joint_count_of', length)
for name, c, part, step, power in (
    ('(b)', witness('CoinCallFloors', 'forger_level_calls', single), 2, 8, 1),
    ('(c)', witness('HonestLengthFloor', 'honestLengthFloor', joint), 8, 8, 2),
    ('22(i)', witness('AdaptiveLengthFloor', 'adaptiveLengthFloor', witness('AdaptiveForger', 'adaptiveFloorSingle')), 16, 16, 2),
):
    # The hypotheses need c log q <= lam <= q, and the bound is positive only if min(Q, 2^(lam/part)) > q^c.
    # The form at polynomial cost starts at (3 (d + 2) (c + 1) (1 + 2 step))^2 + 2 + 36 (d + 2)^2 step c^power
    # (poly_par), here with d = 4 and 2^lam signatures.
    lam0 = least(lambda lam: c * math.log2(lam) < lam / part)
    print(
        'Lean, %s: c = %d,' % (name, c),
        'least lam %.3g, least log2 Q %.3g,' % (lam0, lam0 / part),
        'least lam at cost lam^4 %.3g' % ((18 * (c + 1) * (1 + 2 * step)) ** 2 + 2 + 1296 * step * c**power),
    )
s = witness('CoinCallFloors', 'totalCallFloor', single, r'exp \(\((.*?) \* \(1 / a\)\) \^ 2')
print('Lean, Corollary 4 at completeness 1/2: least lam %.3g' % (((2 * s) ** 2 + 26) / ln(2)))
