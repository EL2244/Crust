"""The numbers that proofs/graupel.md prints, with controls that must fail.

Run: python3 proof-numbers.py (needs mpmath)
"""
from mpmath import mp, mpf, log, exp, sqrt, pi, binomial, matrix, eigsy

mp.prec = 600
two = mpf(2)
lg = lambda x: log(x, 2)
q, P, tau = 8380417, 769, 49
QS, QB, NMAX = two**60, two**64, 128


def sm(s):
    """Smoothing error of the integers at deviation s."""
    return 2 * sum(exp(-2 * pi**2 * s**2 * j * j) for j in range(1, 8))


def merge(s, k):
    """Ratio error of a sum of k draws of deviation s against one draw of deviation s sqrt(k)."""
    out = (1 + sm(s)) * (1 - sm(s))**(-k)
    for i in range(1, k):
        out *= 1 + sm(s * sqrt(mpf(i) / (i + 1)))
    return out - 1


def below(name, value, bound):
    """Prints the value beside the bound, both as powers of two, and checks value < bound."""
    print(f"{name}: 2^{float(lg(value)):.4f} < 2^{float(lg(bound)):.4f}")
    assert value < bound, name


# The step maps, and the widths that follow from them.
A = ([36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], [14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137])
B = ([40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16], [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140])
squares = [2 * sum(w * v * v for w, v in zip(*m)) for m in (A, B)]
assert [sum(m[0]) for m in (A, B)] == [368, 368] and squares == [932422, 5333088]
wire = mpf(2 * sum(squares)) / P
kappa = [mpf(q) * 197256 / P**4, mpf(q) * 32876 / P**4]
sigma_x = [k * sqrt(wire * 20480) for k in kappa]
unit = mpf(sum(squares)) / P
means = [17365 * 223 * unit, 31483 * 123 * unit]
L = 4 * means[0] * means[1] / (means[0] + means[1])
print("kappa", [float(k) for k in kappa], "sigma_x", [float(s) for s in sigma_x], "log2 L", float(lg(L)), "P^4/L", float(P**4 / L))
assert abs(L / (40 * sigma_x[0]**2 / kappa[0]) - 1) < two**-36
nu_max = mpf("0.06115")  # 0.56743 bounds p_0 exp(-theta_Gamma) over the allowed range of theta_Gamma (Theorem 3, in Lean)
theta_max = mpf("8.6") * nu_max
assert 5280 / sigma_x[0] < nu_max and mpf("0.56743") * exp(theta_max) < mpf("0.9602")
below("error of Gamma, tampered", sqrt(1251) * (11900 + 28 * sqrt(128)) / L, two**mpf("-17.15"))
below("error of Gamma, dealt", sqrt(1251) * 27 * sqrt(128) / L, two**mpf("-22.4"))
below("allowed error of Gamma", mpf("6.117467e-5"), two**mpf("-13.99"))

# Smudging (Lemma 3).
sigma_y, sigma_f, sigma_l = [mpf("7887.62"), mpf("1315.04")], mpf("2.00172"), mpf("4.250945")
e_v = two**mpf("-101.49")
digits = sum(P**j for j in range(4))
lead = two**11 * 384 * 729 * e_v * digits
rest = two**11 * 384 * 31 * (digits * (9 * 729 * two**mpf("-122.55") + two**mpf("-110.09")) + 9 * 729 * two**mpf("-127.9") + two**mpf("-110.09")) + two**11 * 384 * 729 * two**mpf("-118.41")
below("lock, leading error", lead, two**mpf("-43.632"))
below("lock, whole error", lead + rest, two**mpf("-43.63"))
alpha = 4096
shift = lambda count, e, s: 2 * alpha * count * e**2 / (2 * s**2)
lock = shift(QS * two**14, two**mpf("-43.63"), sigma_l)
below("shift at the lock", lock, two**mpf("-5.43"))
other = shift(7 * QB, two**mpf("-98.5"), sigma_y[1]) + shift(QS, two**mpf("-55.14"), sigma_f) + shift(QS, two**mpf("-114.82"), sigma_f)
other += 5 * (QS * 1281 * sm(sigma_f) + QS * two**14 * sm(sigma_l) + 7 * QB * 2816 * sm(sigma_y[1]))
below("other shifts", other, two**-39)
below("error on y", q * two**mpf("-121.5"), two**mpf("-98.5"))
below("error on v", two**8 * P**4 * e_v, two**mpf("-55.14"))
below("error on z", two**8 * q * two**mpf("-145.82"), two**mpf("-114.82"))
chi_f = max(merge(sigma_f, k) for k in (1, 2, 3, 17, 128))
below("merge at sigma_f", chi_f, two**mpf("-56.05"))
narrow = sqrt(sigma_l**2 - (mpf("1.5") * 2**11 / P)**2)
assert narrow > mpf("1.453")
chi_l = (1 + merge(sigma_l, 128)) * (1 + sm(sigma_l)) / ((1 - sm(narrow)) * (1 - sm(mpf("1.5")))) - 1
below("split at the lock", chi_l, two**-59)
ratio = lambda count, chi: count * (2 * alpha - 1) * chi**2 * (1 + chi)**(2 * alpha) / 2
merged = ratio(QS * 1281, chi_f) + ratio(QS * two**14, chi_l)
below("merges", merged, two**mpf("-29.4"))
below("ln F1", (1 + mpf(1) / (2 * alpha - 2)) * (two**mpf("-5.43") + two**-39) + two**mpf("-29.4"), two**mpf("-5.429"))

# The table sampler (remark after Lemma 3).
rho = [exp(-mpf(25) * k * k / 8712) for k in range(156)]
total = 1 + 2 * sum(rho[1:])
mass = [int(two**128 * r / total) for r in rho]
density = lambda k: exp(-mpf(k * k) / (2 * mpf("13.2")**2)) / (mpf("13.2") * sqrt(2 * pi))
zero = 1 - mpf(2 * sum(mass[1:])) / two**128
excess = max([zero / density(0)] + [mass[k] / two**128 / density(k) for k in range(1, 156)])
below("a table draw over the normal density", log(excess), two**-104)
w = [1, 6]
while len(w) < 19:
    w.append(7 * w[-1] - w[-2])
uses = [(587 * 2**43, 43, sigma_y[0]), (765 * 2**42, 45, sigma_y[1]), (611 * 2**43, 55, sigma_f), (650 * 2**43, 54, sigma_l)]
worst = 0
for last, k, sigma in uses:
    ws = w + [last]
    norm = [sqrt(sum(mpf(x)**2 for x in ws[:i + 1])) for i in range(20)]
    assert abs(mpf("13.2") * norm[19] / 2**k / sigma - 1) < mpf("1e-5")
    worst = max(worst, 20 * log(excess) + sum(sm(mpf("13.2") * norm[i] / norm[i + 1]) for i in range(19)) + sm(sigma))
below("a weighted sum of 20 draws", worst * (1 + two**-12), two**-99)
draws = 7 * QB * 2816 + QS * 128 * (1 + 1280 + 2**14)
below("draws", draws, two**mpf("81.3"))
moves = shift(7 * QB * 1280, two**-42, sigma_y[0]) + shift(7 * QB * 1536, two**-44, sigma_y[1]) + shift(QS * 128 * 1281, two**-54, sigma_f)
below("the sampler's share", draws * two**-99 + moves + other, two**mpf("-17.04"))
below("lock with the sampler", 2**12 * two**74 * ((two**mpf("-43.63") + two**-53)**2 + 127 * two**-106) / sigma_l**2, two**mpf("-5.43"))

# The table (Lemma 4). Multiplication by the prime above P, on the basis zeta, zeta^2, zeta^4, zeta^3 of Z[zeta_5].
zeta = [exp(2j * pi * k / 5) for k in range(5)]
stretch = [abs(sum(a * zeta[k * 2**i % 5] for i, a in enumerate([-9, 16, -9, 16]))) for k in (1, 2)]
assert abs(stretch[0] * stretch[1] - P) < two**-100


def times_prime(x):
    grid = [0] * 5
    for i, a in enumerate([-9, 16, -9, 16]):
        for j, b in enumerate(x):
            grid[(2**i + 2**j) % 5] += a * b
    return [grid[2**i % 5] - grid[0] for i in range(4)]


M = matrix([times_prime([int(i == j) for i in range(4)]) for j in range(4)])
largest = sqrt(max(eigsy(M * M.T, eigvals_only=True)))
print("largest stretch", float(largest))
assert largest < mpf("62.75") and mpf("284.3") / mpf("62.75") >= mpf("4.53")
coset = 9 * exp(-2 * pi**2 * (mpf("284.3") / mpf("62.75"))**2)
below("a coset of the seed", coset, two**mpf("-580.6"))
below("the seed", 3 * 15360 * coset / 2, two**-566)
joint = 1 / sqrt(1 / mpf("3.2")**2 + 1 / (mpf("4.53")**2 - mpf("3.2")**2))
below("split errors", ((1 + sm(joint)) / (1 - sm(joint)))**(42 * 61440) - 1, two**-122)

# The window of the test: least and largest admitted v - r, in units of L.
weight = [(P**4 + 2**i) >> (i + 1) for i in range(12)]
first = lambda j: -(-P * j // 32) * P**3
gaps = []
for cell in range(32):
    low = sum(weight[i] for i in range(5) if cell >> (4 - i) & 1)
    for step in (5, 25):
        j = (cell + step) % 32
        gaps += [(first(j) - low - sum(weight[5:])) % P**4, (first(j + 1) - 1 - low) % P**4]
print("admitted v - r in units of L:", float(min(gaps) / L), float(max(gaps) / L))
start = 7661000000 / L
print("start of E, at theta_max, at -16.8 nu_max; end of the lower copy:", *(round(float(x), 4) for x in (start, start + theta_max, start - mpf("16.8") * nu_max, (max(gaps) - P**4) / L)))
assert start + theta_max < mpf("0.648") and start - mpf("16.8") * nu_max > mpf("-0.906") and max(gaps) - P**4 < mpf("-1.03") * L
assert min(gaps) > mpf("0.69") * L and max(gaps) < mpf("4.52") * L


# The generator from LWE (Lemma 9): shifts of the ramp and of its mirror fill each interval of 16 or more values.
def ramps(m, width=16, offset=1):
    up = lambda i, s: width - (i - s) if 0 <= i - s < width else 0
    down = lambda i, s: i - s + 1 if 0 <= i - s < width else 0
    return [width * (up(i, 0) + down(i, m)) + sum(up(i, s) + down(i, s + offset) for s in range(m)) for i in range(-2, width + m + 2)]


assert all(ramps(m) == [0, 0] + [16 * 17] * (16 + m) + [0, 0] for m in range(200))
assert min(A[0] + B[0] + [33, 96]) >= 16 and sum(range(1, 17)) == 136
mean = sum(i * (16 - i) for i in range(16)) / mpf(136)
print("deviation of the ramp", float(sqrt(sum(i * i * (16 - i) for i in range(16)) / mpf(136) - mean**2)))
assert 2 * 128 * 8 * QB == two**75 and 120 * 768 == 3 * 15360 * 2
print("linearization, log2 samples:", float(lg(binomial(783, 16))))

# Oracles (Lemmas 5 to 7).
FA = (1 + two**-240) / (1 - two**-240)
below("a ranked point", two**13 * FA * (two**19 / q)**1536, two**mpf("-6128.8"))
assert -(-q // 2**14) == 512
below("two offsets, one w1", two**25 * (mpf(2051) / 2**14)**1536, two**-4579)


def mean_smoothing(widths, n=256):
    """Bound on the mean over A of the dual sum, split by the number z of roots at which the dual vector vanishes."""
    s1, s2 = (q / (w * sqrt(2 * pi)) for w in widths)
    tail = lambda b: (2 * pi * exp(1) * b * b)**(mpf(n) / 2) * exp(-pi * b * b * n)
    line = lambda s, step: 1 + 2 * sum(exp(-pi * (step * k / s)**2) for k in range(1, 40))

    def theta(s, z):
        """Upper bounds on the Gaussian sum over an ideal of index q^z, and on that sum less one."""
        if z == 0:
            whole = (s * line(1 / s, 1))**n
            return whole, whole - 1
        shortest, b0 = mpf(q)**(mpf(z) / n), mpf("0.45")
        whole = max(s**n / mpf(q)**z, (16 * b0)**n) / (1 - tail(b0))
        b = shortest / (16 * s)
        if b > mpf(1) / 2 and 1 + tail(b) / (1 - tail(b)) < whole:
            return 1 + tail(b) / (1 - tail(b)), tail(b) / (1 - tail(b))
        return whole, whole - 1

    total = 12 * n * 2 * exp(-pi * (q / s2)**2)
    for z in range(n):
        whole, less = theta(s2, z)
        total += binomial(n, z) * (theta(s1, z)[0] / mpf(q)**(n - z))**5 * 6 * less * whole**5 if less < 1 else binomial(n, z) * (theta(s1, z)[0] / mpf(q)**(n - z))**5 * whole**6
    return total


below("mean smoothing error of A", mean_smoothing((7884, 1314)), two**mpf("-889.2"))
below("bad A", two**mpf("-889.2") / two**-240 + two**-4579, two**-649)
below("lock samples", 768 * two**14 * QS, two**mpf("83.6"))
below("equal block names", binomial(QB, 2) * (two**-384 + two**-512), two**-257)
below("terms linear in Q_h", two**67 * (two**-384 + two**-512) + QS * two**mpf("-6128.8") + QS * two**-380 + QB * (two**-511 + two**-384), two**-316)

below("constants in Z", two**-257 + two**-306 + 2 * two**-649 + two**mpf("-376.9") + two**-566 + 120 * mpf(P)**-768, two**mpf("-256.9"))
below("twelve switches of precision", 12 * two**(83 - 400), two**-306)
below("Lemma 3 with the sampler", (1 + mpf(1) / (2 * alpha - 2)) * (two**mpf("-5.43") + two**mpf("-17.04")) + two**mpf("-29.4"), two**mpf("-5.429"))
below("ln F1 with the split", two**mpf("-5.429") + two**-122, two**mpf("-5.42"))
below("equal strings or openers", binomial(QB, 2) * two**-384 + binomial(8 * QB, 2) * two**-384, two**mpf("-250.97"))
below("pairs of commitments", binomial(8 * QB, 2) + QB * QB + 7 * QB * 128, two**134)

# Challenge first (Lemma 8).
rest_y = [sqrt(s**2 - x**2 / 120) for s, x in zip(sigma_y, sigma_x)]
print("sigma_r", [float(s) for s in rest_y])
assert min(rest_y) > 3 and sigma_y[0] >= 7884 and sigma_y[1] >= 1314
split = 2 * 2816 * sm(mpf(3))
below("split of the dither", split, two**mpf("-242.8"))
below("F2 - 1", (FA * (1 + two**mpf("-242.8")))**QS - 1, two**-178)

# Rejection (Theorem 2) and the last step. The factors for a block and for a use, and the tail, are those that the Lean
# proof of Theorem 2 gives at these constants (Graupel.Rejection.Abstract states
# the totals at 2^60 uses); this script checks only the closing arithmetic.
fB, fU = 1 + 8037 * two**-69, 1 + 82161 * two**-72
below("F3", (fB * fU)**(QS / 450), two**mpf("0.115"))
below("tail of the rejection theorem", 80115 * two**-213 * QS, two**mpf("-136.7"))
below("F5", (1 + two**-178)**2 / (1 - mpf("0.5675")), two**mpf("1.21"))
assert 2 * ((q - 1) // 32) + 1 + tau * 2**12 == 724481


def bound(qh, core=0, table=0, lock_adv=0, gen=0):
    """The bound of Theorem 1 for given advantages."""
    y = two**-199 + two**mpf("0.0001") * core
    z = table + 5 * lock_adv + 60 * gen + qh * (two**-256 + two**-316) + qh**2 * two**-513 + two**mpf("-256.9")
    z += (1 + two**-178) * (two**mpf("0.115") * y**(mpf(449) / 450) + two**mpf("-136.7"))
    # two**-130.9 below is epsilon_E, which Lean proves for the specified circuit.
    return qh**2 * two**-511 + two**mpf("-250.9") + two**mpf("-130.9") + (exp(two**mpf("-5.42")) * z)**(1 - mpf(1) / alpha)


def loss(adv, **where):
    """Bits lost on one advantage, with the terms that are no advantage taken out."""
    name = next(iter(where))
    a = two**-adv
    y = two**mpf("0.0001") * a / mpf("0.9924")
    z = {"core": (1 + two**-178) * two**mpf("0.115") * y**(mpf(449) / 450), "stmsis": (1 + two**-178) * two**mpf("0.115") * (two**mpf("1.21") * y)**(mpf(449) / 450), "table": a, "lock": 5 * a, "gen": 60 * a}[name]
    return float(lg((exp(two**mpf("-5.42")) * z)**(1 - mpf(1) / alpha)) + adv)


print("no advantage, Q_h = 2^128: %.2f; with the seeded key: %.2f" % (lg(bound(two**128)), lg(bound(two**128) + two**-128)))
for adv in (128, 192):
    print("loss at 2^-%d:" % adv, {k: round(loss(adv, **{k: 1}), 2) for k in ("core", "stmsis", "table", "lock", "gen")})

# Controls: each planted change must fail.
for name, value, cap in [("error 2^4 larger", shift(QS * two**14, two**mpf("-39.63"), sigma_l), two**mpf("-5.43")),
                         ("key test 5,281", 5281 / sigma_x[0], nu_max), ("dither split at 119", sigma_x[1]**2 / 119, sigma_y[1]**2),
                         ("dither half as wide", mean_smoothing((3942, 657)), two**-240),
                         ("mirror shifted by one place less", int(ramps(3, 16, 0) != [0, 0] + [16 * 17] * 19 + [0, 0]), 1)]:
    assert not value < cap, name
    print("control fails as it must:", name)
