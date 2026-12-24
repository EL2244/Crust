"""The numbers that proofs/graupel-dealer.md prints, with controls that must fail.

Run: python3 dealer_samplers.py (needs mpmath)
"""
from fractions import Fraction
from math import factorial
from mpmath import mp, mpf, log, exp, sqrt, pi, binomial, besseli, floor, matrix, eigsy

mp.prec = 600
two = mpf(2)
lg = lambda x: log(x, 2)
q, P = 8380417, 769


def sm(s):
    """Smoothing error of the integers at deviation s."""
    return 2 * sum(exp(-2 * pi**2 * s**2 * j * j) for j in range(1, 8))


def loss(w):
    """Logarithm of (1 + sm)/(1 - sm)."""
    return log((1 + sm(w)) / (1 - sm(w)))


def below(name, value, bound):
    """Prints the value beside the bound, both as powers of two, and checks value < bound."""
    print(f"{name}: 2^{float(lg(value)):.3f} < 2^{float(lg(bound)):.3f}")
    assert value < bound, name


def phi(s, x):
    return exp(-mpf(x)**2 / (2 * s * s)) / (s * sqrt(2 * pi))


# The table of section 10 of the specification.
A = mpf("13.2")
g = [exp(-mpf(25) * k * k / 8712) for k in range(156)]
mass = [int(two**128 * x / (1 + 2 * sum(g[1:]))) for x in g]
assert sum(mass[1:]) == 0x7C21A7F063B9B5BC14E134EC1D3F5A7E and mass[155] == 11774187
chance = [1 - mpf(2 * sum(mass[1:])) / two**128] + [mpf(m) / two**128 for m in mass[1:]]
eta0 = log(max(chance[k] / phi(A, k) for k in range(156)))
below("one table draw over the normal density", eta0, two**-104)

W = [1, 6]
while len(W) < 26:
    W.append(7 * W[-1] - W[-2])


def chain(last, k, draws=20):
    """Width, logarithm of the factor of Lemma 1, and largest size of the noise, in units of an integer."""
    ws = W[:draws - 1] + [last]
    norm = [sqrt(sum(mpf(x)**2 for x in ws[:i + 1])) for i in range(draws)]
    width = A * norm[-1] / two**k
    eta = draws * eta0 + sum(log(1 + sm(A * norm[i] / norm[i + 1])) for i in range(draws - 1))
    return width, eta, Fraction(155 * sum(ws), 2**k)


# Lemma 1 at the four uses of the parties and the three of the dealer.
uses = {"y": (587 * 2**43, 43), "y'": (765 * 2**42, 45), "v and z": (611 * 2**43, 55), "lock": (650 * 2**43, 54),
        "error": (6103532831424678, 54), "seed value": (5982116710048146, 48), "Gamma": (5369639298353418, 55)}
eta = {}
for name, (last, k) in uses.items():
    width, e, reach = chain(last, k)
    eta[name] = e + log(1 + sm(width))
    print(f"{name}: width {mp.nstr(width, 18)}, reach {float(reach):.3f}")
    below(f"  factor of the chain for {name}", eta[name], two**-99)
s_err, s_seed, s_gam = (chain(*uses[n])[0] for n in ("error", "seed value", "Gamma"))
assert s_err > mpf("4.5299") and s_seed > mpf("284.29")
for name, got, target in (("errors", s_err, "4.53"), ("seed values", s_seed, "284.3"), ("Gamma", s_gam, "2")):
    below(f"width for {name}, relative to {target}", abs(got / mpf(target) - 1), two**-53)

# Corollary 1: the blinds of resharings, sums of 27 draws with no rounding.
s_blind, e_blind, _ = chain(542 * 2**61, 0, 27)
print("width of a blind over 2^74:", mp.nstr(s_blind / two**74, 7))
below("factor of one blind", e_blind + log(1 + sm(s_blind)), two**mpf("-98.6"))
below("40 blinds for each of 2^22 resharings", 40 * two**22 * two**mpf("-98.6"), two**mpf("-70.8"))
below("ln F1 with the blinds", max(two**mpf("-5.429"), two**mpf("-6.2")) + two**-122 + two**mpf("-70.6") * 4096 / 4095, two**mpf("-5.42"))
below("64 blinds for each of 2^22 resharings", 64 * two**22 * (e_blind + log(1 + sm(s_blind))), two**mpf("-70.6"))

# Errors and seed values keep their bounds on all bytes.
top_err, top_seed = (int(chain(*uses[n])[2] + Fraction(1, 2)) for n in ("error", "seed value"))
print("largest coefficient of an error and of a seed value:", top_err, top_seed)
assert top_err**2 * 61440 <= 15400**2 < 42200**2 and top_seed**2 * 61440 <= 972000**2 < 2665796**2

# The centre of Gamma.
gamma0 = Fraction(17365 * 223 * 31483 * 123 * P**8, 20480 * (17365 * 223 + 31483 * 123) * (197256 * q)**2)
assert (gamma0 * 2**64).__floor__() == 78047541269218047953
cut = gamma0 * 2**64 - 78047541269218047953
for f in (0, 1, 2**8 - 1, 2**8, 2**8 + 1, 2**9 - 1, 2**63, 2**64 - 2**8 - 1, 2**64 - 2**8, 2**64 - 1):
    assert ((f >> 8) + 1) >> 1 == (Fraction(f, 2**9) + Fraction(1, 2)).__floor__()
# By the key test, 49 a_0 + sum |2 a_k| <= 49 a_0 + sqrt(127) |2a| <= 5280^2.
moved = mpf(cut.numerator) / cut.denominator * two**-64 * 5280**2 + 128 * two**-56
below("sum over the 128 values of the error of the centre", moved, two**mpf("-40.8"))
# Ratio of the density at the true width and centre to that at width 2, at distance up to 27.6.
rel, u = two**mpf("-53.6"), mpf("27.6")
assert abs(s_gam / 2 - 1) < rel
ratio = 128 * (log(1 / (1 - rel)) + u * u / 8 * (1 - (1 + rel)**-2)) + two**mpf("-40.8") * u / (2 * (1 - rel))**2 + 128 * log(1 + sm(mpf(2)))
below("centre and width of Gamma", ratio, two**mpf("-37.4"))

# A refusal at Gamma needs a noise of size 26.5 or more.
last, k = uses["Gamma"]
inner, e19, _ = chain(W[18], 0, 19)


def refused(size):
    """Bound on the chance that one of 128 noises has this size or more: the last draw, then the tail of the other 19."""
    gap = lambda j: max(size * two**k - last * j, 0)
    return 128 * 2 * exp(e19) * sum(chance[abs(j)] * exp(-gap(j)**2 / (2 * inner**2)) for j in range(-155, 156))


assert mpf("26.5") * two**k > last * 155
refusal = refused(mpf("26.5"))
below("a refusal at one of the 128 values", refusal, two**mpf("-160.6"))
p_key = mpf(3) / 4
below("two equal seeds of the key", (1 - p_key) / p_key**2 * two**-256, two**-256)
below("loops cut after 512 refusals", (1 - p_key)**512 + 127 * 6 * 15360 * (1 - 230039041 / two**28)**512 + 3 * two**(-130 * 512) + 2816 / p_key * (mpf(7) / 16)**512, two**-590)
below("refusal, cuts, equal seeds and precision", refusal + two**-590 + two**-256 + 2 * two**-370, two**-160)
long_g = 5 * sum(binomial(960, i) for i in range(730, 961)) / two**960

# The tests on sk, ok and the lock secrets, at 1 - 2^-20 times the bounds of Table 4.
growth = lambda y: y / 32 + mpf(22) / 10000 * y * y
radial = lambda count, weight, u, r: count * exp(weight * growth(mpf(u)**2)) / besseli(0, mpf(u) * r)
mix = list(zip("0.15 0.35 0.55 0.8 1.1 1.45 1.85 2.35 3.25".split(),
               "0.3988 0.4124 0.1682 0.02075 0.0003288 3.99e-7 1.361e-11 2.504e-18 1.571e-34".split()))
tilt, cap_z, degree = Fraction(31, 1000), 3150, 98
mixed = lambda m: sum(Fraction(s) * (Fraction(r)**2 / 4)**m for r, s in mix) / factorial(m)**2
# Term by term, exp(0.031 y) is at most the mixture of I_0(r sqrt y) for 0 <= y <= 3150.
assert all(tilt**m / factorial(m) <= mixed(m) for m in range(degree))
assert exp(mpf("0.031") * cap_z) / mpf(cap_z)**degree <= mpf(mixed(degree).numerator) / mixed(degree).denominator
mean = sum(mpf(s) * exp(mpf("120.5") * growth(mpf(r)**2)) for r, s in mix)
assert mean < mpf("1.9368")
past_cut = radial(256 * 120, mpf("120.5"), "3.13", sqrt(cap_z))
below("one of the 120 * 256 values past the cut", past_cut, two**mpf("-143.5"))
below("sets of 256 embeddings below the cut", 120 * mpf("1.9368")**256 * exp(-mpf("0.031") * 2254997 / 256), two**mpf("-142.9"))
# The Gram matrix of the basis has the largest eigenvalue 256 * 5 * 7 * 11, and one of each conjugate pair takes half.
assert 256 * 5 * 7 * 11 // 2 == 49280 and 4681 < Fraction(230680000, 49280) * (1 - Fraction(1, 2**20)) < 4682


def tails(scale):
    """Sizes of sk and ok at an embedding, sets of 256 embeddings, and the sum over all conjugate pairs."""
    t = mpf("0.217")
    return [radial(30720, 30720, "0.332", scale * mpf("643.8")),
            15360 * exp(1920 * mpf("0.235")**2) / besseli(0, mpf("0.235") * scale * mpf("902.5")),
            120 * exp(-mpf("0.031") * scale * 2255000 / 256) * mean**256 + past_cut,
            exp(-t * (floor(scale * 230680000 / 49280) + 1)) * (mpf(15) / 16 + exp(t) / 16)**61440]


near = tails(1 - two**-20)
for name, value, cap in zip(("the size of sk", "the size of ok", "sets of 256 embeddings", "all embeddings"), near, ("-134.4", "-133.9", "-142.1", "-133.2")):
    below(f"the test on {name}", value, two**mpf(cap))
below("long lock secrets", long_g, two**mpf("-199.6"))
below("the three tests on one draw", sum(near) + long_g, two**mpf("-132.1"))
below("long lock secrets, zero keys and cut halves", long_g + two**-242 + two**-234, two**-197)
Q = 232798721 * 234572801 * 232207361 * 231024641 * 236346881 * 236938241
below("the challenge times the row on s1", (49 * 42200 + mpf(5280) / 2) / Q, two**mpf("-145.82"))
below("the chance of bad keys", two**-131 + two**-197, two**mpf("-130.9"))

# Splits (Lemma 4): cosets of the seed, hard parts of width 3.2, and the sampler for the rests of seed rows.
d, h, stretch = mpf("4.5299"), mpf("3.2"), mpf("62.745")


def times_prime(x):
    """The product by the prime above P, on the basis zeta, zeta^2, zeta^4, zeta^3 of Z[zeta_5]."""
    grid = [0] * 5
    for i, a in enumerate([-9, 16, -9, 16]):
        for j, b in enumerate(x):
            grid[(2**i + 2**j) % 5] += a * b
    return [grid[2**i % 5] - grid[0] for i in range(4)]


M = matrix([times_prime([int(i == j) for i in range(4)]) for j in range(4)])
assert sqrt(max(eigsy(M * M.T, eigvals_only=True))) < stretch and abs(mp.det(M) - P * P) < two**-100
assert mpf("284.29") / stretch > d
w, rest = h * sqrt(d * d - h * h) / d, sqrt(d * d - h * h)
print("w and the least width of a rest:", mp.nstr(w, 6), mp.nstr(rest, 6))
split = lambda rows, seeds: (rows + seeds) * loss(w) + seeds * (loss(d) + loss(rest))
rows, seeds = 24 * 15360 + 45 * 61440, 3 * 61440
print(f"{rows + seeds} Gaussian coefficients of rows")
below("chains of the table", (rows + seeds + 128) * two**-99, two**mpf("-77.3"))
below("splits of the table", split(rows, seeds), two**-122)
total = (rows + seeds + 128) * two**-99 + two**mpf("-37.4") - log(1 - two**mpf("-130.9"))
below("ln of the factor of the reference dealer", total, two**mpf("-37.3"))
below("with the splits", total + split(rows, seeds), two**-37)

# Ranges of Theorem 3 of the signing proof.
unit = mpf(932422 + 5333088) / P
means = [17365 * 223 * unit, 31483 * 123 * unit]
L = 4 * means[0] * means[1] / (means[0] + means[1])
assert 26.5 - two**-40 > 26 and 27.5 + two**-40 < 28
assert mpf("28.5") * sqrt(128) < 323 and 11900 + 323 < 12230 and sqrt(128) / 2 < mpf("5.66")
below("drift by the offsets and a move", sqrt(1251) * (11900 + mpf("5.66")) / L, two**-17)
below("rounding, offsets and a move", sqrt(1251) * 12230 / L, mpf("6.117467e-5"))
below("the same in the simulator of the strong form", sqrt(1251) * (11900 + mpf("5.66") + 1000) / L, mpf("6.117467e-5"))
below("rests at 400 bits, 2^26 draws", two**(26 - 400), two**-370)


# The bound of Theorem 1 with all advantages at zero.
def bound(qh):
    y = two**-199
    z = qh * (two**-256 + two**-316) + qh**2 * two**-513 + two**mpf("-256.9")
    z += (1 + two**-178) * (two**mpf("0.115") * y**(mpf(449) / 450) + two**mpf("-136.7"))
    return qh**2 * two**-511 + two**mpf("-250.9") + two**mpf("-130.9") + (exp(two**mpf("-5.42")) * z)**(1 - mpf(1) / 4096)


qh = two**128
whole = qh * two**-512 + qh * (two**-256 + two**-512) / mpf("0.9924") + two**-160 + exp(two**-37) * bound(qh)
print("no advantage, Q_h = 2^128: direct draws %.2f, reference dealer %.2f" % (lg(bound(qh)), lg(whole)))


# Lemma 1 on a small chain, in exact masses: a table of 40 bits at width 3, cut at 24, weights 1, 2, 5 and a grid of 4.
def toy(centre, moved_centre):
    a, ws, bits = mpf(3), [1, 2, 5], 2
    gs = [exp(-mpf(j * j) / 18) for j in range(25)]
    ms = [int(two**40 * x / (1 + 2 * sum(gs[1:]))) for x in gs]
    one = {j: Fraction(ms[abs(j)], 2**40) for j in range(-24, 25) if j}
    one[0] = 1 - sum(one.values())
    noise = {0: Fraction(1)}
    for x in ws:
        nxt = {}
        for n, p in noise.items():
            for j, pj in one.items():
                nxt[n + x * j] = nxt.get(n + x * j, 0) + p * pj
        noise = nxt
    norm = [sqrt(sum(mpf(x)**2 for x in ws[:i + 1])) for i in range(3)]
    width = a * norm[2] / 2**bits
    e0 = log(max(mpf(p.numerator) / p.denominator / phi(a, j) for j, p in one.items()))
    claim = 3 * e0 + sum(log(1 + sm(a * norm[i] / norm[i + 1])) for i in range(2)) + log(1 + sm(width))
    sums = {}

    def ideal(mu, y):
        if mu not in sums:
            sums[mu] = sum(phi(width, j - mu) for j in range(-80, 81))
        return phi(width, y - mu) / sums[mu]

    pairs = {}
    for n, p in noise.items():
        y, r = divmod(centre + n + 2**(bits - 1), 2**bits)
        key = (y, r) if moved_centre else (y, 0)
        pairs[key] = pairs.get(key, 0) + p
    worst = 0
    for (y, r), p in pairs.items():
        target = ideal(mpf(centre - r + 2**(bits - 1)) / 2**bits, y) / 2**bits if moved_centre else ideal(mpf(centre) / 2**bits, y)
        worst = max(worst, mpf(p.numerator) / p.denominator / target)
    return log(worst), claim


for c in range(4):
    got, claim = toy(c, True)
    assert got <= claim
print("small chain: the largest ratio keeps the factor of the lemma at each centre")

# Controls: each planted change must fail.
rounded = lambda s, y: mp.quad(lambda x: phi(s, x), [y - mpf(1) / 2, y + mpf(1) / 2])
assert log(rounded(s_err, 40) / phi(s_err, 40)) > mpf("0.15")
short = [int(two**64 * x / (1 + 2 * sum(g[1:]))) for x in g]
for name, value, cap in [("a table of 64 bits", 20 * log((1 - mpf(2 * sum(short[1:])) / two**64) / phi(A, 0)), two**-99),
                         ("small chain against a centre that is not moved", *toy(0, False)),
                         ("a rounded normal value against D_4.53 at 40", log(rounded(s_err, 40) / phi(s_err, 40)), two**-25),
                         ("last weight twice as large", chain(2 * uses["error"][0], 55)[1], two**-99),
                         ("hard parts of width 4.4", 3317760 * loss(mpf("4.4") * sqrt(d * d - mpf("19.36")) / d), two**-37),
                         ("a cut of Gamma at distance 24", refused(mpf("23.5")), two**mpf("-130.9")),
                         ("tests at 1 - 2^-8 times the bounds", sum(tails(1 - two**-8)), two**mpf("-130.9"))]:
    assert not value < cap, name
    print("control fails as it must:", name)
