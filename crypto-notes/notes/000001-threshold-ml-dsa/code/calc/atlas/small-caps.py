"""Numbers for proofs/atlas-estimates.md: the bounds on local Gaussian tests for a key with a cap on its signatures.

Run:  python3 small-caps.py              prints the table and checks each printed figure
      python3 small-caps.py --controls   takes a shift that is a fifth shorter and a cap 16 times larger; each check
                                         must then fail

The model is that of proofs/lower-bounds/reject-gauss.md: T of T sign on equal Gaussian pieces with w open, at nonce widths
124,000 and 24,500, and b0 is the shortest shift of a hard key part. Q counts accepted responses. The script evaluates
the theorem of that file at the error 1/Q, and Theorem 13 of reject-gap.md (the leak priced as hints) at the errors 1/Q and
133/Q, each at the best cut-off K. Both theorems hold for every K > 0. The norm of psi comes by quadrature. The last
column is the plain cut at the error 1/Q, which a test attains if the shift has one length. At the best first width the
count is the larger of the bound and the verifier's refusals on z, as in bounds/reject-widths.py. Any 17 of 25 take the
shortest linear sharing, whose squared length is 2.21 (joint-term.out). For a proof that covers 2^44 attempts the count n
solves n = bound at Q = 2^44 / n. The rows for 17 of 17 return the first two columns of Table 1 in reject-sets.md. The row
for any 17 of 25 puts the root of 2.21 on the shift. It is no bound, and reject-sets.md sets its Theorem 2 beside it. Counts
with both widths free, and the bounds for any 17 of 25, come from bounds/reject-sets.py. An attempt costs 1.92 kB as in Rime.
"""
import math

from scipy.integrate import quad
from scipy.special import log_ndtr

from _plain_cut import CONTROLS, check, close, cut_attempts

B0, DISCOUNT, PLACES = 0.020277 * (0.8 if CONTROLS else 1), 0.96465, 2816
MORE = 4 if CONTROLS else 0
log_density = lambda x: -x * x / 2 - math.log(2 * math.pi) / 2
density = lambda x: math.exp(log_density(x))


def psi_norm(k):
    """psi is Phi / phi up to k, and 1 / phi(k) less the Mills ratio above k."""
    below = quad(lambda y: math.exp(2 * log_ndtr(y) - log_density(y)), -12, k, points=[0, k / 2, k - 0.3], epsrel=1e-10)[0]
    upper = math.exp(log_ndtr(-k))
    rest = quad(lambda y: math.exp(2 * log_ndtr(-y) - log_density(y)), k, k + 12, epsrel=1e-10)[0]
    return math.sqrt(below + upper / density(k) ** 2 - 2 * (density(k) - k * upper) / density(k) + rest)


CUTS = [(k / 20, psi_norm(k / 20)) for k in range(8, 190)]


def bound(t, error, hints, shift=math.sqrt(DISCOUNT) * B0):
    """The least attempts for one pass; hints is d / (4 Q), or 0 for a key-free proof."""
    best = 0.0
    for k, norm in CUTS:
        x = math.sqrt(error) * (1 + math.sqrt((k + 1 / k) / density(k))) + math.sqrt(hints) * (1 + norm)
        if x < 1:
            best = max(best, t * (min(2, (k + k / (k * k + 2)) * math.sqrt(t) * shift) + 2 * math.log(1 - x)))
    return math.exp(best)


table = {}
print("cap: key-free bound, hints, hints and a Renyi budget of 133 nats, plain cut")
for t in (3, 5, 9, 13, 17):
    for e in (20, 24, 30, 40, 44, 64):
        q = 2.0 ** (e + MORE if e < 64 else e)
        row = table[t, e] = (bound(t, 1 / q, 0), bound(t, 1 / q, PLACES / (4 * q)), bound(t, 133 / q, PLACES / (4 * q)),
                             cut_attempts(t, B0 * math.sqrt(t), 1 / q))
        print(f"   T = {t}, Q = 2^{e}: " + ", ".join(f"{x:.4g}" for x in row))
share = {t: [math.log(table[t, 30][j]) / math.log(table[t, 64][j]) for j in (0, 3, 1)] for t in (3, 5, 9, 13, 17)}
print("ln of the attempts at 2^30 over that at 2^64: key-free bound, plain cut, hints")
for t in share:
    print(f"   T = {t}: " + ", ".join(f"{x:.2f}" for x in share[t]))

column = lambda t, j, caps: [table[t, e][j] for e in caps]
within = lambda values, printed: all(p <= v < p + step for v, (p, step) in zip(values, printed))
check("at 2^64 the rows of reject-gap.md return: 60,900, 32,800 and 22,500 at T = 17",
      within(table[17, 64][:3], [(60900, 100), (32800, 100), (22500, 100)]))
check("hints: 8, 82 and 830 at T = 17 for 2^24, 2^30 and 2^40", within(column(17, 1, (24, 30, 40)), [(8, 1), (82, 1), (830, 10)]))
check("hints and a Renyi budget: 3.8, 48 and 530", within(column(17, 2, (24, 30, 40)), [(3.8, 0.1), (48, 1), (530, 10)]))
check("key-free: 100, 400 and 2,300", within(column(17, 0, (24, 30, 40)), [(100, 10), (400, 10), (2300, 100)]))
check("the plain cut takes 150, 530 and 3,200, rounded up", within(column(17, 3, (24, 30, 40)), [(140, 10), (520, 10), (3100, 100)]))
check("at 2^20 the key-free bound is 37 and the cut takes 51, and at 2^64 the cut takes 84,000",
      within([table[17, 20][0], table[17, 20][3], table[17, 64][3]], [(37, 1), (50, 1), (83000, 1000)]))
check("with hints the exponent keeps 0.36 to 0.42", [round(share[t][2], 2) for t in (3, 17)] == [0.36, 0.42])
check("hints force nothing at 2^20", all(table[t, 20][1] == 1 for t in share))
check("at 2^30 the key-free bound keeps 0.51 to 0.54 of its exponent, and the cut up to 0.56",
      all(0.505 <= share[t][0] < 0.545 and 0.505 <= share[t][1] < 0.565 for t in share))
check("at 2^30, T = 3 and 5: key-free 1.5 and 2.4, hints 1.3 and 1.8",
      within([table[3, 30][0], table[5, 30][0], table[3, 30][1], table[5, 30][1]], [(1.5, 0.1), (2.4, 0.1), (1.3, 0.1), (1.8, 0.1)]))
check("at 2^44 the rows read 4,300, 1,700, 1,100 and 5,900",
      within(table[17, 44], [(4300, 100), (1700, 100), (1100, 100), (5800, 100)]))
others = [[round(math.log(table[t, e][0]) / math.log(table[t, 64][0]), 2) for t in (3, 17)] for e in (20, 40)]
print(f"the key-free share at T = 3 and 17: {others[0]} at 2^20, {others[1]} at 2^40")
check("the share is a quarter to a third at 2^20, and 0.7 at 2^40", others == [[0.26, 0.33], [0.69, 0.7]])

HARD = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]  # deviations on s2 and on s1
POINTS = [[a ** (1 - u / 50) * b ** (u / 50) for a, b in zip(p, r)] for p, r in zip(HARD, HARD[1:]) for u in range(51)]


def shift_at(width, second=24500):
    """The shortest hard shift at these widths, with the discount of reject-gauss.md."""
    one, two = min(((49 * 1280 * r1**2 / width**2, 49 * 1536 * r2**2 / second**2) for r2, r1 in POINTS), key=sum)
    w1, w2 = one / (one + two), two / (one + two)
    return math.sqrt((1 - 98 * w1 / 1280) ** w1 * (1 - 98 * w2 / 1536) ** w2 * (one + two)) * (0.8 if CONTROLS else 1)


refused_z = lambda width: (1 - math.erfc(524091 / width / math.sqrt(2))) ** -1280
widths = [(shift_at(w), refused_z(w)) for w in range(124000, 220000, 200)]
wide = {}
for e in (30, 40):
    q = 2.0 ** (e + MORE)
    wide[e] = [min(max(bound(17, error, hints, shift), refused) for shift, refused in widths)
               for error, hints in ((1 / q, 0), (1 / q, PLACES / (4 * q)), (133 / q, PLACES / (4 * q)))]
    print(f"best first width, T = 17, Q = 2^{e}: " + ", ".join(f"{x:.3g}" for x in wide[e]))
check("at the best first width: 160, 43 and 27 at 2^30", within(wide[30], [(160, 10), (43, 1), (27, 1)]))
check("and 720, 300 and 210 at 2^40", within(wide[40], [(720, 10), (300, 10), (210, 10)]))
any17 = cut_attempts(17, B0 * math.sqrt(17 * 2.21), 2.0 ** -(24 + MORE))
print(f"any 17 of 25, plain cut at 2^24: {any17:.0f} attempts, {any17 * 1.92e-3:.1f} MB")
check("about 2,450 attempts and 4.7 MB", 2400 < any17 < 2500 and round(any17 * 1.92e-3, 1) == 4.7)


def at_line(count):
    """The n that solves n = count(Q) at Q = 2^44 / n."""
    low, high = 0.0, 20.0
    for _ in range(30):
        middle = (low + high) / 2
        low, high = (middle, high) if count(2.0 ** (44 + MORE) / math.exp(middle)) > math.exp(middle) else (low, middle)
    return math.exp(low)


def least(count, choices):
    """The least over widths of the larger of count(shift), which rises with the shift, and the verifier's refusals."""
    front = []
    for shift, refused in sorted(choices):
        if not front or refused < front[-1][1]:
            front.append((shift, refused))
    low, high = 0, len(front) - 1
    while high - low > 1:
        middle = (low + high) // 2
        low, high = (middle, high) if count(front[middle][0]) < front[middle][1] else (low, middle)
    return min(max(count(shift), refused) for shift, refused in (front[low], front[high]))


line = {}
print("a proof for 2^44 attempts, T = 17: reference widths, best first width")
for name, factor, error, hints in (("17 of 17, key-free", 1, 1, 0), ("17 of 17, hints and budget", 1, 133, PLACES / 4),
                                   ("any 17 of 25, key-free, the root on the shift", 2.21, 1, 0)):
    count = lambda shift: at_line(lambda q: bound(17, error / q, hints / q, math.sqrt(factor) * shift))
    row = line[name] = [count(shift_at(124000)), least(count, widths)]
    print(f"   {name}: {row[0]:.0f}, {row[1]:.0f}; Q = 2^{44 - math.log2(row[0]):.1f} at the reference widths")
cut = at_line(lambda q: cut_attempts(17, B0 * math.sqrt(17), 1 / q))
print(f"   plain cut at the reference widths, 17 of 17: {cut:.0f} attempts, {cut * 1.92e-3:.1f} MB")
free, priced, shared = line.values()
check("17 of 17: 880 and 380 key-free, 230 and 120 with hints and the budget, rounded down",
      within(free + priced, [(880, 10), (380, 10), (230, 10), (120, 10)]))
check("the root on the shift reads about 12,000 and 3,800", all(abs(x / y - 1) < 0.04 for x, y in zip(shared, (12000, 3800))))
check("Q is near 2^34 for key-free proofs and 2^36 with hints and the budget",
      [round(44 + MORE - math.log2(row[0])) for row in (free, priced)] == [34, 36])
check("the plain cut takes 1,100 attempts, rounded up, or 2.1 MB", 1000 < cut <= 1100 and round(cut * 1.92e-3, 1) == 2.1)
full = least(lambda shift: bound(17, 2.0**-64, 0, shift), widths)
print(f"2^64 signatures, 17 of 17, key-free: {full:.0f} at the best first width")
check("the same search returns the 10,000 of reject-counts.md", 10000 <= full < 10500)
close()
