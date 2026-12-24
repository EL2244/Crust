# Evaluates the page's bounds. Query counts and entropies are illustrative inputs.
# Standard library only.
import math
from math import log2, pi, exp, sqrt, log, factorial, e

# Lemma 1: the inequality 0 <= H <= 4 t^2 ln 2, on a grid
w = -9
for r in [1.03, 1.1, 1.5, 2, 3, 5, 8]:
    a = pi * r * r
    den = sum(exp(-a * k * k) for k in range(-12, 13))
    for i in range(1, 2001):
        t = i / 4000
        H = log(sum(exp(-a * k * k + 2 * a * k * t) for k in range(-12, 13)) / den)
        assert H >= -1e-15
        w = max(w, H - 4 * t * t * log(2))
print("tail: max H-4t^2ln2", w, "4ln2/pi", 4 * log(2) / pi, "a(1.03)", pi * 1.03**2, "ln(2+sqrt3)", log(2 + sqrt(3)))
# Theorem 1 and Lemmas 2 and 3: the gap K/beta at several q/beta, and ciphertext counts
al = exp(-pi / 2) / 2
print("alpha", al, "exp const at q=2.06b", 2 * pi * (0.25 - 0.883 / 2.06**2))
for lam in (64, 128, 256):
    print(
        "eps 2^-%d" % lam,
        [(qb, round(sqrt((2 * lam + 1) * log(2) / (2 * pi * (0.25 - 0.883 / qb**2))), 2)) for qb in (1e9, 100, 16, 11)],
        "reps for err 2^-lam",
        math.ceil(2 * lam * log(2) / al**2),
    )
h = lambda p: -p * log2(p) - (1 - p) * log2(1 - p)
cap = sum(1 - h((1 + 2 * al * math.cos(2 * pi * (i + 0.5) / 4000)) / 2) for i in range(4000)) / 4000
print("bits per ct", cap, 128 / cap, 256 / cap, "gap", 4096 - 64)
# Lemma 5: what a verifier reads for a label of L bits, L' = L - log(Q qV^2) - 3.6, in bits and bytes
for L in (256, 384):
    for lq, lv in ((34, 22), (34, 16)):
        Lp = L - lq - 2 * lv - 3.6
        print("L", L, lq, lv, "L'", Lp, Lp / 8)


# Theorem 3(b) and Corollary 3: the least number of touched points or roots that is not excluded
def lC(lq, k):
    return log2(math.comb(2**lq + k, k))


def excl_a(F, O, le, eta):
    kp = log2(1 / (1 - eta))
    return (
        min((1 + d) * (F + O) + O + 2 * log2(1 / d) + (3 + 2 * d) * kp + 8 for d in [i / 1000 for i in range(1, 1001)])
        < le
    )


def excl_b(F, le, eta, d):
    return F + 3 < (1 - eta - d) * le


def root_bits(c, b, qV, gamma, n=4096):
    """Corollary 3(b): bits per leaf for c roots of entropy b, if E fails with probability gamma in each slot."""
    n1 = n - math.floor(2 * gamma * n)
    return n1 * c / n * (b - log2(e * qV / (n1 * c))) - 1 / n


for lam in (128, 256):
    for le in (lam, lam - 34):
        for lq in (22, 48, 60):
            for eta in (2**-10, 1 / 8, 0.5, 2 / 3):
                k = 0
                while excl_a(lC(lq, k), log2(factorial(k)) + 1e-6, le, eta):
                    k += 1
                k2 = 0
                while excl_b(lC(lq, k2), le, eta, 2**-10) or excl_a(lC(lq, k2), 0, le, eta):
                    k2 += 1
                print(
                    "lam",
                    lam,
                    "log1/eps",
                    le,
                    "log q'",
                    lq,
                    "eta",
                    round(eta, 4),
                    "first k not excluded any order/index order",
                    k,
                    k2,
                )
print("const", 0.54 * 2 + 2 * log2(4) + 1 + log2(3), log2(1 / (1 - 4 / 1024)), log2(e) / e)
# Theorem 5: node stubs, with a final proof of 100 kB
pi_ = 100 * 1000 * 8
for lam in (128, 256):
    b = lam
    # p = (n-1)/n is the best choice, at nu = 0
    mn = next(n for n in range(2, 10**5) if (n - 1) * (b - 22 - log2(e * n / (n - 1))) >= pi_ + lam)
    print(
        "lam",
        lam,
        "min nodes",
        mn,
        "first arity with too few nodes at n=2^20",
        next(a for a in range(2, 999) if 2**20 // a < mn),
    )
    a = 8
    n1 = 2**20 // a
    for p in (0.999999, 0.9, 0.5):
        nu = p * (b - 22 - log2(e / p)) - (pi_ + lam) / n1
        print(" a", a, "p", p, "nu", round(nu, 1), "with upper stubs (same arity)", round(nu * (a - 1) / a, 1))
print("challenge bytes per leaf", 32 / 7, 48 / 7, "pi/n", pi_ / 8 / 4096, "body/n", 10**6 / 4096)
# Lemma 3 for one encrypted bit
for lam in (128, 256):
    t = math.ceil(2 * lam * log(2) / al**2)
    l = lam + log2(t)
    print(
        "one bit, advantage 2^-lam: log 1/eps",
        round(l, 2),
        "K/beta",
        round(sqrt((2 * l + 1) * log(2) / (2 * pi * (0.25 - 0.883 / 1e4))), 2),
        "log 1/Adv",
        round(2 * l + 2, 1),
        "ct per key",
        lam * t,
    )
# Corollary 3 in bytes per leaf beyond the final proof, and the modulus of Lemma 6
print("bits per root at qV=nc", [round(root_bits(c, 128, 4096 * c, 2**-10) / c, 2) for c in (4, 5, 7)])
for name, qV in (("nc", lambda c: 4096 * c), ("2^22", lambda c: 2**22)):
    by = [root_bits(c, 128, qV(c), 2**-10) / 8 for c in (4, 5, 7)]
    print(
        "4, 5, 7 roots at qV=" + name,
        "bytes",
        [round(x, 2) for x in by],
        "net of proof",
        [round(x - pi_ / 8 / 4096, 2) for x in by],
    )
print("log q at B=2^20", 16 * log2(2**21 + 3))
# Theorem 3(a) and Corollary 4 at the target, with long labels: the touch bound p
touch = lambda size, bits: (64 * 8 + (bits + 130) / 4096) / (8 * size - 81.6)
print(
    "first label size with p<1/2",
    next(s for s in range(32, 999) if touch(s, pi_) < 0.5),
    "label bytes, p in Theorem 3(a), p in Corollary 4",
    [(s, round(touch(s, pi_), 3), round(touch(s, 8 * 10**6), 3)) for s in (1000, 3000)],
)
# Theorem 5 at the target, with 2,048 nodes that keep nothing: the least p at entropy b
least = lambda b: next((j / 2048 for j in range(1, 2048) if j * (b - 22 - log2(e * 2048 / j)) >= pi_ + 128), None)
print(
    "first entropy at which 2048 nodes suffice",
    next(b for b in range(128, 999) if least(b)),
    "p at b=1024",
    round(least(1024), 3),
)
# After Lemma 3: the exponent at q = 100 beta, and Section H's two gaps at q = 2.06 beta
t = math.ceil(2 * 128 * log(2) / al**2)
print(
    "exp const at q=100b",
    round(2 * pi * (0.25 - 0.883 / 1e4), 4),
    "gaps at q=2.06b",
    [round(sqrt((2 * l + 1) * log(2) / (2 * pi * (0.25 - 0.883 / 2.06**2))), 2) for l in (128, 128 + log2(t))],
)
# Section C: multiplications to simulate G by a random polynomial, 4(4Q)^2
print("log multiplications at Q=2^64", log2(4 * (4 * 2**64) ** 2))
# Theorem 2 with Lemma 4: soundness error below completeness 2^-257, and the least delta at eps_g = 2^-128
print(
    "log 1/eps at gap n-sqrt(n)",
    257 + log2(4096),
    "at gap n-sqrt(2n)",
    257 + 1,
    "that gap",
    round(4096 - sqrt(2 * 4096), 1),
    "log delta",
    round(log2(t) - 64, 3),
)
# The block sizes from which 2^(-0.265 b) reaches the advantages, and the norm at which a kernel vector reaches 2^-258
print(
    "block sizes for 2^-258, 2^-286",
    [math.ceil(x / 0.265) for x in (258, 286)],
    "kernel norm over beta",
    round(sqrt(4 * 257 * log(2) / pi), 2),
)
# Theorem 5 at nu = 0: p at the first entropy for 2,048 nodes, and what p = 1/2 takes
half = lambda n, b, lam: n // 2 * (b - 22 - log2(2 * e)) >= pi_ + lam
print(
    "p at b=415",
    round(least(415), 4),
    "nodes for p=1/2",
    [next(n for n in range(2, 10**5, 2) if half(n, lam, lam)) for lam in (128, 256)],
    "entropy for p=1/2 with 2048 nodes",
    next(b for b in range(128, 2000) if half(2048, b, 128)),
)
