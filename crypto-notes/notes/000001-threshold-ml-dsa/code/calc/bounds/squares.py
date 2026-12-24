"""The price of a nonce that is hidden by opened squares: signs, bytes and the error terms of the bound.

Run: python3 squares.py              prints each figure and asserts it
     python3 squares.py --controls   changes one input at a time; each change must break an assertion

A shown coordinate needs (1/2) log2(1 + G) hidden signs, where G is the ratio of the nonce's variance to that of the
honest noise. Signs are a theorem. Bytes need a model of the engine and of the pass chance, whose inputs are named here.
"""
import math
import sys

LN2 = math.log(2)
N1, N2 = 1280, 1536          # coordinates of the two parts of the nonce (FIPS 204, ML-DSA-65)
K = N1 + N2
TAU = 49

# Inputs taken from unaided Moulin's parameters. A set is (g1, g2, dither 1, dither 2, shift bound B, most signers).
VAR_X = 472433829120         # variance of a nonce coordinate inside the MPC; part j of the nonce is x / (2 g_j)
SETS = {
    "standard key, small set": (5, 20, 11432, 1810, 0.05226, 40),
    "standard key, large set": (6, 24, 10731, 1544, 0.06272, 128),
    "lopsided key, small set": (4, 20, 11432, 1810, 0.0428, 32),
    "lopsided key, large set": (5, 30, 8967, 1661, 0.059, 128),
}
KEY_VAR = {"standard": (20 / 3, 20 / 3), "lopsided": (77.5, 2.5)}   # variances of the coefficients of s1 and s2
SIGNS_MADE = 22              # signs that unaided Moulin spends on a coordinate of each attempt
ACCEPT = {3: 0.580, 17: 0.567, 67: 0.504, 128: 0.354}               # unaided Moulin's pass chance, standard key

# Inputs of the model in bytes.
IN = dict(
    cell=114,                # bits that a party sends for one encrypted value
    opened=44,               # bits of one masked value modulo the working prime
    factor=0.93,             # fitted: 0.946 from the test itself, 0.98 from the norm and the hints
    window=9.0,              # the test is exact up to 9 standard deviations of its exponent
)
DECRYPT = {3: 46, 17: 48, 67: 50, 128: 51}                          # bits of a party's share of one decryption

# What the designs send, in MB a party for a later signature, at 3 of 5, 17 of 25 and 67 of 100 (their own cost scripts and measurements).
BUILT = [
    ("Unaided Moulin", 3.32, 3.44, 3.95),
    ("Unaided Moulin, lopsided key", 3.02, 3.13, 3.70),
    ("Helped Moulin (13 of 25 in the middle column)", 0.985, 1.37, None),
    ("Majority Moulin", 0.725, 1.30, 1.43),
    ("Packed Moulin", None, 0.363, 0.187),
    ("Graupel", 0.0161, 0.0205, 0.044),
]


def signs(ratio):
    return 0.5 * math.log2(1 + ratio)


def widths(name):
    g1, g2, e1, e2, _, _ = SETS[name]
    return math.sqrt(VAR_X) / (2 * g1), math.sqrt(VAR_X) / (2 * g2), e1, e2


def signs_of_set(name, honest=1):
    c1, c2, e1, e2 = widths(name)
    r1, r2 = c1 ** 2 / (honest * e1 ** 2), c2 ** 2 / (honest * e2 ** 2)
    return r1, r2, (N1 * signs(r1) + N2 * signs(r2)) / K


def bare_parts(name, t):
    """The squared shift bound of each part if all the width of t signers' sums were nonce. At ratio G a part's square
    is this times 1 + t/G."""
    c1, c2, e1, e2 = widths(name)
    v1, v2 = KEY_VAR[name.split()[0]]
    s1, s2 = TAU * N1 * v1, TAU * N2 * v2
    scale = SETS[name][4] ** 2 / (s1 / c1 ** 2 + s2 / c2 ** 2)
    return scale * s1 / (c1 ** 2 + t * e1 ** 2), scale * s2 / (c2 ** 2 + t * e2 ** 2)


def bare_bound(name, t):
    return math.sqrt(sum(bare_parts(name, t)))


def cost(t, parts, g1, g2, sign_bits=None, attempt_bits=None, factor=None, root=True, each_pays=False):
    """MB a signature at ratios g1 and g2, the MB for signs, the signs a coordinate and the chance of a signature."""
    sign_bits = sign_bits or IN["cell"] + DECRYPT[t]
    attempt_bits = attempt_bits or IN["cell"] + IN["opened"]
    grow = [(1 + t / g) * ((1 + 1 / g) if root else 1) for g in (g1, g2)]
    p = (factor or IN["factor"]) * math.exp(-IN["window"] * math.sqrt(parts[0] * grow[0] + parts[1] * grow[1]))
    n = (N1 * signs(g1) + N2 * signs(g2)) / K
    total = (sign_bits * n + attempt_bits) / p if each_pays else sign_bits * n + attempt_bits / p
    return K * total / 8e6, K * sign_bits * n / 8e6, n, p


def argmin(f, low=-2.0, high=3.0):
    """The least point of a function of log10 of a ratio, on a grid and then by ternary search."""
    x = min((low + (high - low) * i / 50 for i in range(51)), key=f)
    a, b = x - 0.1, x + 0.1
    for _ in range(40):
        if f(a + (b - a) / 3) < f(b - (b - a) / 3):
            b -= (b - a) / 3
        else:
            a += (b - a) / 3
    return (a + b) / 2


def least_bytes(t, parts, tied=False, **k):
    """The least cost over a ratio for each part (or one ratio for both), with the ratios."""
    if tied:
        x = y = argmin(lambda u: cost(t, parts, 10 ** u, 10 ** u, **k)[0])
    else:
        inner = lambda u: argmin(lambda v: cost(t, parts, 10 ** u, 10 ** v, **k)[0])
        x = argmin(lambda u: cost(t, parts, 10 ** u, 10 ** inner(u), **k)[0])
        y = inner(x)
    return (*cost(t, parts, 10 ** x, 10 ** y, **k), 10 ** x, 10 ** y)


def convex(t):
    """Signs fall as a convex function of a coordinate's share of the squared shift, so equal ratios are best in a part."""
    pts = sorted(((1 + t / g) * (1 + 1 / g), signs(g)) for g in (10 ** (i / 50 - 2) for i in range(251)))
    slopes = [(b[1] - a[1]) / (b[0] - a[0]) for a, b in zip(pts, pts[1:])]
    return all(x <= y for x, y in zip(slopes, slopes[1:]))


def many(b, y, ratio, loss, log_passes=59, log_attempts=60, k=K):
    """Signs that the bound for many attempts gives away, a shown coordinate, at chi = B^2 / 4K; and log2 of tail, slack."""
    h = b * b / (4 * k)
    ln_tail = -b * b / (4 * h) + k / 2 * LN2 + h * y * y
    ell = k / 2 * math.log(1 + h * ratio)
    j = 2.0 ** log_attempts
    ln_slack = math.log(j) + ln_tail + math.log(1 + j * ((1 + 1 / ratio) * b * b / (2 * h) + ell) + k + 2 * h * y * y + ell)
    deficit = signs(ratio) * -math.expm1(-k * h * h / 2) + loss * (1 + h) / (h * 2.0 ** log_passes * k * LN2)
    return deficit, ln_tail / LN2, ln_slack / LN2


def additive_loss(b, ratio, log_attempts=60):
    """The loss in nats that follows from Pr_real <= C Pr_ideal^(511/512) + 2^-139 on all events, at chi = B^2 / 4K."""
    cap = 2 * K * (1 + 1 / ratio) + K / 2 * math.log(1 + b * b / (4 * K) * ratio)
    return 1.0022 * 512 / 511 + 2.0 ** (log_attempts - 139) * cap


def rows():
    out = []

    def row(name, got, want, digits):
        out.append((name, got, want, digits))

    row("signs a coordinate at ratio 6", signs(6), 1.40, 2)
    row("signs a coordinate at ratio 160", signs(160), 3.665, 3)
    for name, want in zip(SETS, ((36.1, 90.1, 2.96), (28.5, 86.0, 2.87), (56.5, 90.1, 3.10), (58.8, 47.6, 2.87))):
        r1, r2, s = signs_of_set(name)
        row(f"{name}: ratio of part 1 to one whole dither", r1, want[0], 1)
        row(f"{name}: ratio of part 2 to one whole dither", r2, want[1], 1)
        row(f"{name}: signs a shown coordinate", s, want[2], 2)
    row("one ratio that gives the signs of the standard key, small set", 4 ** signs_of_set("standard key, small set")[2] - 1, 60, 0)
    row("one ratio that gives the signs of the lopsided key, small set", 4 ** signs_of_set("lopsided key, small set")[2] - 1, 73, 0)
    row("nine honest dithers, standard key, small set: signs", signs_of_set("standard key, small set", 9)[2], 1.47, 2)
    row("signs that unaided Moulin spends on a coordinate of a signature, 17 signers", SIGNS_MADE / ACCEPT[17], 38.8, 1)
    row("log2 of the largest pass constant, test exact at every shift", -K / 2 / LN2, -2031.3, 1)
    row("largest pass constant with no clip, shifts up to 0.05226", math.exp(0.05226 ** 2 / 2 - 0.05226 * math.sqrt(K)), 0.063, 3)

    lop, std = bare_parts("lopsided key, small set", 32), bare_parts("standard key, small set", 40)
    for key, parts, want in (("standard", std, (0.0080, 0.0424, 0.0432)), ("lopsided", lop, (0.0244, 0.0258, 0.0355))):
        row(f"bare shift bound, {key} key, first part", math.sqrt(parts[0]), want[0], 4)
        row(f"bare shift bound, {key} key, second part", math.sqrt(parts[1]), want[1], 4)
        row(f"bare shift bound, {key} key, both parts", math.sqrt(sum(parts)), want[2], 4)
    row("model's chance of a signature at unaided Moulin's bound, standard key", IN["factor"] * math.exp(-IN["window"] * 0.05226), 0.581, 3)
    for key, parts, want in (("standard", std, (0.157, 0.195, 0.237, 0.260)), ("lopsided", lop, (0.155, 0.198, 0.244, 0.270))):
        for t, w in zip(DECRYPT, want):
            row(f"least MB, {key} key, {t} signers", least_bytes(t, parts)[0], w, 3)
    _, part, n, p, g1, g2 = least_bytes(17, std)
    row("  standard key, 17 signers: best ratio of the first part", g1, 1.6, 1)
    row("  best ratio of the second part", g2, 12.6, 1)
    row("  its signs a coordinate", n, 1.33, 2)
    row("  its part for signs, MB", part, 0.076, 3)
    row("  its chance of a signature", p, 0.47, 2)
    row("  unaided Moulin over the least MB", 3.44 / least_bytes(17, std)[0], 17.6, 1)
    for t, w in zip(DECRYPT, (0.169, 0.214, 0.263, 0.289)):
        row(f"one ratio for both parts, standard key, {t} signers", least_bytes(t, std, tied=True)[0], w, 3)
    row("  its ratio at 17 signers", least_bytes(17, std, tied=True)[4], 7.8, 1)
    row("equal ratios are best inside a part (1 = yes)", all(convex(t) for t in DECRYPT), 1, 0)
    row("variant: no factor 1 + 1/G in the chance", least_bytes(17, std, root=False)[0], 0.187, 3)
    row("variant: widths and factor 0.908 of 17 signers",
        least_bytes(17, bare_parts("standard key, small set", 17), factor=0.908)[0], 0.208, 3)
    row("variant: values of 44 bits", least_bytes(17, std, sign_bits=92, attempt_bits=88)[0], 0.109, 3)
    row("variant: 44 bits a sign and an attempt", least_bytes(17, std, sign_bits=44, attempt_bits=44)[0], 0.054, 3)
    row("variant: each attempt pays its signs", least_bytes(17, std, each_pays=True)[0], 0.281, 3)
    row("signs alone at unaided Moulin's own widths, MB", K * 162 * signs_of_set("standard key, small set")[2] / 8e6, 0.169, 3)
    most = max((least_bytes(t, parts)[0] * 8e6 / K - (IN["cell"] + IN["opened"])
                / (IN["factor"] * math.exp(-IN["window"] * math.sqrt(sum(parts))))) / (IN["cell"] + DECRYPT[t])
               for parts in (std, lop) for t in DECRYPT)
    row("most signs a coordinate that fit under the least MB", most, 3.23, 2)
    row("signs of the nonce on lines a coordinate of a signature (8.4 an attempt)", 8.4 / ACCEPT[3], 14.5, 1)
    row("signs a coordinate at ratio 165", signs(165), 3.7, 1)

    b, y = 0.05226, 67.0     # an exact test with a pass constant of 2^-5 caps the nonce's length near 67
    row("longest nonce for an exact test with pass constant 2^-5", (5 * LN2 + b * b / 2) / b, 66.3, 1)
    deficit, tail, slack = many(b, y, 160, 1.0, log_attempts=64)
    row("log2 of the share kappa at chi = B^2 / 4K", math.log2(b * b / (4 * K + b * b)), -22.0, 1)
    row("many attempts, B = 0.05226, L = 1: log10 of the signs given away", math.log10(deficit), -9.5, 1)
    row("  log2 of tail", tail, -2654.6, 1)
    row("  log2 of the slack at 2^64 attempts", slack, -2514.2, 1)
    theta = 9 * b
    for cap, want in ((555.0, -10.9), (3e5, -5.4), (1e7, -2.3)):
        short = theta / cap
        loss = additive_loss(short, 160)
        row(f"clipped test, nonce length up to {cap:g}: log10 of the signs given away",
            math.log10(many(short, cap, 160, loss)[0]), want, 1)
    row("  log2 of the share kappa there", math.log2((theta / 555) ** 2 / (4 * K)), -33.9, 1)
    row("  log2 of kappa times 2^59 passes and K", math.log2((theta / 555) ** 2 / (4 * K) * 2 ** 59 * K), 36.6, 1)
    row("  the shorter bound 9 B / 555, times 10^4, rounded down", math.floor(theta / 555 * 1e6) / 100, 8.47, 2)
    row("  the loss L that the rejection theorem gives", additive_loss(theta / 555, 160), 1.004, 3)
    return out


def failures(show):
    bad = 0
    for name, got, want, digits in rows():
        ok = round(got, digits) == round(want, digits)
        bad += not ok
        if show:
            print(f"{'pass' if ok else 'FAIL'} {name}: {got:.{digits}f}")
    return bad


def main():
    global VAR_X
    bad = failures(True)
    std = bare_parts("standard key, small set", 40)
    print("\nMB a party for a later signature       3 of 5, 17 of 25, 67 of 100")
    for name, *v in BUILT + [("the bound, standard key", *(round(least_bytes(t, std)[0], 2) for t in (3, 17, 67)))]:
        print(f"{name}: " + ", ".join("-" if x is None else f"{x:g}" for x in v))
    if "--controls" in sys.argv:
        for key, value in (("cell", 116), ("opened", 46), ("factor", 0.95), ("window", 8.5)):
            old, IN[key] = IN[key], value
            seen = failures(False) - bad
            IN[key] = old
            print(f"control {key} = {value}: {seen} rows fail")
            assert seen > 0
        old, VAR_X = VAR_X, VAR_X * 1.05
        seen = failures(False) - bad
        VAR_X = old
        print(f"control: variance 5% larger: {seen} rows fail")
        assert seen > 0
    assert bad == 0, f"{bad} rows differ"


main()
