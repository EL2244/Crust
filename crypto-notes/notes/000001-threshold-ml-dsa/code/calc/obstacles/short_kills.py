"""Numbers of proofs/short-kills.md, and the range of F in proofs/glaze-variants.md.

Run: python3 short_kills.py
It uses the standard library alone. Each line gives a label and a value.
The last part checks Propositions 2 and 3 by exhaustion on small sizes.
"""
import itertools
import math

N1, W, BETA, TAU = 1280, 2**20, 196, 49

# Lemma 1: one placed edge squares the rate of the box.
print("box:", f"{(1 - 2 * BETA / W) ** N1:.3f}", "with one placed edge:", f"{(1 - 2 * BETA / W) ** (2 * N1):.3f}")

# Proposition 2 (b): attempts for the test on z alone, T parts of size eta.
for eta in (4, 1):
    d = 2 * TAU * eta / W
    row = [1 / ((1 - d) ** T * (1 - T * d) + T * d**3) ** N1 for T in (2, 5, 9, 17)]
    print(f"public carry, size {eta}, T = 2, 5, 9, 17:", ", ".join(f"{a:.3g}" for a in row))

# Proposition 3: any shape under the verifier's window.
m = 2 * (2**19 - BETA) - 1
print("any shape:", f"{(m / (m + 2 * BETA)) ** N1:.5f}", "the standard's box:", f"{(m / W) ** N1:.4f}")

# Proposition 4.
print("log2 of the number of challenges:", f"{math.log2(math.comb(256, TAU)) + TAU:.1f}")
print("error term over p at T = 17, 2,816 coefficients:", f"{2 * 2816 * 18**2 * 2.0 ** (40 - 64):.3f}")

# Proposition 5: a square matrix over the ring is singular at some root.
print("log2 of 256/(q - 1):", f"{math.log2(256 / (8380417 - 1)):.1f}")


# Proposition 7. Mills' ratio R(x) = Phi(-x)/phi(x) keeps far tails exact.
def mills(x):
    if x < 3:
        return math.erfc(x / math.sqrt(2)) / 2 * math.sqrt(2 * math.pi) * math.exp(x * x / 2)
    f = x
    for k in range(200, 0, -1):
        f = x + k / f
    return 1 / f


def wait(B, n):
    # With a = -(v + B^2/2)/B the chance is phi(a) (R(a) - R(a + B)), and zeta = -(a + B).
    def log_pi(a):
        return -a * a / 2 - math.log(2 * math.pi) / 2 + math.log(mills(a) - mills(a + B))

    lo, hi = -5.0, 12.0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if log_pi(mid) > -math.log(n) else (lo, mid)
    x = lo + B
    log2_factor = (x * x / 2 + math.log(2 * math.pi) / 2 - math.log(mills(x))) / math.log(2)
    return -x, log2_factor, 1 / mills(x) / B


for lg in (6, 10, 20, 64, 72):
    zeta, factor, lean = wait(0.0619, 2.0**lg)
    print(f"B = 0.0619, 2^{lg} attempts: zeta {zeta:.2f}, factor 2^{factor:.1f}, mean of the response {lean:.0f} shifts")

# The estimate of proofs/glaze-variants.md on the road with one challenge: ln(attempts) = slope T width b0 sqrt(F), with
# b0 = 0.02028 and T = 17. Pieces of 750 bytes that fill 100 kB, and the factor F from which the estimate passes them.
pieces = 100_000 / 750
print("pieces:", int(pieces))
for slope, width in ((8.0, 0.86), (7.9, 0.86), (8.0, 0.85), (8.0, 1.0)):
    print(f"F at slope {slope}, width {width}:", f"{(math.log(pieces) / (slope * 17 * width * 0.02028)) ** 2:.2f}")


# Proposition 2 on one coefficient. A state is (shifts, pieces); exactness ties states into classes, and a class
# may pass only if none of its ties leaves the range. The best rate is the mass of the closed classes.
def best_rate(T, w, betas, split):
    shifts = list(itertools.product(*[range(-b, b + 1) for b in betas])) if split else [(v,) for v in range(-betas[0], betas[0] + 1)]
    alive = {(s, y) for s in shifts for y in itertools.product(range(w), repeat=T)}
    total = len(alive)
    while True:
        dead = set()
        for s, y in alive:
            k = sum(y) // w
            for h in range(T):
                i = h if split else 0
                for v in range(-betas[i], betas[i] + 1):
                    s2 = s[:i] + (v,) + s[i + 1:]
                    y2 = y[:h] + (y[h] + s[i] - v,) + y[h + 1:]
                    if (s2, y2) not in alive or sum(y2) // w != k:
                        dead.add((s, y))
        if not dead:
            return len(alive) / total
        alive -= dead


for T, w, betas in ((2, 12, (1,)), (3, 8, (1,))):
    print(f"one key, T = {T}, W = {w}: best rate", best_rate(T, w, betas, False))
for T, w, betas in ((2, 16, (1, 1)), (2, 20, (1, 2)), (3, 12, (1, 1, 1))):
    ds = [2 * b / w for b in betas]
    bound = math.prod(1 - x for x in ds) * (1 - sum(ds)) + ds[0] * ds[1] * sum(ds)
    rate = best_rate(T, w, betas, True)
    print(f"parts {betas}, W = {w}: best rate {rate:.4f}, bound {bound:.4f}, under the bound: {rate <= bound}")

# Proposition 3: all mass functions with denominators 5 on 7 points, shifts up to 1, a window of 3 points.
worst = 0
for f in itertools.product(range(6), repeat=7):
    if sum(f) == 5:
        worst = max(worst, sum(min(f[z - 1], f[z], f[z + 1]) for z in (2, 3, 4)) / 5)
print("best pass in a window of 3 at shifts up to 1:", f"{worst:.3f}", "bound", f"{3 / 5:.3f}")
