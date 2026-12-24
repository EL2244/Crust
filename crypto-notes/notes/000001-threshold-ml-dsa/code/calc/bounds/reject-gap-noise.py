"""Figures for proofs/lower-bounds/reject-gap.md, section 4: what sharper bounds on the noise would give in Theorem 16 (1), on the heuristic's set.

Run: python3 reject-gap-noise.py   (about a minute)
The recursion, Lemma 15 and the set of solved errors are those of reject-gap-charged.py. Write the average of Q' pieces as mu + n, and let m bound
its length from below. The theorem takes m - delta for the mean of the projection. As <mu, mu + n> = |mu + n|^2 - <n, mu> - |n|^2, this mean is also at
least m - s (1 + delta / m) - delta^2 / m, if |n| <= delta and the part of n along mu is at most s. The rows differ in delta, s and the errors of counts.
  moments   delta^2 = 8 T d / (p Q') by Markov's inequality and s^2 = 8 T / (p Q') by Chebyshev's, each at chance 1 / (8 T); counts as in the theorem.
  normal    each error stands four normal deviations out: |n|^2 over d / Q', s, the moduli (Rayleigh), and two readings of a rate on Q' / 5 attempts.
  free      the same, with no error in moduli and rates.
  no noise  one pass gives the mean, so all attempts pay for cuts. No bound on the noise gives more on this family of caps.
The last three rows are estimates, with no proof. Each row takes the best Q' and the best caps of a small family.
"""
import math
from pathlib import Path

text = (Path(__file__).resolve().parent / "reject-gap-charged.py").read_text()
C = {}
exec(text[:text.index('\nprint("T =", *SIZES)')], C)
D, Q, TOP, Z = C["D"], C["Q"], -math.log(0.6), 4
RAYLEIGH = math.sqrt(4 / math.pi - 1)      # deviation over mean of a modulus


def errors(kind, t, passes):
    """The share lost on moduli, the mean of the projection from m and p, and the share lost on a rate p."""
    rel = C["slack"](lambda e: 132 * t + 20 * math.log(Q) / e, passes / 160) if kind in ("theorem", "moments") else 0
    square = lambda m, delta, s: m - s * (1 + delta / m) - delta * delta / m
    near = lambda m, p: square(m, math.sqrt(D * (1 + Z * math.sqrt(2 / D)) / passes), Z / math.sqrt(passes))
    return {"theorem": (rel, lambda m, p: m - math.sqrt(8 * t * D / passes), lambda p: rel),
            "moments": (rel, lambda m, p: square(m, math.sqrt(8 * t * D / (p * passes)), math.sqrt(8 * t / (p * passes))), lambda p: rel),
            "normal": (Z * RAYLEIGH / math.sqrt(passes), near, lambda p: 2 * Z * math.sqrt(5 * (1 - p) / (p * passes))),
            "free": (0, near, lambda p: 0), "no noise": (0, lambda m, p: m, lambda p: 0)}[kind]


def forced(t, length, tails, noise):
    moduli, mean, rate = noise

    def falls(loss):
        shift, level = mean((1 - moduli) * length(loss) * math.sqrt(t), math.exp(-loss)), -loss
        if shift <= 0:
            return False
        for tail in tails:
            level += max(0.0, C["lift"](shift, tail, math.exp(level)) + math.log1p(-rate(math.exp(level))))
            if level > 0:
                return True
        return level + C["plain_lift"](shift) > 0
    lo, hi = 0.0, TOP
    for _ in range(20):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if falls(mid) else (lo, mid)
    return lo


def watching(t, length, kind, bits, slants=(0, 0.5, 1, 1.5, 2)):
    best = (0.0, 0)
    for b in bits:
        room, noise = math.log(Q / (2 * t * 2.0**b)), errors(kind, t, 2.0**b)
        for cut in sorted({t - 1, 3 * t // 4}):
            for slant in slants:
                weights = [math.exp(-slant * h / cut) for h in range(cut)]
                best = max(best, (forced(t, length, [math.exp(-room * w / sum(weights)) for w in weights] + [1.0] * (t - 1 - cut), noise), b))
    return best


BITS = {"theorem": range(32, 41, 2), "moments": range(28, 37, 2), "normal": range(24, 33, 2), "free": range(22, 31, 2), "no noise": (0,)}
print("attempts for one pass at T = 9, 13 and 17, with log2 Q' | no choice of challenge | a choice among 2^21")
rows = {kind: [[watching(t, C["heuristic"](k), kind, bits) for t in (9, 13, 17)] for k in (1, 2**21)] for kind, bits in BITS.items()}
for kind, row in rows.items():
    print(kind.ljust(9), " | ".join(" ".join(f"{math.exp(v):.3f} ({b})" for v, b in part) for part in row))
    assert all(len(BITS[kind]) == 1 or BITS[kind][0] < b < BITS[kind][-1] for part in row for v, b in part[1:])
same = watching(17, C["heuristic"](1), "theorem", range(32, 46, 2), (0, 1, 2))[0] - C["watching"](17, C["heuristic"](1), TOP, range(32, 46, 2))
print(f"on the caps of reject-gap-charged.py the first row returns its count within {abs(same):.0e} nats")
assert abs(same) < 1e-5
short = watching(17, C["heuristic"](1), "normal", (18,))[0]
print(f"control, four deviations on 2^18 passes, too few for the mean: {math.exp(short):.3f}")
assert short == 0
