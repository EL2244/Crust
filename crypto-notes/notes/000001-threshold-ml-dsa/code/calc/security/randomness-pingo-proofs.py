"""Pingo: what a second proof from a copied signer shows.

Run: python3 randomness-pingo-proofs.py   (seconds)
Models: the entries of specs/pingo.md, section 8, that the attack reads, at 5 of 5 and true sizes: the masked direction
under the mask of its block, the gap and the roots for (R9) under the masks of content and attempt, and the first value of
the folding under its field mask. A copy scores again on fresh bytes, so its score is rounded the other way in some runs.
kappa times c is a random vector shorter than B. The other entries, the other values of the folding, gates and seals are left out.
Controls: proofs of two attempts, and of two blocks. Mend: the coins of the score come from the content, so both copies send
one proof and leave nothing to solve. The seal on a second attempt is not modelled. code/glaze/shared/tests/copies.rs tests it on the crate.
"""
import hashlib
from math import expm1, floor, isqrt, log

import numpy as np

from _mldsa65 import report

P, STEP, BT, HALF = 2**255 - 19, log(2) / 256, 398162, round(2**26 * 398162**2 * log(2))
THETA = int(2**63 * (1 + 0.0226 * BT / 2**14 + 1e-5 / STEP))
rng = np.random.default_rng(3)
big = lambda v: np.array([int(x) for x in v], dtype=object)
H = lambda *x, size=32: int.from_bytes(hashlib.shake_256(repr(x).encode()).digest(size), "little")
mask = lambda m, *name: sum(2**(m + 43) * ((H(name, U, 0) % 2**32).bit_count() - 17) + H(name, U, 1) % 2**(m + 43) + H(name, U, 2) % 2**(m + 43) + 1 for U in range(6))


def rest(x):
    y = isqrt(x)
    z = isqrt(x - y * y)
    return y, z, x - y * y - z * z


class Attempt:
    def __init__(self, block, k):
        hat, lean = rng.standard_normal(257), rng.standard_normal(256)
        hat /= np.linalg.norm(hat)
        q, r = np.linalg.qr(rng.standard_normal((257, 257)))
        O, self.radius, self.name = q * np.sign(np.diag(r)), np.sqrt(rng.chisquare(257)), (block, k)
        kc = big(np.rint(0.88 * BT * lean / np.linalg.norm(lean)))  # stands for kappa times c
        self.a, k = big(np.floor(8192 * hat + rng.random(257))), np.append(kc, isqrt(BT**2 - kc @ kc))
        self.turned = k @ np.array([big(x) for x in np.rint(O * 2**24)])
        self.y = (-self.radius * k.astype(float) @ O @ hat - BT**2 * STEP / 2**15) / 2**14

    def prove(self, coins):
        y = self.y + (coins.random() + coins.random() - 1) / 2**10
        n = floor(y) + (coins.random() < expm1(STEP * (y - floor(y))) / expm1(STEP))
        self.gap = 2**63 * n + HALF + round(4096 * self.radius) * (self.turned @ self.a)
        leaf = [x + mask(9, "early", self.name[0], t) for t, x in enumerate(self.a)]
        late = [x + mask(m, "late", self.name, t) for t, (x, m) in enumerate(zip((self.gap, *rest(THETA**2 - self.gap**2)), (63, 63, 32, 33)))]
        sent = (n - H("rho", self.name)) % 2**13
        g1, g7 = (H("fold", j, self.name, sent, leaf, late) % P for j in (1, 7))
        first = (self.a[:256] @ (4 * g1 * self.a[:256] + g7 * self.turned[:256]) - H("mu", self.name)) % P
        return dict(sent=sent, leaf=big(leaf), late=late, g1=g1, g7=g7, first=first)


def two_short(x, y, weight=2**28):
    """The short pair (u, v) with 4 (g1 - g1') u + (g7 - g7') v = first - first' modulo P, by Gauss reduction and rounding."""
    if x["g7"] == y["g7"]:
        return None
    inv = pow(x["g7"] - y["g7"], -1, P)
    goal, a, b = (x["first"] - y["first"]) * inv % P, (0, P), (weight, -4 * (x["g1"] - y["g1"]) * inv % P)
    size, near = (lambda v: v[0]**2 + v[1]**2), (lambda p, q: (2 * p + q) // (2 * q) if q > 0 else (-2 * p - q) // (-2 * q))
    while True:
        a, b = (a, b) if size(a) >= size(b) else (b, a)
        m = near(a[0] * b[0] + a[1] * b[1], size(b))
        if m == 0:
            break
        a = (a[0] - m * b[0], a[1] - m * b[1])
    det = a[0] * b[1] - a[1] * b[0]
    s, t = near(goal * b[0], det), near(-goal * a[0], det)
    return (s * a[0] + t * b[0]) // weight, goal + s * a[1] + t * b[1]


def gap(x, y):
    """The gaps that fit the differences of the gap and of its three roots."""
    d, *want = (p - q for p, q in zip(x["late"], y["late"]))
    if not 0 < abs(d) < 2 * THETA:
        return []
    lo, hi = max(-THETA, d - THETA), min(THETA, d + THETA)
    f = lambda e: [p - q for p, q in zip(rest(THETA**2 - e * e), rest(THETA**2 - (e - d)**2))]
    sign = 1 if f(hi)[0] > f(lo)[0] else -1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        lo, hi = (mid, hi) if sign * f(mid)[0] < sign * want[0] else (lo, mid)
    return [e for e in range(lo - 40, lo + 40) if f(e) == want]


shown = lambda t, x, y: two_short(x, y) == (t.a[:256] @ t.a[:256], t.turned[:256] @ t.a[:256])
found, runs, mended = 0, [], 0
attempts = [Attempt(b, k) for b in range(3) for k in range(8)]
for t in attempts:
    x = t.prove(rng)
    first = t.gap
    runs.append(2)
    while (y := t.prove(rng))["sent"] == x["sent"]:
        runs[-1] += 1
    found += shown(t, x, y) and gap(x, y) == [first]
    mended += shown(t, *(t.prove(np.random.default_rng(H("score", t.name) % 2**64)) for _ in range(2)))
report("event", f"two scores on one attempt, after {min(runs)} to {max(runs)} runs: gap, norm and inner product on 256 coordinates in {found} of 24", found == 24)
proofs = [t.prove(rng) for t in attempts]
differ = lambda i, j: all(proofs[i]["leaf"] - proofs[j]["leaf"] == attempts[i].a - attempts[j].a)
report("event", "two attempts of one block: the difference of their directions", all(differ(i, i + 1) for i in range(7)))
report("control", "two attempts of one block: the inner product", shown(attempts[0], proofs[0], proofs[1]) or gap(proofs[0], proofs[1]))
report("control", "two blocks: the difference of directions", differ(0, 8))
report("mend", "coins of the score from the content", mended)
part = rng.random(20000)[:, None] + (rng.random((20000, 19)) + rng.random((20000, 19)) - 1) / 2**10
up = np.floor(part) + (rng.random(part.shape) < np.expm1(STEP * (part % 1)) / expm1(STEP))
print("share of attempts with both roundings within 2, 3, 9 and 19 runs:", ", ".join(f"{(np.ptp(up[:, :r], 1) > 0).mean():.2f}" for r in (2, 3, 9, 19)))
