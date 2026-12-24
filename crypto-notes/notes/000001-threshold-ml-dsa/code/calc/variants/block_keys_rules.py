"""What a party's test of the description guards, for the keys of proofs/glaze-block-keys.md (sections 2 and 5). Items 1 to 4 drop a rule, and item 5 only measures the lawful key.

Run: python3 block_keys_rules.py   (a few seconds)
1. The blocks in the other order. 2. A weight at an empty place of Table 2, read as an estimate with no noise. 3. One noise for each member of a group.
4. A listed pair of sizes that is one short of its level. 5. The largest weight of an estimate.
"""
from fractions import Fraction
from math import floor
from random import Random

from _block_keys import *


def hidden(key, j, n=None):
    """sigma_*^2 / rho^2 at rho = 1 for blocks of the sizes n under the families, weights and levels of the key. A set with no holder has no piece."""
    other = key.scaled()
    other.n = n or key.n
    count = np.array([c if p < other.n[b] else 0 for c, (b, p) in zip(other.unseen(j)[0], other.family)])
    m = np.array([sum(c for c, (b, p) in zip(count, other.family) if p + 1 == other.size(b, k)) for k in other.levels])
    other.unseen = lambda _: (count, m + 1e-9)  # a level with nothing hidden then gives a variance near zero
    return other.hidden(j, 1.0)


def short_pair(key, rng, lawful, trials=256):
    """Coalitions that miss two parties i, j of block 0 and hold T - n_0 + 1 of block 1. The level has all of block 0. Released sums show fractions only.
    On the sets without j and without i the honest sums are w s + p_i and w s + p_j. On the lawful set they are one sum, the level value."""
    n, right = key.n[0], 0
    a, b = key.family.index((0, n - 2)), key.family.index((0, n - 1))
    w = Fraction(int(key.weight[key.place(0, n), a]), 256)
    piece = lambda f: Fraction(round(rng.gauss(0, key.alpha[f] ** 0.5 * 2 ** 10)), 2 ** 10)
    noise = lambda: Fraction(round(rng.gauss(0, NOISE * 2 ** 8)), 2 ** 18)
    frac = lambda x: x - floor(x)
    period = 1 / w * w.numerator  # w s modulo 1 fixes s modulo this number
    for _ in range(trials):
        s, p_i, p_j = piece(a), piece(b) + noise(), piece(b) + noise()
        top, below = w * s + p_i + p_j, s + noise()  # the hidden values of this level and of the next one down
        shown = frac(top) if lawful else frac(frac(w * s + p_i) + frac(w * s + p_j) - frac(top))
        steps = int(period * 2 ** 10)
        k = int(shown * steps) * pow(w.numerator, -1, steps) % steps
        guess = Fraction(k - steps * (k >= steps // 2), 2 ** 10)
        right += round(guess - frac(below)) == floor(below)
    return right


if __name__ == "__main__":
    ok, rng = True, Random(1)
    for (t, n), key in list(KEYS.items())[1:]:
        print("%d of %d, blocks of %d and %d" % (t, n, *key.n))
        kept = min(hidden(key, j) for j in key.types)
        swapped = {j: hidden(key, j, key.n[::-1]) for j in range(t - 1 - key.n[0], key.n[1] + 1)}
        low = min(swapped, key=swapped.get)
        ok = ok and kept >= 1 and swapped[low] < 1e-9 and max(swapped.values()) < 0.5
        print("  1. least hidden variance %.4f; blocks swapped: %.2f at type (%d, %d), at most %.2f" % (kept, swapped[low], low, t - 1 - low, max(swapped.values())))
        worst = 1
        for i, (b, p) in enumerate(key.family):
            for g in range(1, min(3, key.n[b] - p) + 1):
                if g not in key.nu[i]:
                    other = key.scaled()
                    other.nu[i][g] = 1e-9
                    worst = min(worst, *(hidden(other, j) for j in key.types))
        ok = ok and worst < 1e-3
        print("  2. an exact estimate at one empty place leaves %.1e at worst" % worst)
        other = key.scaled()
        other.nu = [{g: x / g for g, x in v.items()} for v in key.nu]
        many = min(hidden(other, j) for j in key.types)
        ok = ok and many < 0.6
        print("  3. one noise for each member of a group leaves %.2f" % many)
        top, most = key.n[0], max(v for v, _ in key.kinds(0.663))
        got, control = short_pair(key, rng, False), short_pair(key, rng, True)
        ok = ok and got == 256 and control < 128 and key.rest(0, top, 0.663, top - 1, 30)[0] > most
        print("  4. the pair (%d, %d) on the level (%d, %d): a rest has variance %.2f against %.2f; two fractions give %d of 256 coefficients; the same guess on lawful sets %d"
              % (top - 1, t - top + 1, top, t - top, key.rest(0, top, 0.663, top - 1, 30)[0], most, got, control))
        level = key.all_sign(0.663)[0]
        used = [key.rest(b, k, 1.0, None, 30)[1] for k in key.levels for b in (0, 1)] + [key.rest(b, level, 1.0, key.n[b], 30)[1] for b in (0, 1)]
        big = max(abs(x) for v in used for x in v.values())
        ok = ok and big < 1
        print("  5. the largest least-squares weight of an estimate is %.3f in size" % big)
    print("all checks and controls hold" if ok else "FAILED")
    raise SystemExit(not ok)
