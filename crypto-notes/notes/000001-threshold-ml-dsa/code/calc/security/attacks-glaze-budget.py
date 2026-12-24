"""Glaze at N > T: moves against the budget of the key and against the weights of a rest (proofs/glaze.md, Table 1 and key generation).

Run: python3 attacks-glaze-budget.py   (about two minutes on four cores)
T - 1 parties are corrupt and hold all pieces but s*. The budget is rho^2 over the variance of s* given all estimates and u_0, and
the proof needs it at 1 or less.
Part 1 computes the budget after each move. A budget past 1 voids the premise on the key, and is no forgery.
Part 2, computed: the two rows of ML-DSA-87 at 13 of 19 have one first width. One honest holder on the wider row expands the stream
of s* with Rime's sampler at another variance than the others. The difference of the second parts lies under no test, so releases
show it at the rate of part 4, and this part takes it as known. It uses no second noise, so its budget is a lower bound. Unlike
pieces pass 1 on two streams too, and one stream shows more.
Part 3, at 13 of 19: each of the 19 parties should draw a noise of u_0. The coalition knows all of it if one corrupt party draws
it, or if a dealer keeps it. Control: it knows the noises of its twelve parties.
Part 4, at 5 of 7 with the signer of _glaze_signer.py beside four cheaters: a description names weights on pieces at 63/64 of those
of the share. The rest is short and passes the key check, so the test covers next to nothing, and least squares on c gives s*. The
cheaters take their own pieces off each response, so the signer answers on s* alone. Releases show s* less the rest under a noise
that falls as the root of the count, which the runs test. The last line draws this noise for 2^26 releases, as one normal value at
each root. Control: the least-squares weights of the row.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
from _glaze_signer import *

sys.path.insert(0, str(EXPLORE.parent.parent / "rime" / "reference"))
check, table, core = map(importlib.import_module, ("_glaze_key_check", "_glaze_key_rows", "core"))
rng = np.random.default_rng(9)


def views(t, n, move):
    """The variances, over rho^2, of the prior on s* and of the noises under which the coalition sees it."""
    alpha, noise = table.read(table.ROWS[t, n])
    m = n - t + 1
    groups = [v / (100 if move == "noises named at a hundredth" else 1) for g, v in enumerate(noise, start=1) for _ in range(comb(m, g))]
    return alpha, groups + {"a second u_0": [100, 100], "one noise of the m shows": [Fraction(100 * (m - 1), m)]}.get(move, [100])


print("Part 1: the budget at 13 of 19, 14 of 20 and 17 of 25")
for move in ("as printed", "a second u_0", "one noise of the m shows", "noises named at a hundredth"):
    budgets = [1 / a + sum(1 / Fraction(v) for v in seen) for a, seen in (views(t, n, move) for t, n in ((13, 19), (14, 20), (17, 25)))]
    report("control" if move == "as printed" else "event", f"{move}: " + ", ".join(f"{float(b):.4f}" for b in budgets), min(budgets) > 1, ("past 1", "within 1"))


def joint(first, second):
    """The masses of the pairs of values that one cell, sign and threshold give at two variances."""
    (ta, aa), (tb, ab), mass = core.table(*first.as_integer_ratio()), core.table(*second.as_integer_ratio()), defaultdict(float)
    for cell in range(256):
        cuts = sorted({0, ta[cell], tb[cell], 2**96})
        for low, high in zip(cuts, cuts[1:]):
            x, y = cell if low < ta[cell] else aa[cell], cell if low < tb[cell] else ab[cell]
            mass[x, y] += (high - low) / 2**105
            mass[-x, -y] += (high - low) / 2**105
    return mass


def left(mass):
    """The variance of the first value, given the difference."""
    sums = defaultdict(lambda: np.zeros(3))
    for (x, y), p in mass.items():
        sums[x - y] += p, p * x, p * x * x
    return sum(c - b * b / a for a, b, c in sums.values())


print("Part 2: the variance of a coefficient of the narrower second part given the difference, and the budget with it")
alpha, seen = views(13, 19, "as printed")
narrow = alpha * Fraction(663, 1000)**2
assert not core.ladder(*alpha.as_integer_ratio())  # a value is the cell or its alias, with no fair bits
both, same = joint(narrow, alpha), joint(narrow, narrow)
one, other = defaultdict(float), defaultdict(float)
for (x, y), p in both.items():
    one[x], other[y] = one[x] + p, other[y] + p
for kind, text, mass in (("event", "two rows, one stream", both), ("event", "two rows, two streams", {(x, y): p * r for x, p in one.items() for y, r in other.items()}),
                         ("control", "one row", same)):
    own = 0 if mass is same else (1 - 0.663**2) / float(seen[0])  # the holder on the wider row draws its own noise wider
    budget = 0.663**2 / left(mass) + float(sum(1 / v for v in seen)) - own
    report(kind, f"{text}: {left(mass):.2f} of {float(narrow):.2f}, budget {budget:.3f}", budget > 1, ("past 1", "within 1"))

print("Part 3: the error on the second part of s* as read from u_0")
noises, star = [piece(rng, 100 / 7) for _ in range(19)], piece(rng, float(alpha))
held = np.rint(rng.standard_normal((L + K, N)) * RHO * (50387 * float(alpha))**0.5).astype(np.int64)  # the sum of all other pieces
u0 = held + star + sum(noises)
public = ml.Key(rng, (held + star - u0)[:L], (held + star - u0)[L:])
for kind, known in (("event", 19), ("control", 12)):
    found = u0 - held - sum(noises[:known])
    report(kind, f"{known} noises of 19 known: {(found - star)[L:].std():.1f}", signs(public.pk, (held + found - u0)[:L]), ("forged", "not forged"))


class Five:
    """A key at 5 of 7 and party 0 in the set with the four cheaters 3 to 6, where the hidden piece enters its share whole."""

    def __init__(self, named):
        rng, self.num, signers = np.random.default_rng(10), Numbers(5, 7), {0, 3, 4, 5, 6}
        (alpha, noise), beta = table.read(table.ROWS[5, 7]), check.weights(self.num.row, False)
        pieces = {u: piece(rng, float(alpha)) for u in combinations(range(7), 3)}
        groups = [(0,)] + [(0, i) for i in range(1, 7)]
        noises = {g: piece(rng, float(noise[len(g) - 1])) for g in groups}
        weight = {g: beta[len(g), len(signers & set(g)) - 1] for g in groups}

        def rest(pieces, noises):
            share = sum(6 // len(signers & set(u)) * x for u, x in pieces.items() if 0 in u)
            predicted = sum(weight[g] * (noises.get(g, 0) + sum(x for u, x in pieces.items() if set(g) <= set(u))) for g in groups)
            return (share - ((63 * share + 32 >> 6) if named else (6 * predicted + 2**29 >> 30))) / 6

        self.rest, self.honest, total = rest(pieces, noises), pieces[0, 1, 2], sum(pieces.values())
        self.kappa, self.passes = self.num.check(self.rest)
        self.pieces, self.public = [self.honest, total - self.honest], ml.Key(rng, total[:L], total[L:])
        # What the cheaters can form of the rest, and the factor that turns the sum of it and s* less the rest into the best guess of s*.
        self.known = rest({u: x for u, x in pieces.items() if max(u) > 2}, {g: x for g, x in noises.items() if max(g) > 2})
        hidden = [(weight[g] / 2**30, float(noise[len(g) - 1])) for g in groups if max(g) < 3]
        on_star, spread = (63 / 64, 0) if named else (sum(w for w, _ in hidden), sum(w * w * v for w, v in hidden))
        self.factor = on_star * float(alpha) / (on_star**2 * float(alpha) + spread)


KEYS = {named: Five(named) for named in (True, False)}


def play(part):
    seed, named = part
    key, rng = KEYS[named], np.random.default_rng(seed)
    me, they = Signer(key, rng, 100, 8), Coalition(key)
    me.toss(seed)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    challenges = Challenges(rng, me.shape)
    sent = me.score(challenges, pick)
    others = they.scores(rng, me, pick)[0]
    true = first_of_each(pick[0], key.num.passes(sent + others))
    me.prove(true, others[true])
    called, c, cells, z = me.answer(others)
    at = challenges.at_roots(tuple(p[called] for p in pick))
    return (they.shown(c, cells, z) * at.conj()[:, None]).sum(0), (abs(at)**2).sum(0), len(called)


print("Part 4: the deviation of the fit from s* less the rest on the second part, that by the rule, and the slopes on s* less the rest and on the rest")
for named in (True, False):
    key = KEYS[named]
    assert key.passes
    for parts in (1000, 4000):
        top, bottom, count = summed(play, [(s, named) for s in range(parts)])
        fit, rule = back(top / bottom) / np.sqrt(key.num.shown), (key.num.shown[-1, 0] / TAU / count)**0.5
        parts = np.stack([key.honest - key.rest, key.rest]) / np.sqrt(key.num.shown)
        slopes = np.linalg.lstsq(parts.reshape(2, -1).T[:, :1 + (not named)], fit.ravel(), rcond=None)[0]
        off = (back(top / bottom) - key.honest + key.rest)[L:].std()
        print(f"  {'named weights' if named else 'control, weights of the row'}, {count} releases: {off:.2f}; {rule:.2f}; " + ", ".join(f"{x:.2f}" for x in slopes))
        assert abs(off / rule - 1) < 0.06 and abs(slopes[0] - 1) < 0.12 and abs(slopes[1:]).sum() < 0.15
    sums = (rng.standard_normal((K, 128)) + 1j * rng.standard_normal((K, 128))) * (128 * key.num.shown[-1, 0] / TAU / 2**26)**0.5
    found = ((key.honest - key.rest + key.known)[L:] + back(sums)) * key.factor
    report("event" if named else "control", f"2^26 releases by this rule: error {(found - key.honest[L:]).std():.2f} on s*, of deviation 2.84", Coalition(key).forges(found), ("forged", "not forged"))
