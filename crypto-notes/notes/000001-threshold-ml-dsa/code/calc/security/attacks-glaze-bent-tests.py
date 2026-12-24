"""Glaze at 8 of 8: what releases give once the numbers of the test are bent (specs/glaze.md, section 11; code/glaze/core/README.md).

Run: python3 attacks-glaze-bent-tests.py   (about four minutes on four cores)
The model is that of _glaze_signer.py. code/experiments/attacks-glaze shows the first steps on the crates (tests/loads_groups.rs,
loads_engine.rs and loads_keys.rs): groups with a level of 0 or a chain of 4 sign when built by hand (group_plain refuses them), a
rest with one value 1 loads with no list and signs, and a flipped bit in level or window lets attempts with a sum under the row's
level be released once the cheaters take the bent numbers too, since coins of the row are refused. Here the coins follow the bent numbers, and the script goes on to the key.
The coalition reads v = E + theta, the sent score plus its own shares of E. E lies in [0, n ln 2) for a chain of n bits, or far away,
so theta lies in (v - n ln 2, v]. Given theta, a released response has the mean x c (1/2 - theta / B^2). Far from both ends of E
this is zero on average. Near an end it is about 15 x c in size, and least squares gives the rest x. The row's level and chain keep
both ends out of reach.
Part 1. The coordinator names in each block the first passing attempt with v beyond an end, at a level of 0, a chain of 4, and a
window with bit 44 flipped. Controls on the row's numbers: the same two rules, and the first one with its end moved up to 2.2, where
attempts pass. Each line also gives the mean of the responses as a part of the mean that the coalition counts on.
Part 2, not played to the key. A level with bit 40 flipped (0.56 nat), where few attempts serve; a level of 0 with no choice, with
and without weights from v; and the small rest, whose releases keep all of x c. The error falls as the root of the count. It is
printed at two counts beside this rule, with the count at which the same reading reaches the error of part 1. Control: the row,
read as the small rest.
An attempt is scored only if a score within six deviations could make the coordinator name it.
"""
import copy
from scipy import stats
from _glaze_signer import *

KEY = Key(5)
B, ENOUGH, TOP = KEY.num.B, 0.19, 4 * log(2)


def bent(level=None, chain=None, window=None, rest=None):
    key = copy.copy(KEY)
    num = key.num = copy.copy(KEY.num)
    num.level, num.chain, num.window = (old if new is None else new for old, new in ((num.level, level), (num.chain, chain), (num.window, window)))
    num.far = (num.level + num.window // 2 + P // 2) % P
    key.rest = KEY.rest if rest is None else rest
    return key


def unchosen():
    """At level 0 a total score T passes with chance p(T), and the releases keep the part E[p - p'] / E[p] = P(T >= 0) / E[p] of x c."""
    total = np.linspace(-3, 3, 60001)
    mass = stats.norm.pdf(total, -4 * B * B, 8**0.5 * B)
    return mass[total >= 0].sum() / (mass * np.where(total < 0, np.exp(total) * (1 - np.exp(-3.5)), 1 - np.exp(total - 3.5))).sum()


SMALL = np.zeros((L + K, N), np.int64)
SMALL[0, 0] = 1
CASES = {  # the key with its group; the interval of v beyond an end, or the part that the coalition counts on; whether the coordinator chooses by v
    "level 0": (bent(level=0), (-1, 0), True),
    "chain 4": (bent(chain=4), (TOP, TOP + 1), True),
    "window with bit 44 flipped": (bent(window=KEY.num.window ^ 1 << 44), (-1, 0), True),
    "the row, v below 0": (KEY, (-1, 0), True),
    "the row, v above 4 ln 2": (KEY, (TOP, TOP + 1), True),
    "the row, v below 2.2": (KEY, (-1, 2.2), True),
    "level with bit 40 flipped": (bent(level=KEY.num.level ^ 1 << 40), (-1, 0), True),
    "level 0, no choice, weights from v": (bent(level=0), (-1, 0), False),
    "level 0, no choice, no weights": (bent(level=0), unchosen(), False),
    "a rest with one value 1": (bent(rest=SMALL), 1.0, False),
    "the row, read as the small rest": (KEY, 1.0, False),
}


def play(part):
    seed, case, blocks = part
    key, ends, chooses = CASES[case]
    rng, they = np.random.default_rng(seed), Coalition(key)
    me = Signer(key, rng, blocks, 12)
    me.toss(seed)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    others, theta = they.scores(rng, me, pick)
    shares = others - np.rint(theta / UNIT).astype(np.int64)
    if chooses:
        e = centre(shares + me.e[pick], P) * UNIT
        low, high = np.maximum(e - 6 * B, ends[0]), np.minimum(e + 6 * B, ends[1])
        near = (low < high) & (key.num.passes(np.rint((low + theta) / UNIT).astype(np.int64)) | key.num.passes(np.rint((high + theta) / UNIT).astype(np.int64)))
        pick, others, shares = tuple(p[near] for p in pick), others[near], shares[near]
    challenges = Challenges(rng, me.shape)
    sent = me.score(challenges, pick)
    v = centre(sent + shares, P) * UNIT
    named = first_of_each(pick[0], key.num.passes(sent + others) & ((ends[0] < v) & (v < ends[1]) if chooses else True))
    me.prove(named, others[named])
    called, c, cells, z = me.answer(others)
    if isinstance(ends, tuple):  # the mean of 1/2 - theta / B^2 for a normal theta, tilted by the law of E and cut at the near end
        beyond = (v[called] - ends[1] if ends[0] < 0 else ends[0] - v[called]) / B + (B / 2 if ends[0] > 0 else -B / 2)
        gain = np.sign(-ends[0]) * np.exp(stats.norm.logpdf(beyond) - stats.norm.logcdf(beyond)) / B
    else:
        gain = np.full(len(called), ends)
    r = gain[:, None] * challenges.at_roots(tuple(p[called] for p in pick))
    return (they.shown(c, cells, z) * r.conj()[:, None]).sum(0), (abs(r)**2).sum(0), len(called), (gain**2).sum(), 12 * blocks


def read(case, parts, blocks):
    """The estimate of the second part, a text on it, and the counts at which the rule gives the error ENOUGH."""
    top, bottom, count, square, attempts = summed(play, [(s, case, blocks) for s in range(parts)])
    text = f"{case}: {count} releases of 2^{np.log2(attempts):.1f} attempts"
    if not count:
        return None, text, None
    found, rule, x = back(top / bottom), (KEY.num.shown[-1, 0] / TAU / square)**0.5, KEY.honest
    length = (x * x / KEY.num.shown).sum()
    text += f", mean {round((found * x / KEY.num.shown).sum() / length, 2) + 0.0:.2f} (error {(TAU * square * length)**-0.5:.2f})"
    text += f", error {(found - x)[L:].std():.2f} on the second part, {rule:.2f} by the rule"
    return found[L:], text, np.log2(np.array([count, attempts]) * (rule / ENOUGH)**2)


def attack(kind, case, parts, blocks):
    found, text, _ = read(case, parts, blocks)
    report(kind, text, found is not None and Coalition(KEY).forges(found), ("forged", "not forged"))


attack("event", "level 0", 400, 2500)
attack("event", "chain 4", 1200, 5000)
attack("event", "window with bit 44 flipped", 400, 1250)
attack("control", "the row, v below 0", 400, 2500)
attack("control", "the row, v above 4 ln 2", 100, 1250)
attack("control", "the row, v below 2.2", 800, 2500)
for case, parts, blocks in (("level with bit 40 flipped", 80, 5000), ("level 0, no choice, weights from v", 16, 1000),
                            ("level 0, no choice, no weights", 24, 1000), ("a rest with one value 1", 24, 1000)):
    print(read(case, parts, blocks)[1])
    _, text, counts = read(case, 10 * parts, blocks)
    print(f"{text}\n  scaled: this reading reaches {ENOUGH} at 2^{counts[0]:.1f} releases of 2^{counts[1]:.1f} attempts")
print(read("the row, read as the small rest", 240, 1000)[1])
print(f"level 0 keeps {unchosen():.3f} of x c in closed form")
