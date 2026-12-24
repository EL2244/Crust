"""Glaze at 8 of 8: what releases give once the joint test is off (proofs/glaze.md, rules that must not be dropped).

Run: python3 attacks-glaze-test-off.py   (about three minutes on four cores)
The model is that of _glaze_signer.py. The plays of code/experiments/attacks-glaze/tests/test_off*.rs end on the crate with an
honest answer on an attempt that the cheaters pick with v_H = E + theta below zero. This script starts from such answers.
The move: a cheater commits to its share of E plus the middle of the window, so each attempt with a small v_H passes the window.
The cheaters read v_H from the honest scores and their true shares, and ask in each block of 12 for the least v_H, if it is
below zero. The dropped rule is (V16), the sum of the link, on one of its four values. Given v_H a response has the mean x c g,
with g = 1/2 - E[theta | v_H] / V for the variance V of theta. Least squares on c g gives the second part of x, whose surest
coefficients and t give the first part. The lean is the mean of the responses along c x, which the judge measures.
Rows marked short are the same attack on too few releases for this solver.
Controls: the same move under (V16); true shares, where the coordinator asks for the passing attempt of least v_H.
Part 2 has one cheater, who sees the sum of seven responses. It runs at two counts, and the rule gives the count for the key.
Part 3 gives the counts for other bounds on v_H by the rule. The rows with eight honest signers are for two lists, with (V3d)
and the toss seed in the content dropped (tests/test_off_lists.rs), where one attempt in eight can be called.
Part 4 computes the chance that an attempt has v_H below zero and passes the level on the scores that T - 1 cheaters prove at
the better end of each shell, as built and with rules on scores dropped. A tree on m masks in equal parts takes at most the
printed count of hash calls for each proof.
"""
import copy
import re
from _glaze_signer import *

KEY = Key(5)
NUM = KEY.num
B, MIDDLE, ENOUGH = NUM.B, NUM.level + NUM.window // 2, 0.2
POINTS = (np.arange(NUM.chain)[:, None] * LN2 + COMB).ravel() * UNIT
MASS, GRID = np.repeat(0.5**np.arange(NUM.chain), 128), np.arange(-1.5, 7, 0.002)


def table(h):
    """g on a grid of v_H, for h honest signers."""
    theta, var = GRID[:, None] - POINTS, h * B * B
    weight = -(theta + var / 2)**2 / (2 * var)
    weight = MASS * np.exp(weight - weight.max(1, keepdims=True))
    return 0.5 - (weight * theta).sum(1) / weight.sum(1) / var


class Linked(Signer):
    def answer(self, proved, own, others, opened):
        """(V16), and then the other steps of Answer."""
        called = self.proved[self.proved >= 0]
        if "link sum" not in self.drop:
            self.retire(self.pick[0][called][(own(called) + others(called)) % P != opened(called)])
        return super().answer(proved)


def seat(i):
    key = copy.copy(KEY)
    key.honest = key.rest = KEY.pieces[i]
    key.kappa = NUM.check(key.rest)[0]
    return key


def coalition(h):
    key = copy.copy(KEY)
    key.pieces = KEY.pieces[h - 1:]
    return Coalition(key)


SEATS, THEY, GAIN = [seat(i) for i in range(7)], {h: coalition(h) for h in (1, 7)}, {h: table(h) for h in (1, 7, 8)}


def play(part):
    seed, h, drop, false = part
    rng = np.random.default_rng(seed)
    honest = [Linked(SEATS[i], rng, 100, 12, drop) for i in range(h)]
    links, pick = [me.toss(seed) for me in honest], np.nonzero(np.ones((100, 12)))
    challenges = Challenges(rng, (100, 12))
    for me in honest:
        me.commit()
    sent = sum(me.score(challenges, pick) for me in honest)
    share = (NUM.exponentials(rng, 1200) - sum(me.e[pick] for me in honest)) % P  # dealt to the cheaters, with masks
    mask, scores = rng.integers(P, size=1200), rng.normal(-B * B / 2, B, (8 - h, 1200)).sum(0)
    leaf = (share + MIDDLE * false) % P
    total, seen = (sent + leaf + np.rint(scores / UNIT).astype(np.int64)) % P, centre(sent + share, P) * UNIT
    least = np.where(NUM.passes(total), seen, 99).reshape(100, 12).argmin(1) + 12 * np.arange(100)
    asked = least[NUM.passes(total[least]) & (seen[least] < (0 if false else 99))]
    link = lambda e: lambda k: mask[k] + link_challenge(seed) * e[k].astype(object)
    own = [lambda k, f=f: f((pick[0][k], pick[1][k])) for f in links]
    opened = lambda k: (sum(f(k) for f in own) + link(share)(k)) % P
    replies = []
    for i, me in enumerate(honest):
        others = (total - me.sent) % P
        me.prove(asked, others[asked])
        rest = lambda k: sum(f(k) for f in own[:i] + own[i + 1:]) + link(leaf)(k)
        replies.append(me.answer(others, own[i], rest, opened))
    called, c = replies[0][:2]
    if not len(called):
        return 0, 0, 0, 0, 0, 0, 0, len(asked)
    z = THEY[h].shown(c, sum(r[2] for r in replies) % 1024 + (h - 1) // 2, sum(r[3] for r in replies) % Q)
    at, g = roots(c), np.interp(seen[called], GRID, GAIN[h])
    r = at * (g if false else np.ones_like(g))[:, None]
    cx = at[:, None] * sum(me.x for me in honest) / (h * NUM.shown)**0.5  # for the judge
    lean = inner(z / (h * NUM.shown)**0.5, cx).sum(), inner(cx, cx).sum()
    return (z * r.conj()[:, None]).sum(0), (abs(r)**2).sum(0), len(called), g.sum(), (g * g).sum(), *lean, len(asked)


def stages(h, drop, false, ends):
    """The sums after each count of parts: blocks, estimate, releases, predicted and measured lean, and the error by the rule."""
    total = 0
    for start, end in zip([0] + ends, ends):
        total = total + np.array(summed(play, [(10**6 * h + s, h, drop, false) for s in range(start, end)]), object)
        top, bottom, count, g, square, along, length, _ = total
        lean = f"lean {along / length:.2f} (standard error {length**-0.5:.2f}, {abs(g) / count:.2f} by the rule)"
        yield 100 * end, back(top / bottom)[L:], count, lean, (h * NUM.shown[-1, 0] / TAU / square)**0.5


def surest(found, error):
    """The likeliest integer for each coefficient under the distribution of a piece, moved off it by the doubt that is left,
    since first_part orders by this distance."""
    values = np.arange(-12, 13)
    weight = special.softmax(-values**2 / (2 * RHO[-1, 0]**2) - (found[..., None] - values)**2 / (2 * error**2), -1)
    return values[weight.argmax(-1)] + 0.49 * (1 - weight.max(-1))


print("Part 1. Seven cheaters.")
x = KEY.pieces[0][L:]
for kind, (blocks, found, count, lean, rule) in zip(("short", "short", "event", "event", "event"), stages(1, ["link sum"], True, [1500, 2000, 2500, 3000, 7000])):
    text = f"{count} releases from {blocks} blocks: {lean}, error {(found - x).std():.3f} ({rule:.3f} by the rule), {(np.rint(found) == x).sum()} of 1536 round right"
    report(kind, text, THEY[1].forges(surest(found, rule)), ("forged", "not forged"))
*_, count, _, _, _, _, asked = summed(play, [(s, 1, [], True) for s in range(100)])
report("control", f"the same move under (V16): {asked} calls in 10000 blocks, {count} releases", count, ("released", "refused"))
for blocks, found, count, lean, _ in stages(1, [], False, [3700]):
    text = f"true shares, {count} releases from {blocks} blocks: {lean}, correlation {np.corrcoef(found.ravel(), x.ravel())[0, 1]:.2f}"
    report("control", text, THEY[1].forges(found), ("forged", "not forged"))

print("Part 2. One cheater.")
x = sum(KEY.pieces[:7])[L:]
for blocks, found, count, lean, rule in stages(7, ["link sum"], True, [80, 320]):
    error = (found - x).std()
    print(f"{count} releases from {blocks} blocks: {lean}, error {error:.2f} ({rule:.2f} by the rule), so an error of {ENOUGH} at 2^{np.log2(count * (error / ENOUGH)**2):.1f} releases")
    assert abs(error / rule - 1) < 0.1

print(f"Part 3. By the rule, for an error of {ENOUGH}: honest signers, bound on v_H, share of blocks, root mean square of g, releases, blocks")
rng = np.random.default_rng(1)
for h, bound in ((1, 0.1), (1, 0), (1, -0.1), (1, -0.2), (7, 0), (7, -0.4), (8, 0), (8, -0.4)):
    v = rng.normal(-h * B * B / 2, h**0.5 * B, (10**6, 12)) + NUM.exponentials(rng, (10**6, 12)) * UNIT
    least = np.where(rng.random(v.shape) < (1 / 8 if h == 8 else 1), v, 99).min(1)
    g = np.interp(least[least < bound], GRID, GAIN[h])
    count = h * NUM.shown[-1, 0] / TAU / (g * g).mean() / ENOUGH**2
    print(f"{h} | {bound} | {len(g) / 10**6:.3f} | {(g * g).mean()**0.5:.1f} | 2^{np.log2(count):.1f} | 2^{np.log2(count * 10**6 / len(g)):.1f}")

print("Part 4. Row, rule dropped, chance of v_H below zero with a pass in one attempt, such releases in 2^72 attempts, hash calls for a proof")
TABLES = (EXPLORE.parent.parent / "glaze/core/src/tables.rs").read_text()
LOW, HIGH = (np.array(re.findall(r"\d+", TABLES.split(name + ": [u32; 63] = [")[1].split("]")[0]), float) / 1024 for name in ("LOW", "HIGH"))
# From the relation and its first set of parameters: slack 0.0036 nat, norm 4,101 of 4,096, 27 of 8,192 positions, 12 bits of work.
DUE, STEP = np.repeat([1 / 32, 1 / 1024], [31, 32]), 0.001
u = np.linspace(-1, 1, 200001)[1:-1]  # the last coordinate of a uniform unit vector
one = np.exp(127 * np.log1p(-u * u))
one /= one.sum()
best = lambda m: one * m * np.cumsum(one)**(m - 1)  # the largest of m
tries = lambda m: 12 + sum(np.log2((8192 - i) / (8192 / m - i)) for i in range(27))
for t in (8, 20):
    num = Numbers(t, t)
    b, n, level = num.B, t - 1, num.level * UNIT
    law = lambda x, mass: np.bincount(np.rint((np.clip(x, -3, 9) + 3) / STEP).astype(int), mass, 6001)  # on steps from -3 on
    proved = lambda low, high, x: 0.0036 - b * b / 2 + b * 4101 / 4096 * np.where(x > 0, high, low) * x
    shells = lambda x, mass: sum(d * law(proved(low, high, x), mass) for d, low, high in zip(DUE, LOW, HIGH))
    v, points = np.arange(-1, 0, STEP) + STEP / 2, (np.arange(2)[:, None] * LN2 + COMB).ravel() * UNIT
    seen = np.exp(-(v[:, None] - points + b * b / 2)**2 / (2 * b * b)) @ np.repeat([1 / 256, 1 / 512], 128) * STEP / (2 * np.pi)**0.5 / b
    for rule, single, m in (("none", shells(u, one), 1), ("degree test, masks on a and -a", shells(abs(u), one), 2), ("degree test, 16 masks on independent directions", shells(u, best(16)), 16),
                            ("forced shell", law(proved(LOW[0], HIGH[-1], u), one), 1), ("a rotation for each party", None, 1)):
        if single is None:  # one u for all, with each end of a shell at its mean
            total, start = law(n * proved(DUE @ LOW, DUE @ HIGH, u), one), -3
        else:
            total, start = np.ones(1), -3 * n
            for _ in range(n):
                total = np.convolve(total, single)
        tail = np.append(np.cumsum(total[::-1])[::-1], 0)
        chance = np.log2(seen @ tail[np.minimum(np.rint((level - v - start) / STEP).astype(int), len(total))])
        print(f"{t} of {t} | {rule} | 2^{chance:.0f} | 2^{chance + 72:.0f} | 2^{tries(m):.0f}")
