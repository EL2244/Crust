"""Glaze at 20 of 20: cheaters who steer their true scores switch the test off (proofs/lower-bounds/joint-rounds.md, section 3).

Run: python3 attacks-bounds-glaze-chain.py   (about two minutes on four cores)

The strategies are those of Table 4 there. The row is 20 of 20 of specs/glaze.md, with a higher level than the rows of the table and the range 364 on
kappa against b = 64,403, where they have about 44,500, so the counts differ. The honest signer is that of _glaze_signer.py and keeps
all its steps. The 19 cheaters score truly, by the formula that the proofs test, on a kappa and a latent that the dropped link lets them choose. They know
their total a before the call. The coordinator calls a block only at an attempt where a lies between 2B and 2B + 1 over the level. There the coin no
longer weighs the honest score, and the response keeps its shift c x.
  late kappa  kappa is bound after the toss, under a relation that tests its norm alone. At each root it follows the part of the latent along one phase
              for all, at a mean of 49 kappa^2 of 0.8 B^2.
  in ranges   the same with integer coefficients of size 364, the range of KeyCheck. Such totals are rare, so this line gives their share alone.
  one root    the latents are bound before the toss, which only turns them by a signed monomial and forces the pad entry. All lie on one root, and so
              does kappa, with integer coefficients in this range.
  own hash    each party hashes its own list. A cheater takes kappa = 0, and the list of 2^7 with the best pad entry at one attempt of the block.
Control: forced draws under a kappa from KeyCheck, where such totals do not come, and the coordinator calls any pass.
The inner product in a score keeps the range of the joined form, a cosine of 0.7748. Least squares on the releases gives the rest x with the error
deviation / sqrt(49 releases). Each move runs at two counts, far below the count that rounds. The last columns scale this rule to an error of 0.18 on the
second part, from which attacks-glaze-scores.py forges: the releases, and these over the share of attempts that pass with the test off. A block gives one release.
Ideal, beside the head of _glaze_signer.py: one draw of the cheaters' latents serves 256 attempts, each under a challenge of its own, and a block is as
long as the move needs.
"""
from math import log2, sqrt

from _glaze_signer import *

KEY = Key(3, 20)
THEY, NUM = Coalition(KEY), KEY.num
B, LEVEL, WINDOW, CHEATERS, ROOT, TRIES = NUM.B, NUM.level * UNIT, NUM.window * UNIT, 19, 37, 7
HONEST = np.array([roots(NUM.check(x)[0]).real / NUM.S for x in KEY.pieces[1:]])


PEAK = np.rint(back(np.eye(128)[ROOT] * B * NUM.S * sqrt(128 * 0.2 / TAU) + 0j))
assert abs(PEAK).max() <= 364


def follow(g):
    """kappa at the roots, from the latents g of all cheaters. The phase is that of the leading direction at each root."""
    phase = np.sqrt((g * g).sum(0))
    part = (g * (phase / abs(phase)).conj()).real
    return part * B * np.sqrt(0.8 / TAU / (part**2).mean(1, keepdims=True))


def in_ranges(g):
    phase = g.sum(0)
    for _ in range(5):
        whole = 364 * np.sign(back((g * (phase / abs(phase)).conj()).real + 0j))
        whole[:, 0], whole[:, 128], whole[:, 129:] = 5520, 0, -whole[:, 127:0:-1]
        kappa = roots(whole).real / NUM.S
        phase = (kappa * g).sum(0)
    return kappa


def totals(move, rng, c):
    """The sum of the cheaters' true scores under the challenges c, or minus infinity where a score has no value or leaves its range."""
    pads = rng.standard_normal((len(c), CHEATERS))
    if move == "own hash":
        return (B * special.ndtri(rng.random(pads.shape) ** 2.0**-TRIES) - B * B / 2).sum(1)  # the largest of 2^TRIES normal values
    if move == "one root":
        kappa, turns = np.tile(roots(PEAK).real / NUM.S, (CHEATERS, 1)), TURNS[rng.integers(2 * N, size=pads.shape), ROOT]
        along = kappa[:, ROOT] * (c[:, ROOT, None] * (sqrt(128 * N) * turns).conj()).real / 128
    else:
        g, pads = roots(rng.standard_normal((CHEATERS, N))), pads[:1]
        kappa = HONEST if move == "forced" else follow(g) if move == "late kappa" else in_ranges(g)
        along = (c @ (kappa * g.conj()).T).real / 128
    room = B * B - abs(c)**2 @ (kappa**2).T / 128
    inner_product = -along - np.sqrt(np.maximum(room, 0)) * pads
    fits = (room >= 0) & (abs(inner_product) <= 0.7748 * B * np.sqrt(N + pads**2))
    return np.where(fits.all(1), (inner_product - B * B / 2).sum(1), -np.inf)


def gain(a):
    """The mean share of the shift in a release at the total a: 1/2 - theta / B^2 over honest scores that the coin lets pass."""
    theta = -B * B / 2 + B * np.linspace(-7, 7, 141)
    over = a[:, None] + theta - LEVEL
    mass = np.exp(-np.linspace(-7, 7, 141)**2 / 2) * (np.exp(np.minimum(over, 0)) - np.exp(over - WINDOW))
    return 0.5 - mass @ theta / mass.sum(1) / B**2


def play(part):
    seed, move, attempts = part
    rng = np.random.default_rng(seed)
    me = Signer(KEY, rng, 256, attempts)
    me.toss(seed)
    me.commit()
    challenges = Challenges(rng, me.shape)
    a = np.array([totals(move, rng, challenges.at_roots((slice(None), k))) for k in range(attempts)]).T
    off = (a >= LEVEL + 2 * B) & (a < LEVEL + 2 * B + 1)
    pick = np.nonzero(off if move != "forced" else np.ones(me.shape))
    sent = me.score(challenges, pick)
    others = (NUM.exponentials(rng, len(sent)) - me.e[pick] + np.rint(a[pick] / UNIT).astype(np.int64)) % P
    first = first_of_each(pick[0], NUM.passes(sent + others))
    me.prove(first, others[first])
    called, c, cells, z = me.answer(others)
    at = tuple(p[called] for p in pick)
    weight = gain(a[at]) if move != "forced" else np.ones(len(called))
    r = weight[:, None] * challenges.at_roots(at)
    passed = NUM.passes(sent + others).sum() if move != "forced" else 0
    return (THEY.shown(c, cells, z) * r.conj()[:, None]).sum(0), (abs(r)**2).sum(0), len(called), (weight**2).sum(), a.size, off.sum(), passed


forced = special.log_ndtr(-(LEVEL + 2 * B + CHEATERS * B * B / 2) / (B * sqrt(CHEATERS))) / log(2)
print(f"B = {B:.4f}, level {LEVEL:.3f}; forced draws reach the level plus 2B in 2^{forced:.1f} of the attempts, by the normal tail")
print("move | attempts; share with the test off; releases; share of the rest in the estimate; error over rule; releases and attempts for an error of 0.18")
for move, attempts, sizes in (("late kappa", 512, (48, 192)), ("one root", 64, (32, 128)), ("own hash", 1, (24, 96)), ("in ranges", 1024, (64,)), ("forced", 200, (128,))):
    for parts in sizes:
        top, bottom, count, square, tried, off, passed = summed(play, [(s, move, attempts) for s in range(parts)])
        found, rule = back(top / bottom), np.sqrt(NUM.shown / TAU / square)
        part = (found * KEY.honest / rule**2).sum() / (KEY.honest**2 / rule**2).sum()
        spread, error = (KEY.honest**2 / rule**2).sum() ** -0.5, ((found - part * KEY.honest) / rule).std()
        text, need = f"{move} | 2^{log2(tried):.1f}; " + (f"2^{log2(off / tried):.1f}" if off else "none"), log2(count * (rule[-1, 0] / 0.18)**2)
        if move == "in ranges":
            print(f"share   | {text}, from {off} attempts; -; -; -; 2^{need:.0f}, 2^{need + log2(tried / passed):.0f}")
            continue
        assert abs(error - 1) < 0.05
        text += f"; {count}; {part:.2f} +- {spread:.2f}; {error:.2f}"
        if move == "forced":
            report("control", text, abs(part) > 3.5 * spread, ("the shift shows", "no shift"))
        else:
            releases = need
            report("event", f"{text}; 2^{need:.1f}, 2^{need + log2(tried / passed):.1f}", abs(part - 1) < 3.5 * spread < part, ("the shift shows", "no shift"))
print(f"A block of this row has 296 attempts (specs/glaze.md, Table 1), so these releases take 2^{releases + log2(296):.1f} attempts or more")
