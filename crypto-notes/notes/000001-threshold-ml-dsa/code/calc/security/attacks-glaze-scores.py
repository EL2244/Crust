"""Glaze at 8 of 8: what known scores give (proofs/glaze.md, one toss for each coin, and the drop of a block by public values only).

Run: python3 attacks-glaze-scores.py   (about seven minutes on four cores)
The model is that of _glaze_signer.py. Given its score theta, a released response has the mean x c (1/2 - theta / B^2), so least
squares on this value gives the rest x. The surest coefficients of the second part and t give the first part.
Part 1. In each pool of 100 blocks (4,000 pools for the forgery), a copy of the signer from before Pool2 meets another list and so a second toss. Two shares of a link under two values of lambda' give the
share of E, and the sent score less this share is theta. Control: no copy, and the process refuses a second toss.
Part 2. After Score the caller drops a block if the own score of the called attempt, which was sent under its share of E, lies
under its mean. So each release shows one bit of the score. Control: a caller that drops a block by the lowest bit of the sent score, which is public.
The error falls as the root of the count, and each part prints it at two counts beside this rule, the first too small.
"""
import copy
from scipy import stats
from _glaze_signer import *

KEY = Key(3)
THEY, NUM = Coalition(KEY), KEY.num
B = NUM.B


def play(part):
    seed, move = part
    rng = np.random.default_rng(seed)
    me = Signer(KEY, rng, 100, 12)
    twin = copy.copy(me) if move == "copy" else me
    link, again = me.toss(seed), twin.toss(seed + 10**6)
    me.commit()
    pick = np.nonzero(np.ones(me.shape))
    challenges = Challenges(rng, me.shape)
    sent = me.score(challenges, pick)
    others = THEY.scores(rng, me, pick)[0]
    true = first_of_each(pick[0], NUM.passes(sent + others))
    if move == "secret choice":
        me.retire(pick[0][true][me.theta[true] < -B * B / 2])
    if move == "public choice":
        me.retire(pick[0][true][sent[true] % 2 == 0])
    me.prove(true, others[true])
    called, c, cells, z = me.answer(others)
    at, shares = tuple(p[called] for p in pick), 0
    if again:
        share = (link(at) - again(at)) * pow(link_challenge(seed) - link_challenge(seed + 10**6), -1, P) % P
        shares = (share == me.e[at]).sum()
        gain = 0.5 - centre(sent[called] - share.astype(np.int64), P) * UNIT / B**2
    else:  # the mean of the same value over scores above the mean, after the tilt of the test
        gain = np.full(len(called), -stats.norm.pdf(B) / stats.norm.cdf(B) / B)
    r = gain[:, None] * challenges.at_roots(at)
    return (THEY.shown(c, cells, z) * r.conj()[:, None]).sum(0), (abs(r)**2).sum(0), len(called), (gain**2).sum(), shares


def attack(kind, text, move, parts):
    top, bottom, count, square, shares = summed(play, [(s, move) for s in range(parts)])
    found = back(top / bottom)[L:]
    rule = (NUM.shown[-1, 0] / TAU / square)**0.5
    assert move != "copy" or shares == count
    text += f", {count} releases{', each share of E found' * (move == 'copy')}: error {(found - KEY.honest[L:]).std():.2f} on the second part, {rule:.2f} by the rule"
    report(kind, text, THEY.forges(found), ("forged", "not forged"))


attack("control", "a second toss on a copy, too few", "copy", 1000)
attack("event", "a second toss on a copy", "copy", 4000)
attack("control", "no copy", "none", 4000)
attack("control", "a drop by the own score, too few", "secret choice", 3000)
attack("event", "a drop by the own score", "secret choice", 12000)
attack("control", "a drop by a public bit", "public choice", 12000)
