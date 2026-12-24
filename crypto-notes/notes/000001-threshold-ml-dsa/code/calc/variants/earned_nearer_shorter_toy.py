"""Rime with earned responses on coded grids, with several short vectors in the file and a pick that ranks by admission, as messages between parties, for the stock ML-DSA-87 verifier (proofs/rime-earned-nearer.md, "A shorter attempt").

Run: python3 earned_nearer_shorter_toy.py   (about two minutes)
It extends the parties of _rime_earned_parties.py, whose rules stand. Plays run at 3 of 5 on replicated pieces, where party 2 is honest. Each must show nothing under all rules, and its event with the rule of its row dropped.
Real: nonces, grids, pads, offsets, picks, sessions and the verifier. Ideal: hashes and the dealer. Draws are in floating point, sums travel as indices and not as halves and words, and rows are not priced.
A play forms its move from messages and public values. Its event may compare these with true values of party 2, and the event on the noise reads true values alone. No play shows the key.
"""
import sys
from math import exp, pi

import numpy as np

import _earned_coded as EC
import _earned_shorter_attempt as SA
from _earned_coded import CELL, Run, World, key, lead, round_coded, syndrome
from _inputs_kit import controls

S = (0, 1, 2)
def sessions(n, number, count, last):
    k = key(number); P = [n.start(i, [k], i < 2) for i in S]; lead.approve(P, k, b"m")
    for _ in range(count):
        x = Run(n, P, k, S); steps = [x.commit, x.open, x.steer, x.refine, lambda: x.reveal(b"m"), x.sign]
        if not all(f() for f in steps[:last]): return
        yield x, P[2].states[x.cms[2][0]]
def leans(n):
    """Event, on public values: the parities of the low indices form words of the code, as the pads ensure, and the refined places lean on the parity of b, the low index plus that of the offset."""
    k = key(n.uses("halves", 44, 45)); P = [n.start(i, [k], i < 2) for i in S]; got, word = [], True
    for _ in range(3):
        x = Run(n, P, k, S)
        if not (x.commit() and x.open() and x.steer() and x.refine()): return False
        got += [(x.low[j][I] + (k.off(x.file, x.named[j], x.low[j])[1][I] + x.r.step[-1]//2)//x.r.step[-1]) % 2 for j, I in x.sets.items()]; word &= not any(any(syndrome((y % 2)[256:], x.r.block)) for y in x.low)
    shares.append(np.mean(got)); return word and abs(np.mean(got) - .5) > .045
shares = []
def early(n): return any(((x.sw[2] - st["index"]) % 2 == 0).all() for x, st in sessions(n, n.uses("word in the pad", 44, 47), 1, 1))
def tops(number):
    """After Open the reply of party 2 and its first seed give its low indices. Event: their parities are those of its true top bits, up to a word."""
    def play(n):
        low = lambda x: (x.sw[2] - x.k.pads(1, 2, x.first[2]))[0] % x.r.n
        return any(not any(syndrome((low(x) % 2 ^ (st["index"][0] % (16*x.r.n)//x.r.n) % 2)[256:], x.r.block)) for x, st in sessions(n, number, 1, 2))
    return play
def bent(n):
    got = [(np.cos(pi*st["err"][:, 256:]/x.r.step[-1]).mean(), exp(-pi*pi*x.r.va/2/x.r.step[-1]**2)) for x, st in sessions(n, 44, 10, 1)]
    cosines.append(np.mean([a for a, _ in got])/got[0][1]); return cosines[-1] < .5
cosines = []
def past(**how):
    def play(n):
        k = key(44); P = [n.start(i, [k], i < 2) for i in S]; lead.approve(P, k, b"m"); x = Run(n, P, k, S, vectors=how.get("vectors", 0))
        return x.commit() and x.open() and x.steer(how.get("first", 0)) and x.refine() and any(e >= k.row.J for j, e in enumerate(x.named) if j in x.fines[2])
    return play
def longer(n):
    """A file with 16 vectors gives more offsets under the bound of the score than the row allows in the mean."""
    k = key(44); P = [n.start(i, [k], i < 2) for i in S]; x = Run(n, P, k, S, vectors=16)
    return x.commit() and x.open() and x.steer() and x.refine() and any(e >= k.row.J for j, e in enumerate(x.named) if j in x.fines[2])
def outside(n): return any(n.unadmitted() for _ in sessions(n, 48, 2, 6))
def block(keeps, n=8, x=3.0, count=60000):
    """The mean cosine of the noise on 14 shortest vectors of the dual, for one block at a coarse step, over its value for a Gaussian."""
    step = CELL//32; var = x*step*step/(2*pi*pi); most = exp(n*SA.ripple(var, 32, "RM(1,3)")); rng = np.random.default_rng(1); k, e, out, four = np.empty(n, np.int64), np.empty(n, np.int64), [], np.array([w for b in range(16) for w in [EC.word(b, 8)] if w.sum() == 4])
    EC.seed(1)
    for _ in range(count):
        if round_coded(rng.integers(0, 8380417, n), var, step, n, most, keeps, True, k, e): out.append((np.cos(pi*(four @ e)/step).mean(), syndrome(k % 2, n)))
    return np.mean([a for a, _ in out])/exp(-x), max(b for _, b in out), len(out)/count*most

if __name__ == "__main__":
    ok, got, tally = [], [], []
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    a, b = block(True), block(False)
    check("one block of eight: all points lie on the grid, the cosine is %.2f of its Gaussian value, and the chance to keep is %.3f over the bound" % (a[0], a[2]), a[1] == 0 and abs(a[0] - 1) < .25 and abs(a[2] - 1) < .02)
    check("control seen to fail: with no redraw the cosine is %.2f of this value" % b[0], b[0] < .5)
    table = [("halves", "scores and gains read half of the index: the set leans on the parities of b, which a word and the named offset fix", [leans]), ("word in the pad", "the pad holds a word of the code: parities show before Open", [early]),
             ("even steps", "the steps are even (a row with the step 33, and one with even steps): top parities show before Reveal, up to a word", [tops(46), tops(44)]), ("word by weights", "the word is drawn by its weight: the noise is not Gaussian", [bent]),
             ("vectors of the row, J from the row", "the length of the file, and J from the row and not from the file, together: an offset past J", [longer]),
             ("admitted", "Sign tests the admission of the pick: a flag on a pair that is not admitted", [outside])]
    idle = [("vectors of the row", "the length of the file alone", [longer]), ("J from the row", "J from the row alone", [past(first=1), longer])]
    class Seen(World):
        def __init__(n, *a): super().__init__(*a); tally.append(n.tally)
    lead.key = key; plan = lead.runs(got, [(41, 16), (42, 16), (49, 8), (43, 6)])
    controls(lambda name, holds: name.startswith("each rule") or check(name, holds), table, idle, plan, Seen)
    print("   share of odd b among the refined places: %.3f on halves, %.3f on whole indices; mean cosine of the noise over its Gaussian value: %.2f by weights, %.2f on uniform words" % (*shares, *cosines))
    for x, t, r in zip(got, tally, (41, 42, 49, 43)):
        r = key(r).row; want = SA.ranked(r.pick[1], r.pick[0], r.admit)[0]
        print("   ML-DSA-%d, %d of %d, widths %g and %g, M %g, K %d, D %d, C %d: %d of %d pass the stock verifier; for each %.1f attempts opened, %.2f responses, %.2f waits, %.1f kB" % x, "| steps %d and %d, blocks %d and %d, %d bytes at Commit | picks admitted %.3f (%.3f)" % (r.n[0], r.n[-1], r.block0, r.block, r.bits, t[1]/t[0], want))
    share = sum(t[1] for t in tally[:4])/sum(t[0] for t in tally[:4]); check("with 0.9 of all pairs admitted, the pick of 7 in 8 is admitted in %.3f of the attempts" % share, share > .93)
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
