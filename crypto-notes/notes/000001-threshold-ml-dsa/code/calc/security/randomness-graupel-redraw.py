"""Graupel in a variant whose dither comes from the source: copies taken before P3 meet new challenges on one block, and give the key.

Run: python3 randomness-graupel-redraw.py   (about two minutes on four cores)
Parties: those of _graupel.py at 2 of 3, on the ring of six components, which the move does not read. Party 2 is corrupt
and adds no dither. Party 1 is copied after P2, and each copy runs the batch of eight blocks on one approved message.
Rule: the dither is a draw on the batch's string and bid. In the variant each process reads it from its source.
The coordinator relays truly. _graupel_repeat.py has the steps from v, z and t to the key. attacks-graupel-rejected.py has
the slower route by averaging the responses of one nonce.
Under the specified draws a copy repeats y, and two passes give the key once the corrupt party moves its part of w.
Control: processes that start each batch on a new string. The blocks differ, and differences of v are not small.
"""
from multiprocessing import Pool

from _graupel import *
from _graupel_repeat import observe, recover

deal, S, MESSAGE, BLOCKS, COPIES = Deal(2, 3, "redraw", 6), [1, 2], b"approved", 8, 120


class Redrawing(Party):
    def nonce(self, j, bid, X):
        return tuple(noisy(G("source", self.source(48)), use, x) for use, x in (("y", X[:1280]), ("y-prime", X[1280:])))


class Plain(Party):
    def nonce(self, j, bid, X):
        y = ((2 * q * X + Q) // (2 * Q) % q).astype(np.int64)
        return y[:1280], y[1280:]


def opened(kind):
    co, approvals = Coordinator(deal.group), Application()
    approvals.approve(co.g["kid"], S, b"", MESSAGE)
    parties = {1: deal.party(1, kind=kind, application=approvals), 2: deal.party(2, kind=Plain)}
    return co, parties, co.relay(each(parties, "P2", co.relay(each(parties, "P1", co.task(BLOCKS, S)))))


STATE = {kind: opened(kind) for kind in (Party, Redrawing)}


def resumed(n, kind, J=None):
    co, parties, openers = STATE[kind]
    parties = {i: p.clone() for i, p in parties.items()}
    parties[1].source = Source(f"the source of copy {n}")
    each(parties, "End", co.after_P3(each(parties, "P3", openers)))
    return observe(co, deal.t, *session(co, parties, J or range(7 * BLOCKS), MESSAGE))


class Moving(Plain):
    def nonce(self, j, bid, X):
        y, y2 = super().nonce(j, bid, X)
        return y, (y2 + 1000) % q


def responses(kind):
    co, parties, openers = STATE[Party]
    parties = {i: p.clone() for i, p in parties.items()}
    parties[2].__class__ = kind
    each(parties, "End", co.after_P3(each(parties, "P3", openers)))
    v, sent = session(co, parties, range(7), MESSAGE)
    read = lambda j: co.unmask(j, co.sums(j, sent)[1], decode(co.sums(j, sent)[0], 2)) - samplers.offset(co.picked[j][0])
    return {j: (read(j), co.picked[j][3]) for j in v if co.finish(j, sent)}


def anew(n):
    co, parties = Coordinator(deal.group), {1: deal.party(1, kind=Redrawing, source=Source(f"start {n}")), 2: deal.party(2, kind=Plain)}
    prepare(co, parties)
    return session(co, parties, range(7), MESSAGE)[0]


one, two = responses(Plain), responses(Moving)
report("play", "specified draws: two copies give s1 and a forgery", any(forges(deal.pk, s1_from_two(*one[j], *two[j])) for j in one if j in two))
near = lambda runs: all(abs(int(centred(r[j] - runs[0][j], P4))) < 2**35 for r in runs for j in r if j in runs[0])
report("control", "new strings: differences of v on one place of eight batches stay under 2^35", near([anew(n) for n in range(8)]))
first = resumed(0, Redrawing)
J = [j for j in first if first[j][2] is not None]
with Pool(4) as pool:
    later = pool.starmap(resumed, [(n, Redrawing, J) for n in range(1, COPIES)])
print(f"{len(J)} of {len(first)} attempts signed at the first copy; differences of v stay under 2^35: {near([{j: r[j][1] for j in r} for r in [first] + later])}")
least = recover(deal, [first] + later, J)
report("play", f"dither from the source: after {least} copies s1 signs a new message for the stock verifier", least)
