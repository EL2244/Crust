"""Graupel, the coin of a batch: without the tests on the own entries the coordinator alone fixes the coin and takes the key.

Run: python3 attacks-graupel-coin.py   (about two minutes on four cores)
Parties: those of _graupel.py at 2 of 3, on the ring of six components, which the move does not read. Nobody is corrupt,
each batch has new strings, and each application approves one message for one signer set.
Rule: the own entry stands in the lists of the coin. Check C2 tests the commitment. The two halves of C3 test the opener
and so, once more, the commitment. The play drops C2 and the first half of C3, and each alone is a control.
Move: the coordinator lists commitments and openers of its own at all places, the same in each batch of eight blocks.
Blocks repeat, and only the dither and so the challenge are new. After the first batch it opens the attempts that
signed. _graupel_repeat.py has the steps from v, z and t to the key. The count is that of this method.
"""
from multiprocessing import Pool

from _graupel import *
from _graupel_repeat import observe, recover

deal, S, MESSAGE, BLOCKS, BATCHES = Deal(2, 3, "coin", 6), [1, 2], b"approved", 8, 124


def batch(n, drop, J=None, own=""):
    """One batch on the coordinator's lists. With own set, each party finds its true commitment or opener at its place."""
    co, parties = Coordinator(deal.group), {}
    for i in S:
        approvals = Application()
        approvals.approve(co.g["kid"], S, b"", MESSAGE)
        parties[i] = deal.party(i, source=Source(f"party {i}, batch {n}"), application=approvals, drop=drop)
    task = co.task(BLOCKS, S)
    openers = {i: seed("the coordinator's opener", 48, i) for i in S}
    cms = {i: G("commit-coin", Hash("task", task), i, openers[i]).read(64) for i in S}
    true = each(parties, "P1", task)
    true = {i: p.P2(co.relay({**cms, i: true[i]} if own == "commitment" else cms)) for i, p in parties.items()}
    sent = {i: p.P3(co.relay({**openers, i: true[i]} if own == "opener" else openers)) for i, p in parties.items()}
    each(parties, "End", co.after_P3(sent))
    return co.bid, observe(co, deal.t, *session(co, parties, J or range(7 * BLOCKS), MESSAGE))


for drop, own in (([], ""), (["C2"], ""), (["C2"], "opener"), (["C3 own"], ""), (["C3 own"], "commitment")):
    try:
        batch(0, drop, own=own)
        stop = None
    except Refuse as refused:
        stop = str(refused)
    move = f"the true {own} at the own place" if own else "the coordinator's entries at all places"
    report("control", f"dropped {drop or 'nothing'}, {move}: the parties stop at {stop}; a batch on this list", not stop)

DROP = ["C2", "C3 own"]
name, first = batch(0, DROP)
J = [j for j in first if first[j][2] is not None]
with Pool(4) as pool:
    later = pool.starmap(batch, [(n, DROP, J) for n in range(1, BATCHES)])
print(f"{len(J)} of {len(first)} attempts signed in the first batch; names of batches in {BATCHES} runs: {len({name} | {b for b, _ in later})}")
least = recover(deal, [first] + [seen for _, seen in later], J)
report("play", f"dropped {DROP}: after {least} batches s1 signs a new message for the stock verifier", least)
