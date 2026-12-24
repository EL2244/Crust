"""Unaided Moulin under all rules: one cheater ends a batch at the final check or at the loading of the key (ideas/test-hidden/preprocessing-engine.md).

Run: python3 attacks-moulin-unaided-failed-batches.py   (about two minutes on three cores; needs a C compiler)

The parties are those of the second program, at full size and on the lattice engine (_moulin_unaided_plays.py). Ideal: the links, and the engine of key generation.
Party 3 of three signers adds 1 to the first value of one message. The coordinator is honest. A line names the check that fails and who makes it.
Not played: key generation, resharing, and a replay or a name after the failure.
"""
import numpy as np

import _moulin_unaided_plays as K


def batch(rno, name):
    g = K.Group(K.WHOLE, "failed batches", 3, 4, {3})
    g.keygen()
    s = g.open_batch([1, 2, 3], 4, lattice=True)
    if rno:
        v = s.run(until=rno).values(rno, 3, name)
        s.put(rno, 3, name, K.pack((v + (np.arange(len(v)) == 0)) % K.P, K.P))
    s.run()
    ended = ", ".join("%s at %s" % (c, "party %d" % i if i else "the coordinator") for i, c in sorted(s.aborts.items()))
    return not any(g[i].batches for i in (1, 2)), ended


if __name__ == "__main__":
    ENDS = ("no honest party holds a batch", "the batch stands")
    K.table([("event", "limit: a false share of an opened value in round 5", lambda: batch(5, "open"), ENDS),
             ("event", "limit: a false share at the loading, round 17", lambda: batch(17, "load"), ENDS),
             ("control", "no cheat", lambda: batch(0, ""), ENDS)])
