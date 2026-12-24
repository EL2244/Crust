"""Nunatak on oblivious transfer: the rule that a failed test ends the session, on digits of a whole byte (proofs/nunatak-ot.md).

Run:  python3 carried_digits.py          (under five minutes)

The parties are those of carried_inputs.py, where digits lie below 8. Here the 45 digits of a verifier are uniform on all bytes. Tags on blocks are real, and adders, proofs, transfers and channels are ideal.
In each batch the cheater enters 1 more at one place of its mask blocks and takes a guess of this digit off its tags. The batch passes only on the right guess. With all digits it puts true tags on false sums.
"""
import sys

import _carried_signer
from _carried_plays import *

_carried_signer.DIG = BYTE = 256


def clear(r):
    """Drops what only ended batches hold, to spare memory."""
    r.forget()
    r.net.links.clear()
    r.net.ideal = {k: v for k, v in r.net.ideal.items() if isinstance(k[0], str)}
    passed = {x[0] for x in r.atts}
    r.true = {k: v for k, v in r.true.items() if k[k[0] == "att"] in passed}
    own = r.view(r.S[1])      # the cheater tests nothing, so it has kept the items of all batches
    own.update({k: {x: v for x, v in own[k].items() if x[0] in passed} for k in ("nonces", "atts", "marks")})


def play(net):
    """Gives the batches that the cheater ran, the digits that it found, whether these are the digits of the verifier, and whether a false release followed."""
    r = start(net)
    cheat, found, first = r.ps[r.S[1]], {22: [], 23: []}, r.n
    for part, places in enumerate(found):
        for p in range(places):
            at = (np.arange(places) == p)[:, None]
            for d in range(1, BYTE):
                cheat.lie.update({"cols": lambda x: x + at if x.shape[-2:] == (places, COMBOS) else x, "batch tags": lambda t, j: [(x - d * at) % Q if i == part else x for i, x in enumerate(t)]})
                passed = r.batch(new=1, na=1) is not None
                clear(r)
                if passed:
                    break
                if r.view()["dead"]:      # the adversary learns each end
                    return r.n - first, sum(map(len, found.values())), False, False
            else:
                d = 0
            found[places].append(d)
    cheat.lie.clear()
    batches, D = r.n - first, {m: np.array(x) for m, x in found.items()}
    return batches, 45, all((D[m] == r.view()["D"][m]).all() for m in D), forged(r, D)


good = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    good.append(holds)


batches, count, right, false = play(Ideal(0, ["failure ends"]))
check("without the rule %d batches give %d digits, which are those of the verifier, and a false release follows" % (batches, count), right and false)
kept = [play(Ideal(i)) for i in range(20)]
check("under the rule the session ends after %d batches in 20 plays, with %d digits found and no false release" % (sum(x[0] for x in kept), sum(x[1] for x in kept)), not any(x[2] or x[3] for x in kept))
sys.exit(0 if all(good) else 1)
