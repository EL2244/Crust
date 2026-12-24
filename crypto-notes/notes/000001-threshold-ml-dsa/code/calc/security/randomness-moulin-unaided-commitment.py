"""Unaided Moulin: a form in which the coins of a commitment to a check share read the digest alone (security/randomness-moulin-unaided-graupel.md, one good signer).

Run: python3 randomness-moulin-unaided-commitment.py   (about three minutes; it needs a C compiler)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). The batch runs on the lattice engine, and key generation takes the engine as ideal.
Three signers of 3 of 3: party 1 is copied, party 2 is good and runs once, and party 3 and the coordinator are corrupt.
A commitment to x is (fp, pad xor x). If its coins do not read x, two copies on one digest share the pad, and the xor of their commitments is x xor ((x + s) mod P) for the shift s that a false private value causes.
The share that shows still carries the pad labelled check, and it opens in the true run one round later.
"""
import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, WHOLE

COINS = K.Rule("the coins of a commitment to a check share read the committed value (3.1)",
               ("rows", 'run.draw("check", "check-rnd", 0, run.dg, x)', 'run.draw("check", "check-rnd", 0, run.dg)'))
S = [1, 2, 3]


def fits(x, probes):
    return all(x ^ (x + s) % P == d for s, d in probes)


def learned(probes):
    """The bits of x below the top one that pairs (s, d) with d = x xor ((x + s) mod P) show. P is odd, so bit 0 of d tells whether the sum wrapped. A carry that differs from the bit of s hands on the bit of x."""
    known, x = 0, 0
    for s, d in probes:
        s = (s - P * ((s ^ d) & 1)) % 2**44
        carry = d ^ s
        learn = (carry ^ s) & (2**43 - 1)
        known, x = known | learn, x & ~learn | (carry >> 1) & learn
    return known, x


def choose(probes, rng):
    """The first shift wraps if x is large. A later one copies the known bits, which fixes their carries, and differs from a known carry at the next open bit, in the form that allows for this wrap.
    A random shift follows a probe that showed nothing new. With all low bits known, the shift wraps only if the top bit is set."""
    if not probes:
        return P - 2**43 + int(rng.integers(2**40))
    known, x = learned(probes)
    if known == 2**43 - 1:
        return max(1, P - (x | 2**43))
    if known == learned(probes[:-1])[0]:
        return int(rng.integers(1, P))
    after = (known << 1 | 1) & ~known
    plan = x & known | ~(x << 1) & after & 2**43 - 1 | int(rng.integers(2**43)) & ~known & ~after
    return plan + P - 2**43 if (probes[0][0] ^ probes[0][1]) & 1 else plan


def resumptions(ask, rng, chosen=True):
    """Asks for the xor under shifts of three values until each value is fixed. Gives the values and the count, or None if nothing fits."""
    probes = [[], [], []]
    for n in range(1, 41):
        shift = np.array([choose(p, rng) for p in probes]) if chosen else rng.integers(1, P, 3)
        for k, d in enumerate(ask(shift)):
            probes[k].append((int(shift[k]), d))
        found = [[y for y in (x, x | 2**43) if y < P and fits(y, p)] if known == 2**43 - 1 else None for p in probes for known, x in [learned(p)]]
        if any(f == [] for f in found):
            return None, n
        if all(f and len(f) == 1 for f in found):
            return [f[0] for f in found], n
    return None, n


def early_share(b):
    """Party 1 is copied before the reply to round 3. A copy gets the recorded replies, but for three hidden products that key row 0 alone reads, so its digest stays and its check share moves by a known amount."""
    g = K.Group(b, "commitment", 3, 3, {3})
    g.keygen()
    s = g.open_batch(S, lattice=True).run(until=3)
    B, hidden = s.memory(0)["mpc"].B, s.memory(0)["mpc"].field.hidden[1]
    row = B.row_list[0]
    places = [int(hidden[:B.pairs.index((row.keys[2][0][0], ct)) * 16384 + slot].sum()) for ct, slot in row.masks[6:]]

    def again(data):
        replies, shift = data
        delta = np.zeros(int(hidden.sum()), dtype=np.int64)
        delta[places] = shift
        for rno in range(3, 18):
            reply = dict(replies[rno])
            if rno == 3:
                reply["products"] = (reply["products"][0], K.shifted(reply["products"][1], delta))
            s.give(1, reply)
        return s.message(18, 1, "load-commit")[0]
    with K.Copy([g[2]], again) as copy:
        s.run(until=18)
        replies, base = {rno: s.got[rno][1] for rno in range(3, 18)}, s.message(18, 1, "load-commit")[0]

        def ask(shift):
            x = int.from_bytes(WHOLE.channel.xor(copy.resume((replies, shift))[64:], base[64:]), "little")
            return [x >> 44 * k & 2**44 - 1 for k in range(3)]
        got, n = resumptions(ask, np.random.default_rng(3))
    truth = K.unpack(s.run(until=19).memory(0)["run"].uncommit(1, "load-open", base, s.message(19, 1, "load-open")[0]), 3, P)
    return got is not None and got == truth.tolist(), "%d resumptions" % n


def mean_resumptions(chosen, trials=5000):
    rng, counts = np.random.default_rng(2), []
    for _ in range(trials):
        x = rng.integers(0, P, 3).tolist()
        got, n = resumptions(lambda shift: [a ^ (a + int(s)) % P for a, s in zip(x, shift)], rng, chosen)
        assert got == x
        counts.append(n)
    return np.mean(counts)


EARLY = ("the padded check share, before it opens", "nothing fits")
K.table([("event", "coins on the digest alone", lambda: early_share(K.build(COINS)), EARLY),
         ("control", "all rules", lambda: early_share(WHOLE), EARLY)])
print("resumptions for three uniform values, mean of 5,000 trials on the xor alone: %.1f under chosen shifts, %.1f under random ones" % (mean_resumptions(True), mean_resumptions(False)))
