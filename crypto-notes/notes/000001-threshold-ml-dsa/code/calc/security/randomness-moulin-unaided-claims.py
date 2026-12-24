"""Unaided Moulin: a copy that is taken as late as round 10 of a batch gives the key with no message, under all rules of the specifications.

Run: python3 randomness-moulin-unaided-claims.py   (about four minutes)

The parties are those of the second program, at full size and on the lattice engine (_moulin_unaided_plays.py). The key comes from a key generation on the plain engine.
Three parties compute. Case A: two are corrupt and one is hit. Case C: one is corrupt, one is hit and one is good. The coordinator puts zeros for the good party's message of round 11 and hands on that party's recorded echo of round 12.
No message is approved. "The key" means that the adversary signs a message for the stock verifier.
"""
import contextlib
import itertools

import numpy as np

import _moulin_unaided_plays as K
import _moulin_unaided_replay as R
from _moulin_unaided_plays import P, WHOLE

S = [1, 2, 3]
ring, E = WHOLE.ring, WHOLE.engine
PRIME = ring.PRIMES[1]


def inverse(a):
    """1/a in Z_p[Y]/(Y^128 + 1), which is a product of fields of p^16 elements."""
    out, e = np.eye(1, 128, dtype=np.uint64)[0], PRIME**16 - 2
    while e:
        out, a, e = ring.polymul_mod(out, a, PRIME) if e & 1 else out, ring.polymul_mod(a, a, PRIME), e >> 1
    return out


def solve(M):
    """Elimination over that ring. M has one column more than unknowns. None if a pivot is missing."""
    n, one = M.shape[1] - 1, np.eye(1, 128, dtype=np.uint64)[0]
    for c in range(n):
        for r in range(c, len(M)):
            inv = inverse(M[r, c])
            if (ring.polymul_mod(inv, M[r, c], PRIME) == one).all():
                break
        else:
            return None
        M[[c, r]] = M[[r, c]]
        M[c, c:] = ring.polymul_mod(M[c, c:], inv[None], PRIME)
        M[c + 1:, c:] = (M[c + 1:, c:] + PRIME - ring.polymul_mod(M[c + 1:, c:c + 1], M[c:c + 1, c:], PRIME)) % np.uint64(PRIME)
    x = np.zeros((n, 128), dtype=np.uint64)
    for c in reversed(range(n)):
        x[c] = (M[c, n] + (PRIME - ring.polymul_mod(M[c, c + 1:n], x[c + 1:], PRIME)).sum(axis=0)) % np.uint64(PRIME)
    return x


def factors(D):
    """The factors of the 128 parts of x in part 0 of D x: part 0 of D, and Z^128 times part 128 - k of D for part k of x."""
    parts = WHOLE.toss.parts_O(D)[:0:-1]
    return np.concatenate([D[None, ::128], np.concatenate([(PRIME - parts[:, -1:]) % np.uint64(PRIME), parts[:, :-1]], axis=1)])


def claims(s):
    """For each opening claim, its factors on the parts of sk and of lk, which a corrupt party holds, and its sum."""
    lanes = s.memory(3)["mpc"].Pb.lanes()
    total = lambda c: sum(E.rns_unpack(s.message(13, i, "cl%d" % c), 1, (128,)).res[1] for i in S) % np.uint64(PRIME)
    return np.stack([np.concatenate([factors(lanes[l, k][0].res[1]), factors(lanes[l, k][1].res[1]), total(12 + 8 * l + k)[None]]) for l in range(3) for k in range(8)])


def picks(bits):
    """Range bits for four attempts: the first candidate, the second or none. The squares that move lie in two ciphertexts, one for the attempts 0 and 1 and one for 1 to 3.
    So the equations of two picks are independent if these differ on both, in candidates or in the number of attempts that stay."""
    names = lambda p: [(sum(map(any, p)), p[:2]), (sum(map(any, p)), any(p[0]), p[1:])]
    seen, out = names(tuple((1, 0) if a else (0, b) for a, b in bits.tolist())), []
    for p in itertools.product(((1, 0), (0, 1), (0, 0)), repeat=4):
        if any(map(any, p)) and not any(name in seen for name in names(p)):
            seen, out = seen + names(p), out + [p]
    return out


def tenth(case, rno=10):
    """A copy before the reply to round 10. Other range bits pick other candidates, so the claims weigh other variables under the same masks.
    Each difference is an exact equation on the 256 parts of sk and lk. With rno = 11 the copy comes one round later, and the ties of round 11 move."""
    g, good = K.Group(WHOLE, "tenth", 3, 3, {2, 3} if case == "A" else {3}), None if case == "A" else 2
    g.keygen()
    s = g.open_batch(S, lattice=True).run(until=rno)
    size = len(R.summed(s, rno, "open"))

    def branch(data):
        values, messages = data
        R.leave(s, good)
        s.step(lambda r, to, reply: {"open": K.pack(np.array(values), P)})
        R.replay(s, good, messages)
        if good:
            s.put(11, good, "open", bytes(len(s.message(11, 1, "open"))))
        s.run(until=13, lie=K.onward)
        return s.aborts.get(1) or claims(s)
    with contextlib.ExitStack() as stack:
        copy, *more = [stack.enter_context(K.Copy([g[i] for i in S if i == good], branch)) for _ in range(3)]       # three forks of one state, to resume side by side
        true = claims(s.run(until=13))
        s.run()
        old = R.recorded(s, good, (12,))
        if rno == 11:
            same = (copy.resume(((R.opened(s, 11, "open", size) + 1) % P, old)) == true).all()
            return not same, "the claims are those of the true run" if same else ""
        told = picks(R.opened(s, 10, "open", 8).reshape(4, 2))[:1 if good else 11]
        got = sum(K.each([lambda c=c, k=k: [c.resume((sum(p, ()), old)) for p in told[k::3]] for k, c in enumerate([copy, *more])]), [])
    if isinstance(got[0], str):
        return False, "the copy stops at %s" % got[0]
    M = (np.concatenate(got) + PRIME - np.tile(true, (len(got), 1, 1))) % np.uint64(PRIME)
    x = solve(M)
    if x is None:
        return False, "the equations do not fix sk"
    sk = -K.centred(x[:128].T.ravel().astype(np.int64), PRIME)
    return K.judge_key(g.pk, K.centred(R.opened(s, 17, "load", 1280) + R.masks("batch", s.got[1][0], sk), P)), "%d resumptions" % len(got)


K.table([("event", "batch, case A, a copy before the reply to round 10", lambda: tenth("A"), ("the key", "no key")),
         ("control", "batch, case C, the same copy", lambda: tenth("C"), ("the key", "no key")),
         ("control", "batch, case A, a copy before the reply to round 11", lambda: tenth("A", 11), ("the claims move", "nothing moves"))])
