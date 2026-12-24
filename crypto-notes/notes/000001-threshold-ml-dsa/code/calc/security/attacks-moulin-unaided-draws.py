"""Unaided Moulin: three faults of a build that spend a random value twice, keep signatures valid and give the key to a reader of the coordinator's replies.

Run: python3 attacks-moulin-unaided-draws.py   (about three minutes)

The parties are those of the second program, at full size (_moulin_unaided_plays.py), at 2 of 3. All run the same build and nobody is corrupt. The coordinator tells no lie, and in two plays it ends a first run early.
The shared mask lies in the program, and runs on the plain engine. The other faults run on the lattice engine. "The key" means that the adversary signs a message that nobody approved, for the stock verifier.
An event counts only if the build also gives a valid signature on an approved message.
"""
import itertools

import numpy as np

import _moulin_unaided_plays as K
import _moulin_unaided_replay as R
from _moulin_unaided_plays import P, WHOLE
from _moulin_unaided_replay import N, NK

SHARED = K.Rule("the masks on the tags of the key lie in slots of their own (engine, L2); here they are the masks of the digit rows",
                ("program", 'm2 = cx.ct(B.plain_at["m2"])', "m2 = concat([row.masks for rows_ in digits for row in rows_])[:2946]"))
KEPT = K.Rule("sk is drawn from the key of the session (engine, Table 3); here from the lasting coin secret",
              ("lattice", "keys = lambda step: run.engine_key(", 'keys = lambda step: run.hk if step == "kept" else run.engine_key('),
              ("engine", 'self.sk, self.uk, self.ck = sm("sk", N),', 'self.sk, self.uk, self.ck = dr.small(self.dk("kept"), "sk", 0, N),'))
SAME = K.Rule("each draw reads a stream of its own (engine, 7); here e0 reads the stream of sk",
              ("engine", 'self.e0, self.e1, self.e4 = sm("e0", N),', 'self.e0, self.e1, self.e4 = sm("sk", N),'))
TEXT = b"pay one coin"
S = [1, 2]
ring, E, power = WHOLE.ring, WHOLE.engine, WHOLE.field.power


def spend(g, s, more=2):
    """One request for each attempt of the batch. Gives the opened commitments W, the number of valid signatures and a remark on them. If none signs, the count comes from a further batch."""
    sid, W, good = s.out[0], {}, 0
    for a in sorted(g.coord.batches[sid].att):
        run = g.open_sign(S, sid, [a], K.framed(TEXT)).run()
        W[a] = R.opened(run, 1, "online-1", 768)
        good += any(o["sig"] and K.judge_valid(g.pk, TEXT, o["sig"]) for o in run.out[0].values())
    if more and not good:
        return W, *spend(g, g.open_batch(S, lattice=s.lattice).run(), more - 1)[1:]
    return W, good, "%d of %d attempts give valid signatures" % (good, len(W))


def shared_mask(b):
    """W less the loaded difference is the mask of the digit rows, which opens the tags chi s_j. Each of the 729 values of the first element gives a guess of chi, and the guesses that make the elements short are tried."""
    g = K.Group(b, "shared", 2, 3)
    g.keygen()
    W = {}
    while list(W)[:2] != [0, 1]:                                    # the first two attempts must not be void
        s = g.open_batch(S).run()
        W, good, remark = spend(g, s)
    load = R.opened(s, 17, "load", NK + 1536)
    tags = ((load[2949:2949 + 1536] + np.concatenate([W[0], W[1]]) - load[NK:]) % P).reshape(512, 3)[:427]
    over = K.finv(tags[0])
    for head in itertools.product(range(-4, 5), repeat=3):
        inverse = K.fmul(np.array(head) % P, over)                  # 1/chi, if the first element is head
        if any(head) and np.abs(K.centred(K.fmul(tags[1], inverse), P)).max() <= 4 and K.judge_key(g.pk, K.centred(K.fmul(tags, inverse[None]), P).ravel()[:1280]):
            return good > 0, remark
    return False, remark


def gaps(first, second, places):
    """Under one secret, the difference of two sums of ciphertexts is the difference of their phases."""
    a, b, out = first.got[1][0], second.got[1][0], {}
    for j in sorted({int(j) for j, _ in places}):
        x = (E.rns_unpack(a["ct%d" % j], 4, (N,)) - E.rns_unpack(b["ct%d" % j], 4, (N,))).scale(ring.PRIMES[0])
        out[j] = ring.slots((ring.R(1, np.concatenate([np.zeros((1, N), dtype=np.uint64), x.res])).centred() % P).astype(np.int64))
    return R.at(out, places)


def kept_keygen(b):
    """The coordinator ends a first key generation once the cubes are open, and the retry passes. A source is one of three roots of its cube, and the difference of two sources picks both roots."""
    g = K.Group(b, "kept", 2, 3)
    first = g.open_keygen(True).run(until=6)
    second = g.keygen(True)
    B = R.layout("key", 0, False, 0)
    d = gaps(first, second, [B.twin_at["trit", t][1] for t in range(5632)])
    a, a2 = (power(R.opened(s, 5, "open", 5632), WHOLE.params.CUBE_E) for s in (first, second))
    trit = np.zeros(5632, dtype=np.int64)
    for k, k2 in itertools.product(range(3), repeat=2):
        w, w2 = (pow(WHOLE.params.VARSIGMA, e, P) for e in (k, k2))
        trit[(K.mul(a, w) - K.mul(a2, w2) - d) % P == 0] = (0, 1, -1)[k2]
    _, good, remark = spend(g, g.open_batch(S, lattice=True).run())
    return good > 0 and K.judge_key(g.pk, (trit[:2816] + 3 * trit[2816:])[:1280]), remark


def kept_batches(b):
    """Two batches. The squares of the sources are open, so (x^2 - y^2)/(x - y) gives x + y. The judge counts the sources of the second batch that are right."""
    g = K.Group(b, "kept batches", 2, 3)
    g.keygen()
    first, second = g.open_batch(S, lattice=True).run(until=4), g.open_batch(S, lattice=True).run(until=4)
    B = R.layout("batch", 4, False, 0)
    places = np.concatenate([np.stack([np.full(o.sum(), j), np.flatnonzero(o)], axis=1) for (j, _), o in zip(B.pairs, B.opened)])
    d, (x2, y2) = gaps(first, second, places), (K.unpack(s.got[3][0]["products"][0], len(places), P) for s in (first, second))
    y = K.mul((K.mul((x2 - y2) % P, power(d, P - 2)) - d) % P, (P + 1) // 2)
    right = int((y == sum(K.judge_memory(second, i)["mpc"].at(places) for i in S) % P).sum())
    _, good, remark = spend(g, second.run())
    return good > 0 and right == len(places), "%d of %d; %s" % (right, len(places), remark)


def over(a, p):
    """1/a in Z_p[Z]/(Z^N + 1). Each step multiplies by the element with Z^k negated, which halves the ring, until a number is left."""
    out = np.eye(1, N, dtype=np.uint64)[0]
    for k in (2**e for e in range(14)):
        other = a.copy()
        other[k::2 * k] = (p - other[k::2 * k]) % np.uint64(p)
        out, a = ring.polymul_mod(out, other, p), ring.polymul_mod(a, other, p)
    return ring._mulmod(out, np.uint64(pow(int(a[0]), -1, p)), p)


def same_stream(b):
    """One key generation. The sum Ka is (ka + 1) sk, and sk opens the masks R."""
    g = K.Group(b, "same", 2, 3)
    s, p = g.keygen(True), ring.PRIMES[1]
    ka = WHOLE.crs.consts()["ka"].res[1].copy()
    ka[0] = (ka[0] + 1) % np.uint64(p)
    sk = K.centred(ring.polymul_mod(E.rns_unpack(s.got[1][0]["Ka"], 2, (N,)).res[1], over(ka, p), p).astype(np.int64), p)
    _, good, remark = spend(g, g.open_batch(S, lattice=True).run())
    return good > 0 and K.judge_key(g.pk, K.centred(R.opened(s, 17, "open", 1280) + R.masks("key", s.got[1][0], sk), P)), remark


def main():
    KEY, SOURCES = ("the key", "no key"), ("the sources of all signs show", "they stay hidden")
    K.table([("event", "sk is kept, two batches", lambda: kept_batches(K.build(KEPT)), SOURCES),
             ("control", "all rules", lambda: kept_batches(WHOLE), SOURCES),
             ("event", "e0 is drawn as sk, one key generation", lambda: same_stream(K.build(SAME)), KEY),
             ("control", "all rules", lambda: same_stream(WHOLE), KEY),
             ("event", "sk is kept, a key generation and its retry", lambda: kept_keygen(K.build(KEPT)), KEY),
             ("control", "all rules", lambda: kept_keygen(WHOLE), KEY),
             ("event", "tags of the key and W share masks, one batch", lambda: shared_mask(K.build(SHARED)), KEY),
             ("control", "all rules", lambda: shared_mask(WHOLE), KEY)])


main()
