"""Key generation by Table A of proofs/glaze-bound-late.md, for five parties on stock pieces with masked sums, and a verifier.

Pieces, images and masks have the sizes of ML-DSA-65, and a stock verifier judges signatures. Hashes, the KEM and the identity keys are ideal. There is no key check, failed draw, store or load.
"""
import hashlib
import importlib
import sys
from itertools import combinations
from pathlib import Path

import numpy as np

from _bound_late_parties import ALL, total
from _inputs_kit import H, Party, Refused, flow, step, xor

sys.path.append(str(Path(__file__).absolute().parent.parent / "rime"))
ml, combine = importlib.import_module("_mldsa"), importlib.import_module("_steer").combine
PS, Q = ml.SETS[65], ml.Q
HELD = [frozenset(h) for h in combinations(ALL, 3)]
DEALER = {h: sorted(h)[m % 3] for m, h in enumerate(HELD)}


def drawn(low, high, size, *a): return np.random.default_rng(int.from_bytes(H(*a), "little")).integers(low, high, size)
def image(rho, x): return (ml.mat_vec(ml.expand_a(PS, rho), x[:PS.n1] % Q, ml.ZETAS) + x[PS.n1:]) % Q
def unpack(x): return np.unpackbits(np.frombuffer(x, np.uint8), bitorder="little").reshape(-1, 23).astype(np.int64) @ (1 << np.arange(23))
def padded(x, sid, i, sd): return xor(x, flow(len(x), "pad", sid, i, sd))
def dealt(i, j): return [h for h in HELD if DEALER[h] == i and j in h]
def toward(sent, i): return {j: sent[j][1][i] for j in ALL if j != i}
def public(record): return ml.pk_encode(record[4], ml.power2round(unpack(record[5]))[0])


def sign(record, key, m):
    """A signature under the key of the record from a short vector, or none if the vector is no preimage of its t."""
    A, t1, mu = ml.expand_a(PS, record[4]), ml.power2round(unpack(record[5]))[0], ml.message_hash(public(record), b"", m)
    for n in range(40):
        y = drawn(-400000, 400000, PS.n1, "nonce", mu, n)
        w1 = ml.decompose(PS, ml.mat_vec(A, y % Q, ml.ZETAS))[0]
        ctilde = hashlib.shake_256(mu + ml.w1_encode(PS, w1)).digest(PS.ctilde)
        c = ml.sample_in_ball(PS, ctilde)
        out = combine(PS, A, t1, w1, ctilde, c, (y + ml.times(c, key[:PS.n1])) % Q)
        if out:
            return out
    return b""


class Run(Party):
    def __init__(s, net, i, lasting, did, eks, supplied, plant=None):
        super().__init__(net, i)
        s.i, s.lasting, s.did, s.eks, s.plant, s.round, s.others = i, lasting, did, eks, plant, 1, [j for j in ALL if j != i]
        s.run = H("run", lasting["string"], did, i, H("build", lasting["string"], "one", supplied))

    def at(s, now, holds=lambda: True):
        was, s.round = s.round, None
        if was != now or not holds():
            raise Refused("round %d" % now)
        s.round = now + 1

    def root(s, *g): return H("root", s.sid, sorted(g), [s.seeds[h] for h in HELD if set(g) <= h])
    def keyed(s, label, i, j, cm, link, *more): return H(label, s.did, i, j, cm, link, more)

    @step()
    def one(s):
        s.at(1)
        s.coin, s.seeds, s.sent, out = H("draw", s.run, 0), {h: H("draw", s.run, 1, h) for h in dealt(s.i, s.i)}, {}, {}
        s.cm = H("coin", s.did, s.i, s.coin)
        for j in s.others:
            link = s.sent[j] = s.net.encaps(s.eks[j], H("draw", s.run, 2, j))
            box = [xor(s.seeds[h], s.keyed("pad", s.i, j, s.cm, link, h)) for h in dealt(s.i, j)]
            out[j] = (link[0], box, s.keyed("tag", s.i, j, s.cm, link, box))
        return s.cm, out

    @step("cms", "parcels")
    def two(s, cms, parcels):
        got = {j: (parcels[j][0], s.net.decaps(s.lasting["dk"], parcels[j][0])) for j in s.others}
        s.at(2, lambda: cms[s.i] == s.cm and all(parcels[j][2] == s.keyed("tag", j, s.i, cms[j], got[j], parcels[j][1]) for j in s.others))
        s.cms, s.sid = cms, H("view", s.did, cms)
        s.seeds.update({h: xor(x, s.keyed("pad", j, s.i, cms[j], got[j], h)) for j in s.others for h, x in zip(dealt(j, s.i), parcels[j][1])})
        s.want = {j: H("same", s.sid, j, s.i, s.sent[j], s.root(s.i, j)) for j in s.others}
        return xor(s.coin, H("veil", 0, s.sid, s.i, H("parcels", s.sid, s.i, parcels), s.want)), {j: H("same", s.sid, s.i, j, got[j], s.root(s.i, j)) for j in s.others}

    @step("coins", "same")
    def three(s, coins, same):
        s.at(3, lambda: len(coins) == len(ALL) and all(H("coin", s.did, j, coins[j]) == s.cms[j] for j in ALL) and same == s.want)
        toss = flow(64, "toss", s.sid, coins)
        s.rho, s.salt = toss[:32], toss[32:]
        s.carried = sum((drawn(-4, 5, PS.n1 + PS.n2, "piece", s.salt, h, s.root(*h)) for h in dealt(s.i, s.i)), np.zeros(PS.n1 + PS.n2, np.int64))
        masks = sum((1 if j > s.i else -1) * drawn(0, Q, PS.n2, "mask", s.salt, {s.i, j}, s.root(s.i, j)) for j in s.others)
        op = s.plant or ml.pack((image(s.rho, s.carried) + masks * s.keeps("masks of pairs")) % Q, 23)
        s.sd = H("draw", s.run, 3, H("state", s.root(s.i), op))
        s.entry = (H("commit", s.sid, s.i, s.sd), padded(op, s.sid, s.i, s.sd))
        return s.entry

    @step("entries")
    def four(s, entries):
        s.at(4, lambda: entries[s.i] == s.entry)
        s.entries, s.lst = entries, H("list", s.sid, entries)
        s.gates = {j: H("gate", s.lst, j, s.i, s.root(s.i, j)) for j in s.others}
        return xor(s.sd, H("veil", 1, s.lst, s.i, s.gates)), {j: H("gate", s.lst, s.i, j, s.root(s.i, j)) for j in s.others}

    @step("sds", "gates")
    def five(s, sds, gates):
        s.at(5, lambda: gates == total(s.gates.values()) and all(H("commit", s.sid, j, sds[j]) == s.entries[j][0] for j in ALL))
        images = [unpack(padded(s.entries[j][1], s.sid, j, sds[j])) for j in ALL]
        if max(x.max() for x in images) >= Q:
            raise Refused("V7")
        record = (s.did, s.sid, s.lst, s.salt, s.rho, ml.pack(sum(images) % Q, 23))
        return record, s.net.sign(s.lasting["sk"], H("id", record), s.i)


class Group:
    """A description, and a coordinator that relays runs on supplied bytes."""

    def __init__(c, net):
        kem, sig = [net.pair("kem") for _ in ALL], [net.pair("sig") for _ in ALL]
        c.net, c.eks, c.vks = net, [x[1] for x in kem], [x[1] for x in sig]
        c.did, c.lasting = H("description", c.eks, c.vks), [dict(string=net.rng.bytes(64), dk=kem[i][0], sk=sig[i][0]) for i in ALL]

    def key(c, supplied, plant=None):
        """It gives record, certificate, the openings and the runs. Party 0 opens to plant, if there is one."""
        runs = [Run(c.net, i, c.lasting[i], c.did, c.eks, supplied[i], None if i else plant) for i in ALL]
        one = [r.one() for r in runs]
        cms = [x[0] for x in one]
        two, sid = [runs[i].two(cms=cms, parcels=toward(one, i)) for i in ALL], H("view", c.did, cms)
        coins = [xor(two[i][0], H("veil", 0, sid, i, H("parcels", sid, i, toward(one, i)), toward(two, i))) for i in ALL]
        entries = [runs[i].three(coins=coins, same=toward(two, i)) for i in ALL]
        four, lst = [r.four(entries=entries) for r in runs], H("list", sid, entries)
        sds = [xor(four[i][0], H("veil", 1, lst, i, toward(four, i))) for i in ALL]
        five = [runs[i].five(sds=sds, gates=total(toward(four, i).values())) for i in ALL]
        return five[1][0], [x[1] for x in five], [unpack(padded(entries[j][1], sid, j, sds[j])) for j in ALL], runs


class Namer(Party):
    """The group, which names a kid once each operator has said that its party loaded the key."""

    def __init__(s, net, listed):
        super().__init__(net, "group")
        s.listed, s.kid = listed, None

    @step("kid", "words", "keys?")
    def count(s, kid, words, keys=None):
        keys = s.listed if s.keeps("words under listed keys") else keys
        if s.kid or len(words) != 5 or not all(s.net.valid(keys[j], words[j], "loaded", kid, j) for j in ALL):
            raise Refused("words")
        s.kid = kid
        return kid


class Verifier(Party):
    def __init__(s, net, did, vks, kid):
        super().__init__(net, "verifier")
        s.did, s.vks, s.kid = did, vks, kid

    @step("record", "certificate", "signature", "message")
    def verify(s, record, certificate, signature, message):
        kid = H("id", record)
        if record[0] != s.did or not all(s.net.valid(s.vks[j], certificate[j], kid, j) for j in ALL):
            raise Refused("V9")
        s.need(the_kid_in_use=kid == s.kid)
        return ml.stock_verify(PS, public(record), b"", message, signature)
