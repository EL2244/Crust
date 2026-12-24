"""Unaided Moulin with the engine's keys kept across batches: a failed run shows the engine's key, then old masks, then the signing key.

Run: python3 attacks-moulin-unaided-kept-engine-key.py      (it imports code/moulin/unaided/reference and needs a C compiler; about three minutes)
Models: Upload, JointKey and Multiply of specs/moulin-unaided-engine.md on the reference code, at its ring and moduli,
among 17 signers of 25. One signer is honest. The coordinator and the others are the adversary. They know the honest
signer's pads, so pads are left out. The layout has two ciphertexts, each squared (a batch has 24 or more). The first
holds the masks m, and the key loads as in section 7.2 of specs/moulin-unaided.md: signer i sends L_i sh_i - m_i.
The rule: the secrets of the engine live for one session.
The idea that drops it: a signer keeps sk, uk and the result of JointKey, and later batches skip that step. The
elements A_j are then hashed from the name of the session, since one A_j under one sk would show differences of phases.
The move. The first batch runs honestly, and the key loads. In the second, the coordinator adds E_j to the sum ct_j that
it returns, with 2 E_j A_j = -P b_j for a multiple b_j of p0 near Q1 / (16^(j + 1) P). No check reads this sum before
the product share leaves. The share moves by P b_j sk, so its low bits show one digit of each coefficient of sk in base
16, and two pairs show sk. The products are false and the run fails. With sk the honest upload of the first batch gives
its phase, so m_i, so the share of the key. The adversary wins if it signs a fresh message.
Not played: the program and the final check, which come after the share has left.
Control: the same move under the rule. It reads the key of the second session, which opens nothing of the first.
"""
import functools
import importlib
import sys
from pathlib import Path

import numpy as np

from _mldsa65 import K, L, N, Key, centre, forges, lagrange, report

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "moulin" / "unaided" / "reference"))
E, r, crs, toss = (importlib.import_module("moulin." + name) for name in ("engine", "ring", "crs", "toss"))
P, SET, HONEST, SIZE = E.P, list(range(1, 18)), 16, (L + K) * N
LAYOUT = E.Layout(2, [(0, 0), (1, 1)], [np.zeros(r.N, dtype=bool)] * 2)


def session(name):
    crs.A = functools.lru_cache(2)(lambda j: crs.element("ct", name, j, 0, 1, r.N))


class Signer(E.Party):
    """The reference party. With 'kept' it takes over the engine's secrets of an earlier session."""

    def __init__(self, rank, rng, kept=None):
        keys = {step: rng.bytes(64) for step in (1, 2, 3)}
        super().__init__(rank, SET, LAYOUT, b"seed", keys.get)
        self.kept = kept

    def upload(self):
        small = E.dr.small
        if self.kept:
            E.dr.small = lambda dk, name, *rest: getattr(self.kept, name) if name in ("sk", "uk", "e0", "e1") else small(dk, name, *rest)
            self.lk = self.kept.lk
        fields = dict(zip(self.upload_order(), super().upload()))
        E.dr.small = small
        times_p0 = lambda x: r.R(1, np.concatenate([np.zeros((1, r.N), dtype=np.uint64), x.scale(r.PRIMES[0]).res]))
        return {"ct": [times_p0(E.rns_unpack(fields[f"ct{j}"], 4, (r.N,))) for j in range(2)],
                "Ka": E.rns_unpack(fields["Ka"], 2, (r.N,)), "Kb": E.rns_unpack(fields["Kb"], 2, (r.N,))}


def batch(name, signers, ms=None, offsets=None):
    """Rounds 1 to 3. Gives the uploads, the true sums and the product shares. The offsets go into the honest signer's reply."""
    session(name)
    total = lambda parts: functools.reduce(lambda a, b: a + b, parts)
    uploads = [s.upload() for s in signers]
    sums = {"ct": [total(u["ct"][j] for u in uploads) for j in range(2)], "Ka": total(u["Ka"] for u in uploads), "Kb": total(u["Kb"] for u in uploads)}
    if ms is None:
        for s in signers:
            s.read_upload(sums)
        opened = r.R.of(2, sum(E.unpack_wide(s.jointkey(r.R.zeros(2, (r.N,))), r.N, 77) for s in signers) * 2 ** 41 % r.Q2).centred()
        ms = E.rnd(opened, E.UPS)
        assert E.within(ms, len(SET) * E.B_KEY) and E.within(opened - E.UPS * ms, len(SET) * E.B_KEY)  # E1
    sums["ms"] = np.asarray(ms, dtype=np.int64)
    for s in signers:
        s.read_upload(sums)
    if offsets:
        signers[HONEST].read_upload(dict(sums, ct=[ct + e for ct, e in zip(sums["ct"], offsets())]))
    lengths = {1: 2 * r.N, 2: 4 * r.N, 3: (12 * len(SET) + 32) * 1024}
    projections = {k: toss.Pi(name, b"toss", k, n) for k, n in lengths.items()}
    shares = [E.unpack_wide(s.multiply(projections)[0], 2 * r.N, s.bt).reshape(2, r.N) for s in signers]
    return uploads, sums, shares


def products_true(signers, shares):
    """The judge: Decode gives the squares of the summed values, under the signers' masks."""
    values = sum(s.slot_shares() for s in signers).astype(object) % P
    masks = sum(np.array(s.hw, dtype=object) for s in signers) * r.N
    return bool(((E.decode(sum(shares) % 2 ** signers[0].bt, LAYOUT, signers[0].bt) - masks - values * values) % P == 0).all())


# The adversary.
def invert(a):
    """The inverse of a ring element modulo each prime, by multiplying with conjugates until a constant is left."""
    inverse, step = r.R.of(1, np.eye(1, r.N, dtype=np.int64)[0]), 1
    while step < r.N:
        other = r.R(1, a.res.copy())
        other.res[:, step::2 * step] = (-a).res[:, step::2 * step]
        inverse, a, step = inverse * other, a * other, 2 * step
    return r.R(1, np.stack([r._mulmod(v, np.uint64(pow(int(c), -1, p)), p) for v, c, p in zip(inverse.res, a.res[:, 0], a.primes)]))


def offsets():
    p0 = r.PRIMES[0]
    return [invert(crs.A(j).scale(2)).scale(-P * p0 * E.rnd(r.Q1, 16 ** (j + 1) * P * p0)) for j in range(2)]


def read_engine_key(corrupt, sums, share):
    bt, sk = corrupt[0].bt, 0
    for j in range(2):
        known = E.dp_terms(sums, LAYOUT)[j] + corrupt[0].ds(j, r.R.of(1, sum(s.sk for s in corrupt)), r.R.of(1, sum(s.lk for s in corrupt)))
        place = (share[j].astype(object) * r.Q1 + (known.ints() * pow(P, -1, r.Q1) % r.Q1 << bt)) * P % (r.Q1 << bt)  # sk / 16^(j + 1) of a turn
        sk = sk + 16 ** j * (E.rnd(place * 16 ** (j + 1) - sk * (r.Q1 << bt), 16 ** j * (r.Q1 << bt)) % 16)
    return centre(sk, 256).astype(np.int64)


def play(seed, kept):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    coefficients = [np.concatenate([key.s1.ravel(), key.s2.ravel()]).astype(object)] + [rng.integers(0, P, SIZE).astype(object) for _ in SET[1:]]
    weighted = [w * sum(a * i ** k for k, a in enumerate(coefficients)) % P for i, w in zip(SET, lagrange(SET, 0, P))]
    first = [Signer(rank, rng) for rank in range(len(SET))]
    uploads, sums, shares = batch(b"first", first)
    good, old_a = products_true(first, shares), crs.A(0)
    loaded = (weighted[HONEST] - first[HONEST].slot_shares()[0, :SIZE]) % P  # the honest signer's message of the loading
    second = [Signer(rank, rng, first[rank] if kept else None) for rank in range(len(SET))]
    _, sums, shares = batch(b"second", second, sums["ms"] if kept else None, offsets)
    sk = read_engine_key(second[:HONEST], sums, shares[HONEST])
    phase = (uploads[HONEST]["ct"][0] - old_a * r.R.of(1, sk)).centred()
    mask = r.slots((phase % P).astype(np.int64))[:SIZE]
    s1 = centre((loaded + mask + sum(weighted[:HONEST])) % P, P)[:L * N].reshape(L, N).astype(np.int64)
    text = (f"products true in the first batch: {good}, in the second: {products_true(second, shares)}; "
            f"the second session's engine key read: {bool((sk == second[HONEST].sk).all())}")
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng), text


for kind, name, kept in (("event", "kept keys", True), ("control", "keys of one session", False)):
    for seed in range(2):
        got, text = play(seed, kept)
        report(kind, f"{name}, seed {seed}: {text}", got)
