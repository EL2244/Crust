#!/usr/bin/env python3
"""Cloned and repeated runs of key generation in Rime: keys from seeds, and repair.
Run: python3 resets-rime-runs.py      (it imports code/rime/reference)

Part 1 plays the move of randomness-rime-keys.py on more parameter sets. An honest run is hit if it is cloned before it
takes the reply to round 3. The clones and the corrupt parties take that reply on a side branch, and a corrupt dealer
hides its own image less the images that it read there. A key is planted if the corrupt parties sign alone under it.
Part 2 makes two keys on one description. Some parties run the second on the bytes of the first, and one helper
answers a device of the adversary under the first key. In part 3 the adversary reads a device that a correct repair
set up under the first key. Honest parties run the reference unchanged, and the adversary
reads only messages and the states of corrupt parties. Signatures go to the verifier of the package cryptography."""
import copy
import importlib
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

CODE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(CODE / "rime" / "reference")]
fips, core, K, repair, suites = map(importlib.import_module, "fips core keygen repair suites".split())
Abort, Record, split, xor, q = core.Abort, core.Record, core.split, core.xor, core.q


def fresh(label, size=32): return fips.shake256(label.encode()).read(size)
def show(parties): return "".join(map(str, sorted(parties))) or "none"
def subsets_of(parties): return [set(x) for size in range(len(parties) + 1) for x in combinations(parties, size)]


def signs_alone(g, s1, tries=24):
    """Whoever knows a short s1 with A s1 near t signs after a few tries, since it need not hide s1."""
    mu = fips.message_hash(g.pk, b"", b"forged")
    for k in range(tries):
        y = core.unpack(fresh(f"forge/{k}", 3200), 20) - 2**19 + 1
        w1 = fips.high_bits(core.image(g.P, g.rho, np.concatenate([y, np.zeros(1536, np.int64)])))
        ctilde = fips.shake256(mu + fips.w1_encode(w1)).read(48)
        c = fips.sample_in_ball(65, ctilde)
        sig = core.combine(g, Record(w1=w1, ctilde=ctilde, c=c), (y + core.times(c, s1)) % q)
        try:
            if sig:
                MLDSA65PublicKey.from_public_bytes(g.pk).verify(sig, b"forged", b"")
                return True
        except InvalidSignature:
            pass
    return False


def group(byte, T, N):
    P = suites.params(suites.suite_of(byte), T, N)
    seeds = {i: fresh(f"identity/{i}") for i in range(1, N + 1)}
    return Record(seeds=seeds, description=K.describe(P, b"clones", [K.identity(s)[0] for s in seeds.values()]))


def to_round_3(G, coins):
    parties, co = {i: K.Party(G.seeds[i], G.description, coins[i]) for i in G.seeds}, K.Coordinator(G.description)
    messages = {i: p.message() for i, p in parties.items()}
    for _ in range(2):
        messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
    return Record(seeds=G.seeds, description=G.description, coins=coins, parties=parties, co=co, m3=messages)


def passing(G, name, kept={}):
    """A run up to round 3 on the first bytes with which an honest run ends well. Parties in kept repeat these bytes."""
    for draw in range(40):
        base = to_round_3(G, {i: kept.get(i) or fresh(f"{name}/{draw}/{i}") for i in G.seeds})
        try:
            base.honest = play(base, set(), set())
            return base
        except Abort:
            continue


def hidden(P, j): return slice(64 * (P.N - j) + K.ids_size(P, j), K.entry_size(P, 3, j))


def play(base, C, hit):
    parties, co, m3 = copy.deepcopy((base.parties, base.co, base.m3))
    P, sets = co.P, core.subsets(co.P.N, co.P.T - 1)
    twins = {i: copy.deepcopy(parties[i]) for i in C | hit}
    side = {i: twins[i].step(reply) for i, reply in copy.deepcopy(co).replies(m3).items() if i in twins}
    read = {}
    for j in filter(lambda j: core.dealt(P, j), twins):
        locks = [split(side[l], 48)[K.gated(P, l).index(j) - len(K.gated(P, l))] for l in K.above(P, j) if P.bound and l in side]
        padded = m3[j][hidden(P, j)]
        clear = xor(padded, co.image_pad(j, xor(side[j][:48], *locks), len(padded)))
        if clear[:64] == bytes(64):
            read.update(zip(core.dealt(P, j), (core.unpack(x, 23) for x in split(clear[64:], K.image_size(P)))))
    cut = [U for U in sets if C <= set(U) and U in read and any(core.dealt(P, i) for i in C)]
    if cut:
        own = min((U for U in sets if core.dealer(P, U) in C), key=lambda U: len(set(U) | C) < P.N)
        c = parties[core.dealer(P, own)]
        at = hidden(P, c.i)
        clear = xor(m3[c.i][at], c.image_pad(c.i, c.opening, at.stop - at.start))
        images = dict(zip(core.dealt(P, c.i), split(clear[64:], K.image_size(P))))
        images[own] = core.pack_mod_q((core.unpack(images[own], 23) - sum(read[U] for U in cut)) % q)
        clear = clear[:64] + b"".join(images.values())
        m3[c.i] = m3[c.i][:at.start] + xor(clear, c.image_pad(c.i, c.opening, len(clear))) + m3[c.i][at.stop:]
        c.mine = m3[c.i][:at.stop], b""
    size = K.secret_size(P) + 64
    for i in C:  # A corrupt party certifies an empty box, with no test.
        parties[i].certify = lambda p=parties[i]: bytes(size) + K.identity_sign(
            p.seed, b"certify", K.certified(K.group(p.d, p.views[4], p.public), p.i, bytes(size)), bytes(32))
    messages = m3
    for _ in range(2):
        messages = {i: parties[i].step(reply) for i, reply in co.replies(messages).items()}
    return Record(data=co.recovery_data(messages), cut=cut, twins=twins, parties=parties)


def outcome(base, C, hit):
    try:
        r = play(base, C, hit)
        g = [K.recover(base.seeds[i], base.description, r.data) for i in base.seeds if i not in C][0].g
    except Abort:
        return "refused"
    known = {U: seed for i in C for U, seed in r.twins[i].seeds.items()}
    s = sum(core.piece(g.P, seed, g.sid, U) for U, seed in known.items())
    return "planted" if signs_alone(g, s[:1280]) else "cut" if r.cut else "whole"


print("Part 1. Each line plays every set of hit runs beside each listed corrupt set.")
print("The rule: a plant needs N - T + 1 corrupt parties and hits of the T - f lowest-numbered honest parties, or with locks of all.")
print("set | T of N | corrupt sets | locks | plays | planted | cut, not planted | whole | refused | as the rule | least hits that plant")
seen = []
for byte, T, N, corrupt, options in [(11, 2, 3, "1 3", (0, 1)), (11, 3, 4, "12 24 34", (0, 1)), (7, 4, 5, "45 24", (0, 1))]:
    for bound in options:
        base, results = passing(group(byte + suites.BOUND * bound, T, N), "run"), []
        for C in ({int(x) for x in word} for word in corrupt.split()):
            honest = sorted(set(base.seeds) - C)
            needed = set(honest if bound else honest[:T - len(C)])
            results += [(outcome(base, C, hit), len(C) > N - T and needed <= hit, len(hit), hit == set(honest)) for hit in subsets_of(honest)]
        count = [sum(r[0] == word for r in results) for word in ("planted", "cut", "whole", "refused")]
        agree = sum((r[0] == "planted") == r[1] for r in results)
        least = min((r[2] for r in results if r[0] == "planted"), default="none")
        print(f"{byte} | {T} of {N} | {corrupt} | {'yes' if bound else 'no'} | {len(results)} |", " | ".join(map(str, count)), f"| {agree} | {least}")
        assert agree == len(results)
        seen += [(bound, *r) for r in results]
print("control, the rule 'locks stop every plant' is broken in", sum(b and r == "planted" for b, r, *_ in seen), "plays")
print("control, the rule 'a plant needs hits of all honest runs' is broken with no locks in", sum(not b and r == "planted" and not every for b, r, _, _, every in seen), "plays")


def second_key(byte, T, N, C, repeat, helper, p):
    """Key A, then key B with the bytes of A at the parties in repeat. The helper answers a device of the adversary
    for party p under A alone. Gives whether the corrupt parties then sign alone under B."""
    G = group(byte + suites.BOUND, T, N)
    A = passing(G, "first")
    B = passing(G, "second", {i: A.coins[i] for i in repeat})
    a = K.recover(G.seeds[helper], G.description, A.honest.data)
    g = K.check(B.honest.data)
    assert a.g.gid != g.gid and a.g.pk != g.pk
    ek, dk = fips.kem_keygen(fresh("own/d"), fresh("own/z"))
    message = repair.assist(G.seeds[helper], a, p, ek, lambda *_: True)
    ct = message[2:1570]
    got = dict(zip(core.common(g.P, helper, p), split(repair.wrap(fips.kem_decaps(dk, ct), a.g.gid, helper, p, ct, message[1570:]), 32)))
    assert all(got[U] == a.seeds[U] for U in got)
    known = got | {U: seed for i in C for U, seed in B.honest.parties[i].seeds.items()}
    s = sum(core.piece(g.P, seed, g.sid, U) for U, seed in known.items())
    return signs_alone(g, s[:1280])


print("\nPart 2. One wrong confirmation under key A, beside T - 1 corrupt parties, with locks. Do they sign alone under key B?")
print("set | T of N | corrupt | dealer of the piece they lack | repeat their bytes in B | sound runs in B | helper, for party | sign alone under B")
for byte, T, N, C, repeat, helper, p in [(11, 2, 3, {3}, {1}, 2, 1), (11, 2, 3, {3}, {2}, 2, 1), (11, 2, 3, {3}, set(), 2, 1),
                                         (11, 3, 5, {4, 5}, {1}, 2, 3), (11, 3, 5, {4, 5}, {2, 3}, 2, 3),
                                         (7, 3, 5, {4, 5}, {1}, 2, 3), (7, 3, 5, {4, 5}, set(), 2, 3)]:
    honest = set(range(1, N + 1)) - C
    won = second_key(byte, T, N, C, repeat, helper, p)
    print(f"{byte} | {T} of {N} | {show(C)} | {min(honest)} | {show(repeat)} | {show(honest - repeat)} | {helper}, {p} | {'yes' if won else 'no'}")
    assert won == (min(honest) in repeat)


def old_device(byte, T, N, C, repeat, p):
    """Key A is published, and a correct repair sets up an honest device of p under it. Key B takes the bytes of A at
    the parties in repeat. The adversary then reads this device alone. Gives whether the device opens a box on B, and
    whether the corrupt parties sign alone under B."""
    G = group(byte + suites.BOUND, T, N)
    A = passing(G, "first")
    a, data = K.check(A.honest.data), A.honest.data
    record = K.confirm(data, [K.acknowledge(G.seeds[i], G.description, a.gid, data, fresh(f"ack/{i}")) for i in G.seeds])
    device = fresh("new device")
    gid, ek = repair.device_key(device, a.d.pid, record, p, a.gid)
    right = lambda *word: word == (a.gid, p, ek)
    box = repair.rebuild(device, gid, data, p, [repair.assist(G.seeds[i], K.recover(G.seeds[i], G.description, data), p, ek, right)
                                                for i in G.seeds if i != p])
    B = passing(G, "second", {i: A.coins[i] for i in repeat})
    g = K.check(B.honest.data)
    assert g.gid != a.gid and g.pk != a.pk
    try:
        opens = bool(K.recover(device, G.description, B.honest.data, p, box))
    except Abort:
        opens = False
    known = dict(K.recover(device, G.description, data, p, box).seeds) | {U: seed for i in C for U, seed in B.honest.parties[i].seeds.items()}
    return opens, signs_alone(g, sum(core.piece(g.P, seed, g.sid, U) for U, seed in known.items())[:1280])


print("\nPart 3. A device from a correct repair under key A is read, beside T - 1 corrupt parties, with locks.")
print("set | T of N | corrupt | dealer of the piece they lack | repeat their bytes in B | device of | opens a box on B | sign alone under B")
for byte, T, N, C, repeat, p in [(11, 2, 3, {3}, {1}, 2), (11, 2, 3, {3}, set(), 2), (11, 3, 5, {4, 5}, {1}, 3),
                                 (11, 3, 5, {4, 5}, {2, 3}, 3), (7, 3, 5, {4, 5}, {1}, 3)]:
    honest = set(range(1, N + 1)) - C
    opens, won = old_device(byte, T, N, C, repeat, p)
    print(f"{byte} | {T} of {N} | {show(C)} | {min(honest)} | {show(repeat)} | {p} | {'yes' if opens else 'no'} | {'yes' if won else 'no'}")
    assert not opens and won == (min(honest) in repeat)
