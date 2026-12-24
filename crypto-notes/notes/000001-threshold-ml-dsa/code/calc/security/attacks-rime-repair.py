#!/usr/bin/env python3
"""Repair in Rime's suites with keys from seeds (specs/rime-variants.md section 4), on the Python reference at full size.
Run: python3 attacks-rime-repair.py      (it imports code/rime/reference)

Suite 11 at 3 of 5. The adversary sees each message of a helper, and holds the shares of the corrupt parties. It keeps a
seed that meets its public identifier. It has the key if the pieces of its seeds sign a message that nobody approved,
for the verifier of the package cryptography. A fault changes a value that a helper holds or forms, at a place that
the adversary knows. Links and the channel of the confirmation are ideal."""
import copy
import hashlib
from itertools import combinations
from multiprocessing import Pool

from _rime_play import *

key = born(11, 3, 5)
g, P, IDS = key.g, key.P, keygen.seed_ids(key.g)


def skips(*tests): return changed("require", lambda require, holds, why, party=0: require(holds or why in tests, why, party))
def device(name, p): return repair.device_keys(fresh(name), g.gid, p)
def held_by(corrupt): return {U: x for i in corrupt for U, x in key.shares[i].seeds.items()}
def true_seeds(i, p, x): return {U: y for U, y in zip(core.common(P, i, p), split(x, 32)) if keygen.seed_id(P, y, g.sid, U) == IDS[U]}
def unwrap(message, shared, p): return true_seeds(core.num(message[:2]), p, repair.wrap(shared, g.gid, core.num(message[:2]), p, message[2:1570], message[1570:]))
def opened(message, dk, p): return unwrap(message, fips.kem_decaps(dk, message[2:1570]), p) if message else {}


def helps(i, p, ek, admits=yes, seed=None, share=None):
    """Help at party i. A refusal sends nothing."""
    try:
        return repair.assist(seed or key.seeds[i], share or key.shares[i], p, ek, admits)
    except Abort:
        return b""


def has_key(seeds):
    s1 = sum(core.piece(P, x, g.sid, U)[:P.n1] for U, x in seeds.items())
    return "the key" if signs_alone(g, s1) else "no key, %d of 10 seeds" % len(seeds)


print("Wrong confirmations: helper i sends to a device of the adversary for the honest party p.")
wrong = {(i, p): opened(helps(i, p, device("adversary", p)[0]), device("adversary", p)[1], p) for i, p in combinations(range(1, 6), 2)}
for corrupt, chosen in (((), [(1, 2), (1, 3), (2, 3), (4, 5)]), ((5,), [(1, 2), (3, 4)]), ((4, 5), [(1, 2)])):
    gather = lambda pairs: held_by(corrupt) | {U: x for pair in pairs for U, x in wrong[pair].items()}
    most = max(combinations([x for x in wrong if not set(x) & set(corrupt)], len(chosen) - 1), key=lambda pairs: len(gather(pairs)))
    print(f"corrupt {list(corrupt)}, pairs {chosen}: {has_key(gather(chosen))} | control, the best choice of one pair fewer: {has_key(gather(most))}")

shown = keygen.key_from_seeds(g, wrong[1, 2], 1, 2) == key.shares[1].pair[2]
print("the answer for the pair (1, 2) also gives the pair key of these two:", shown)
record = key.world.confirm(key.seeds, key.data)
C, EK = held_by((4, 5)), repair.device_key(fresh("owner"), g.d.pid, record, 1, g.gid)[1]
owner = lambda gid, p, ek: (gid, p, ek) == (g.gid, 1, EK)
print("control, under (V19), with the word of the owner of 1 on its own key:", has_key(C | opened(helps(2, 1, device("adversary", 1)[0], owner), device("adversary", 1)[1], 1)))


def short_code(bits):
    """The confirmation binds a code of this many bits of ek. The adversary draws keys until one has the code of the owner's key."""
    code = lambda ek: core.num(hashlib.sha3_256(ek).digest()) % 2**bits
    tries = []
    for n in range(200):
        target = device(f"owner/{n}", 1)[0]
        count, (ek, dk) = next((k + 1, x) for k in range(10**6) for x in [device(f"search/{bits}/{n}/{k}", 1)] if code(x[0]) == code(target))
        tries.append(count)
    gain = lambda admits: has_key(C | opened(helps(2, 1, ek, admits), dk, 1))
    return "%d keys in the mean of 200 searches. The last key found gives %s | control, all bytes bound: %s" % (
        np.mean(tries), gain(lambda gid, p, x: code(x) == code(target)), gain(lambda gid, p, x: x == target))


def faulty(kind):
    """One message of helper 2 under a fault, after a true confirmation, and what parties 4 and 5 read from it."""
    share = copy.copy(key.shares[2])
    if kind == "seed":  # the coins of ML-KEM follow from public values
        message = helps(2, 1, EK, owner, seed=bytes(32))
        return unwrap(message, fips.kem_encaps(EK, repair.derive(bytes(32), g.gid, 2, 1, EK)[:32])[0], 1) if message else {}
    if kind == "pieces":  # a sound message and one on zeros take one pad
        share.seeds = dict.fromkeys(share.seeds, bytes(32))
        message = helps(2, 1, EK, owner, share=share)
        return true_seeds(2, 1, xor(helps(2, 1, EK, owner)[1570:], message[1570:])) if message else {}
    if kind == "ek":  # a key of zeros has the secret key zero
        with changed("parcel", lambda parcel, seed, a, p, ek: parcel(seed, a, p, bytes(1568))):
            return opened(helps(2, 1, EK, owner), bytes(3104) + hashlib.sha3_256(bytes(1568)).digest() + bytes(32), 1)
    if kind == "p":  # a true repair of the corrupt party 5, whose number loses a bit
        ek, dk = device("adversary", 5)
        with changed("parcel", lambda parcel, seed, a, p, ek: parcel(seed, a, p & 3, ek)):
            return opened(helps(2, 5, ek, lambda *x: x == (g.gid, 5, ek)), dk, 1)
    if kind in ("first", "both"):  # the coins of ML-KEM are zero
        runs = iter([True, kind == "both"])
        with changed("derive", lambda derive, *a: bytes(64) if next(runs) else derive(*a)):
            message = helps(2, 1, EK, owner)
        return unwrap(message, fips.kem_encaps(EK, bytes(32))[0], 1) if message else {}
    return opened(helps(2, 1, EK, owner), device("adversary", 1)[1], 1)


class Host:
    """The host of helper 2, with its mark on disk. Each call here is confirmed. The rule is to write the mark before the rest of the call, and late drops it."""

    def __init__(self, late): self.late, self.disk = late, {"mark": False}

    def call(self, p, ek, share, power_fails):
        """The message, or nothing. The power fails, if it does, once the wait has shown that no message comes."""
        core.require(not self.disk["mark"], "the mark stands")
        self.disk["mark"] = not self.late
        message = helps(2, p, ek, share=share)
        if message or not power_fails:
            self.disk["mark"] = not message
        return message


def verdicts(job):
    """A fault clears one bit of the seed that parties 4 and 5 lack, in one call. They ask for true repairs of party 5, or watch
    whether the process comes up. after says what follows a failed test."""
    where, late, after = job
    ek, bits, failed, U, host = device("adversary", 5)[0], 0, 0, (4, 5), Host(late)
    snapshot = dict(host.disk)
    for at in range(256):
        clear = lambda x: le(core.num(x) & ~(1 << at), 32)
        try:
            if where == "Help":
                share = copy.copy(key.shares[2])
                share.seeds = share.seeds | {U: clear(share.seeds[U])}
                passed = bool(host.call(5, ek, share, after == "cut"))
            else:
                place = 32 * core.held(P, 2).index(U)
                with changed("load", lambda load, g, i, x: load(g, i, x[:place] + clear(x[place:place + 32]) + x[place + 32:])):
                    passed = bool(keygen.recover(key.seeds[2], key.description, key.data))
        except Abort as e:
            if str(e) == "the mark stands":
                return f"{has_key(C)}, since the host refuses after call {at}"
            passed = False
        if after == "restore":
            host.disk = dict(snapshot)
        if after == "clearing":
            host.disk["mark"] = False
        bits, failed = bits | (not passed) << at, failed + (not passed)
    seed = le(bits, 32)
    got = {U: seed} if keygen.seed_id(P, seed, g.sid, U) == IDS[U] else {}
    return "%s, from 256 calls with %d failed tests, so %.2f bits for each" % (has_key(C | got), failed, 256 / failed)


READS = {"Help, a person clears the mark after each failure": ("Help", False, "clearing"), "Help, a restore of the disk takes the mark back": ("Help", False, "restore"),
         "Help, the mark is written after a failure, and the power fails first": ("Help", True, "cut"), "control: the mark is written first, and the power fails": ("Help", False, "cut"),
         "control: the mark stays": ("Help", False, ""), "Recover, which has no mark": ("Recover", False, "")}
with Pool() as pool:
    codes = pool.map_async(short_code, (5, 7, 9), 1)
    reads = pool.map(verdicts, READS.values(), 1)
    codes = codes.get()
print("\nA confirmation that binds a short code of ek, parties 4 and 5 corrupt. A search takes 2^bits keys in the mean.")
for bits, out in zip((5, 7, 9), codes):
    print(f"{bits} bits: {out}")

print("\nOne fault at helper 2, parties 4 and 5 corrupt | without (V27) | with (V27)")
for kind, words in (("seed", "its seed is wiped"), ("pieces", "the seeds of its pieces are wiped, beside a sound message"), ("ek", "ek is wiped after (V19)"),
                    ("p", "p turns from 5 to 1 after (V19)"), ("first", "the coins of ML-KEM are zero in the first run"), ("both", "they are zero in both runs"), ("", "control, no fault")):
    with skips("a fault"):
        dropped = has_key(C | faulty(kind))
    print(words, "|", dropped, "|", has_key(C | faulty(kind)))

print("\nFaults that clear single bits, under (V27), parties 4 and 5 corrupt.")
for words, out in zip(READS, reads):
    print(f"{words}: {out}")

print("\nDevices of the honest party 1 after a true repair, parties 4 and 5 corrupt.")
messages = [helps(i, 1, EK, owner) for i in (2, 3, 4)]
box = repair.rebuild(fresh("owner"), g.gid, key.data, 1, messages)
print("the new device recovers the share:", keygen.recover(fresh("owner"), key.description, key.data, 1, box).seeds == key.shares[1].seeds)
print("the seed of the new device is read or known, beside one message to it:", has_key(C | opened(messages[0], device("owner", 1)[1], 1)), "| control, another seed:", has_key(C | opened(messages[0], device("guess", 1)[1], 1)))
print("the old seed is read after the repair:", has_key(C | keygen.recover(key.seeds[1], key.description, key.data).seeds), "| control, no read:", has_key(C))

retired = born(11, 3, 5, run=1)
for words, published in (("takes the gid of the data", retired.g.gid), ("control, takes the published gid", g.gid)):
    try:
        gid, ek = repair.device_key(fresh("second"), g.d.pid, retired.world.confirm(retired.seeds, retired.data), 1, published)
        box = repair.rebuild(fresh("second"), gid, retired.data, 1, [repair.assist(retired.seeds[i], retired.shares[i], 1, ek, yes) for i in (2, 3, 4)])
        out = "it ends with the share of the retired key: %s" % (keygen.recover(fresh("second"), key.description, retired.data, 1, box).seeds == retired.shares[1].seeds)
    except Abort as e:
        out = f"it refuses, {e}"
    print(f"a new device gets the confirmed data of a retired run, and {words}: {out}")
