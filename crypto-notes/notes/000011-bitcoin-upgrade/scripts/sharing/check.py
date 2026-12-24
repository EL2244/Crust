#!/usr/bin/env python3
"""Weights, attack tests and a fuzzer for the sharing rule in model.py (Chapter 10, Appendix F).

python3 check.py [rounds of 50 mutants under the proposed rule]    (a few minutes)
"""

import random
import sys
from collections import Counter, namedtuple
from dataclasses import replace
from multiprocessing import Pool
from model import *

rng = random.Random(1)
rand = rng.randbytes
A, B, C, THIEF = (rand(48) for _ in range(4))
# One signature check to satisfy: witness element "slot" of input "i".
Check = namedtuple("Check", "i slot key kind codesep", defaults=(0, NO_CODESEP))


def output():
    return le(5000, 8) + var(b"\x52\x20" + rand(32))


def clone(tx):
    return Tx([replace(x, witness=list(x.witness)) for x in tx.ins], list(tx.outs), tx.locktime)


def valid(tx, variant="proposed", **kw):
    return Validator(tx, Rules(variant, **kw)).valid()


def salted(key, *prefix):
    return coin(script(*prefix, rand(16), DROP, typed(key), CHECKSIG))


def two_of_three(a, b, c):
    return script(typed(a), CHECKSIG, typed(b), CHECKSIGADD, typed(c), CHECKSIGADD, TWO, NUMEQUAL)


def ec_half(key, m):
    return sign(key[-66:], m, 132) if len(key) > 48 else b""


def reference(kind, i, slot):
    return bytes([kind & ~FLAGS | REFERENCE]) + le(i, 2) + le(slot, 2)


def coin(code, args=1, version=PQC, sibling=None):
    """An unsigned input that spends the given script from a two-leaf tree."""
    sibling = sibling or rand(32)
    return Input(
        rand(36), branch(leaf_hash(version, code), sibling), [b""] * args + [code, bytes([version]) + sibling]
    )


def record(kind, key, hashes, sig=None):
    sig = sig or sign(key, list_hash(key, hashes))
    return (
        bytes([kind & ~FLAGS | RECORD])
        + key
        + bytes([len(hashes)])
        + b"".join(hashes)
        + le(len(sig), 2)
        + sig
    )


def sign_alone(tx, c):
    """Satisfy one check with an ordinary signature."""
    m = sighash(tx, c.i, c.kind, c.codesep)
    half = ec_half(c.key, m)
    shrincs = sign(c.key[:48], m) if len(c.key) != 66 else b""
    tx.ins[c.i].witness[c.slot] = bytes([c.kind]) + shrincs + half


def share(tx, checks, variant="proposed"):
    """Satisfy all the checks with one SHRINCS signature, which the first of them holds."""
    first, key = checks[0], checks[0].key[:48]
    kinds = [c.kind | (RECORD if c is first else REFERENCE) for c in checks]
    hashes = [sighash(tx, c.i, k, c.codesep, variant) for c, k in zip(checks, kinds)]
    halves = [ec_half(c.key, m) for c, m in zip(checks, hashes)]
    for c, k, half in zip(checks, kinds, halves):
        if variant == "implicit":
            arg = bytes([k]) + (sign(key, list_hash(key, hashes)) if c is first else b"")
        else:
            arg = record(k, key, hashes) if c is first else reference(k, first.i, first.slot)
        tx.ins[c.i].witness[c.slot] = arg + half
    return tx


def sweep(n, variant="proposed", kind=0, hybrid=False, outs=1):
    """A transaction whose n inputs share one signature under key A."""
    keys = [A + rand(66) if hybrid else A for _ in range(n)]
    tx = Tx(
        [coin(script(typed(k), CHECKSIG)) if hybrid else salted(k) for k in keys],
        [output() for _ in range(outs)],
    )
    return share(tx, [Check(i, 0, k, kind) for i, k in enumerate(keys)], variant)


def repoint(tx):
    """Point each reference at an element that lists its sighash. This needs no secret."""
    for i, x in enumerate(tx.ins):
        for slot, arg in enumerate(x.witness):
            if len(arg) in (5, 137) and arg[0] & FLAGS == REFERENCE:
                try:
                    hashes = [sighash(tx, i, arg[0], p) for p in (NO_CODESEP, 2)]
                except Invalid:
                    continue
                homes = [
                    (j, k)
                    for j, y in enumerate(tx.ins)
                    for k, e in enumerate(y.witness)
                    if any(m in e for m in hashes)
                ]
                if homes:
                    x.witness[slot] = reference(arg[0], *rng.choice(homes)) + arg[5:]
    return tx


def split(arg):
    """A record's key, list and signature, and what follows them; None if arg is not shaped like one."""
    if len(arg) < 52 or arg[0] & FLAGS != RECORD or len(arg) < (p := 50 + 32 * arg[49]) + 2:
        return None
    end = p + 2 + num(arg[p : p + 2])
    return arg[1:49], [arg[q : q + 32] for q in range(50, p, 32)], arg[p + 2 : end], arg[end:]


def relist(tx):
    """Add every flagged argument's present sighash to every record, under the old signature."""
    hashes = []
    for i, x in enumerate(tx.ins):
        for arg in x.witness[:-2]:
            try:
                hashes += [sighash(tx, i, arg[0], p) for p in (NO_CODESEP, 2) if arg[:1] and arg[0] & FLAGS]
            except Invalid:
                pass
    for x in tx.ins:
        for slot, arg in enumerate(x.witness[:-2]):
            if parts := split(arg):
                key, old, sig, rest = parts
                new = old + [m for m in hashes if m not in old]
                x.witness[slot] = record(arg[0], key, new[:255], sig or b"\0") + rest


def describe(tx, i, kind, codesep):
    """What a signature of this type approves under BIPs 341 and 342, as plain data and without the flags.

    The fuzzer judges spends by this, and so also tests that sighash() leaves nothing out.
    """
    x, (_, code, control, annex) = tx.ins[i], tx.ins[i].parts()
    spent = [(y.outpoint, y.amount, y.root, y.sequence) for y in ([x] if kind & ANYONECANPAY else tx.ins)]
    paid = {NONE: [], SINGLE: tx.outs[i : i + 1]}.get(kind & 3, tx.outs)
    place = None if kind & ANYONECANPAY else i
    return kind & ~FLAGS, tx.locktime, tuple(spent), tuple(paid), place, annex, control[0], code, codesep


def bip340(key, m, sig):
    """Schnorr verification on secp256k1, for the one real signature below."""
    p, n = 2**256 - 2**32 - 977, 2**256 - 0x14551231950B75FC4402DA1732FC9BEBF
    big = lambda b: int.from_bytes(b, "big")
    lift = lambda x: (x, min((y := pow(x**3 + 7, (p + 1) // 4, p)), p - y, key=lambda v: v % 2))

    def add(a, b):
        if a is None or b is None:
            return a or b
        if a[0] == b[0] and (a[1] + b[1]) % p == 0:
            return None
        s = 3 * a[0] ** 2 * pow(2 * a[1], -1, p) if a == b else (b[1] - a[1]) * pow(b[0] - a[0], -1, p)
        x = (s * s - a[0] - b[0]) % p
        return x, (s * (a[0] - x) - a[1]) % p

    def mul(k, a):
        out = None
        for bit in bin(k)[2:]:
            out = add(add(out, out), a if bit == "1" else None)
        return out

    g = lift(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798)
    e = big(tagged(b"BIP0340/challenge", sig[:32], key, m)) % n
    return add(mul(big(sig[32:]), g), mul(n - e, lift(big(key)))) == lift(big(sig[:32]))


def vector():
    """The model's serialization and sighash agree with a Taproot script spend on Bitcoin's chain."""
    h = bytes.fromhex
    x = Input(
        h("3cfe8b95d22502698fd98837f83d8d4be31ee3eddd9d1ab1a95654c64604c4d100000000"),
        h("f3778defe5173a9bf7169575116224f961c03c725c0e98b8da8f15df29194b80"),
        [
            b"",
            h("206d4ddc0e47d2e8f82cbe2fc2d0d749e7bd3338112cecdc76d8f831ae6620dbe0ac"),
            h("c0924c163b385af7093440184af6fd6244936d1288cbb41cc3812286d3f83a3329"),
        ],
        20_000,
        0xFFFFFFFF,
        0x51,
    )
    tx = Tx([x], [h("983a0000000000001600140de745dc58d8e62e6f47bde30cd5804a82016f9e")])
    txid = sha(sha(tx.base()))[::-1].hex()
    assert txid == "797505b104b5fb840931c115ea35d445eb1f64c9279bf23aa5bb4c3d779da0c2"
    sig = h(
        "01769105cbcbdcaaee5e58cd201ba3152477fda31410df8b91b4aee2c4864c77"
        "00615efb425e002f146a39ca0a4f2924566762d9213bd33f825fad83977fba7f"
    )
    key = x.witness[1][1:33]
    assert bip340(key, sighash(tx, 0, ALL), sig) and not bip340(key, sighash(tx, 0, NONE), sig)
    print(f"The model gives the txid of transaction {txid}, and the sighash on which its signature verifies.\n")


# 1. Weights. Separate signatures are counted without a sighash-type byte, as in ../weights.py.


def separate(tx, size):
    """The weight of tx if each input had its own signature of this size."""
    tx = clone(tx)
    for x in tx.ins:
        x.witness[0] = bytes(size)
    return tx.weight()


def weights():
    print("1. Weight of a sweep to one output (WU)\n")
    print("inputs  separate  shared  saved | hybrid separate  shared  saved")
    for n in (1, 2, 5, 10, 20, 50):
        p, h = sweep(n), sweep(n, hybrid=True)
        for tx in (p, h):
            v = Validator(tx)
            assert v.valid() and v.verifications == 1
        a, b = separate(p, 5777), separate(h, 5777 + 132)
        print(
            f"{n:6} {a:9} {p.weight():7} {1 - p.weight() / a:6.0%} | {b:15} {h.weight():7} {1 - h.weight() / b:6.0%}"
        )
    print(f"each further input: {sweep(3).weight() - sweep(2).weight()} WU")
    two, three = sweep(2, hybrid=True), sweep(3, hybrid=True)
    print(
        f"each further hybrid input: {three.weight() - two.weight()} WU shared, "
        f"or {separate(three, 548 + 132) - separate(two, 548 + 132)} with its own 548-byte signature"
    )
    tx = sweep(1)
    least = len(tx.ins[0].witness[0])
    tx.ins[0].witness[0] = record(0, A, [sighash(tx, 0, RECORD)] + [rand(32) for _ in range(254)])
    assert valid(tx)
    most = len(tx.ins[0].witness[0])
    print(f"largest record: {most} bytes, of which {most - least} can be padding")
    print(f"record for 20 inputs: {len(sweep(20).ins[0].witness[0])} bytes")
    # A record that a script gets past lists a sighash. A stateful signature at depth one takes 245
    # hashes to verify, and deeper ones take fewer per byte. A stateless one takes 143, and at most
    # 520 for each layer. One more hash covers the list.
    for mode, size, hashes in (("stateful", 548, 245), ("stateless", 5777, 143 + 5 * 520)):
        each = 3 + 52 + 32 + size
        count = 4_000_000 // each
        print(f"a block of {mode} records, of {each} WU: at most {count} verifications and {count * (hashes + 1)} hashes")


# 2. Each test returns True if the failure occurs under the given variant.


def hidden_input(variant):
    "A coordinator spends a coin that the signer took for someone else's"
    tx = share(Tx([salted(A) for _ in range(3)], [output()]), [Check(0, 0, A), Check(1, 0, A)], variant)
    tx.ins[2].witness[0] = tx.ins[1].witness[0]
    return valid(tx, variant)


def wrong_leaf(variant):
    "A signature for a leaf that needs a cosigner is moved to one that does not"
    joint, alone = script(typed(A), CHECKSIGVERIFY, typed(B), CHECKSIG), script(typed(A), CHECKSIG)
    tx = share(Tx([coin(joint, 2, sibling=leaf_hash(PQC, alone))], [output()]), [Check(0, 1, A)], variant)
    tx.ins[0].witness = [tx.ins[0].witness[1], alone, bytes([PQC]) + leaf_hash(PQC, joint)]
    return valid(tx, variant)


def inflate(variant):
    "A relay replaces references by copies of the record"
    tx = sweep(10, variant)
    before = tx.weight()
    for x in tx.ins:
        x.witness[0] = tx.ins[0].witness[0]
    if valid(tx, variant):
        print(f"    (same txid and fee, {before} -> {tx.weight()} WU)")
    return valid(tx, variant)


def move_record(variant):
    "A relay moves the record to another input"
    tx = sweep(2, variant)
    tx.ins[0].witness[0], tx.ins[1].witness[0] = reference(0, 1, 0), tx.ins[0].witness[0]
    return valid(tx, variant)


def foreign_record(variant):
    "A thief lists the victim's sighash in the thief's own record"
    return valid(
        share(Tx([salted(THIEF), salted(A)], [output()]), [Check(0, 0, THIEF), Check(1, 0, A)], variant),
        variant,
    )


def chain_split(variant):
    "Defining an OP_SUCCESS opcode makes an invalid transaction valid"
    tx = share(Tx([salted(A), salted(A, SUCCESS)], [output()]), [Check(0, 0, A), Check(1, 0, A)], variant)
    assert valid(tx, variant, upgraded=True)
    return not valid(tx, variant)


def no_merge(variant):
    "Two SINGLE|ANYONECANPAY transactions under one key cannot be merged"
    s, t = (sweep(2, variant, SINGLE | ANYONECANPAY, outs=2) for _ in range(2))
    assert valid(s, variant) and valid(t, variant)
    return not valid(repoint(Tx(s.ins + t.ins, s.outs + t.outs)), variant)


def spare_sweep(n, keys, known, signers):
    """Spend n spare leaves, which have a hash lock and a key of the reserved type for each of keys.

    The spender has the hash locks' secrets for the keys in known, and can sign for those in signers.
    """
    tx = Tx([], [output()])
    for _ in range(n):
        secrets = {k: rand(32) for k in keys}
        ops = [
            op for k in keys for op in (SHA256, sha(secrets[k]), EQUALVERIFY, RESERVED + k, CHECKSIGVERIFY)
        ]
        x, sibling = coin(script(rand(16), DROP, *ops[:-1], CHECKSIG), 0), rand(32)
        x.root = branch(x.root, sibling)  # the spare leaf and the PQC leaf are at depth two
        x.witness[-1] += sibling
        for k in keys:
            x.witness[:0] = [b"\1", secrets[k] if k in known else bytes(32)]
        tx.ins.append(x)
    for k in signers:
        share(tx, [Check(i, 2 * keys[::-1].index(k), k) for i in range(n)])
    return tx


def attacks():
    print("\n2. Failures of weakened rules; the proposed rule has none of them\n")
    for test, variant in (
        (hidden_input, "whole_tx"),
        (wrong_leaf, "whole_tx"),
        (inflate, "free_flags"),
        (move_record, "free_flags"),
        (foreign_record, "any_key"),
        (chain_split, "implicit"),
        (no_merge, "implicit"),
    ):
        print(f"{variant:11} {test.__doc__}")
        assert test(variant) and not test("proposed")

    print("\n3. Limits of the proposed rule, and a spare leaf\n")
    tx = share(
        Tx([coin(script(typed(A), CHECKSIGVERIFY, typed(A), CHECKSIG), 2)], [output()]),
        [Check(0, 1, A), Check(0, 0, A)],
    )
    assert valid(tx)
    tx.ins[0].witness[0] = tx.ins[0].witness[1]
    assert valid(tx)
    print("A script that repeats a key can have its witness inflated.")

    tx = Tx([salted(A), salted(A)], [output()])
    both = record(0, A, [sighash(tx, i, k) for i, k in ((0, RECORD), (1, REFERENCE), (1, RECORD))])
    tx.ins[0].witness[0], tx.ins[1].witness[0] = both, reference(0, 0, 0)
    assert valid(tx)
    tx.ins[1].witness[0] = both
    assert valid(tx)
    print("So can an input for which a record lists a sighash that the transaction does not use.")

    tx = Tx([salted(A) for _ in range(3)], [output()])
    twice = record(0, A, [sighash(tx, i, k) for i, k in enumerate((RECORD, RECORD, REFERENCE))])
    tx.ins[0].witness[0] = tx.ins[1].witness[0] = twice
    for j in (0, 1):
        tx.ins[2].witness[0] = reference(0, j, 0)
        assert valid(tx)
    print("If a record appears twice, a relay can point a reference at either copy.")

    tx = Tx([salted(A), salted(A), coin(script(DROP, ONE))], [output()])
    share(tx, [Check(0, 0, A), Check(1, 0, A)])
    tx.ins[2].witness[0], tx.ins[1].witness[0] = tx.ins[0].witness[0], reference(0, 2, 0)
    assert valid(tx)
    print("A relay can copy a record into an element that no script checks, and point references at it.")

    keys = [A + rand(66) for _ in range(2)]
    tx = Tx([coin(script(typed(k), CHECKSIG)) for k in keys], [output()])
    share(tx, [Check(i, 0, k) for i, k in enumerate(keys)])
    halves = [x.witness[0][-132:] for x in tx.ins]
    for form in (b"\0" + sign(A, sighash(tx, 1, 0)), record(0, A, [sighash(tx, 1, RECORD)])):
        u = clone(tx)
        u.ins[1].witness[0] = form + halves[1]
        assert not valid(u)
    u = clone(tx)
    sign_alone(u, Check(1, 0, keys[1]))
    assert valid(u)
    u.ins[1].witness[0] = record(0, A, [sighash(tx, 1, RECORD)]) + u.ins[1].witness[0][-132:]
    assert not valid(u)
    u, listed = clone(tx), split(tx.ins[0].witness[0])[1]
    u.ins[0].witness[0] = record(0, A, listed + [rand(32) for _ in range(253)]) + halves[0]
    assert valid(u)
    print(
        "With a hybrid's SHRINCS key alone, an argument keeps its form, "
        f"but a record can be padded ({tx.weight()} -> {u.weight()} WU)."
    )

    x = salted(A)
    s, t = (clone(Tx([x], [output()])) for _ in range(2))
    s.ins[0].witness[0] = t.ins[0].witness[0] = record(0, A, [sighash(u, 0, RECORD) for u in (s, t)])
    assert valid(s) and valid(t)
    print("One record can sign two transactions, and publishing either one releases both.")

    tx = sweep(2, kind=NONE | ANYONECANPAY)
    assert valid(tx) and not valid(Tx([coin(script(DROP, ONE)), tx.ins[1]], tx.outs))
    print("The same reference, key and sighash fail in a transaction without the record.")

    v = Validator(
        share(
            Tx(
                [salted(A), coin(script(*[DUP, typed(A), CHECKSIGVERIFY] * 500, typed(A), CHECKSIG))],
                [output()],
            ),
            [Check(0, 0, A), Check(1, 0, A)],
        )
    )
    assert v.valid() and v.verifications == 1
    print(f"{len(v.passed)} checks against one record cost one verification.")

    for n, ok in ((2, True), (3, False)):
        tx = Tx([salted(A), coin(script(typed(A), *[DUP2, CHECKSIGVERIFY] * (n - 1), CHECKSIG))], [output()])
        assert valid(share(tx, [Check(0, 0, A), Check(1, 0, A)])) == ok
    print("Each check of a reference is charged to its input's budget, so a short script cannot repeat it freely.")

    places = [(j, k) for j in (1, 2) for k in range(3)]
    pushes = script(*(e for j, k in places for e in (reference(0, j, k), typed(A), CHECKSIGVERIFY)), ONE)
    tx = Tx([coin(pushes, 0)] + [coin(script(DROP, DROP, DROP, ONE), 3) for _ in range(2)], [output()])
    for j, k in places:
        tx.ins[j].witness[k] = record(0, A, [sighash(tx, 0, REFERENCE), rand(32)])
    v = Validator(tx)
    assert v.valid() and v.verifications == len(places)
    print("A script can contain references, so an input with no arguments can have every record verified.")

    assert not valid(sweep(2), sharing_at_launch=False)
    print("Adding sharing to existing scripts would be a hard fork.")

    print(
        "A spare 2-of-2 leaf with a reserved key type gains sharing by soft fork. Valid before and after it:"
    )
    for who, known, signers, expected in (
        ("both owners", [A, B], [A, B], [True, True]),
        ("someone who knows only the script", [], [], [False, False]),
        ("one owner alone", [A], [A], [False, False]),
        ("someone with both secrets but no signing key", [A, B], [], [True, False]),
    ):
        tx = spare_sweep(5, [A, B], known, signers)
        assert [valid(tx, sharing_at_launch=False, upgraded=u) for u in (False, True)] == expected
        print(f"    {who}: {expected[0]}, {expected[1]}")
    two, three = (spare_sweep(n, [A], [A], [A]).weight() for n in (2, 3))
    lock = three - two - (sweep(3).weight() - sweep(2).weight()) - 32
    print(f"    With one signer, each further input takes {three - two} WU, of which the hash lock takes {lock}.")
    limit = 1 + 5777 + 132 + 64
    fits = [n for n in range(1, 21) if valid(spare_sweep(n, [A], [A], [A]), item_limit=limit)]
    print(f"    If old nodes limit arguments to {limit} bytes, a stateless record serves {max(fits)} inputs at most.")


# 4. The fuzzer signs random transactions, then mutates them. It has none of the secret keys.


def random_tx(variant):
    """An honestly signed transaction, and the (key, description) pairs that its signers approved."""
    n = rng.randint(1, 5)
    tx, checks, usual = Tx([], [output() for _ in range(n)]), [], rng.choice(TYPES)
    for i in range(n):
        a, b, c = (k + rand(66) if rng.random() < 0.25 else k for k in rng.sample([A, B, C], 3))
        form, e = rng.randrange(9), rand(66)
        if form == 0:
            x = coin(two_of_three(a, b, c), 3)
            slots = [(2, a), (1, b), (0, c)]
            del slots[rng.randrange(3)]
        elif form == 1:
            x, slots = coin(script(typed(a), CHECKSIGVERIFY, CODESEP, typed(a), CHECKSIG), 2), [
                (1, a),
                (0, a, 2),
            ]
        elif form == 2:
            x, slots = salted(a, SUCCESS), [(0, a)]
        elif form == 3:
            x, slots = coin(script(typed(e), CHECKSIG), version=ECC), [(0, e)]
        elif form == 4 and variant != "implicit":  # a spare leaf
            secret = rand(32)
            x, slots = coin(script(SHA256, sha(secret), EQUALVERIFY, RESERVED + a, CHECKSIG), 2), [(0, a)]
            x.witness[1] = secret
        else:
            x, slots = salted(a), [(0, a)]
        if rng.random() < 0.2:
            x.witness.append(b"\x50" + rand(8))
        tx.ins.append(x)
        checks += [
            Check(i, s, k, usual if rng.random() < 0.7 else rng.choice(TYPES), *p) for s, k, *p in slots
        ]
    groups = {}
    for c in checks:
        if len(c.key) == 66 or rng.random() < 0.15:
            sign_alone(tx, c)
        else:
            groups.setdefault((c.key[:48], variant != "implicit" and rng.random() < 0.15), []).append(c)
    for g in groups.values():
        if variant != "implicit":
            rng.shuffle(g)
        share(tx, g, variant)
    return tx, {(c.key, describe(tx, c.i, c.kind, c.codesep)) for c in checks}


def mutate(tx, other):
    """Make one random change to tx, which may merge in another honest transaction."""
    i, j = (rng.randrange(len(tx.ins)) for _ in range(2))
    w, u = tx.ins[i].witness, tx.ins[j].witness
    s, t = (rng.randrange(max(1, len(z) - 2)) for z in (w, u))
    kind, op = (w[s] or b"\0")[0], rng.randrange(21)
    if op == 0:
        w[s] = u[t]
    elif op == 1:
        w[s], u[t] = u[t], w[s]
    elif op == 2:
        w[s] = reference(kind, j, t) + rng.choice([b"", w[s][-132:]])
    elif op == 3:
        w[s] = bytes([rng.choice(TYPES) | rng.choice([0, RECORD, REFERENCE])]) + w[s][1:]
    elif op == 4 and w[s]:
        p = rng.randrange(min(len(w[s]), rng.choice([5, 150, 9999])))
        w[s] = w[s][:p] + bytes([w[s][p] ^ 1 << rng.randrange(8)]) + w[s][p + 1 :]
    elif op == 5:
        w[s] = rng.choice([b"", w[s][:-1], w[s] + b"\0"])
    elif op == 6:
        w.insert(rng.choice([0, len(w)]), rng.choice([u[t], b"\x50" + rand(8)]))
    elif op == 7:
        tx.outs[i] = output()
    elif op == 8:
        tx.ins[i].sequence ^= 1
    elif op == 9 and len(tx.ins) > 1:
        del tx.ins[i], tx.outs[i]
    elif op == 10:
        for z in (tx.ins, tx.outs):
            z[i], z[j] = z[j], z[i]
    elif op == 11:
        tx.ins += clone(other).ins
        tx.outs += other.outs
    elif op == 12:
        tx.ins[i].outpoint = rand(36)  # another coin at the same address
    elif op == 13:
        tx.locktime ^= 1
    elif op == 17:
        tx.ins[i].amount ^= 1  # what the signer was told about a coin
    elif op == 18 and w[-1][:1] == b"\x50":
        w[-1] = rng.choice([w[-1] + b"\0", b"\x50" + rand(8)])
    elif op == 19 and (parts := split(w[s])):  # the list is reordered, or an entry repeated or dropped
        key, hashes, sig, rest = parts
        hashes = rng.choice([hashes[::-1], hashes + hashes[:1], hashes[:-1]])
        w[s] = record(kind, key, hashes[:255], sig or b"\0") + rest
    elif op == 20:  # a record under a victim's key, with a signature taken from elsewhere
        try:
            m = sighash(tx, i, kind & ~FLAGS | RECORD)
        except Invalid:
            return
        w[s] = record(kind, rng.choice([A, B, C]), [m], u[t][1:5778] or b"\0")
    elif 14 <= op <= 16:  # the attacker adds an input that holds any data
        tx.ins.append(coin(script(DROP, ONE)))
        tx.outs.append(output())
        tx.ins[-1].witness[0] = u[t]
        if op == 16:
            try:
                tx.ins[-1].witness[0] = record(0, THIEF, [sighash(tx, i, REFERENCE)])
            except Invalid:
                return
            w[s] = reference(0, len(tx.ins) - 1, 0)
    if rng.random() < 0.1:
        relist(tx)
    if rng.random() < 0.5:
        repoint(tx)


def fuzz(variant, rounds):
    """Validate 50 mutants in each round, and count the outcomes."""
    rng.seed(variant)
    seen, new = Counter(), Rules(variant, upgraded=True)
    for _ in range(rounds):
        (honest, approved), (other, more) = random_tx(variant), random_tx(variant)
        approved |= more
        assert Validator(honest, new).valid()
        for _ in range(50):
            tx = clone(honest)
            while tx == honest:
                for _ in range(rng.randint(1, 3)):
                    mutate(tx, other)
            v = Validator(tx, new)
            ok = v.valid()
            seen["mutants"] += 1
            # Each input, validated alone and with no cache, must give the same overall result.
            seen["inputs interact"] += ok != all(Validator(tx, new).valid(i) for i in range(len(tx.ins)))
            if not ok:
                continue
            seen["accepted"] += 1
            seen["unauthorized"] += any(
                (k, describe(tx, i, kind, p)) not in approved for k, i, kind, p in v.passed
            )
            seen["malleated"] += tx.base() == honest.base()
            seen["chain split"] += not valid(tx, variant)
    return seen


if __name__ == "__main__":
    vector()
    weights()
    attacks()
    print("\n4. Fuzzing. Accepted mutants are legitimate uses of NONE, SINGLE and ANYONECANPAY,")
    print("   unless they are also counted to the right.\n")
    columns = ("mutants", "accepted", "unauthorized", "malleated", "chain split", "inputs interact")
    print(f"{'':11}" + "".join(f"{c:>16}" for c in columns), flush=True)
    runs = [("proposed", int(sys.argv[1]) if sys.argv[1:] else 20_000)] + [(v, 1_000) for v in ("implicit", "whole_tx", "free_flags", "any_key")]
    with Pool(2) as pool:
        for (variant, _), seen in zip(runs, pool.starmap(fuzz, runs, 1)):
            print(f"{variant:11}" + "".join(f"{seen[c]:16}" for c in columns))
            assert seen["accepted"] and any(seen[c] for c in columns[2:]) == (variant != "proposed")
