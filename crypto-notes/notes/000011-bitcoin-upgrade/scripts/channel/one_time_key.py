#!/usr/bin/env python3
"""The channel's derived one-time keys (Chapter 9, Appendix A), on serialized transactions.

Run: python3 one_time_key.py

A key has the smallest tree that SHRINCS specifies (depth one) and a constant stateless root.
The proposal leaves encodings open. We take an output to be a version byte and the root of a
BIP 341 script tree, and the signed message to be BIP 342's sighash.
"""

import copy
import hmac
import json
import random
import sys
from hashlib import sha256

sys.path.insert(0, "../shrincs")
from costs import LEAF_HASHES, SIGN_HASHES, STATELESS, stateful
from leaves import LEAVES
from reference import DISABLED, load

S = load()
SECRET, SHAPE = bytes(range(32)), bytes([S.FXMSS_SHAPE_UNBALANCED, 1])
calls, real = [], S.sha256
S.sha256 = lambda x: (calls.append(len(x)), real(x))[1]

H = lambda x: sha256(x).digest()
le = lambda x, n: x.to_bytes(n, "little")
var = lambda b: (bytes([len(b)]) if len(b) < 253 else b"\xfd" + le(len(b), 2)) + b
push = lambda b: bytes([len(b)]) + b
tagged = lambda tag, x: H(2 * H(tag) + x)


def leaf_hash(t, htlc, conds, key):
    """The hash of one leaf's script, for the HTLC (if any) whose derived key this is."""
    lock = lambda h: b"\x82\x01\x20\x88\xa8" + push(h) + b"\x88"
    part = {
        "holder": lambda: push(b"\1" + bytes.fromhex(t["K"])) + b"\xad",
        "peer": lambda: push(b"\1" + bytes.fromhex(t["K'"])) + b"\xad",
        "derived": lambda: b"\x82" + push(le(549, 2)) + b"\x88" + push(b"\1" + key) + b"\xad",
        "revocation": lambda: lock(bytes.fromhex(t["revocation hash"])),
        "preimage": lambda: lock(bytes.fromhex(htlc["payment hash"])),
        "delay": lambda: push(le(t["delay"], 2)) + b"\xb2\x69",
        "expiry": lambda: push(le(htlc["expiry"], 3)) + b"\xb1\x69",
        "locktime": lambda: b"",
    }
    return tagged(b"TapLeaf", bytes([t["leaf version"]]) + var(b"".join(part[c]() for c in conds) + b"\x51"))


def script(t, kind, htlc=None, key=None):
    """An output's script. The layout says which of three leaves is nearest the root."""
    nodes = [leaf_hash(t, htlc, conds, key) for conds in LEAVES[kind].values()]
    if len(nodes) == 3:
        nodes = nodes[t["layout"] :] + nodes[: t["layout"]]
    while len(nodes) > 1:
        nodes = nodes[:-2] + [tagged(b"TapBranch", b"".join(sorted(nodes[-2:])))]
    return b"\x52\x20" + nodes[0]


def messages(t, keys):
    """Fill in the keys. Return each HTLC transaction's sighash, and each HTLC's output index."""
    out = lambda value, s: le(value, 8) + var(s)
    kinds = ["offered" if h["offered"] else "received" for h in t["htlcs"]]
    htlcs = [(h["amount"], script(t, k, h, e), h["expiry"]) for h, k, e in zip(t["htlcs"], kinds, keys)]
    outs = [(0, b"\x51\x02\x4e\x73", 0), (t["balance"], script(t, "balance"), 0)]
    outs += [(t["peer balance"], script(t, "peer balance"), 0)] + htlcs
    if t["order"] == "BOLT 3":  # by amount, script and expiry
        outs.sort()
    txid = H(
        H(
            le(t["version"], 4)
            + b"\1"
            + bytes.fromhex(t["funding outpoint"])
            + b"\0"
            + le(t["sequence"], 4)
            + bytes([len(outs)])
            + b"".join(out(v, s) for v, s, _ in outs)
            + le(t["locktime"], 4)
        )
    )
    signed = []
    for h, k, e, o in zip(t["htlcs"], kinds, keys, htlcs):
        leaf = LEAVES[k]["timeout" if h["offered"] else "success"]
        signed.append(
            tagged(
                b"TapSighash",
                bytes([0, t["sighash type"]])
                + le(t["version"], 4)
                + le(h["expiry"] * h["offered"], 4)
                + b"\2"
                + txid
                + le(outs.index(o), 4)
                + out(*o[:2])
                + le(t["HTLC sequence"], 4)
                + H(out(h["amount"], script(t, "balance")))
                + leaf_hash(t, h, leaf, e)
                + b"\0"
                + b"\xff" * 4,
            )
        )
    return signed, [outs.index(o) for o in htlcs]


def template(t, omit=None):
    """An injective encoding of everything but the derived keys. Leaving a field out is a mutant."""
    keep = lambda d: {k: v for k, v in d.items() if k != omit}
    return json.dumps(keep({**t, "htlcs": [keep(h) for h in t["htlcs"]]}), sort_keys=True).encode()


def seed(tmpl, i):
    return hmac.digest(SECRET, H(tmpl) + i.to_bytes(2, "big"), "sha512")[:48]


def derive(tmpl, i, root=DISABLED):
    s = seed(tmpl, i)
    sk = s + root + SHAPE + S.fxmss_node(s[:16], 0, S.FXMSS_HEIGHT, s[32:], *SHAPE)
    return sk, S.shrincs_pubkey_from_seckey(sk)


def presign(t):
    keys = [derive(template(t), i, bytes.fromhex(t["stateless root"])) for i in range(len(t["htlcs"]))]
    signed, _ = messages(t, [pk for _, pk in keys])
    return [(m, S.shrincs_sign(m, b"", sk, 0, None), pk) for m, (sk, pk) in zip(signed, keys)]


def terms(r, n):
    hx = lambda k: r.randbytes(k).hex()
    htlc = lambda: {"offered": r.randrange(2), "amount": 5000, "payment hash": hx(32), "expiry": 900_000}
    return {
        "funding outpoint": hx(36),
        "version": 3,
        "sequence": 0x80000001,
        "locktime": 0x20000001,
        "balance": 10**6,
        "peer balance": 2 * 10**6,
        "K": hx(48),
        "K'": hx(48),
        "revocation hash": hx(32),
        "delay": 144,
        "leaf version": 0xC2,
        "layout": 0,
        "order": "BOLT 3",
        "sighash type": 0x83,
        "HTLC sequence": 0,
        "stateless root": DISABLED.hex(),
        "htlcs": [htlc() for _ in range(n)],
    }


def changed(t, field):
    """The same terms, with one field changed."""
    t = copy.deepcopy(t)
    d = t if field in t else t["htlcs"][0]
    v = d[field]
    d[field] = (
        "as listed" if field == "order" else v ^ 1 if isinstance(v, int) else f"{int(v[0], 16) ^ 1:x}{v[1:]}"
    )
    return t


def cost(f, *args):
    """The calls to SHA-256 that f makes, and their 64-byte blocks, less one fixed block per call."""
    calls.clear()
    f(*args)
    return len(calls), sum((n + 8) // 64 for n in calls)


t = terms(random.Random(1), 10)
first = presign(t)
assert all(len(sig) == 548 and S.shrincs_verify(m, sig, b"", pk) for m, sig, pk in first)
assert not any(S.shrincs_verify(a[0], b[1], b"", b[2]) for a in first for b in first if a != b)
sk, pk = derive(template(t), 0)
assert not S.shrincs_verify(first[0][0], S.shrincs_sign(first[0][0], b"", sk, None, None), b"", pk)
print("Ten derived keys sign in 548 bytes. Each verifies only for its own sighash, and not statelessly.")
assert presign(copy.deepcopy(t)) == first
print("Repeating a template repeats its signatures.")
print("Output indices of the ten HTLCs, in BOLT 3's order:", *messages(t, [pk for *_, pk in first])[1])

print("\nChange one field. How many of ten keys then sign a second message, if the template")
print(f"{'':20}{'has the field':>16}{'omits it':>12}")
for field in [f for f in t if f != "htlcs"] + list(t["htlcs"][0]):
    reused = []
    for omit in None, field:
        runs = []
        for u in t, changed(t, field):
            seeds = [seed(template(u, omit), i) for i in range(10)]  # each fixes a one-time key
            keys = [s[32:] + bytes.fromhex(u["stateless root"]) + s[:16] for s in seeds]  # stand-ins
            runs.append(dict(zip(seeds, messages(u, keys)[0])))
        reused.append(sum(runs[1].get(k, m) != m for k, m in runs[0].items()))
    print(f"{field:20}{reused[0]:16}{reused[1]:12}")
    assert reused == [0, 10]

small, full = cost(derive, b"", 0), cost(S.shrincs_keygen, seed(b"", 0), SHAPE)
print(f"\nKey generation: {small[0]} hashes, against {full[0]} with a stateless root.")
print(f"Ten keys and signatures, without caching: {cost(presign, t)[0]} hashes.")
sign = sum(cost(S.shrincs_sign, le(j, 32), b"", sk, 0, None)[1] for j in range(1000)) / 1000 - (
    LEAF_HASHES - 1
)
print(
    f"In blocks: {(small[1] + 1) // 2} per one-time key, and a mean of {sign:.0f} to sign with the tree stored."
)
assert small[1] + 1 == 2 * LEAF_HASHES and abs(sign - SIGN_HASHES) < 10

for shape, depth, state in (1, 1, 0), (1, 8, 0), (1, 9, 511), (0, 255, 255), (0, 1, None):
    sk, pk = S.shrincs_keygen(seed(b"", depth), bytes([shape, depth]))
    sig = S.shrincs_sign(b"", b"", sk, state, None)
    assert S.shrincs_verify(b"", sig, b"", pk) and len(sig) == (
        STATELESS if state is None else stateful(depth)
    )
print("The sizes in costs.py match valid signatures at depths 1, 8, 9 and 255, and in the stateless mode.")
