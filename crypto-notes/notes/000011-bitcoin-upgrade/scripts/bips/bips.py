#!/usr/bin/env python3
"""Runs Bitcoin's own test vectors on our Schnorr code and our model validator (Chapter 7, Appendix F).

1. BIP 340's vectors on the verifier and curve arithmetic of ../schnorr/schnorr.py, with secp256k1's
   parameters and encodings put in. The signer, which differs from ours, is written here.
2. BIP 341's wallet vectors on the hashes, Merkle paths, serialization, weight and sighash of ../sharing/model.py.
3. Script-path spends from Bitcoin Core's tests on the model's interpreter, with Taproot's keys put in.
4. Cases we wrote, from the text of BIPs 341 and 342, for the rules of the model that those do not reach.

    python3 bips.py    (ten seconds)
"""

import csv
import json
import re
import sys
from collections import Counter
from dataclasses import dataclass
from io import BytesIO
from types import ModuleType

sys.dont_write_bytecode = True
sys.path[:0] = "..", "../sharing"
import model
import weights
from model import CHECKSIG, CHECKSIGADD, DROP, EQUALVERIFY, NUMEQUAL, ONE, SHA256, SINGLE, TWO
from model import le, need, num, script, sha, tagged, var

h, big = bytes.fromhex, int.from_bytes
schnorr = ModuleType("schnorr")  # with fields of 32 bytes
exec(re.sub(r"\b66\b", "32", open("../schnorr/schnorr.py").read()).replace("!= 132", "!= 64"), vars(schnorr))
CURVE = schnorr.Curve(
    p=2**256 - 2**32 - 977,
    a=0,
    b=7,
    n=2**256 - 0x14551231950B75FC4402DA1732FC9BEBF,
    G=(
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
)

# 1. BIP 340 writes a point as its x, and admits only those with even y.
schnorr.P521, schnorr.N, schnorr.G = CURVE, CURVE.n, CURVE.G
schnorr.encode = lambda point: point[0].to_bytes(32) + b"odd" * (point[1] % 2)
schnorr.decode = lambda data: CURVE.lift(big(data), 0) if len(data) == 32 else None
schnorr.challenge = lambda R, key, m: big(schnorr.tagged_hash("BIP0340/challenge", R + key + m))


def even(k):
    """The scalar, negated if its point has odd y, and that point's encoding."""
    x, y = CURVE.mul(k, CURVE.G)
    return CURVE.n - k if y % 2 else k, x.to_bytes(32)


def sign(secret, message, aux):
    d, key = even(big(secret))
    masked = d ^ big(schnorr.tagged_hash("BIP0340/aux", aux))
    k, R = even(big(schnorr.tagged_hash("BIP0340/nonce", masked.to_bytes(32) + key + message)) % CURVE.n)
    return key, R + ((k + schnorr.challenge(R, key, message) * d) % CURVE.n).to_bytes(32)


count = Counter()
for row in csv.DictReader(open("bip340.csv")):
    key, message, signature = h(row["public key"]), h(row["message"]), h(row["signature"])
    valid = row["verification result"] == "TRUE"
    assert schnorr.verify(key, message, signature) == valid, row["index"]
    if row["secret key"]:
        assert sign(h(row["secret key"]), message, h(row["aux_rand"])) == (key, signature)
    count.update([valid, "made" * bool(row["secret key"])])
print(f"BIP 340: {count[True]} signatures accepted, {count[False]} rejected, and {count['made']} made, as expected")


# 2. The model's outputs commit to a script tree alone. Taproot's add it to an internal key.
def tweak(internal, root):
    P = schnorr.decode(internal)
    return P and CURVE.add(P, CURVE.mul(big(tagged(b"TapTweak", internal, root)), CURVE.G))


@dataclass
class OutputKey:
    """Equal to the Merkle root that leads from the control block's internal key to this key."""

    key: bytes
    control: bytes

    def __eq__(self, root):
        Q = tweak(self.control[1:33], root)
        return Q and (Q[0].to_bytes(32), Q[1] % 2) == (self.key, self.control[0] % 2)


class Input(model.Input):
    """An input that spends the given output. In the model the control block lacks Taproot's key."""

    def __init__(self, outpoint, sequence, spent, witness):
        super().__init__(outpoint, None, witness, num(spent[:8]), sequence)
        self.spent = spent

    def spk(self):
        return self.spent[8:]

    def parts(self):
        arguments, code, control, annex = super().parts()
        need(33 <= len(control) and self.spent[8:11] == b"\x22\x51\x20")
        self.root = OutputKey(self.spent[11:], control)
        return arguments, code, bytes([control[0] & 0xFE]) + control[33:], annex


def parse(raw, spent):
    """A transaction without witnesses, whose inputs spend the given serialized outputs."""
    f = BytesIO(raw)
    size = lambda: n if (n := f.read(1)[0]) < 253 else num(f.read(2 << n - 253))
    version = num(f.read(4))
    ins = [(f.read(36), f.read(size()), num(f.read(4))) for _ in range(size())]
    outs = [f.read(8) + var(f.read(size())) for _ in range(size())]
    locktime = f.read()
    assert len(locktime) == 4  # so no earlier read was cut short, and nothing follows
    return model.Tx([Input(a, c, s, []) for (a, _, c), s in zip(ins, spent, strict=True)], outs, num(locktime), version)


def leaves(tree):
    return [tree] if isinstance(tree, dict) else leaves(tree[0]) + leaves(tree[1])


def root(tree):
    if isinstance(tree, dict):
        return model.leaf_hash(tree["leafVersion"], h(tree["script"]))
    return model.branch(*map(root, tree))


vectors, paths = json.load(open("bip341.json")), 0
for v in vectors["scriptPubKey"]:
    tree, mid, out = v["given"]["scriptTree"], v["intermediary"], v["expected"]
    assert tweak(h(v["given"]["internalPubkey"]), root(tree) if tree else b"")[0] == big(h(mid["tweakedPubkey"]))
    if tree:
        assert [root(x).hex() for x in leaves(tree)] == mid["leafHashes"] and root(tree).hex() == mid["merkleRoot"]
        for leaf, control in zip(leaves(tree), out["scriptPathControlBlocks"], strict=True):
            for changed in (0, 1):  # the model does not run scripts under these leaf versions
                witness = [h(leaf["script"]) + b"\0" * changed, h(control)]
                x = Input(bytes(36), 0, bytes(8) + var(h(out["scriptPubKey"])), witness)
                assert model.Validator(model.Tx([x], [])).valid() != changed
            paths += 1
print(f"BIP 341: {len(vectors['scriptPubKey'])} output keys and {paths} Merkle paths agree")

(v,) = vectors["keyPathSpending"]
raw, signed = h(v["given"]["rawUnsignedTx"]), h(v["auxiliary"]["fullySignedTx"])
tx = parse(raw, [le(u["amountSats"], 8) + var(h(u["scriptPubKey"])) for u in v["given"]["utxosSpent"]])
assert tx.base() == raw
for spend in v["inputSpending"]:
    # The vectors spend by key. A spend by script signs the same message, with another type and the leaf appended.
    i, kind, message = spend["given"]["txinIndex"], spend["given"]["hashType"], h(spend["intermediary"]["sigMsg"])
    at = 10 + 128 * (kind < 0x80) + 32 * (kind & 3 < 2)
    assert message[at] == 0 and tagged(b"TapSighash", message).hex() == spend["intermediary"]["sigHash"]
    tx.ins[i].witness = [b"\x51", b"\xc0" + bytes(32)]
    extension = model.leaf_hash(0xC0, b"\x51") + b"\0" + b"\xff" * 4
    assert model.sighash(tx, i, kind) == tagged(b"TapSighash", message[:at], b"\2", message[at + 1 :], extension)
    tx.ins[i].witness = list(map(h, spend["expected"]["witness"]))
# Of the other two inputs, one has a witness of two items and one a script of 107 bytes, which the model lacks.
tx.ins[5].witness = [signed[-310:-239], signed[-238:-205]]
witnesses = b"".join(x.witness_bytes() for x in tx.ins)
assert signed.endswith(witnesses + raw[-4:]) and len(signed) == len(raw) + 107 + 2 + len(witnesses)
assert tx.weight() + 4 * 107 == 3 * (len(raw) + 107) + len(signed)
print(f"BIP 341: the transaction, its weight and the messages for {len(v['inputSpending'])} sighash types agree")


# 3. The model's interpreter, with BIP 342's leaf version, keys, signatures and limit on items.
class Tapscript(model.Validator):
    def check(self, i, version, key, arg, codesep):
        need(key)
        if arg and len(key) == 32:
            need(len(arg) == 64 or len(arg) == 65 and 0 < arg[64] and not arg[64] & model.FLAGS)
            need(schnorr.verify(key, model.sighash(self.tx, i, num(arg[64:]), codesep), arg[:64]))
        return 50 * bool(arg)


model.PQC, model.ECC, count = 0xC0, None, Counter()
for line in open("core.jsonl"):
    t = json.loads(line)
    tx = parse(h(t["tx"]), list(map(h, t["prevouts"])))
    assert 0 <= t["index"] < len(tx.ins)
    for result in ("success", "failure"):
        if result in t:
            x = tx.ins[t["index"]]
            x.witness = list(map(h, t[result]))
            assert len(x.witness_bytes()) == weights.witness(*map(len, x.witness))
            validator = Tapscript(tx, model.Rules(item_limit=520))
            assert validator.valid(t["index"]) == (result == "success"), (t["comment"], result)
            count[t["comment"].split("/")[0], result] += 1
print("Bitcoin Core's spends, by kind of test: accepted, rejected")
for kind in sorted({kind for kind, _ in count}):
    print(f"  {kind:12}{count[kind, 'success']:5}{count[kind, 'failure']:5}")


# 4. Each case is a result, a script and its arguments. A key of 33 bytes has an unknown type, and accepts any signature.
def valid(code, arguments=(), control=b"\xc0"):
    root = model.leaf_hash(control[0], code)
    x = model.Input(bytes(36), model.branch(root, control[1:]) if control[1:] else root, [*arguments, code, control])
    return Tapscript(model.Tx([x], []), model.Rules(item_limit=520)).valid()


SUMS = [("81", ""), ("", "01"), ("80", "01"), ("7e", "7f"), ("7f", "8000"), ("ff00", "0001")]
SUMS += [("8180", "8080"), ("8080", "ff"), ("0181", "0081")]
CASES = [
    *((True, script(b"x", h(a), bytes(33), CHECKSIGADD, h(b), EQUALVERIFY, ONE)) for a, b in SUMS),
    (True, script(b"", h("81"), bytes(33), CHECKSIGADD, h("81"), EQUALVERIFY, ONE)),
    (True, script(b"", bytes(33), CHECKSIG, b"", EQUALVERIFY, ONE)),
    *((True, script(h(a), h(b), NUMEQUAL)) for a, b in [("02", "0200"), ("81", "0180"), ("", "80"), ("ffffff7f",) * 2]),
    *((False, script(h(a), h(b), NUMEQUAL)) for a, b in [("01", "02"), ("02", "01"), ("01", "81"), ("0100000000",) * 2]),
    (True, script(TWO, h("02"), EQUALVERIFY, ONE, TWO, NUMEQUAL, b"", EQUALVERIFY, ONE)),
    *((False, script(h(a), h(b), EQUALVERIFY, ONE)) for a, b in [("01", "02"), ("02", "01"), ("01", "0100")]),
    (True, script(SHA256, sha(b"x"), EQUALVERIFY, ONE), [b"x"]),
    (False, script(SHA256, sha(b"x"), EQUALVERIFY, ONE), [b"y"]),
    *((True, script(h(a))) for a in ("01", "81", "8000", "0001", "01" * 76)),
    *((False, script(h(a))) for a in ("", "00", "80", "0080")),
    *((True, h(code)) for code in ("50", "0050", "504c", "00504c", "6a50", "4c0101")),
    *((False, h(code)) for code in ("", "75", "5151", "516a", "0201", "4c", "4c0201", "0250")),
    (True, script(*[DROP] * 999), [b"\1"] * 1000),
    (False, script(*[DROP] * 1000), [b"\1"] * 1001),
    (False, script(ONE, *[DROP] * 1000), [b"\1"] * 1000),
    (True, script(ONE), [], b"\xc0" + bytes(32)),
    *((False, script(ONE), [], b"\xc0" + bytes(n)) for n in (16, 31)),
    (True, script(ONE), [], b"\x52"),
    (False, script(ONE), [], b"\x50"),  # this is an annex, which leaves no script
    (False, script(CURVE.G[0].to_bytes(32), CHECKSIG), [bytes(64) + bytes([SINGLE])]),  # there is no output to sign
]
for result, *case in CASES:
    assert valid(*case) == result, case[0].hex()
assert (model.compact(252), model.compact(253)) == (h("fc"), h("fdfd00"))
print(f"Cases of our own: {len(CASES)} as expected")
