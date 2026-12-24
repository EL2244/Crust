"""Each line of parts.txt in graupel/reshare/vectors, computed from the specifications and the READMEs.

Run: python3 reshare_vectors.py
It is independent of the Rust code. G is specs/graupel.md and K is specs/graupel-keygen.md. The hash
functions are those of graupel/core/reference, which need pycryptodomex. Each planted change must make a line fail,
and each line must fail under some change.
"""
import hashlib
import runpy
import sys
from pathlib import Path

import Cryptodome  # noqa: F401 (hashes.py needs it)

ROOT = Path(__file__).resolve().parents[2]
HASHES = runpy.run_path(str(ROOT / "graupel/core/reference/hashes.py"))
G, Hash, PRF, Uniform = (HASHES[x] for x in ("G", "Hash", "PRF", "Uniform"))

TEXT = (ROOT / "graupel/reshare/vectors/parts.txt").read_text()
GIVEN = dict(line.split(" = ") for line in TEXT.splitlines() if line and not line.startswith("#"))
Q5 = 236938241  # prime 5 (G, section 4)


def seed(label, n):
    return hashlib.shake_256(b"harness/seed" + bytes(8) + label.encode()).digest(n)


def digest(data):
    return hashlib.shake_256(data).digest(32)


a, b, key = seed("digest a", 64), seed("digest b", 64), seed("pair key", 32)


def lines(labels={}, names={}, width=2, entry=1, ends=1, sender=1, order=1, joined=False, prime=False, signed=False):
    """The defaults are the true reading. A value of -1 swaps a pair."""
    label = lambda x: labels.get(x, x)
    name = lambda x: names.get(x, x)
    number = lambda x: x.to_bytes(width, "little")
    pair = lambda lo, hi: [number(x) for x in (lo, hi)[::ends]]
    tag = lambda named, by, other, view: PRF(
        key, label("echo"), a, *pair(2, 130), name(named), number((by, other)[::sender][0]), view).read(32)
    signers = b"".join(x.to_bytes(entry, "little") for x in (1, 3))
    weights = G(label("reshare-weights"), *(a, "fresh")[::order]).read(1000)
    if signed:
        weights = b"".join((x - 128).to_bytes(8, "little", signed=True) for x in weights)
    ciphertexts = ["lowhigh"] if joined else ["low", "high"][::order]
    return {
        # K, section 8, steps 1, 4 and 7.
        'task of "request"': Hash(label("reshare-task"), "request"),
        'id of a, [1, 3], "nonces"': Hash(label("reshare-id"), a, *(signers, "nonces")[::order]),
        'view of a, "fresh"': Hash(label("reshare-view"), *(a, "fresh")[::order]),
        'handle of a, "lists"': Hash(label("reshare-handle"), *(a, "lists")[::order]),
        'weights of a, "fresh", 1,000 bytes': digest(weights),
        # K, section 7, step 1.
        "stored pair key of key, a, 2, 5": PRF(key, label("stored"), a, *pair(2, 5)).read(32),
        'record of "share", "keys"': Hash(label("record"), *("share", "keys")[::order]),
        "coin key of b, a, b": PRF(b, label("coin-key"), *(a, b)[::order]).read(32),
        # K, section 8: the coins, then steps 1 to 3.
        'draw of b, 130, "fresh", "nonce", 4, a, 40 bytes':
            PRF(b, label("reshare-draw"), number(130), "fresh", name("nonce"), *(number(4), a)[::order]).read(40),
        'pair key part of key, 2, 130, a, "low", "high"':
            PRF(key, label("pair"), *[number(x) for x in (2, 130)[::sender]], a, *ciphertexts).read(32),
        'tag of key, a, 2, 130, "joined", from 130, b': tag("joined", 130, 2, b),
        'tag of key, a, 2, 130, "dealt", from 2, a': tag("dealt", 2, 130, a),
        'point of key, a, 2, 130, "point", prime 5, 8 values': Uniform(PRF(
            key, label("reshare-point"), a, *pair(2, 130), name("point"),
            Q5.to_bytes(4, "little") if prime else number(5)), Q5, 8),
    }


def failing(**change):
    """The numbers, from 1, of the lines of the file that differ from the computed value or have none."""
    shown = {k: v.hex() if isinstance(v, bytes) else " ".join(map(str, v)) for k, v in lines(**change).items()}
    return [n for n, (k, v) in enumerate(GIVEN.items(), 1) if shown.get(k) != v]


def swap(x, y):
    return {x: y, y: x}


CHANGES = {
    "labels reshare-task and reshare-id swapped": dict(labels=swap("reshare-task", "reshare-id")),
    "labels reshare-view and reshare-handle swapped": dict(labels=swap("reshare-view", "reshare-handle")),
    "labels stored and coin-key swapped": dict(labels=swap("stored", "coin-key")),
    "labels pair and echo swapped": dict(labels=swap("pair", "echo")),
    "label report for record": dict(labels={"record": "report"}),
    "labels draw, point and weights without reshare-":
        dict(labels={"reshare-" + x: x for x in ("draw", "point", "weights")}),
    "name joined for dealt": dict(names={"dealt": "joined"}),
    "name pad for point": dict(names={"point": "pad"}),
    "sender swapped with receiver": dict(sender=-1),
    "low and high numbers swapped": dict(ends=-1),
    "last two inputs swapped": dict(order=-1),
    "numbers in one byte": dict(width=1),
    "entries of the signer list in two bytes": dict(entry=2),
    # Other readings of the texts.
    "names with the prefix of a label": dict(names={x: "graupel/" + x for x in ("nonce", "joined", "dealt", "point")}),
    "both ciphertexts in one part": dict(joined=True),
    "the prime's value in four bytes for its index": dict(prime=True),
    "weights digested as integers less 128": dict(signed=True),
}

failed, caught, missed = failing(), set(), 0
for n, text in enumerate(GIVEN, 1):
    print(f"{n} {text}: {'fail' if n in failed else 'pass'}")
print(f"lines: {len(GIVEN) - len(failed)} of {len(GIVEN)} pass")
for text, change in CHANGES.items():
    hit = [n for n in failing(**change) if n not in failed]
    caught.update(hit)
    missed += not hit
    print(f"change, {text}: {'fails ' + ' '.join(map(str, hit)) if hit else 'not caught'}")
print(f"changes: {len(CHANGES) - missed} of {len(CHANGES)} caught")
print(f"lines that fail under some change: {len(caught)} of {len(GIVEN)}")
sys.exit(1 if failed or missed or len(caught) < len(GIVEN) or len(GIVEN) != len(lines()) else 0)
