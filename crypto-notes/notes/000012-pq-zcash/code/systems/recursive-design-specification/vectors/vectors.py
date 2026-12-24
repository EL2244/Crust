"""Test vectors for the seed's children, the token key and the cc words (Appendix A of the specification)."""

import hashlib
from blake3 import blake3
from Crypto.Hash import KMAC256

NETWORK, PID, LGE, DI, DH, MAX, ALG = 1, 0, 12, 25, 32, 2_100_000_000_000_000, 1
TAG = dict(txid=21, chunk=22, cells=37, memo=38, token=201, cc=205, acct=208)
ZERO = bytes(32)


def word(*limbs):
    """The word with these 64-bit limbs, lowest first."""
    return b"".join(x.to_bytes(8, "little") for x in limbs).ljust(32, b"\0")


PREFIX = int.from_bytes(b"pq-hash\0", "little")
CHAINID = blake3(word(PREFIX, 2, 0, NETWORK) + ZERO + word(PID, LGE, DI, DH) + word(MAX)).digest()


def H(tag, *words):
    return blake3(word(PREFIX, 0, TAG[tag], NETWORK) + CHAINID + b"".join(words)).digest()


def T(tag, *words):
    return hashlib.sha256(word(tag) + word(NETWORK) + b"".join(words)).digest()


def root(tag, depth, items):
    if not items:
        return ZERO
    if depth == 0:
        return items[0]
    half = 1 << (depth - 1)
    return H(tag, root(tag, depth - 1, items[:half]), root(tag, depth - 1, items[half:]))


def tree(tag, items):
    return root(tag, max(len(items) - 1, 0).bit_length(), items)


def ask(se, kind, label):
    data = bytes(8) + CHAINID + kind.to_bytes(8, "little") + ALG.to_bytes(8, "little") + label
    return KMAC256.new(key=se, data=data, mac_len=64, custom=b"pq eo").digest()


def txid(n, branch, expiry, descriptors, field):
    chunks = [H("chunk", *field[i : i + 8]) for i in range(0, len(field), 8)]
    return H(
        "txid",
        word(n, 0, branch, expiry),
        word(len(descriptors), len(field)),
        ZERO,
        ZERO,
        tree("memo", chunks),
        tree("cells", descriptors),
    )


def show(name, value):
    print(name, value.hex())


# Sample 4 of NIST's examples for KMAC (SP 800-185).
assert (
    KMAC256.new(key=bytes(range(0x40, 0x60)), data=bytes(range(4)), mac_len=64, custom=b"My Tagged Application")
    .hexdigest()
    .startswith("20c570c31346f703c9ac36c61c03cb64")
)

show("chainid", CHAINID)
for s, seed in enumerate((ZERO, bytes(range(32)))):
    core, se = T(303, seed), T(307, seed)
    show(f"seed{s}", seed)
    show(f"seed{s}.core", core)
    show(f"seed{s}.se", se)
    show(f"seed{s}.transparent", b"".join(T(300, seed, word(7), word(1), word(i))[:16] for i in range(3)))
    for name, kind, label in (
        ("single0", 0, word(0)),
        ("single7", 0, word(7)),
        ("shared", 1, word(ALG + 256 * 5, 6, 7, 8)),
    ):
        a = ask(se, kind, label)
        show(f"seed{s}.{name}.label", label)
        show(f"seed{s}.{name}.sk", H("acct", core, word(kind), label))
        show(f"seed{s}.{name}.ask", a)
        show(f"seed{s}.{name}.tk", H("token", a))

for c, memo_words in ((1, 60), (3, 174)):
    n, branch, expiry = 4 * c, 1, 1048
    descriptors = [word(1, c, j) for j in range(c)]
    memo = [word(2, c, i) for i in range(memo_words)]
    cc = [word(3, c, j) for j in range(c)]
    field = memo + cc
    show(f"cc{c}.field.sha256", hashlib.sha256(len(field).to_bytes(2, "little") + b"".join(field)).digest())
    show(f"cc{c}.txid", txid(n, branch, expiry, descriptors, field))
    show(f"cc{c}.txid.without", txid(n, branch, expiry, descriptors, memo))
    for j in range(c):
        show(f"cc{c}.pair{j}", H("cc", descriptors[j], ZERO, word(j), descriptors[j - 1]) + cc[j])
