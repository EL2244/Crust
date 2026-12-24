"""Section 2 of specs/pingo.md (hashes, packing, private draws), and the seeds, meter and files of the tests."""
import hashlib
import os
import sys

NOTE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "..")
sys.path += [os.path.join(NOTE, "specs", "reference"), os.path.join(NOTE, "code", "rime", "reference")]
from glaze_helped import H, Hk, group, le, short, stream, xor  # noqa: E402, F401

num = lambda b: int.from_bytes(b, "little")
cut = lambda b, n: [b[i:i + n] for i in range(0, len(b), n)]
numbers = lambda *x: b"".join(le(v, 2) for v in x)
bits = lambda s, n: num(s.read(-(-n // 8))) % 2**n


def Stream(label, seed, G, x):
    """G is a set of parties, or the number that stands for a group."""
    return stream(label, seed + (le(G, 8) if isinstance(G, int) else group(G)) + x)


def Draw(own, pid, b, i, e, x): return H("draw", own, pid, le(b, 2), le(i, 2), bytes([e]), x)


def pack(values, w):
    values = [int(v) for v in values]
    assert all(0 <= v < 1 << w for v in values)
    return le(int("".join(format(v, f"0{w}b") for v in reversed(values)) or "0", 2), -(-w * len(values) // 8))


def unpack(data, w, count):
    assert len(data) == -(-w * count // 8) and num(data) >> w * count == 0
    text = format(num(data), f"0{w * count}b")[::-1] if count else ""
    return [int(text[w * i:w * i + w][::-1], 2) for i in range(count)]


class Seeds:
    """The fixed seeds of the tests under a label."""

    def __init__(s, label): s.label = label

    def get(s, purpose, party, counter, size):
        return hashlib.shake_256(b"harness/seed" + le(counter, 8) + f"{s.label}/{purpose}/{party}".encode()).digest(size)


KEYGEN, OFFLINE, ONLINE = range(3)


class Meter:
    """The digest of all messages, with their places and lengths."""

    def __init__(m): m.hash, m.phase, m.step = hashlib.shake_256(), KEYGEN, 0

    def begin(m, phase): m.phase, m.step = phase, 0

    def note(m, from_party, party, message):
        m.hash.update(bytes([m.phase, from_party]) + le(m.step, 8) + le(party, 8) + le(len(message), 8) + message)

    def round(m, parties, to, replies=()):
        """to is one message for all or a list. A party that refuses has the reply None, and a delivery has no replies."""
        for i, x in zip(parties, [to] * len(parties) if isinstance(to, bytes) else to, strict=True):
            m.note(0, i, x)
        for i, x in zip(parties, replies):
            if x is not None:
                m.note(1, i, x)
        m.step += 1
        return replies

    def transcript(m): return m.hash.copy().hexdigest(32)


def judge(path, lines):
    """Compares the file with the pairs of name and value that lines gives, in order, and exits."""
    kept = [tuple(x.rstrip("\n").split(" = ")) for x in open(path) if not x.startswith("#")]
    count = 0
    for count, made in enumerate(lines, 1):
        if count > len(kept) or made != kept[count - 1]:
            sys.exit(f"FAIL at {made[0]}")
    if count != len(kept) or not kept:
        sys.exit("FAIL the file has other lines")
    print(f"agrees on {count} lines")
