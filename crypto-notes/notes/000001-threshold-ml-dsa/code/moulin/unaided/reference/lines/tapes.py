"""Tapes, seeds and the forms of values."""
import hashlib
import numpy as np
from moulin import ring as r
from moulin.encoding import Stream


def tape(name):
    """SHAKE256 of the name alone."""
    return Stream(hashlib.shake_256(name.encode()))


class Tape(Stream):
    """The tapes of engine.txt."""

    def __init__(self, name):
        super().__init__(hashlib.shake_256(b"\x00moulin vectors " + name.encode()))

    def U(self, b, n=r.N):
        return (np.frombuffer(self.read(8 * n), dtype="<u8") & np.uint64((1 << b) - 1)).astype(np.int64)

    def S(self, b, n=r.N):
        return self.U(b + 1, n) - (1 << b)


def residues(stream, iota, n=r.N):
    """n residues for each prime of Q_iota in turn."""
    return r.R(iota, np.stack([stream.uniform(n, r.PRIMES[k]).astype(np.uint64) for k in r.MODULI[iota]]))


def seed(name, purpose, p, c):
    return hashlib.shake_256(b"harness/seed" + c.to_bytes(8, "little") + ("%s/%s/%d" % (name, purpose, p)).encode()).digest(64)


def long(b):
    return "%d %s" % (len(b), hashlib.sha3_256(b).hexdigest())


def show(v, full=128):
    """Text as it is, bytes in hex up to this length, and a long value above it."""
    return v if isinstance(v, str) else v.hex() if len(v) <= full else long(v)


def nums(v):
    return " ".join(str(int(x)) for x in v)


def words(v):
    return np.asarray(v).astype("<i8").tobytes()
