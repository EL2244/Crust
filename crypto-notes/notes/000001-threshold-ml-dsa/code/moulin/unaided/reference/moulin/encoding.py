"""Encodings, hashes and streams of moulin-unaided.md, section 2."""
import hashlib
import numpy as np
from .sp800185 import encode_string, cshake256_state, kmacxof256_state


class Abort(Exception):
    def __init__(self, check, why=""):
        super().__init__(check + ": " + why)
        self.check, self.why = check, why


def bits_of(m):
    return (m - 1).bit_length()


def packed_len(n, m):
    return (n * bits_of(m) + 7) // 8


def pack_bits(v, w):
    v = np.ascontiguousarray(np.asarray(v).ravel(), dtype="<i8")
    if w == 44:
        n = len(v)
        u = np.concatenate([v, np.zeros(n % 2, dtype=np.int64)]).view(np.uint64).reshape(-1, 2)
        out = np.empty((len(u), 11), dtype=np.uint8)
        out[:, :8] = (u[:, 0] | (u[:, 1] << np.uint64(44))).view(np.uint8).reshape(-1, 8)
        out[:, 8:] = (u[:, 1] >> np.uint64(20)).view(np.uint8).reshape(-1, 8)[:, :3]
        return out.tobytes()[:(44 * n + 7) // 8]
    b = np.unpackbits(v.view(np.uint8).reshape(-1, 8), axis=1, bitorder="little")[:, :w]
    return np.packbits(b.ravel(), bitorder="little").tobytes()


def unpack_bits(data, n, w):
    """(values, the padding bits are zero)."""
    extra = 8 * len(data) - n * w
    clean = extra == 0 or data[-1] >> (8 - extra) == 0
    if w == 44:
        raw = np.frombuffer(data + bytes(11 * ((n + 1) // 2) - len(data)), dtype=np.uint8).reshape(-1, 11)
        lo = np.ascontiguousarray(raw[:, :8]).view(np.uint64)[:, 0]
        hi = np.ascontiguousarray(raw[:, 3:]).view(np.uint64)[:, 0]
        v = np.stack([lo & np.uint64(2**44 - 1), hi >> np.uint64(20)], axis=1).ravel()[:n]
        return v.astype(np.int64), clean
    b = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")[:n * w].reshape(n, w)
    return b.astype(np.int64) @ (1 << np.arange(w, dtype=np.int64)), clean


def pack(v, m):
    """A vector modulo m, little-endian at ceil(log2 m) bits a value."""
    return pack_bits(v, bits_of(m))


def unpack(data, n, m, check="C3"):
    if len(data) != packed_len(n, m):
        raise Abort(check, "length")
    v, clean = unpack_bits(data, n, bits_of(m))
    if not clean:
        raise Abort(check, "padding")
    if (v >= m).any():
        raise Abort(check, "range")
    return v


def enc(x):
    """One part as bytes."""
    if isinstance(x, (bytes, bytearray)):
        return bytes(x)
    if isinstance(x, str):
        return x.encode("ascii")
    if isinstance(x, (int, np.integer)):
        return int(x).to_bytes(2, "little")
    raise TypeError(type(x))


def counted(xs):
    return bytes([len(xs)]) + bytes(xs)


def join(parts):
    return b"".join(encode_string(enc(p)) for p in parts)


def label(purpose):
    return b"moulin-u/" + purpose.encode("ascii")


def Hash(purpose, *parts):
    return hashlib.sha3_512(join((label(purpose),) + parts)).digest()


class Stream:
    """An output stream that is read once, from the front."""

    def __init__(self, state):
        self.state, self.buf, self.pos = state, b"", 0

    def _fill(self, end):
        if end > len(self.buf):
            self.buf = self.state.digest(max(end, 2 * len(self.buf)))

    def read(self, n):
        self._fill(self.pos + n)
        self.pos += n
        return self.buf[self.pos - n:self.pos]

    def uniform(self, n, m):
        """n values modulo m by rejection. Words are little-endian, and the next
        draw starts right after the last word read."""
        if n == 0:
            return np.zeros(0, dtype=np.int64)
        w = bits_of(m)
        size, limit = (w + 7) // 8, 2 * n + 1024
        for words in (min(limit, n + n // 12 + 64), limit):
            self._fill(self.pos + size * words)
            raw = np.zeros((words, 8), dtype=np.uint8)
            raw[:, :size] = np.frombuffer(self.buf, np.uint8, size * words, self.pos).reshape(words, size)
            v = raw.view("<i8")[:, 0] & (2**w - 1)
            good = np.flatnonzero(v < m)
            if len(good) >= n:
                self.pos += size * (int(good[n - 1]) + 1)
                return v[good[:n]]
        raise Abort("draw", "the words do not suffice")


def G(purpose, *parts):
    return Stream(cshake256_state(join(parts), b"", label(purpose)))


def PRF(key, purpose, *parts):
    return Stream(kmacxof256_state(key, join(parts), label(purpose)))
