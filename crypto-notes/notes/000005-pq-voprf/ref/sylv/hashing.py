"""SPEC section 3: tags, hashes, streams, packing, public sampling."""
import hashlib
import json
import os
import numpy as np

_J = json.load(open(os.path.join(os.path.dirname(__file__), "..", "..", "params", "suites.json")))
# Bytes in a digest, in an element of F_p, and in what is reduced mod p.
NH, NP, NW = 8 * _J["digest_words"], _J["field"]["p_bytes"], 8 * _J["wide_words"]

KID, H1, H2, TAG_HASH, CHECK, KEYGEN_SEED, RHO, BLIND_HEDGE, BLIND_SEED = range(9)
X_A, X_KEY, X_PRF_KEY, X_GUARD = 0x10, 0x11, 0x12, 0x13
X_SLOTS, X_W, X_BETA, X_R, X_E, X_Y = range(0x18, 0x1E)
INIT, ROOT, LEAF, NODE, ABSORB, CHAL, QUERY, COINS = range(8)
SYS_CLIENT, SYS_KEY = 0x40, 0x80
U64 = np.uint64


class DeserializeError(Exception):
    pass


class SampleFail(Exception):
    """Unif, Query or Grind failed."""


def le64(w):
    return int(w).to_bytes(8, "little")


def tg(sid, kind, index=0):
    assert 0 <= index < 1 << 32
    return (0x53 << 56) + (0x01 << 48) + (sid << 40) + (kind << 32) + index


def H(tag, m):
    assert len(m) % 8 == 0
    return hashlib.shake_256(le64(tag) + m).digest(NH)


def _framed(tag, fields):
    h = hashlib.shake_256(le64(tag))
    for f in fields:
        h.update(le64(len(f)))
        h.update(f)
    return h


def HF(tag, *fields):
    return _framed(tag, fields).digest(NH)


def HP(p, tag, *fields):
    return int.from_bytes(_framed(tag, fields).digest(NW), "little") % p


class Stream:
    def __init__(self, tag, seed, sid):
        assert len(seed) == NH
        self.prefix = hashlib.shake_256(le64(tag) + seed + le64(sid))
        self.block = 0
        self.buf = b""

    def bytes(self, n):
        """The next n bytes; n is a multiple of 8."""
        assert n % 8 == 0
        parts, have = [self.buf], len(self.buf)
        while have < n:
            h = self.prefix.copy()
            h.update(le64(self.block))
            parts.append(h.digest(136))
            self.block += 1
            have += 136
        data = b"".join(parts)
        self.buf = data[n:]
        return data[:n]

    def words(self, n):
        return np.frombuffer(self.bytes(8 * n), dtype="<u8").astype(U64)

    def word(self):
        return int.from_bytes(self.bytes(8), "little")


def pack(v, b):
    """Pack_b along the last axis; returns an array of bytes with the same leading axes."""
    v = np.ascontiguousarray(v, dtype="<u8")
    assert b == 64 or not (v >> U64(b)).any()
    n = v.shape[-1]
    bits = np.unpackbits(v.view(np.uint8).reshape(v.shape + (8,)), axis=-1, bitorder="little")
    bits = bits[..., :b].reshape(v.shape[:-1] + (n * b,))
    pad = -(n * b) % 64
    bits = np.concatenate([bits, np.zeros(v.shape[:-1] + (pad,), np.uint8)], axis=-1)
    return np.packbits(bits, axis=-1, bitorder="little")


def Pack(v, b):
    return pack(np.asarray(v, dtype=U64).reshape(-1), b).tobytes()


def packed_len(n, b):
    return 8 * ((n * b + 63) // 64)


class Reader:
    """Reads sections from a byte string and records where each one lies."""

    def __init__(self, data):
        self.data, self.pos, self.sections = data, 0, []

    def take(self, n, name="bytes"):
        if self.pos + n > len(self.data):
            raise DeserializeError("short input: " + name)
        out = self.data[self.pos:self.pos + n]
        self.sections.append((name, self.pos, n))
        self.pos += n
        return out

    def unpack(self, n, b, name, bound=None):
        """Returns (values, raw bytes)."""
        raw = self.take(packed_len(n, b), name)
        bits = np.unpackbits(np.frombuffer(raw, np.uint8), bitorder="little")
        if bits[n * b:].any():
            raise DeserializeError("padding bit set: " + name)
        full = np.zeros((n, 64), np.uint8)
        full[:, :b] = bits[:n * b].reshape(n, b)
        v = np.packbits(full, axis=-1, bitorder="little").view("<u8").reshape(n).astype(U64)
        if bound is not None and (v >= U64(bound)).any():
            raise DeserializeError("value out of range: " + name)
        return v, raw

    def done(self):
        if self.pos != len(self.data):
            raise DeserializeError("trailing bytes")


def enc(a):
    return int(a).to_bytes(NP, "little")


def dec(p, b):
    a = int.from_bytes(b, "little")
    if len(b) != NP or a >= p:
        raise DeserializeError("F_p element")
    return a


def Unif(st, q, n):
    """n elements of F. Never reads past the word that gives the last element."""
    mask = U64((1 << q.bit_length()) - 1)
    out, have, run = [], 0, 0
    while have < n:
        w = st.words(n - have) & mask
        ok = np.flatnonzero(w < U64(q))
        gaps = np.diff(np.concatenate([[-1 - run], ok, [len(w)]])) - 1  # rejections in a row
        if gaps.max() >= 256:
            raise SampleFail("Unif")
        run = int(gaps[-1])
        out.append(w[ok])
        have += len(ok)
    return np.concatenate(out) if out else np.zeros(0, U64)


def Bin(st, J, c):
    assert J % 4 == 0 and c % 8 == 0
    B = np.frombuffer(st.bytes(J // 4 * c), np.uint8).reshape(J // 4, 1, c)
    u = np.arange(4, dtype=np.uint8).reshape(1, 4, 1)
    R = ((B >> (2 * u)) & 1).astype(np.int8) - ((B >> (2 * u + 1)) & 1).astype(np.int8)
    return R.reshape(J, c)


def Query(tag, h, nonce, gr, D, l):
    if nonce >= 1 << 32:
        raise SampleFail("nonce")
    st = Stream(tag, h, nonce)
    if st.word() % (1 << gr):
        raise SampleFail("grinding")
    chosen = set()
    for _ in range(l):
        for _ in range(256):
            x = st.word() % D
            if x not in chosen:
                chosen.add(x)
                break
        else:
            raise SampleFail("Query")
    return sorted(chosen)


def Grind(tag, h, gr):
    prefix = hashlib.shake_256(le64(tag) + h)
    zero, mask = le64(0), (1 << gr) - 1
    for nonce in range(1 << 32):
        s = prefix.copy()
        s.update(le64(nonce) + zero)
        if int.from_bytes(s.digest(8), "little") & mask == 0:
            return nonce
    raise SampleFail("Grind")


def WideP(st, p):
    return int.from_bytes(st.bytes(NW), "little") % p
