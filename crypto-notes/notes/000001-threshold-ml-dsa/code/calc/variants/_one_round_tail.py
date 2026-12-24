"""Parts of the toy for a garbled tail on Frazil: three machines (clear, garbler, evaluator), the circuit, and small fields."""
import hashlib
from collections import Counter

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

Q, BITS, LB = 8380417, 200, 25
VAL, LOW = 1 << BITS, (1 << BITS) - 1
b2 = hashlib.blake2b


def Hash(*parts, n=32):
    """The hash of the machinery, outside the SHA-3 family. Fields are framed by their lengths."""
    h = b2(digest_size=n)
    for p in parts:
        p = p if isinstance(p, bytes) else p.to_bytes(LB + 1, "little") if isinstance(p, int) else str(p).encode()
        h.update(len(p).to_bytes(4, "little") + p)
    return h.digest()


def stream(n, *parts):
    return Cipher(algorithms.AES(Hash(*parts)), modes.CTR(bytes(16))).encryptor().update(bytes(n))


def residues(n, m, *parts): return (np.frombuffer(stream(8 * n, *parts), np.uint64) % np.uint64(m)).astype(np.int64)
def xor(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()


class Clear:
    """A wire is an integer whose bits are its values on many inputs. It counts ciphertexts and the garbler's hash calls."""

    def __init__(s, width):
        s.one, s.part, s.ct, s.calls, s.off = (1 << width) - 1, "", Counter(), Counter(), 0

    def outer(s, hot, b):
        seen = 0
        for h in hot:
            s.off, seen = s.off | seen & h, seen | h
        s.off |= seen ^ s.one      # the inputs on which a vector has no hot wire, or two
        s.ct[s.part] += 1
        s.calls[s.part] += len(hot)
        return [h & b for h in hot]


class Garbler:
    """A wire is its zero label. The constant 1 has the offset as zero label."""

    def __init__(s, name, delta):
        s.name, s.one, s.out, s.part = name, delta, [], ""

    def outer(s, hot, b):
        t = s.name + len(s.out).to_bytes(4, "little")
        res = [int.from_bytes(b2(t + k.to_bytes(2, "little") + z.to_bytes(LB, "little"), digest_size=LB).digest(), "little") for k, z in enumerate(hot)]
        for r in res:
            b ^= r
        s.out.append(b)
        return res


class Evaluator:
    """A wire is its active label, with its value in the bit above. It lacks the zero label of the hot wire alone."""

    def __init__(s, name, table):
        s.name, s.one, s.table, s.at, s.part, s.shown = name, VAL, table, 0, "", []

    def outer(s, hot, b):
        t, c, at = s.name + s.at.to_bytes(4, "little"), s.table[s.at] ^ b, -1
        s.at += 1
        res = []
        for k, z in enumerate(hot):
            if z >> BITS:
                at = k
                res.append(0)
            else:
                r = int.from_bytes(b2(t + k.to_bytes(2, "little") + z.to_bytes(LB, "little"), digest_size=LB).digest(), "little")
                res.append(r)
                c ^= r
        if at >= 0:
            res[at] = c
        elif c & LOW:
            s.shown.append(c & LOW)      # no wire is hot: the ciphertext gives the zero label of b, and beside its one label the offset
        return res


def AND(m, a, b): return m.outer([a ^ m.one, a], b)[1]
def two(m, a, b, ab): return [m.one ^ a ^ b ^ ab, a ^ ab, b ^ ab, ab]


def total(ws):
    r = 0
    for w in ws:
        r ^= w
    return r


def chi(m, a):
    """Five products on a cycle in four ciphertexts: each step multiplies a one-hot vector on two bits by the next bit."""
    p, hot = [AND(m, a[0], a[1])], None
    hot = two(m, a[0], a[1], p[0])
    for i in (2, 3, 4):
        r = m.outer(hot, a[i])
        p.append(r[2] ^ r[3])
        first = r[1] ^ r[3]
        hot = two(m, a[0], a[i], first)
    p.append(first)      # p[i] = a_i a_(i+1)
    return [a[i] ^ a[(i + 2) % 5] ^ p[(i + 1) % 5] for i in range(5)]


ROT, RC, x, y, r = [[0] * 5 for _ in range(5)], [], 1, 0, 1
for t in range(24):
    ROT[x][y], x, y = (t + 1) * (t + 2) // 2 % 64, y, (2 * x + 3 * y) % 5
    c = 0
    for j in range(7):
        c |= (r & 1) << (2 ** j - 1)
        r = (r << 1 ^ (r >> 7) * 0x71) & 255
    RC.append(c)


def keccak(m, s, lanes=25):
    """Keccak-f on 1,600 wires, bit z of lane x + 5y at 64 (x + 5y) + z. The last round makes this many lanes."""
    for t in range(24):
        c = [[s[64 * x + z] ^ s[320 + 64 * x + z] ^ s[640 + 64 * x + z] ^ s[960 + 64 * x + z] ^ s[1280 + 64 * x + z] for z in range(64)] for x in range(5)]
        d = [[c[(x - 1) % 5][z] ^ c[(x + 1) % 5][(z - 1) % 64] for z in range(64)] for x in range(5)]
        b = [0] * 1600
        for x in range(5):
            for y in range(5):
                at, to, r = 64 * (x + 5 * y), 64 * (y + 5 * ((2 * x + 3 * y) % 5)), ROT[x][y]
                for z in range(64):
                    b[to + (z + r) % 64] = s[at + z] ^ d[x][z]
        s, need = [0] * 1600, lanes if t == 23 else 25
        for y in range(5):
            n = min(5, need - 5 * y)
            for z in range(64 if n > 0 else 0):
                a = [b[320 * y + 64 * x + z] for x in range(5)]
                for x, w in enumerate(chi(m, a) if n > 3 else [a[x] ^ a[x + 2] ^ AND(m, a[x + 1], a[x + 2]) for x in range(n)]):
                    s[320 * y + 64 * x + z] = w
        for z in range(64):
            if RC[t] >> z & 1:
                s[z] ^= m.one
    return s[:64 * lanes]


def clear_state(data):
    """The state after absorbing whole blocks of 136 bytes, as 1,600 bits."""
    m, s = Clear(1), [0] * 1600
    for at in range(0, len(data), 136):
        s = keccak(m, [w ^ b for w, b in zip(s, bits_of(data[at:at + 136]) + [0] * 512)])
    return s


def bits_of(data): return np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").tolist()


def add_tail(m, eta, kappa):
    """kappa + eta modulo 16 on each nibble, for a public kappa: two ciphertexts."""
    out = []
    for j, k in enumerate(kappa):
        e, carry = eta[4 * j:4 * j + 4], 0
        for i in range(4):
            bit = k >> i & 1
            out.append(e[i] ^ carry ^ (m.one if bit else 0))
            if i == 0:
                carry = e[0] if bit else 0
            elif i < 3:
                carry = AND(m, e[i], carry) ^ (e[i] ^ carry if bit else 0)
    return out


def ball(m, s, default=True):
    """SampleInBall on 8 bytes of signs and 64 bytes for positions. It gives the wires [c_k != 0] and [c_k = -1]."""
    m.part = "bytes"
    hot, R = [[0] * (208 + t) for t in range(49)], {0: m.one}      # R: the count of refused bytes, up to 15, or None once all steps have a byte
    for at in range(64):
        keys, v, nxt = list(R), list(R.values()), {}
        for i in range(8):
            b = s[64 + 8 * at + i]
            p = [b] if at == i == 0 else m.outer(v, b)
            v = [a ^ c for a, c in zip(v, p)] + p
        for n, r in enumerate(keys):
            leaves = v[n::len(keys)]
            if r is None:
                nxt[None] = nxt.get(None, 0) ^ R[r]
                continue
            t = at - r
            row = hot[t]
            for k in range(208 + t):
                row[k] ^= leaves[k]
            no = total(leaves[208 + t:])
            for to, w in ((r if t < 48 else None, R[r] ^ no), (min(r + 1, 15), no)):
                nxt[to] = nxt.get(to, 0) ^ w
        R = nxt
    O, S, past = [0] * 256, [0] * 256, []
    for t, H in enumerate(hot):
        if default:
            H[-1] ^= m.one ^ total(H)      # a step with no byte takes j = i, so that exactly one wire is hot
        low, high = [total(H[k] for k in range(len(H)) if k >> i & 1) for i in range(4)], [total(H[16 * u:16 * u + 16]) for u in range(16)]
        vo, vs, hit, old = [0] * 16, [0] * 16, 0, 0
        m.part = "pairs"
        for s0, (lo, W, U) in enumerate(past):
            e = [a ^ b ^ m.one for a, b in zip(lo, low)]
            r = m.outer(W, AND(m, AND(m, e[0], e[1]), AND(m, e[2], e[3])))
            for u in range(16):
                vo[u] ^= r[u] ^ r[32 + u]
                vs[u] ^= r[32 + u] ^ r[48 + u]
            r = m.outer(U, H[207 + s0])
            hit, old = hit ^ r[1] ^ r[2], old ^ r[2]
        m.part = "steps"
        for u in range(16 if past else 0):
            hit, old = hit ^ AND(m, high[u], vo[u]), old ^ AND(m, high[u], vs[u])
        delta = old ^ s[t]
        a, b = m.outer(H, hit) if past else [0] * len(H), m.outer(H, delta)
        for k in range(len(H)):
            O[k] ^= H[k] ^ a[k]
            S[k] ^= b[k]
        O[207 + t] ^= hit
        S[207 + t] ^= old
        if t < 48:
            hh = [total(a[16 * u:16 * u + 16]) for u in range(16)]
            W = [p ^ q for p, q in zip(high, hh)] + hh
            r = m.outer(W, delta)
            past.append((low, [p ^ q for p, q in zip(W, r)] + r, [m.one ^ hit, hit ^ old, old]))
    return O, S


def blocks(m, O, S, size):
    """One-hot vectors on blocks of ternary coefficients. Digit i of a leaf's index is 0, 1 or 2 for c = 0, 1, -1."""
    m.part, out = "blocks", []
    for at in range(0, 256, size):
        v = [m.one ^ O[at], O[at] ^ S[at], S[at]]
        for k in range(at + 1, min(at + size, 256)):
            a, b = m.outer(v, O[k]), m.outer(v, S[k])
            v = [p ^ q for p, q in zip(v, a)] + [p ^ q for p, q in zip(a, b)] + b
        out.append(v)
    return out


def circuit(m, state, eta, kappa, size, default=True):
    """From the state with the public part of block six, and the hidden tail, to the hash value and the wires of c."""
    const = lambda data: [m.one if b else 0 for b in bits_of(data)]
    m.part = "adder"
    tail = add_tail(m, eta, kappa)
    m.part = "permutations"
    s = keccak(m, state[:992] + [a ^ b for a, b in zip(state[992:1088], tail[:96])] + state[1088:])
    last = tail[96:] + const(b"\x1f" + bytes(118) + b"\x80")
    ct = keccak(m, [a ^ b for a, b in zip(s, last)] + s[1088:], 6)
    O, S = ball(m, keccak(m, ct + const(b"\x1f" + bytes(86) + b"\x80" + bytes(64)), 9), default)
    return tail, ct, O, S, blocks(m, O, S, size)


# GF(256), on arrays of bytes
EXP, LOG, v = np.zeros(512, np.uint8), np.zeros(256, np.int64), 1
for i in range(255):
    EXP[i], LOG[v] = v, i
    v ^= v << 1 ^ (0x11B if v & 128 else 0)
    v &= 255
EXP[255:510] = EXP[:255]
MUL = np.where((np.arange(256)[:, None] > 0) & (np.arange(256) > 0), EXP[(LOG[:, None] + LOG) % 255], 0).astype(np.uint8)


def lag2(points, at):
    """Lagrange weights over GF(256) of these points at one point."""
    out = []
    for a in points:
        num = den = 1
        for b in points:
            if b != a:
                num, den = MUL[num, at ^ b], MUL[den, a ^ b]
        out.append(int(MUL[num, EXP[255 - LOG[den]]]))
    return out


def lagp(points, at, p):
    out = []
    for a in points:
        num = den = 1
        for b in points:
            if b != a:
                num, den = num * (at - b) % p, den * (a - b) % p
        out.append(num * pow(den, -1, p) % p)
    return out


def read2(points, values, at):
    r = np.zeros_like(values[0])
    for w, v in zip(lag2(points, at), values):
        r ^= MUL[w, v]
    return r


def readp(points, values, at, p): return sum(w * v for w, v in zip(lagp(points, at, p), values)) % p
def ints(a): return [int.from_bytes(r.tobytes(), "little") for r in a]
