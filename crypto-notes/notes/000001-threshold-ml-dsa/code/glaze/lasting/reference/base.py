"""Sections 1 and 2 of specs/glaze-lasting.md: hashes, residues, draws, the ring, the matrix G and the rounding of products."""
import bisect
import hashlib
from math import isqrt

import mpmath as mp
import numpy as np
from Cryptodome.Hash import cSHAKE256

P, Q, N = 240 * 8380417 * 8192 + 1, 2**132 - 10239, 256
CHAINS = dict(nz=(18, 185 << 42), y=(23, 185 << 56), pm=(44, 190 << 114), g=(39, 208 << 99), w=(13, 0), tie=(18, 0))
le = lambda x, size: int(x).to_bytes(size, "little", signed=x < 0)
num = lambda b: int.from_bytes(b, "little")
obj = lambda x: np.array([int(v) for v in x], object)
cen = lambda x, m: (x + m // 2) % m - m // 2
near = lambda x, y: x + cen(y - x, P)
digest = lambda b: hashlib.shake_256(b).hexdigest(32)


def left(n):
    size = max(1, (n.bit_length() + 7) // 8)
    return bytes([size]) + n.to_bytes(size, "big")


def string(b): return left(8 * len(b)) + b
def strings(parts): return b"".join(map(string, parts))
def cshake(label, data): return cSHAKE256.new(data=data, custom=label.encode())
def H(name, *parts): return cshake("glaze-lasting/" + name, strings(parts))


def K(key, label, a, b, *parts):
    head = left(136) + string(key)
    return cSHAKE256._new(head + bytes(-len(head) % 136) + strings((bytes([a, b]),) + parts) + b"\0\1", label.encode(), b"KMAC")


def draw(s, count, m):
    bits, out = m.bit_length(), []
    while len(out) < count:
        x = num(s.read((bits + 7) // 8)) & (1 << bits) - 1
        out += [x] * (x < m)
    return obj(out)


def pack(values, bits):
    values = list(values)
    assert all(0 <= v < 1 << bits for v in values)
    return le(sum(int(v) << bits * i for i, v in enumerate(values)), (bits * len(values) + 7) // 8)


def tables():
    mp.mp.prec = 400
    rho = [mp.exp(-mp.mpf(k * k) / (2 * mp.mpf("13.2") ** 2)) for k in range(156)]
    mass = [int(mp.floor(2**128 * r / (1 + 2 * sum(rho[1:])))) for r in rho]
    wide = [mp.exp(-mp.mpf(k * k) / (2 * 128**2)) for k in range(4000)]
    whole = 2 * sum(wide) - 1
    steps = [int(mp.floor(2 ** (31 if s == 0 else 32) * wide[s] / whole)) for s in range(734)]
    return [sum(mass[k:]) for k in range(155, 0, -1)], list(np.cumsum(obj(steps)))


TAILS, SIZES = tables()  # the tails rise here
WEIGHTS = [1, 6]
while len(WEIGHTS) < 45:
    WEIGHTS.append(7 * WEIGHTS[-1] - WEIGHTS[-2])
weights = lambda chain: WEIGHTS[:chain[0]] + [chain[1]] * (chain[1] > 0)
top = lambda chain: 155 * sum(weights(chain))


def gauss(b):
    x = num(b)
    return (155 - bisect.bisect_right(TAILS, x >> 1)) * (-1 if x & 1 else 1)


class Draws:
    def __init__(d, secret, sid): d.key = H("draw-key", secret, sid).read(64)
    def stream(d, name, k): return H("draw", d.key, name.encode(), le(k, 4))
    def mod(d, name, k, count, m): return draw(d.stream(name, k), count, m)

    def chain(d, name, k, chain, count):
        seeds, w, at = d.stream(name, k).read(256), weights(chain), [0] * 4
        raw = [hashlib.shake_256(seeds[64 * i:64 * i + 64]).digest(16 * len(w) * (count // 4 + 1)) for i in range(4)]
        return obj(sum(a * gauss(raw[i % 4][16 * (i // 4 * len(w) + e):][:16]) for e, a in enumerate(w)) for i in range(count))


def matrices(root, m, order):
    there = np.array([[pow(root, (2 * e + 1) * t, m) for t in range(N)] for e in order], object)
    back = np.array([[pow(root, -(2 * e + 1) * t, m) * pow(N, -1, m) % m for e in order] for t in range(N)], object)
    return (lambda x: x.reshape(-1, N).dot(there.T).reshape(-1) % m), (lambda x: x.reshape(-1, N).dot(back.T).reshape(-1) % m)


values, coefficients = matrices(pow(5, (Q - 1) // 512, Q), Q, [int(format(i, "08b")[::-1], 2) for i in range(N)])
slots, from_slots = matrices(pow(7, (P - 1) // 512, P), P, range(N))
flip = lambda x: np.concatenate([np.append(e[0], -e[:0:-1]) for e in x.reshape(-1, N)])
unslot = lambda w: from_slots(w) * N % P
phi = lambda w: cen(flip(unslot(w)), P)


class Vectors:
    """a[j, u] holds the values of entry u of a_j."""

    def __init__(v, store, sid, samples, rank):
        v.a = np.array([draw(H("vector", store, sid, le(j, 2)), N * rank, Q).reshape(N, rank).T for j in range(samples)])
        v.rank = rank

    def inner(v, x): return (v.a * x.reshape(v.rank, N)).sum(1).reshape(-1) % Q

    def quadratic(v, t):
        pairs = [(a, b) for a in range(v.rank) for b in range(a, v.rank)]
        return sum((1 + (a != b)) * v.a[:, a] * v.a[:, b] * e for (a, b), e in zip(pairs, t.reshape(-1, N))).reshape(-1) % Q

    def adjoint(v, g): return flip(coefficients((v.a * values(flip(g)).reshape(-1, 1, N)).sum(0) % Q)) % Q


def toss(sid, number, total, i, r): return cshake("moulin-u/toss", strings((sid, le(number, 2), total, le(i, 2), le(r, 2))))


def matrix(sid, total, n):
    rows = []
    for r in range(48):
        s, row = toss(sid, 1, total, 0, r), []
        while len(row) < n:
            x = num(s.read(4))
            row += [bisect.bisect_right(SIZES, x >> 1) * (-1 if x & 1 else 1)] * (x >> 1 < SIZES[733])
        rows.append(row)
    return np.array(rows, object)


def k2(G):
    A, L = (6 * 2**28 * np.eye(48, dtype=int).astype(object) - 5 * G.dot(G.T)) * 2**40, np.zeros((48, 48), object)
    for j in range(48):
        d = A[j, j] - 2**42 - L[j, :j].dot(L[j, :j])
        if d <= 0:
            return False
        L[j, j] = isqrt(d)
        for i in range(j + 1, 48):
            x = A[i, j] - L[i, :j].dot(L[j, :j])
            L[i, j] = abs(x) // L[j, j] * (1 if x >= 0 else -1)
            if abs(L[i, j]) > 2**36:
                return False
    rest = A - L.dot(L.T)
    return all(2 * rest[i, i] >= abs(rest[i]).sum() and rest[i, i] >= 0 for i in range(48))


bt = lambda s: 40 + (15 * s).bit_length() + (s in (2, 4))
top_bits = lambda x, bits: (((x * pow(P, -1, Q) % Q << bits + 1) + Q) // (2 * Q)) % 2**bits
decode = lambda sums, bits: slots(-Q * ((P * sums + 2 ** (bits - 1)) >> bits) % P)


def lines():
    """The lines of arithmetic.txt."""
    d, ints = Draws(b"\1" * 64, b"\2" * 64), lambda x, size: b"".join(le(v, size) for v in x)
    yield "bytes (bytes, 7)", d.stream("bytes", 7).read(48).hex()
    yield "three draws mod Q (q, 1)", pack(d.mod("q", 1, 3, Q), 132).hex()
    yield "four draws mod P (p, 2)", pack(d.mod("p", 2, 4, P), 44).hex()
    for k, chain in enumerate(CHAINS.values()):
        yield f"five values of chain {k} (chain, {k})", ints(d.chain("chain", k, chain, 5), 24).hex()
        yield f"top of chain {k}", le(top(chain), 24).hex()
    x, a = d.mod("x", 0, 2304, Q), Vectors(b"\3" * 64, b"\2" * 64, 2, 3)
    hat = values(x)
    yield "values 0 and 1 of the first element of x", pack(hat[:2], 132).hex()
    yield "values of x", digest(pack(hat, 132))
    yield "values of <a_j, x> on the first 3 elements", digest(pack(a.inner(hat[:768]), 132))
    yield "values of a_j t a_j on the last 6 elements", digest(pack(a.quadratic(hat[768:]), 132))
    yield "weights of the first 2 elements of x through a_j", digest(pack(a.adjoint(x[:512]), 132))
    nz = d.chain("nz", 0, CHAINS["nz"], 512)
    yield "slots of (nz, 0), 512 values", digest(pack(slots(nz), 44))
    yield "phi of (w, 0), 512 weights", digest(ints(phi(d.mod("w", 0, 512, P)), 8))
    G = matrix(b"\2" * 64, b"\4" * 64, 512)
    yield "row 5 of G begins", str(list(G[5, :12]))
    yield "G", digest(ints(G.flat, 2))
    yield "K2", str(k2(G) and not k2(7 * G)).lower()
    yield "G times (nz, 0)", digest(ints(G.dot(nz), 16))
    yield "the first 48 values of x times G", digest(pack(x[:48].dot(G) % Q, 132))
    sent = top_bits(x[:256], 48)
    yield "the first values of x at 48 bits", str(list(sent[:3]))
    yield "Decode of the first 256", digest(pack(decode(sent, 48), 44))
