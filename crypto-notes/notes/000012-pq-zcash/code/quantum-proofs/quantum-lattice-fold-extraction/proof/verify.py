#!/usr/bin/env python3
"""A second verifier for the wallet proof, which shares no code with the C++ one.

It reads lines of hexadecimal from standard input, three to a proof: the identifier, the public input and
the proof. It verifies each proof and names the check that refuses. A proof that comes without a line of
text before it, as a label, is then altered in each of its parts. Needs numpy, mpmath and pycryptodome."""

import hashlib
import os
import sys
from math import ceil, erf, floor, log2, sqrt

import mpmath
import numpy as np
from Crypto.Cipher import AES

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__)) + '/../../../shared/keccakf.py'))
from keccakf import keccak_f1600 as keccak_f

P, D = 67694954581, 64
NONCE, LEVEL2_BITS = 48, 26000


class Refused(Exception):
    pass


def need(condition, check):
    if not condition:
        raise Refused(check)


# ---- Arithmetic: F_p on int64 arrays, and K = F_p[t]/(t^4 - 2) on a last axis of length 4 ----


def mul(a, b):
    return (((a * (b >> 18)) % P << 18) + a * (b & 0x3FFFF)) % P


def kmul(a, b):
    a, b = np.broadcast_arrays(a, b)
    out = np.zeros(a.shape, np.int64)
    for i in range(4):
        for j in range(4):
            out[..., (i + j) % 4] += mul(a[..., i], b[..., j]) * (1 if i + j < 4 else 2)
    return out % P


def kscale(a, s):
    return mul(a, np.asarray(s, np.int64)[..., None] % P)


def kconst(s):
    out = np.zeros(np.shape(s) + (4,), np.int64)
    out[..., 0] = np.asarray(s) % P
    return out


def ksum(a, axis=0):
    return a.sum(axis) % P


def kpowers(x, n):
    out = [kconst(1)]
    while len(out) < n:
        out.append(kmul(out[-1], x))
    return np.array(out)


def lagrange(n, x):
    """The basis of the nodes 0, ..., n - 1 at x, which may be an array of points. The node is the first axis."""
    gap = [(x - kconst(j)) % P for j in range(n)]
    before, after = [kconst(np.ones(x.shape[:-1], np.int64))], [kconst(np.ones(x.shape[:-1], np.int64))]
    for j in range(n - 1):
        before.append(kmul(before[-1], gap[j]))
        after.append(kmul(after[-1], gap[n - 1 - j]))
    out = []
    for j in range(n):
        den = 1
        for i in range(n):
            den = den * (j - i or 1) % P
        out.append(kscale(kmul(before[j], after[n - 1 - j]), pow(den, -1, P)))
    return np.array(out)


def matmul(a, b):
    """The product modulo p, from exact floating-point products of 18-bit halves."""
    a, b = a % P, b % P
    out = np.zeros((a.shape[0], b.shape[1]), np.int64)
    for s in range(0, a.shape[1], 1 << 16):
        x, y = a[:, s : s + (1 << 16)], b[s : s + (1 << 16)]
        x0, x1, y0, y1 = (v.astype(np.float64) for v in (x & 0x3FFFF, x >> 18, y & 0x3FFFF, y >> 18))
        low, mid, high = ((v.astype(np.int64)) % P for v in (x0 @ y0, x0 @ y1, x1 @ y1))
        mid = (mid + (x1 @ y0).astype(np.int64)) % P
        out = (out + low + (((high << 18) + mid) % P << 18)) % P
    return out


SHIFT = np.arange(D)[None, :] - np.arange(D)[:, None]  # SHIFT[s, i] = i - s


def rotations(x):
    """For ring elements x, the rows x X^s, s = 0, ..., 63."""
    return np.where(SHIFT < 0, -1, 1) * x[..., SHIFT % D]


def ring_apply(key, x):
    """A matrix of ring elements times a vector, which may be shorter than a row."""
    return matmul(key[:, : len(x)].reshape(len(key), -1), rotations(x).reshape(-1, D))


# ---- Hashes and keys ----


def sponge(rate, data, size, suffix=0x1F):
    data = bytearray(data + bytes([suffix]) + bytes(-(len(data) + 1) % rate))
    data[-1] ^= 0x80
    s = [0] * 25
    for at in range(0, len(data), rate):
        for i in range(rate // 8):
            s[i] ^= int.from_bytes(data[at + 8 * i : at + 8 * i + 8], 'little')
        s = keccak_f(s)
    return b''.join(v.to_bytes(8, 'little') for v in s)[:size]


assert sponge(136, bytes(500), 58) == hashlib.shake_256(bytes(500)).digest(58)
assert sponge(104, bytes(500), 48, 6) == hashlib.sha3_384(bytes(500)).digest()


def key_words(name, role, n):
    seed = hashlib.shake_256(bytes([len(role)]) + role.encode() + name).digest(32)
    counter = np.zeros(((n + 1) // 2, 2), '<u8')
    counter[:, 0] = np.arange(len(counter))
    return np.frombuffer(AES.new(seed, AES.MODE_ECB).encrypt(counter.tobytes()), '<u8')[:n]


def key(name, role, *shape):
    n = int(np.prod(shape))
    x = key_words(name, role, n + n // 32 + 64) >> np.uint64(28)
    return x[x < P][:n].astype(np.int64).reshape(shape)


def fields(data, width):
    """The whole string as little-endian fields, the last one padded with zeros."""
    bits = np.unpackbits(np.frombuffer(data, np.uint8), bitorder='little')
    bits = np.concatenate([bits, np.zeros(-len(bits) % width, np.uint8)]).reshape(-1, width)
    return bits.astype(np.int64) @ (1 << np.arange(width))


def pack(x, width):
    bits = (np.asarray(x).reshape(-1, 1) >> np.arange(width) & 1).astype(np.uint8)
    return np.packbits(bits.reshape(-1), bitorder='little').tobytes()


def elements(data, check):
    x = fields(data, 36)
    need((x < P).all(), check)
    return x


def as_ring(x):
    return np.concatenate([x, np.zeros(-len(x) % D, np.int64)]).reshape(-1, D)


# ---- The oracle ----


def block(point, j):
    return hashlib.sha512(point + j.to_bytes(4, 'little')).digest()


def field_challenges(point, n):
    word = lambda b, i: int.from_bytes(b[8 * i : 8 * i + 8], 'little')
    return np.array(
        [
            [(word(b, 2 * j) << 64 | word(b, 2 * j + 1)) % P for j in range(4)]
            for b in (block(point, 1 + i) for i in range(n))
        ],
        np.int64,
    )


mpmath.mp.prec = 100
COSINE = [int(mpmath.nint(mpmath.cospi(mpmath.mpf(i) / D) * 2**40)) for i in range(2 * D)]


def ring_challenge(point, i):
    for attempt in range(32):
        b = block(point, 1 + 32 * i + attempt)
        signs, rest = int.from_bytes(b[:8], 'little'), int.from_bytes(b[8:], 'little')
        place, c = list(range(D)), [0] * D
        for j in range(46):
            rest, digit = divmod(rest, D - j)
            place[j], place[j + digit] = place[j + digit], place[j]
            c[place[j]] = (1 if j < 32 else 2) * (-1 if signs >> j & 1 else 1)
        a = [sum(c[t] * c[t + s] for t in range(D - s)) for s in range(D)]
        if all(
            (a[0] << 40) + sum(2 * a[s] * COSINE[j * s % (2 * D)] for s in range(1, D)) <= (289 << 40) - (1 << 16)
            for j in range(1, D, 2)
        ):
            return c
    raise Refused('challenge')


# ---- The coding of the response ----


def read_gaussian(data, at, sigma, n):
    low = max(0, floor(log2(sigma)) - 2)
    step = 2.0**low
    half = ceil(14 * sigma / step)
    freq = []
    for s in range(2 * half):
        a = ((s - half) * step - 0.5) / (sigma * sqrt(2))
        freq.append(1 + int((erf(a + step / (sigma * sqrt(2))) - erf(a)) / 2 * (65536 - 2 * half)))
    freq[half] += 65536 - sum(freq)
    start = np.cumsum([0] + freq).tolist()
    symbol = np.repeat(np.arange(2 * half), freq).tolist()
    count, state = int.from_bytes(data[at : at + 2], 'little'), int.from_bytes(data[at + 2 : at + 8], 'little')
    end = at + 8 + 2 * count
    stop = end + (low * n + 7) // 8
    need(stop <= len(data) and 1 << 31 <= state < 1 << 47, 'encoding')
    at += 8
    high = []
    for _ in range(n):
        s = symbol[state & 65535]
        state = freq[s] * (state >> 16) + (state & 65535) - start[s]
        if state < 1 << 31:
            need(at < end, 'encoding')
            state, at = state << 16 | data[at] | data[at + 1] << 8, at + 2
        high.append(s - half)
    need(at == end and state == 1 << 31, 'encoding')
    x = np.array(high, np.int64) << low
    if low:
        tail = fields(data[end:stop], low)
        need(not tail[n:].any(), 'encoding')
        x += tail[:n]
    return x.reshape(-1, D), stop


# ---- The relation ----

BIT0, BIT1, BIT2, XOR01, XOR012, SELECT, VALUE = range(7)
TABLES = [
    [w & 1 for w in range(8)],
    [w >> 1 & 1 for w in range(8)],
    [w >> 2 for w in range(8)],
    [(w ^ w >> 1) & 1 for w in range(8)],
    [(w ^ w >> 1 ^ w >> 2) & 1 for w in range(8)],
    [w >> 2 if w & 1 else w >> 1 & 1 for w in range(8)],
    list(range(8)),
]
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
H1, DEPTH, VALUE_BITS, MIX_STRIPS, FEED_STRIPS = 20, 30, 51, 48, 4
COPY = 2 * (DEPTH + 1)
FILLER = COPY + 2 * DEPTH
SPARE, SCALAR = FILLER + 1, FILLER + 2


def transposed(ring_key, weight):
    """The weight of each input of x -> (the first coefficients of ring_key x), given the weights of the outputs."""
    table = rotations(ring_key).transpose(1, 2, 0, 3).reshape(-1, len(ring_key) * D)
    return matmul(table[:, : len(weight)], weight)


def plus(*terms):
    """A sum of linear forms, given as pairs (coefficient, form). A form maps atoms to coefficients."""
    out = {}
    for c, form in terms:
        for atom, v in form.items():
            out[atom] = (out.get(atom, 0) + c * v) % P
    return out


class Payment:
    """The constraints as linear forms in atoms. An atom is 'one', ('public', i), ('cell', i) for a single bit,
    or ('word', element, function, half, rotation) for the 32 bits that a function reads from half an element."""

    h1, batch_rows = H1, 128

    def __init__(self, label, tree_rows, filler_bits):
        tree_rows, filler_bits = int(tree_rows), int(filler_bits)
        self.rows, self.bits = tree_rows, 36 * tree_rows
        self.per_level = ceil(self.bits / D)
        self.tree = key(label.encode(), 'tree', tree_rows, 2, self.bits)
        self.filler = ceil(filler_bits / D)
        self.filler_key = key(f'{label} {tree_rows} {filler_bits}'.encode(), 'filler', 2, self.filler, D)
        self.first_tree = (MIX_STRIPS + FEED_STRIPS) * H1
        self.first_cell = self.first_tree + 2 * DEPTH * self.per_level
        self.forms, self.scalars = [], 0
        self.cells = self.mixes = self.feeds = 0
        self.public = tree_rows
        self.words32 = []  # the public values that are 32-bit words of the fee
        self.maps = []  # ring maps on runs of cells: first cell, key, group, outputs
        self.build()
        self.strips = self.first_cell // H1 + ceil(self.cells / (3 * D * H1))
        self.groups = SCALAR + (self.scalars - 1) // 64 + 1

    def zero(self, form, place=None):
        if place is None:
            place, self.scalars = (SCALAR + self.scalars // 64, self.scalars % 64), self.scalars + 1
        self.forms.append((place, form))

    def number(self, bits):
        self.cells += bits
        return {('cell', self.cells - bits + i): 1 << i for i in range(bits)}

    def publish(self):
        self.public += 1
        return {('public', self.public - 1): 1}

    def add(self, total, x, y, message=None):
        """total = x + y + message modulo 2^32. A message word that is still None takes its value from here."""
        gap = plus((1 << 32, self.number(2 if message else 1)), (1, total), (-1, x), (-1, y))
        if message and message[0][message[1]] is None:
            message[0][message[1]] = gap
        else:
            self.zero(plus((1, gap), (-1, message[0][message[1]] if message else {})))

    def mix(self, v, a, b, c, d, x, y):
        word = lambda function, half, rotation: {('word', self.mixes, function, half, rotation): 1}
        a1, d1, a2, d2 = word(BIT1, 0, 0), word(XOR01, 0, 16), word(BIT2, 0, 16), word(XOR012, 0, 24)
        c1, b1, c2, b2 = word(BIT1, 1, 0), word(XOR01, 1, 12), word(BIT2, 1, 12), word(XOR012, 1, 19)
        self.zero(plus((1, v[d]), (-1, word(BIT0, 0, 0))))
        self.zero(plus((1, v[b]), (-1, word(BIT0, 1, 0))))
        self.add(a1, v[a], word(BIT0, 1, 0), x)
        self.add(c1, v[c], d1)
        self.add(a2, a1, b1, y)
        self.add(c2, c1, d2)
        v[a], v[b], v[c], v[d] = a2, b2, c2, d2
        self.mixes += 1

    def compress(self, chain, first, second, length, flags):
        v = list(chain) + [{'one': w} for w in IV[:4] + [0, 0, length, flags]]
        m = [(first, i) for i in range(8)] + [(second, i) for i in range(8)]
        for _ in range(7):
            for i in range(4):
                self.mix(v, i, 4 + i, 8 + i, 12 + i, m[2 * i], m[2 * i + 1])
            for i in range(4):
                self.mix(v, i, 4 + (i + 1) % 4, 8 + (i + 2) % 4, 12 + (i + 3) % 4, m[8 + 2 * i], m[9 + 2 * i])
            m = [m[j] for j in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)]
        out = []
        for i in range(8):
            word = lambda function: {('word', MIX_STRIPS * H1 + self.feeds // 2, function, self.feeds % 2, 0): 1}
            self.zero(plus((1, v[i]), (-1, word(BIT0))))
            self.zero(plus((1, v[i + 8]), (-1, word(BIT1))))
            out.append(word(XOR01))
            self.feeds += 1
        return out

    def build(self):
        start, end, root, keyed = 1, 2, 8, 16
        role = lambda r: [{'one': w ^ r} for w in IV]
        secret = lambda: [None] * 8
        keyed_hash = lambda k, x, y: self.compress(k, x, y, 64, start | end | root | keyed)

        def commitment(address, rho, randomness, value):
            chain = self.compress(role(3), address, rho, 64, start | keyed)
            return self.compress(chain, randomness, list(value) + [{}] * 6, 40, end | root | keyed)

        def reveal(words):
            shown = [self.publish() for _ in words]
            for w, s in zip(words, shown):
                self.zero(plus((1, w), (-1, s)))
            return shown

        value = [(self.number(32), self.number(VALUE_BITS - 32)) for _ in range(4)]
        nullifier = []
        for n in range(2):
            nk, ak, diversifier, rho, randomness, salt = (secret() for _ in range(6))
            address = keyed_hash(role(2), keyed_hash(role(1), nk, ak), diversifier)
            cm = commitment(address, rho, randomness, value[n])
            nullifier.append(reveal(keyed_hash(nk, rho, cm)))
            reveal(keyed_hash(role(4), ak, salt))
            for i in range(8):
                self.zero(cm[i], (n * (DEPTH + 1), i))
            for i in range(self.rows):
                self.zero({('public', i): -1}, (n * (DEPTH + 1) + DEPTH, i))
        randomness = [secret(), secret()]
        for n in range(2):
            reveal(commitment(secret(), nullifier[n], randomness[n], value[2 + n]))
        reveal(keyed_hash(role(5), *randomness))
        if self.filler:
            self.ring_map(self.filler_key, FILLER, [{}] * (2 * D))
        self.balance(value)

    def ring_map(self, ring_key, group, added):
        """New cells whose image under a ring matrix, plus the given forms, is public."""
        self.maps.append((ceil(self.cells / D) * D, ring_key, group, len(added)))
        self.cells = self.maps[-1][0] + ring_key.shape[1] * D
        for i, form in enumerate(added):
            self.zero(plus((1, form), (-1, self.publish())), (group, i))

    def balance(self, value):
        self.words32 = [self.public, self.public + 1]
        net = [
            plus((1, value[0][j]), (1, value[1][j]), (-1, value[2][j]), (-1, value[3][j]), (-1, self.publish()))
            for j in range(2)
        ]
        carry = plus((1, self.number(3)), (-4, {'one': 1}))
        self.zero(plus((1, net[0]), (-(1 << 32), carry)))
        self.zero(plus((1, net[1]), (1, carry)))

    def weigh(self, x, group, row, node, column, k):
        """The batched public value, and the weight of each function at each column and lane, at the point where
        ring element e has the Lagrange weight node[e]."""
        value = elements(x, 'public input')
        need(len(x) == ceil(36 * self.public / 8) and not value[self.public :].any(), 'public input')
        need((value[self.words32] < 1 << 32).all(), 'fee')
        out = np.zeros((len(TABLES), k, D, 4), np.int64)
        atoms = [(place, atom, c) for place, form in self.forms for atom, c in form.items()]
        places = np.array([a[0] for a in atoms])
        weight = kscale(kmul(group[places[:, 0]], row[places[:, 1]]), [a[2] for a in atoms])
        constant, cell, words = np.zeros(4, np.int64), np.zeros((self.cells, 4), np.int64), {}
        for (_, atom, _), w in zip(atoms, weight):
            if atom == 'one':
                constant += w
            elif atom[0] == 'public':
                constant += mul(w, value[atom[1]])
            elif atom[0] == 'cell':
                cell[atom[1]] += w
            else:
                words[atom[1:]] = words.get(atom[1:], 0) + w
        at = np.array(list(words))
        weight = kmul(np.array(list(words.values())) % P, node[at[:, 0]])
        by_kind = {}
        for (element, function, half, rotation), w in zip(words, weight):
            kind = (function, column[element], half, rotation)
            by_kind[kind] = by_kind.get(kind, 0) + w
        for (function, i, half, rotation), w in by_kind.items():
            out[function, i, 32 * half : 32 * half + 32] += kscale(w % P, 1 << (np.arange(32) - rotation) % 32)

        for first, ring_key, g, outputs in self.maps:
            cell[first : first + ring_key.shape[1] * D] += transposed(ring_key, kmul(group[g], row[:outputs]))
        index = np.arange(self.cells)
        element = self.first_cell + index // (3 * D)
        np.add.at(out, (index // D % 3, column[element], index % D), kmul(cell % P, node[element]))

        # The paths. The hash of the children at one level is the chosen child at the next.
        pad = lambda w: np.concatenate([w, np.zeros((self.per_level * D - self.bits, 4), np.int64)]).reshape(-1, D, 4)
        left, right = (pad(matmul(self.tree[:, side].T, row[: self.rows])) for side in range(2))
        chosen = pad(kscale(row[np.arange(self.bits) // 36], 1 << np.arange(self.bits) % 36))
        copies = ksum(row[: self.per_level])
        for first in range(0, 2 * DEPTH, H1):
            level = np.arange(first, first + H1)
            here = level // DEPTH * (DEPTH + 1) + level % DEPTH
            for j in range(self.per_level):
                element = self.first_tree + (first // H1 * self.per_level + j) * H1 + np.arange(H1)
                i, share = column[element[0]], lambda g: ksum(kmul(group[g], node[element]))
                out[BIT1, i] += kmul(left[j], share(here + 1))
                out[BIT2, i] += kmul(right[j], share(here + 1))
                out[SELECT, i] -= kmul(chosen[j], share(here))
                out[BIT0, i] += kmul(row[j], share(COPY + level))
                if j == 0:
                    out[BIT0, i, 0] -= D * kmul(copies, share(COPY + level))
        return -constant % P, out % P


# ---- The verifier ----

ROOT = 62531291871  # a square root of -1; the last claim lives modulo X^32 - ROOT
SCALE = pow(2 * pow(ROOT, -1, P), pow(4, -1, (P - 1) // 4), P)
assert (ROOT * ROOT + 1) % P == 0 and (pow(SCALE, 4, P) * ROOT - 2) % P == 0


def coordinates(half):
    """32 coefficients modulo X^32 - ROOT as 8 elements of K, where t = SCALE X^8."""
    return mul(
        np.swapaxes(half.reshape(half.shape[:-1] + (4, 8)), -1, -2), np.array([pow(SCALE, -t, P) for t in range(4)])
    )


def in_slot(a):
    return (a[..., :32] % P + mul(a[..., 32:] % P, ROOT)) % P


RELATIONS = {'payment': Payment}


class System:
    def __init__(self, name):
        self.id = name
        _, relation, self.name, lattice, digest, work = name[1:].decode().split('/')
        self.rel = RELATIONS[relation.split()[0]](*relation.split())
        self.name = relation + ': ' + self.name
        lattice = lattice.split()
        self.k, h1, self.h2, self.rows, self.blinding, self.drop, self.drop0 = map(int, lattice[:7])
        log_beta, sigma_w, sigma_r, sigma_b = map(float, lattice[7:])
        rank1, rank2, self.rate, self.digest_bytes = map(int, digest.split())
        self.work, *challenge = map(int, work.split())
        assert challenge == [32, 14, 17, 32]
        k, h2 = self.k, self.h2
        assert h1 == self.rel.h1 and self.rel.strips <= k * h2
        self.d2, self.d3, half = 9 * (h1 - 1) + 1, 9 * h2, 4 * k
        self.monomials = (
            [(min(e, self.d2 - half), 0) for e in range(0, self.d2, half)]
            + [(0, min(e, self.d3 - half)) for e in range(half, self.d3, half)]
            + [(1, 1)]
        )
        self.witness_key = key(name, 'commitment, witness', self.rows, h1 * h2, D)
        self.blinding_key = key(name, 'commitment, blinding', self.rows + 4 + len(self.monomials), self.blinding, D)
        self.claim = (4 * D + D // 2) * 36 // 8
        self.lengths = [
            k * self.rows * D * (36 - self.drop) // 8 + 18,
            18 * (self.d2 - 1),
            18 * (self.d3 - 1),
            self.rows * D * (36 - self.drop0) // 8 + (k + 1) * self.claim,
        ]
        self.second = key(name, 'second level', rank2, ceil(LEVEL2_BITS / D), D)
        self.first = [
            key(name, f'first level {r + 1}', rank1, ceil(8 * n / (6 * D)), D) if 8 * n > LEVEL2_BITS else None
            for r, n in enumerate(self.lengths)
        ]
        self.flips = (key_words(name, 'complements', k)[:, None] >> np.arange(D, dtype=np.uint64) & np.uint64(1)) == 1
        self.beta2 = int(2 ** (2 * log_beta))
        spread = 88 * k
        self.sigmas = (
            sigma_w,
            sqrt(sigma_b**2 + spread * sigma_r**2),
            sqrt((spread * 4.0**self.drop + 2 * 4.0**self.drop0) / 12) / 2.0**self.drop0,
        )

    def digest(self, r, message, nonce):
        if self.first[r - 1] is not None:
            message = pack(ring_apply(self.first[r - 1], as_ring(fields(message, 6))), 36)
        short = pack(ring_apply(self.second, as_ring(fields(message, 1))), 36)
        return sponge(self.rate, bytes([r]) + short + nonce, self.digest_bytes)

    def parts(self):
        """The names and lengths of the parts of fixed length."""
        return [
            ('commitments', self.lengths[0] - 18),
            ('sum of the mask', 18),
            ('s_1', self.lengths[1]),
            ('s_2', self.lengths[2]),
            ('claims', self.k * self.claim),
            ('nonces', 4 * NONCE),
            ('last digest', self.digest_bytes),
        ]

    def verify(self, x, proof):
        k, h1, h2, rows, rel = self.k, self.rel.h1, self.h2, self.rows, self.rel
        part, at = {}, 0
        for name, size in self.parts():
            part[name], at = proof[at : at + size], at + size
        need(at <= len(proof), 'encoding')
        rounded = lambda a, drop: (a + (1 << drop - 1)) >> drop
        high = fields(part['commitments'], 36 - self.drop).reshape(k, rows, D)
        need((high <= rounded(P - 1, self.drop)).all(), 'encoding')
        mask_sum, s1, s2 = (elements(part[n], 'encoding').reshape(-1, 4) for n in ('sum of the mask', 's_1', 's_2'))
        claims = elements(part['claims'], 'encoding').reshape(k, -1)
        zw, at = read_gaussian(proof, at, self.sigmas[0], h1 * h2 * D)
        zb, at = read_gaussian(proof, at, self.sigmas[1], self.blinding * D)
        hint, at = read_gaussian(proof, at, self.sigmas[2], rows * D)
        need(at == len(proof), 'encoding')

        nonce = [part['nonces'][NONCE * r : NONCE * (r + 1)] for r in range(4)]
        messages = [part['commitments'] + part['sum of the mask'], part['s_1'], part['s_2']]
        digests = [self.digest(r + 1, m, nonce[r]) for r, m in enumerate(messages)] + [part['last digest']]
        point = [bytes([r]) + self.id + x + b''.join(digests[:r]) for r in range(1, 5)]
        need(all(int.from_bytes(block(y, 0)[:8], 'big') >> 64 - self.work == 0 for y in point), 'work bits')
        c = np.array([ring_challenge(point[3], i) for i in range(k)])

        # Vis. Ring element e is slot e % h1 of strip s = e // h1, which is node s // k of column s % k.
        rho = field_challenges(point[0], k * D + h1 + h2 + rel.groups + rel.batch_rows)
        lane, slot, node2, group, row = np.split(rho, np.cumsum([k * D, h1, h2, rel.groups]))
        r1, r2 = field_challenges(point[1], 1)[0], field_challenges(point[2], 1)[0]
        l1, l2 = lagrange(h1, r1), lagrange(h2, r2)
        e = np.arange(k * h2 * h1)
        target, weight = rel.weigh(x, group, row, kmul(l1[e % h1], l2[e // h1 // k]), e // h1 % k, k)
        s1 = np.concatenate([[(target + mask_sum[0] - ksum(s1[: h1 - 1])) % P], s1])
        s2 = np.concatenate([[(ksum(kmul(s1, lagrange(self.d2, r1))) - ksum(s2[: h2 - 1])) % P], s2])
        w = claims[:, : 4 * D].reshape(k, 4, D).transpose(0, 2, 1)
        w = np.where(self.flips[..., None], (kconst(7) - w) % P, w)
        basis, in_range = lagrange(8, w), kconst(256)
        for j in range(8):
            in_range = kmul(in_range, (w - kconst(j)) % P)
        v = kmul(kmul(ksum(kmul(slot, l1)), ksum(kmul(node2, l2))), kmul(lane.reshape(k, D, 4), in_range))
        for f, table in enumerate(TABLES):
            v += kmul(weight[f], ksum(kscale(basis, np.array(table)[:, None, None])))
        p1, p2 = kpowers(r1, self.d2), kpowers(r2, self.d3)
        mask = kmul(coordinates(claims[:, 4 * D :]).reshape(-1, 4), np.concatenate([p1[: 4 * k], p2[: 4 * k]]))
        need(((ksum(v.reshape(-1, 4)) + ksum(mask) - ksum(kmul(s2, lagrange(self.d3, r2)))) % P == 0).all(), 'sumcheck')

        # Val, and the two linear equations solved for U_0 and Y_0.
        square = lambda a: sum(int(t) ** 2 for t in a.reshape(-1))
        twice_centre = 7 * rotations(c.sum(0)).sum(0)
        z = zw + twice_centre // 2
        blinded = ring_apply(self.blinding_key, zb)
        folded = lambda a: np.einsum('i...s,ist->...t', a, rotations(c))
        seen = (ring_apply(self.witness_key, z) + blinded[:rows] - (folded(high) << self.drop)) % P
        u0 = (rounded(seen, self.drop0) + hint) % (rounded(P - 1, self.drop0) + 1)
        rest = ((u0 << self.drop0) - seen + P // 2) % P - P // 2
        need(square(zw) + square(zb) + square(rest) <= self.beta2, 'norm')
        vanishing = kconst(1)
        for b in range(h2):
            vanishing = kmul(vanishing, (r2 - kconst(b)) % P)
        j = np.arange(h1 * h2)
        value = matmul(kmul(l1[j % h1], l2[j // h1]).T, z) + kmul(blinded[rows : rows + 4].T, vanishing).T
        value = (value - folded(claims[:, : 4 * D].reshape(k, 4, D))) % P
        monomial = np.array([kmul(p1[a], p2[b]) for a, b in self.monomials])
        opened = ksum(kmul(coordinates(in_slot(blinded[rows + 4 :])), monomial[:, None]))
        opened = mul(opened, np.array([pow(SCALE, t, P) for t in range(4)])).T.reshape(-1)
        extended = np.concatenate([claims[:, 4 * D :], np.zeros((k, D // 2), np.int64)], 1)
        opened = (opened - in_slot(folded(extended))) % P
        m4 = pack(u0, 36 - self.drop0) + pack(np.concatenate([value.reshape(-1), opened]), 36) + part['claims']
        need(self.digest(4, m4, nonce[3]) == digests[3], 'last digest')


def outcome(system, x, proof):
    try:
        system.verify(x, proof)
        return 'accepted'
    except Refused as check:
        return f'refused ({check})'


def flipped(data, byte):
    return data[:byte] + bytes([data[byte] ^ 4]) + data[byte + 1 :]


def alter(system, x, proof):
    at = 0
    for part, size in system.parts():
        print(f'  a bit flipped in the {part}: {outcome(system, x, flipped(proof, at + size // 2))}')
        at += size
    for part, byte in (
        ('coded response', at + 100),
        ('low bits of the response', at + (len(proof) - at) * 2 // 5),
        ('blinding part', len(proof) - 4000),
        ('hint', len(proof) - 100),
    ):
        print(f'  a bit flipped in the {part}: {outcome(system, x, flipped(proof, byte))}')
    print(f'  a bit flipped in the public input: {outcome(system, flipped(x, 200), proof)}')


def main():
    systems, lines = {}, sys.stdin.read().splitlines()
    while lines:
        label = lines.pop(0) if ' ' in lines[0] else None
        name, x, proof = (bytes.fromhex(lines.pop(0)) for _ in range(3))
        if name not in systems:
            systems[name] = System(name)
        system = systems[name]
        print(f'{label or system.name}: {outcome(system, x, proof)}')
        if not label:
            alter(system, x, proof)


if __name__ == '__main__':
    main()
