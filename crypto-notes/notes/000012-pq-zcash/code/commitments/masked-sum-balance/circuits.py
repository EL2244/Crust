"""The circuits of the six codes and of the two hashes: tests and gate counts."""

import hashlib
import random
from functools import cache
from itertools import product

import blake3
from sympy import isprime

import gates
from gates import Circuit, constant, pad

GF256 = 1 << 256 | 1 << 10 | 1 << 5 | 1 << 2 | 1
GF384 = 1 << 384 | 1 << 12 | 1 << 3 | 1 << 2 | 1
NET_BITS = 64  # a part's net value in the codes for one asset, in two's complement
AMOUNT_BITS = 63  # one note's amount in the codes for many assets
WINDOW = 3  # bits of an exponent per field product

# ---- the codes. Each function requires z = mask + encoded value.


def scaled(c, gamma, v, modulus):
    """A non-negative sum congruent to gamma * v for a signed v, and a bound on it."""
    top = len(v) - 1
    shifted = v[:top] + [c.inv(v[top])]  # v + 2^top
    width = None if modulus & 1 else modulus.bit_length() - 1
    s = c.total((c.product(gamma, shifted, width), 0, 1), (gamma, top, -1), const=modulus << top)
    return s, modulus << top + 1


def ring(c, k, gamma, z, w, v):
    s, _ = scaled(c, gamma, v, 1 << k)
    c.require_equal(c.resolve(c.total((s, 0, 1), (w, 0, 1)), k), z)


def vector(c, prime, gammas, zs, masks, v):
    """masks holds (w,) or (w, u) for each coordinate. Two masks use Horner's rule."""
    top = 1 << prime.bit_length()
    for gamma, z, mask in zip(gammas, zs, masks):
        s, bound = scaled(c, gamma, v, prime)
        if len(mask) == 2:
            t = c.reduce(c.total((s, 0, 1), (mask[1], 0, 1)), bound + top, prime)
            s, bound = c.product(gamma, t), top * top
        c.require_congruent(c.total((s, 0, 1), (mask[0], 0, 1)), bound + top, z, prime)


def reciprocal(c, prime, gamma, z, mask, notes):
    """notes holds (sign, asset, amount). The prover supplies each amount / (gamma - asset)."""
    k = prime.bit_length()
    terms, bound = [(mask[0], 0, 1)], len(notes) + 1 << k + 1
    for sign, asset, amount in notes:
        d = c.resolve(c.total((gamma, 0, 1), (asset, 0, -1)), k)  # positive, as gamma > asset
        xi = c.hint(k, lambda: [b * pow(x, -1, prime) % prime for b, x in zip(c.read(amount), c.read(d))])
        c.require_congruent(c.product(xi, d), 1 << 2 * k, amount, prime)
        terms.append((xi, 0, sign))
    if len(mask) == 2:
        terms.append((c.product(gamma, mask[1]), 0, 1))
        bound += 1 << 2 * k
    c.require_congruent(c.total(*terms, const=2 * len(notes) * prime), 2 * bound, z, prime)


def power(c, modulus, gamma, z, w, notes):
    """z times the outputs' powers must equal w times the spends' powers."""
    n = modulus.bit_length() - 1
    mul = lambda a, b: c.field_product(a, b, modulus)
    square = lambda a: c.field_square(a, modulus)
    side = {1: w, -1: z}
    for sign, asset, amount in notes:
        table = [constant(1, n), c.xor_all(gamma, asset)]
        for i in range(2, 1 << WINDOW):
            table.append(mul(table[i - 1], table[1]) if i & 1 else square(table[i // 2]))
        acc = None
        for i in reversed(range(0, len(amount), WINDOW)):
            row = table
            for bit in amount[i : i + WINDOW]:
                row = [c.select(bit, row[j], row[j + 1]) for j in range(0, len(row), 2)]
            if acc:
                for _ in range(WINDOW):
                    acc = square(acc)
            acc = mul(acc, row[0]) if acc else row[0]
        side[sign] = mul(side[sign], acc)
    c.require_equal(side[1], side[-1])


def pads(c, z, v, signed_pads):
    """Committed pads: z = v plus or minus each pad, modulo 2^64."""
    c.require_equal(c.resolve(c.total((v, 0, 1), *[(r, 0, s) for s, r in signed_pads]), 64), z)


# ---- the hashes

IV64 = [
    0x6A09E667F3BCC908,
    0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B,
    0xA54FF53A5F1D36F1,
    0x510E527FADE682D1,
    0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B,
    0x5BE0CD19137E2179,
]
IV32 = [x >> 32 for x in IV64]
PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
# fmt: off
SIGMA = [
    "0123456789abcdef", "ea489fd61c02b753", "b8c052fdae367194", "7931dcbe265a40f8", "905724afe1bc683d",
    "2c6a0b834d75fe19", "c51fed4a0763928b", "db7ec13950f4862a", "6fe9b308c2d714a5", "a2847615fb9e3cd0",
]
# fmt: on
COLUMNS_AND_DIAGONALS = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
]


def rounds(c, state, message, schedule, rotations):
    for order in schedule:
        for g, (i, j, k, l) in enumerate(COLUMNS_AND_DIAGONALS):
            for half in (0, 1):
                r1, r2 = rotations[2 * half : 2 * half + 2]
                state[i] = c.add(c.add(state[i], state[j]), message[order[2 * g + half]])
                x = c.xor_all(state[l], state[i])
                state[l] = x[r1:] + x[:r1]
                state[k] = c.add(state[k], state[l])
                x = c.xor_all(state[j], state[k])
                state[j] = x[r2:] + x[:r2]
    return state


def blake3_call(c, chain, message, parameters):
    """One compression. parameters are the counter's two words, the length and the flags."""
    schedule = [list(range(16))]
    while len(schedule) < 7:
        schedule.append([schedule[-1][i] for i in PERMUTATION])
    state = chain + c.words(IV32[:4], 32) + parameters
    state = rounds(c, state, message, schedule, (16, 12, 8, 7))
    return [c.xor_all(state[i], state[i + 8]) for i in range(8)]


def blake2b_call(c, chain, message, parameters):
    """One compression. parameters are the counter's two words and the two flags."""
    iv = c.words(IV64, 64)
    state = chain + iv[:4] + [c.xor_all(a, b) for a, b in zip(iv[4:], parameters)]
    schedule = [[int(x, 16) for x in SIGMA[r % 10]] for r in range(12)]
    state = rounds(c, state, message, schedule, (32, 24, 16, 63))
    return [c.xor_all(chain[i], c.xor_all(state[i], state[i + 8])) for i in range(8)]


@cache
def hash_gates(name):
    """Gates of one compression with every input a wire, tested on a one-block message."""
    bits, call = {"BLAKE3": (32, blake3_call), "BLAKE2b": (64, blake2b_call)}[name]
    data = random.randbytes(2 * bits)
    c = Circuit(1)
    message = [int.from_bytes(data[i : i + bits // 8], "little") for i in range(0, len(data), bits // 8)]
    if name == "BLAKE3":
        chain, parameters, want = IV32, [0, 0, 64, 11], blake3.blake3(data).digest()
    else:
        chain = [IV64[0] ^ 0x01010040] + IV64[1:]
        parameters, want = [128, 0, 2**64 - 1, 0], hashlib.blake2b(data).digest()
    out = call(c, *(c.words(x, bits) for x in (chain, message, parameters)))
    assert b"".join(c.read(x)[0].to_bytes(bits // 8, "little") for x in out) == want
    return c.ands, c.xors


# ---- runs on random and extreme inputs. Lanes 0 to 3 are honest, and 4 to 7 have a wrong z.

LANES = 8


def field_times(a, b, modulus):
    out, n = 0, modulus.bit_length() - 1
    while b:
        out, a, b = out ^ a * (b & 1), a << 1, b >> 1
        a ^= modulus * (a >> n)
    return out


def field_power(a, e, modulus):
    out = 1
    for bit in bin(e)[2:]:
        out = field_times(out, out, modulus)
        if bit == "1":
            out = field_times(out, a, modulus)
    return out


def draw(low, high):
    """One value of range(low, high) per lane, with both ends among them."""
    ends = random.sample([low, high - 1], 2)
    return (ends + [random.randrange(low, high) for _ in range(2)]) * 2


def spoil(zs, modulus):
    return zs[:4] + [(z + random.randrange(1, modulus)) % modulus for z in zs[4:]]


@cache
def code_gates(code, modulus, coordinates=1, masks=1, notes=0):
    """AND and XOR gates of a part's check. modulus is a prime, 2^k or a polynomial."""
    c = Circuit(LANES)
    k = (modulus - 1).bit_length() - (code == "power")
    if code in ("ring", "vector"):
        v = draw(-1 << NET_BITS - 1, 1 << NET_BITS - 1)
        wires = []
        for coordinate in range(coordinates):
            gamma, mask = draw(0, modulus), [draw(0, 1 << k) for _ in range(masks)]
            z = [
                (m[0] + g * x if masks == 1 else m[0] + g * m[1] + g * g * x) % modulus
                for g, x, *m in zip(gamma, v, *mask)
            ]
            z = spoil(z, modulus) if coordinate == coordinates - 1 else z
            wires.append((c.input(gamma, k), c.input(z, k), [c.input(m, k) for m in mask]))
        v = c.input(v, NET_BITS)
        if code == "ring":
            ring(c, k, wires[0][0], wires[0][1], wires[0][2][0], v)
        else:
            vector(c, modulus, *zip(*wires), v)
    else:
        terms = [((-1) ** i, draw(0, 1 << k - 2), draw(0, 1 << AMOUNT_BITS)) for i in range(notes)]
        wires = [(s, pad(c.input(a, k - 2), k), c.input(b, AMOUNT_BITS)) for s, a, b in terms]
        if code == "reciprocal":
            gamma, mask = draw(1 << k - 1, modulus), [draw(0, 1 << k) for _ in range(masks)]
            z = [
                (
                    mask[0][i]
                    + (g * mask[1][i] if masks == 2 else 0)
                    + sum(s * b[i] * pow(g - a[i], -1, modulus) for s, a, b in terms)
                )
                % modulus
                for i, g in enumerate(gamma)
            ]
            reciprocal(
                c, modulus, c.input(gamma, k), c.input(spoil(z, modulus), k), [c.input(m, k) for m in mask], wires
            )
        else:
            gamma, z = draw(1 << k - 1, 1 << k), draw(1, 1 << k)
            w = c.input(z, k)
            for s, a, b in terms:
                z = [
                    field_times(x, field_power(g ^ a[i], s * b[i] % ((1 << k) - 1), modulus), modulus)
                    for i, (x, g) in enumerate(zip(z, gamma))
                ]
            power(c, modulus, c.input(gamma, k), c.input(spoil(z, 1 << k), k), w, wires)
    assert c.accepts == 0b00001111
    return c.ands, c.xors


def per_note(code, modulus):
    one, two = (code_gates(code, modulus, notes=n) for n in (1, 2))
    return two[0] - one[0], two[1] - one[1]


@cache
def pad_gates(m):
    c = Circuit(LANES)
    v, rs = draw(-1 << 63, 1 << 63), [((-1) ** j, draw(0, 1 << 64)) for j in range(m - 1)]
    z = [(x + sum(s * r[i] for s, r in rs)) % 2**64 for i, x in enumerate(v)]
    pads(c, c.input(spoil(z, 2**64), 64), c.input(v, 64), [(s, c.input(r, 64)) for s, r in rs])
    assert c.accepts == 0b00001111
    return c.ands, c.xors


def exhaustive(prime, masks, net_bits):
    """Over all inputs and all hints, some hint is accepted exactly when z is right."""
    k = prime.bit_length()
    hint_bits = []
    probe = Circuit(1, lambda n: hint_bits.append(n) or [0] * n)
    vector(probe, prime, [[0] * k], [[0] * k], [[[0] * k] * masks], [0] * net_bits)
    lanes = 1 << sum(hint_bits)
    for gamma, z in product(range(prime), repeat=2):
        for mask in product(range(1 << k), repeat=masks):
            for v in range(-1 << net_bits - 1, 1 << net_bits - 1):
                c = Circuit(lanes)
                free = iter(c.input(range(lanes), sum(hint_bits)))
                c.hints = lambda n: [next(free) for _ in range(n)]
                wire = lambda x, n: [c.ones * (x >> i & 1) for i in range(n)]
                vector(c, prime, [wire(gamma, k)], [wire(z, k)], [[wire(m, k) for m in mask]], wire(v, net_bits))
                right = (mask[0] + gamma * v if masks == 1 else mask[0] + gamma * mask[1] + gamma**2 * v) % prime == z
                assert (c.accepts != 0) == right


def exhaustive_reciprocal(prime, amount_bits):
    """The same for one note in the reciprocal code, with the mask 0 or all ones."""
    k = prime.bit_length()
    hint_bits = []
    probe = Circuit(1, lambda n: hint_bits.append(n) or [0] * n)
    reciprocal(probe, prime, [0] * k, [0] * k, [[0] * k], [(1, [0] * k, [0] * amount_bits)])
    lanes = 1 << sum(hint_bits)
    hints = Circuit(lanes).input(range(lanes), sum(hint_bits))
    for gamma, z, mask, sign, a, b in product(
        range(1 << k - 1, prime), range(prime), (0, (1 << k) - 1), (1, -1), range(1 << k - 2), range(1 << amount_bits)
    ):
        c, free = Circuit(lanes), iter(hints)
        c.hints = lambda n: [next(free) for _ in range(n)]
        wire = lambda x, n: [c.ones * (x >> i & 1) for i in range(n)]
        reciprocal(c, prime, wire(gamma, k), wire(z, k), [wire(mask, k)], [(sign, wire(a, k), wire(b, amount_bits))])
        assert (c.accepts != 0) == ((mask + sign * b * pow(gamma - a, -1, prime)) % prime == z)


def is_irreducible(f):
    """Rabin's test, for a degree whose only prime factors are 2 and 3."""
    n = f.bit_length() - 1
    frobenius = lambda d: field_power(2, 1 << d, f) ^ 2

    def gcd(a, b):
        while b:
            while a.bit_length() >= b.bit_length():
                a ^= b << a.bit_length() - b.bit_length()
            a, b = b, a
        return a

    return frobenius(n) == 0 and all(gcd(f, frobenius(n // p)) == 1 for p in (2, 3) if n % p == 0)


# name, code, modulus, coordinates, masks
CODES = {
    "P1": [
        ("Vector", "vector", 2**64 - 59, 2, 1),
        ("Ring", "ring", 2**192, 1, 1),
        ("Vector, two masks", "vector", 2**68 - 23, 2, 2),
        ("One prime, two masks", "vector", 2**130 - 5, 1, 2),
        ("Reciprocal", "reciprocal", 2**256 - 189, 1, 1),
        ("Power", "power", GF256, 1, 1),
    ],
    "P2": [
        ("Vector", "vector", 2**64 - 59, 4, 1),
        ("Ring", "ring", 2**320, 1, 1),
        ("Vector, two masks", "vector", 2**66 - 5, 4, 2),
        ("One prime, two masks", "vector", 2**258 - 87, 1, 2),
        ("Reciprocal", "reciprocal", 2**384 - 317, 1, 1),
        ("Power", "power", GF384, 1, 1),
    ],
}

if __name__ == "__main__":
    random.seed(1)
    unit = hash_gates("BLAKE3")
    row = lambda name, g: print(f"  {name:40} {g[0]:8,} {g[1]:10,} {g[0] / unit[0]:6.2f} " f"{sum(g) / sum(unit):6.2f}")
    print(f"  {'':40} {'AND':>8} {'XOR':>10} {'units':>6} {'all':>6}")
    for name in ("BLAKE3", "BLAKE2b"):
        row(name + " call", hash_gates(name))
    for profile, codes in CODES.items():
        print(profile)
        for name, code, modulus, coordinates, masks in codes:
            assert {"ring": lambda m: True, "power": is_irreducible}.get(code, isprime)(modulus)
            if code in ("ring", "vector"):
                row(name, code_gates(code, modulus, coordinates, masks))
            else:
                row(name + ", per note", per_note(code, modulus))
                row(name + ", five terms", code_gates(code, modulus, notes=5))
            if code == "power":
                c, n = Circuit(1), modulus.bit_length() - 1
                c.field_product([0] * n, [0] * n, modulus)
                row(name + ", one field product", (c.ands, c.xors))
            if code == "reciprocal":
                row(name + ", five terms, two masks", code_gates(code, modulus, masks=2, notes=5))
    print("Committed pads, the sum alone")
    for m in (2, 3, 4, 16):
        row(f"m = {m}", pad_gates(m))
    gates.KARATSUBA_FROM = 4
    exhaustive(13, 1, 4)
    exhaustive(5, 2, 3)
    exhaustive_reciprocal(13, 2)
    print(
        "exhaustive tests passed: the vector circuit at prime 13 with one mask and 5 with two,"
        " the reciprocal circuit at 13"
    )
