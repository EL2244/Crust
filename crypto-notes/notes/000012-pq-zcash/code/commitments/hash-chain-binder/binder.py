"""Reference implementation of notes/commitments/hash-chain-binder.md."""

from collections import Counter, namedtuple

from blake3 import blake3

Set = namedtuple("Set", "k v w N")
SETS = [Set(0, 110, 14, 257), Set(1, 88, 16, 287), Set(2, 68, 32, 373)]
TRIES = 1 << 17
MODULUS = 1 << 64 | 0b11011  # X^64 + X^4 + X^3 + X + 1
STEP, CLOSE = 0, 1
calls = Counter()  # hash calls so far, by tag


def context(s, tag):
    return "hash-chain binder, set %d,%d,%d,%d, tag %s" % (*s, tag)


def H(s, tag, left, right):
    """BLAKE3's key derivation mode on 64 bytes: one compression under a constant key."""
    assert len(left) == len(right) == 32
    calls[tag] += 1
    return blake3(left + right, derive_key_context=context(s, tag)).digest()


def xor_index(label, i):
    return (int.from_bytes(label, "little") ^ i).to_bytes(32, "little")


def times_x(z):
    z <<= 1
    return z ^ MODULUS if z >> 64 else z


# The code for the digits


class Register:
    """Collects the bits that a loop emits. Its final value is Dec(b)."""

    def __init__(self, s):
        self.k, self.z, self.first, self.low = s.k, (0, 0, 0, 0), True, 0

    def shift(self, bit):
        z0, z1, z2, z3 = self.z
        self.z = (times_x(z3) ^ bit, z0, z1, z2)

    def emit(self, bit, last):
        if self.k == 0:
            if not last:
                self.shift(bit)
        elif bit == STEP:
            self.low = (self.low + 1) % (1 << self.k)
            if self.low == 0 and not self.first:
                self.shift(0)
        else:
            if not self.first:
                self.shift(1)
                for i in reversed(range(self.k)):
                    self.shift(self.low >> i & 1)
            self.first, self.low = False, 0

    def value(self):
        return b"".join(z.to_bytes(8, "little") for z in self.z)


def digest_bits(y):
    """The 256 bits of y, in the order in which they would enter the register."""
    words = [format(int.from_bytes(y[i : i + 8], "little"), "064b") for i in (24, 16, 8, 0)]
    return "".join(map("".join, zip(*words)))


def digits_of(s, y):
    """The digits that y encodes, or None if y is not valid."""
    bits, at, digits = digest_bits(y) + "1" * (s.k == 0), 0, []
    while at < len(bits):
        one = bits.find("1", at)
        end = one + 1 + s.k
        if one < 0 or end > len(bits):
            return None
        digits.append((one - at << s.k) + int("0" + bits[one + 1 : end], 2))
        at = end
    if s.k:
        digits.insert(0, s.N - s.v - sum(digits))
    valid = len(digits) == s.v and 0 <= min(digits) and max(digits) < s.w
    return digits if valid else None


def bits_of(digits):
    return [bit for a in digits for bit in [STEP] * a + [CLOSE]]


def digest(s, P, m, c):
    return H(s, "e", H(s, "f", P, m), xor_index(bytes(32), c))


def search(s, P, m):
    """The least counter that gives a valid digest, with the digest and its digits."""
    f = H(s, "f", P, m)
    for c in range(TRIES):
        y = H(s, "e", f, xor_index(bytes(32), c))
        digits = digits_of(s, y)
        if digits:
            return c, y, digits
    return None


# The two loops


def loop_vr(s, P, bits, values):
    """N calls. Returns acc and Dec(b), or None if the witness has the wrong shape."""
    if len(bits) != s.N or not set(bits) <= {STEP, CLOSE} or bits[-1] != CLOSE:
        return None
    if len(values) != sum(bits) or any(len(x) != 32 for x in values):
        return None
    values, acc, register = iter(values), bytes(32), Register(s)
    x = next(values)
    for j, bit in enumerate(bits, 1):
        register.emit(bit, j == s.N)
        if bit == STEP:
            x = H(s, "b", x, P)
        else:
            acc, x = H(s, "b", x, acc), next(values, None)
    return acc, register.value()


def loop_hd(s, P, sd, bits):
    """N + v calls, whose steps and closes follow bits. Returns acc, Dec(b), W,
    whether the last call closed, and the values drawn."""
    bits, acc, register, W = iter(bits), bytes(32), Register(s), 1
    closed, drawn = True, []
    for j in range(1, s.N + s.v + 1):
        if closed:
            x, closed = H(s, "x", sd, xor_index(P, j)), False
            drawn.append(x)
            continue
        closed = next(bits, STEP) == CLOSE
        register.emit(closed, j == s.N + s.v)
        W = times_x(W)
        if closed:
            acc = H(s, "b", x, acc)
        else:
            x = H(s, "b", x, P)
    return acc, register.value(), W, closed, drawn


def x_power(n):
    W = 1
    for _ in range(n):
        W = times_x(W)
    return W


def vr(s, P, lk, m, witness):
    c, bits, values = witness
    return loop_vr(s, P, bits, values) == (lk, digest(s, P, m, c))


def hd(s, P, lk, m, witness):
    c, bits, sd = witness
    return loop_hd(s, P, sd, bits)[:4] == (lk, digest(s, P, m, c), x_power(s.N), True)


# The algorithms. Open and Hard return None if the search fails.


def chain(s, P, ls, i, steps):
    x = H(s, "s", ls, xor_index(P, i))
    for _ in range(steps):
        x = H(s, "b", x, P)
    return x


def soft(s, P, ls):
    acc = bytes(32)
    for i in range(1, s.v + 1):
        acc = H(s, "b", chain(s, P, ls, i, s.w - 1), acc)
    return acc


def open_(s, P, ls, m):
    found = search(s, P, m)
    return found and [chain(s, P, ls, i, s.w - 1 - a) for i, a in enumerate(found[2], 1)]


def hard(s, P, sd, m):
    """The key, its opening at m, and the witness of Hd."""
    found = search(s, P, m)
    if not found:
        return None
    c, _, digits = found
    lk, _, _, _, opening = loop_hd(s, P, sd, bits_of(digits))
    return lk, opening, (c, bits_of(digits), sd)


def ver(s, P, lk, m, opening):
    """A witness of Vr if the opening is accepted, and otherwise None."""
    found = search(s, P, m)
    if not found:
        return None
    c, y, digits = found
    accept = loop_vr(s, P, bits_of(digits), opening) == (lk, y)
    return (c, bits_of(digits), opening) if accept else None
