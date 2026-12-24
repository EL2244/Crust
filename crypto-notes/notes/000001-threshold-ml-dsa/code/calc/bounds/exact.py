"""Counts of the textbook circuit for one exact attempt of ML-DSA-65, for specs/exact-circuit.md.

Run:  python3 exact.py              builds the circuit, runs it in the clear against FIPS 204, prints its counts
      python3 exact.py --controls   plants a fault in each part; each check must then fail

Gates are counted while the circuit runs, and nothing is measured on an engine. Section 1 is a circuit over an arithmetic
black box modulo q. It takes under a minute.
"""
import hashlib
import random
import sys
from math import comb, log2

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


# ---- 0. FIPS 204, written plainly ----
Q, G1, BETA, OMEGA, TAU, K, L = 8380417, 2**19, 196, 55, 49, 6, 5
G2 = (Q - 1) // 32


def decompose(r):  # Algorithm 36
    r %= Q
    r0 = r % (2 * G2)
    if r0 > G2:
        r0 -= 2 * G2
    return (0, r0 - 1) if r - r0 == Q - 1 else ((r - r0) // (2 * G2), r0)


def centred(x):
    x %= Q
    return x - Q if x > Q // 2 else x


def polymul(a, b):  # in Z_q[X]/(X^256 + 1), by one product of long integers
    pack = lambda p: sum((x % Q) << (64 * i) for i, x in enumerate(p))
    prod = pack(a) * pack(b)
    c = [(prod >> (64 * i)) & (2**64 - 1) for i in range(512)]
    return [(c[i] - c[i + 256]) % Q for i in range(256)]


def matvec(A, v):
    return [[sum(col) % Q for col in zip(*(polymul(a, x) for a, x in zip(row, v)))] for row in A]


def challenge(mu, w1):  # Algorithms 28 and 29
    flat = [x for p in w1 for x in p]
    ct = hashlib.shake_256(mu + bytes(flat[i] | flat[i + 1] << 4 for i in range(0, len(flat), 2))).digest(48)
    out = hashlib.shake_256(ct).digest(1024)
    signs, c, at = int.from_bytes(out[:8], "little"), [0] * 256, 8
    for i in range(256 - TAU, 256):
        while out[at] > i:
            at += 1
        j, at = out[at], at + 1
        c[i], c[j], signs = c[j], 1 - 2 * (signs & 1), signs >> 1
    return c


def mark_z(y, e):  # 1 if the coefficient of z passes
    return int(abs(y + e) < G1 - BETA)


def mark_low(w, e, delta):  # 0 fails, 1 passes, 2 passes and sets a hint (Algorithms 7 and 39)
    if abs(decompose(w - e)[1]) >= G2 - BETA:
        return 0
    return 1 + (decompose(w - e + delta)[0] != decompose(w - e)[0])


def keygen(rng):
    A = [[[rng.randrange(Q) for _ in range(256)] for _ in range(L)] for _ in range(K)]
    s1 = [[rng.randint(-4, 4) for _ in range(256)] for _ in range(L)]
    s2 = [[rng.randint(-4, 4) for _ in range(256)] for _ in range(K)]
    t = [[(a + b) % Q for a, b in zip(p, r)] for p, r in zip(matvec(A, s1), s2)]
    t0 = [[(x + 4095) % 8192 - 4095 for x in p] for p in t]  # Power2Round, Algorithm 35
    return A, s1, s2, t0


def times(c, v):
    return [centred(x) for p in v for x in polymul(c, p)]


def reference(key, y, mu=None, c=None):
    """One pass of the signer's loop on the nonce y: w1, c, and the marks."""
    A, s1, s2, t0 = key
    w = matvec(A, y)
    w1 = [[decompose(x)[0] for x in p] for p in w]
    c = c or challenge(mu, w1)
    flat = lambda v: [x for p in v for x in p]
    zs = [mark_z(a, e) for a, e in zip(flat(y), times(c, s1))]
    lows = [mark_low(a, e, d) for a, e, d in zip(flat(w), times(c, s2), times(c, t0))]
    return flat(w1), c, zs, lows


def accepts(zs, lows):
    return all(zs) and all(lows) and lows.count(2) <= OMEGA


# ---- 1. The circuit over an arithmetic black box ----
class Values:
    """Runs the circuit on numbers and counts bits, products and openings."""

    def __init__(self, rng):
        self.rng, self.bits, self.products, self.opens = rng, 0, 0, 0

    def bit(self):
        self.bits += 1
        return self.rng.getrandbits(1)

    def mul(self, a, b):
        self.products += 1
        return a * b % Q

    def open(self, x):
        self.opens += 1
        return x % Q, 0

    def open_packed(self, xs, base):  # as many digits to one opening as fit below q
        per, out = int(log2(Q) / log2(base)), []
        for i in range(0, len(xs), per):
            part = xs[i:i + per]
            v = self.open(sum(x * base**j for j, x in enumerate(part)))[0]
            out += [v // base**j % base for j in range(len(part))]
        return out

    def at(self, x, when):
        return x


class Round:
    """A hidden value of which only the round is known, so that no step can read it."""

    def __init__(self, r):
        self.r = r

    def __add__(self, o):
        return Round(max(self.r, o.r)) if isinstance(o, Round) else self

    __radd__ = __sub__ = __rsub__ = __add__

    def __mul__(self, k):
        assert not isinstance(k, Round)
        return self

    __rmul__ = __mul__


class Rounds:
    """Runs the same circuit and counts rounds: a bit, a product or an opening takes one."""

    bit = staticmethod(lambda: Round(1))
    mul = staticmethod(lambda a, b: Round(max(a.r, b.r) + 1))
    open = staticmethod(lambda x: (12345, x.r + 1))
    at = staticmethod(lambda x, when: Round(max(when, x.r if isinstance(x, Round) else 0)))


def number(bits):
    return sum(b * 2**i for i, b in enumerate(bits))


def with_pairs(box, bits):  # a mask: 23 bits and the products of neighbouring bits
    return bits, [box.mul(bits[i], bits[i + 1]) for i in range(0, 22, 2)]


def at_least(box, mask, tau, when=0):
    """[R >= tau] for a public tau, by a tree over eleven pairs of bits and the top bit."""
    bits, pairs = mask
    parts = []
    for j, p in enumerate(pairs):
        lo, hi, t = bits[2 * j], bits[2 * j + 1], tau >> (2 * j) & 3
        onehot = [1 - lo - hi + p, lo - p, hi - p, p]
        parts.append((box.at(sum(onehot[t + (j > 0):]), when), box.at(onehot[t], when)))
    top = bits[22]
    parts.append((box.at(0 if tau >> 22 else top, when), box.at(top if tau >> 22 else 1 - top, when)))

    def join(i, n):  # (above, equal) on parts i to i + n - 1; the lowest part counts equality as above
        if n == 1:
            return parts[i]
        m = 1 if CONTROLS else (n + 1) // 2
        low, high = join(i, m), join(i + m, n - m)
        return high[0] + box.mul(high[1], low[0]), box.mul(high[1], low[1]) if i else None

    return join(0, 12)[0]


def round_ahead(box, w, mask, fault=None):
    """Hides s = (q - 1)/2 - 16 w, whose low four bits are HighBits(w), and prepares those bits."""
    bits, pairs = mask
    s = (Q - 1) // 2 - 16 * w
    D, when = box.open(s - number(bits))
    wrap = at_least(box, mask, Q - D, when)
    zero = box.mul(1 - bits[0] - bits[1] + pairs[0], 1 - bits[2] - bits[3] + pairs[1])
    borrow = box.mul(wrap, zero)
    return s, D, number(bits[:4]) - wrap + (0 if fault == "no borrow" else 16) * borrow


def arcs(box, mask, o, when, ends):
    """For ends x of arcs, a function that gives [x <= o - R < y] in cyclic order."""
    tau = {name: (o - x + 1) % Q for name, x in ends.items()}
    ge = {name: at_least(box, mask, t, when) for name, t in tau.items()}
    return lambda x, y: ge[y] - ge[x] + (tau[y] > tau[x])


def test_low(box, s, w1, e, delta, mask, when=0, fault=None):
    o, when = box.open(box.at(s - w1 + 16 * e + number(mask[0]), when))
    a, b = 16 * (BETA + (fault != "bound off by one")), Q - 16 * (BETA + 1)
    h = 16 * delta if delta > 0 else 16 * (2 * G2 + delta + (w1 == 0 and fault != "cell 0 as the others"))
    arc = arcs(box, mask, o, when, dict(a=a, b=b, h=min(max(h, a), b)))
    return arc("a", "b") + (arc("a", "h") if delta > 0 else arc("h", "b"))


def test_z(box, z, mask, when=0, fault=None):
    o, when = box.open(box.at(z + number(mask[0]), when))
    return arcs(box, mask, o, when, dict(a=-(G1 - BETA - 1), b=G1 - BETA + (fault == "z bound off by one")))("a", "b")


MASKS, SPARES = 2 * 1536 + 1280, 24


def arithmetic_attempt(box, key, mu, fault):
    """One whole attempt. Returns the nonce (for the comparison alone), what opened, and the counts before the message."""
    A, s1, s2, t0 = key
    y = [[number([box.bit() for _ in range(20)]) - G1 + 1 for _ in range(256)] for _ in range(L)]
    masks = [with_pairs(box, [box.bit() for _ in range(23)]) for _ in range(MASKS + SPARES)]
    over = box.open_packed([at_least(box, m, Q) for m in masks], 2)
    masks = [m for m, bad in zip(masks, over) if not bad]
    assert len(masks) >= MASKS
    ahead = [round_ahead(box, w, m, fault) for w, m in zip((x for p in matvec(A, y) for x in p), masks)]
    before = (box.bits, box.products, box.opens)
    w1 = [(D + E) % 16 for (_, D, _), E in zip(ahead, box.open_packed([E for _, _, E in ahead], 16))]
    c = challenge(mu, [w1[i:i + 256] for i in range(0, 1536, 256)])
    z = [a + e for a, e in zip((x for p in y for x in p), times(c, s1))]
    lows = [test_low(box, r[0], a, e, d, m) for r, a, e, d, m in
            zip(ahead, w1, times(c, s2), times(c, t0), masks[1536:])]
    zs = [test_z(box, x, m) for x, m in zip(z, masks[3072:])]
    return y, (w1, c, box.open_packed(zs, 2), box.open_packed(lows, 3)), before


print("1. The circuit over an arithmetic black box")
rng = random.Random(1)
key = keygen(rng)
same, signed, RUNS = 0, 0, 25
for run in range(RUNS):
    box = Values(rng)
    mu = rng.randbytes(64)
    y, shown, before = arithmetic_attempt(box, key, mu, "no borrow" if CONTROLS else None)
    same += shown == reference(key, y, mu)
    signed += accepts(shown[2], shown[3])
print(f"   {RUNS} whole attempts with SHAKE256: {same} equal to FIPS 204's pass in w1, c and every mark; {signed} accepted")
check("every attempt equals the plain pass, and some are accepted", same == RUNS and signed > 0)


def edge_cases(rng):
    """Values of w beside each edge of a cell, of the test and of the hint, with masks beside each wrap."""
    for cell in (0, 1, 7, 15):
        for e in (-196, -195, -1, 0, 1, 195, 196):
            for delta in (-200704, -16000, -198, -197, -196, 0, 196, 197, 198, 16000, 200704):
                marks = (G2, G2 - BETA + e, -G2 + BETA + e, G2 - delta + e, -G2 - delta + e, rng.randrange(-G2, G2))
                for low in sorted({m + d for m in marks for d in (-1, 0, 1)} | {-G2}):
                    yield (2 * G2 * cell + low) % Q, e, delta


def edges_wrong(fault):
    rng, wrong, cases = random.Random(2), 0, 0
    box = Values(rng)
    mask = lambda R: with_pairs(box, [R >> i & 1 for i in range(23)])
    for w, e, delta in edge_cases(rng):
        s = ((Q - 1) // 2 - 16 * w) % Q
        R1 = rng.choice((0, Q - 1, s, (s + 1) % Q, rng.randrange(Q), rng.randrange(Q) & ~15))
        R2 = rng.choice((0, Q - 1, 3152, Q - 3152, rng.randrange(Q)))
        s, D, E = round_ahead(box, w, mask(R1), fault)
        w1 = (D + E % Q) % 16
        got = (E % Q < 16, w1, test_low(box, s, w1, e, delta, mask(R2), fault=fault) % Q)
        wrong += got != (True, decompose(w)[0], mark_low(w, e, delta))
        cases += 1
    for e in range(-196, 197, 7):
        for edge in (-G1 + 1, -G1 + BETA - e, G1 - BETA - e, G1):
            for y in range(max(edge - 1, -G1 + 1), min(edge + 1, G1) + 1):
                R = rng.choice((0, Q - 1, G1 - BETA, rng.randrange(Q)))
                wrong += test_z(box, y + e, mask(R), fault=fault) % Q != mark_z(y, e)
                cases += 1
    return wrong, cases


wrong, cases = edges_wrong("bound off by one" if CONTROLS else None)
print(f"   {cases:,} cases at the edges of cells, tests and hints: {wrong} wrong")
check("no edge case is wrong", wrong == 0)
faults = ["no borrow", "bound off by one", "cell 0 as the others", "z bound off by one"]
caught = sum(edges_wrong(None if CONTROLS else f)[0] > 0 for f in faults)
print(f"   planted faults that the edge cases catch: {caught} of {len(faults)}")
check("each planted fault is caught", caught == len(faults))

one = Values(rng)
at_least(one, ([0] * 23, [0] * 11), 1)
bits, products_ahead, opens_ahead = before
products_after, opens_after = box.products - products_ahead, box.opens - opens_ahead
print(f"   one comparison: {one.products} products")
print(f"   before the message: {bits:,} bits, {products_ahead:,} products, {opens_ahead:,} openings")
print(f"   after it: {products_after:,} products, {opens_after:,} openings, and 1,280 more on acceptance")
print(f"   in all: {bits + box.products:,} bits and products")
check("18 products a comparison", one.products == 18)
check("126,248 bits, 157,624 products and 1,735 openings ahead", before == (126248, 157624, 1735))
check("129,024 products and 3,293 openings after", (products_after, opens_after) == (129024, 3293))
check("412,896 bits and products in all", bits + box.products == 412896)

R = Rounds()
mask = with_pairs(R, [R.bit() for _ in range(23)])
checked = R.open(at_least(R, mask, Q))[1]
mask = ([R.at(b, checked) for b in mask[0]], [R.at(p, checked) for p in mask[1]])
rounds_ahead = round_ahead(R, R.bit(), mask)[2].r
ready = ([Round(0)] * 23, [Round(0)] * 11)
hashed = R.open(Round(0))[1]
rejected = max(R.open(test_low(R, Round(0), 3, Round(0), 5000, ready, hashed))[1],
               R.open(test_z(R, Round(0), ready, hashed))[1])
print(f"   rounds: {rounds_ahead} ahead; after the message {rejected} if rejected, {rejected + 1} if accepted")
check("13 rounds ahead, 7 and 8 after", (rounds_ahead, rejected) == (13, 7))
drop = (2**23 - Q) / 2**23 * (8 if CONTROLS else 1)
n = MASKS + SPARES
void = sum(comb(n, j) * drop**j * (1 - drop) ** (n - j) for j in range(SPARES + 1, 120))
print(f"   {SPARES} spare masks run out with chance 2^{log2(void):.0f}")
check("spares run out with chance about 2^-37", round(log2(void)) == -37)


print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
