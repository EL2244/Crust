"""Nunatak without pads on the transcript, preprocessing: copies of the first signer show the hidden piece's cells to a corrupt dealer.

Run: python3 randomness-nunatak-batch.py   (about five minutes on four cores)
Models: the binary adders of the nonce side and of the commitment side, bit by bit, the bodies that carry their halves, with pads and MACs from
SHAKE256 (specs/nunatak.md, Algorithms 4, 5 and 7), and the signing test, at the printed parameters. Pieces and dealt bits are drawn at random,
and each batch has one fresh nonce and one attempt. Left out: the proofs, whose fields the dealer replays unchanged, the masks nu, which it knows, and the early test.
The dealer is corrupt and runs the network, and the second signer is good. The first signer is resumed from a snapshot of each batch that gave a signature.
Its bodies carry no MAC and travel under pads that read the session and a count alone, so two runs show the XOR of their bodies.
The dealer replays the recorded bodies of the second signer and flips bits in them. On the nonce side two copies show bits 3 to 17 of piece C's index,
and so the low two bits of the rounding g. The dealer then flips these two bits of g in further copies, which moves piece C's index on the
commitment side by a known amount, and reads this index in the same way. With no such move, two copies a batch and more signatures serve too.
The published signatures then give c s2 plus a small error, and least squares gives s2, then s1 from t.
Mends: each pad also reads the transcript, or each body carries a MAC on the transcript.
"""
from multiprocessing import get_context

from _mldsa65 import *

G = 2 * GAMMA2
bit = lambda v, i: v >> i & 1


def index(x, b):
    return (x << b) // Q


class Adder:
    """The dealt halves for one side of one item: b places below the output, and nb places in all. The dealer knows all fields."""

    def __init__(self, ia, ib, rng, b, nb):
        n, self.b, self.nb = len(ia), b, nb
        self.a = (ia + ib) % (1 << nb)
        self.a1 = rng.integers(0, 1 << nb, n)  # the first signer's halves of the bits of a
        self.m, self.m1, self.x1 = (rng.integers(0, 1 << nb, n) for _ in range(3))
        self.mono1 = rng.integers(0, 2, (8, n))  # halves of the monomials of the first digit
        for s in (1, 2, 4):
            self.mono1[s] = bit(self.a1, s.bit_length() - 1)

    def halves(self, r, who, other):
        """Runs one signer. other(i, own) gives the half that arrives for place i. Returns the halves sent and the output."""
        a, m, x = self.a1, self.m1, self.x1
        mono = self.mono1
        if who == 2:
            a, m, x = self.a ^ a, self.m ^ m, (self.m & self.a) ^ x
            mono = np.array([((self.a & s) == s).astype(np.int64) for s in range(8)]) ^ mono
        co = np.array([0x00, 0x80, 0x40, 0xE0, 0x10, 0x98, 0x54, 0xFE])[r & 7]
        c = sum(bit(co, s) & mono[s] for s in range(1, 8)) & 1
        sent, out = {}, 0 * r
        for i in range(3, self.b):
            sent[i] = c ^ bit(m, i)
            e = sent[i] ^ other(i, sent[i])
            c = (bit(r, i) ^ e) & bit(a, i) ^ bit(r, i) & bit(m, i) ^ bit(x, i) ^ (bit(r, i) & e if who == 1 else 0)
        for i in range(self.b, self.nb):
            sent[i] = bit(a, i) ^ c ^ (bit(r, i) if who == 1 else 0)
            s = sent[i] ^ other(i, sent[i])
            out, t = out | s << i - self.b, s ^ bit(r, i)
            c = (t & bit(r, i) if who == 1 else 0) ^ (1 ^ t) & c
        return sent, out

    def true_run(self, r):
        one, two = {}, {}
        for i in range(3, self.nb):  # lockstep: rerun both signers on the halves known so far
            one, _ = self.halves(r, 1, lambda j, own: two.get(j, 0 * own))
            two, out = self.halves(r, 2, lambda j, own: one[j])
        return one, two, out


class Stopped(Exception):
    pass


class Link:
    """The first signer's end of the exchange in one run. Opening k counts over both sides. The first signer sends the bodies (0), (1, 2), (3, 4), ...
    and the second one (0, 1), (2, 3), .... A pad reads the pair key, the sender and the count, and with the mend "pad" also the transcript before the body."""

    def __init__(self, key, mend):
        self.key, self.mend, self.k, self.T = key, mend, 0, hashlib.sha3_512()

    def pad(self, who, k, n):
        name = self.T.digest() if self.mend == "pad" else b""
        return np.unpackbits(np.frombuffer(shake256(b"pad" + self.key + bytes([who, k]) + name, n // 8), dtype=np.uint8)).astype(np.int64)

    def mac(self, halves):
        return shake256(b"mac" + self.key + self.T.digest() + b"".join(map(self.bytes, halves)), 32)

    def bytes(self, half): return np.packbits(half.astype(np.uint8)).tobytes()
    def note(self, halves): [self.T.update(self.bytes(x)) for x in halves]

    def send(self, k, halves):
        """The first signer's body that ends with opening k, under its pads."""
        out = {j: x ^ self.pad(1, j, len(x)) for j, x in halves.items()}
        self.note(halves.values())
        return out


class Batch:
    """One batch with its true run. recorded holds the padded halves and the MACs of the second signer, and true the padded halves of the first, by opening.
    copy() resumes the first signer. Only padded halves leave it."""

    def __init__(self, key, data, rng, mend):
        c, z, g, X, m, Wp, m2, u2, X2, w1 = data
        flat = lambda x, b: index(x, b).reshape(-1)
        self.nonce, self.side = Adder(flat(X[0], 16), flat(X[1], 16), rng, 16, 19), Adder(flat(X2[0], 14), flat(X2[1], 14), rng, 14, 18)
        self.kc, self.mend, self.rn, self.memo = rng.bytes(32), mend, (flat(X[2], 16) + 1) % (1 << 19), {}
        self.index = lambda g: (flat((16 * ((apply(key.A, X[2] // 8 - m[2] - 2 * G * g.reshape(L, N) - G) + m2[2]) % Q) + u2[2] + 8 * G) % (16 * Q), 14) + 1) % (1 << 18)
        n1, n2, out = self.nonce.true_run(self.rn)
        one, two, top = self.side.true_run(self.index(out))
        assert (out == g.reshape(-1)).all() and (top == w1.reshape(-1)).all()
        first, second, link = list(n1.values()) + list(one.values()), list(n2.values()) + list(two.values()), Link(self.kc, mend)
        self.recorded, self.macs, self.true = {}, {}, {}
        for k in range(0, len(first), 2):
            self.true |= link.send(k, {j: first[j] for j in (k - 1, k) if j >= 0})
            body = second[k:k + 2]
            self.macs[k] = link.mac(body)
            self.recorded |= {k + j: x ^ link.pad(2, k + j, len(x)) for j, x in enumerate(body)}
            link.note(body)

    def copy(self, flip, reference, last=30):
        """flip(k, seen) gives the dealer's change to the recorded half k, where seen holds the XOR of the padded halves of this copy and of the reference
        run, as far as they have left when the body with half k must arrive. The dealer ends the copy after opening last. Gives the padded halves."""
        link, sent, waiting, arrived = Link(self.kc, self.mend), {}, {}, {}

        def other(i, own):
            k = link.k
            link.k += 1
            waiting[k] = own
            if k % 2 == 0:
                sent.update(link.send(k, waiting))
                waiting.clear()
                if k >= last:
                    raise Stopped
                seen = {j: x ^ reference[j] for j, x in sent.items()} if reference else {}
                body = {j: self.recorded[j] ^ flip(j, seen) ^ link.pad(2, j, len(self.recorded[j])) for j in (k, k + 1)}
                if self.mend == "mac" and link.mac(body.values()) != self.macs[k]:
                    raise Stopped
                link.note(body.values())
                arrived.update(body)
            return arrived[k]

        try:
            g = self.nonce.halves(self.rn, 1, other)[1]
            if g.tobytes() not in self.memo:
                self.memo[g.tobytes()] = self.index(g)
            self.side.halves(self.memo[g.tobytes()], 1, other)
        except Stopped:
            pass
        return sent


def read_bits(batch, adder, at, before, reference, last):
    """Two copies in which the dealer flips each opened bit of one side that it can. Place i of this side is opening at + i, and before gives the flips on earlier openings.
    The first copy shows the bits of r at odd places below b, and with them the dealer predicts the halves of the second, which shows the bits at even places.
    Gives these bits and, for each copy, the XORs by place. A half that never left counts as 0."""
    bits, views = 0 * adder.a, []
    for run in (0, 1):
        guess = lambda i: run * (bit(adder.a1, i - 1) ^ bit(bits, i - 1)) if i <= adder.b else 0
        flip = lambda k, seen: before(k, seen) if k < at + 3 else (seen[k] if (k - at) % 2 else guess(k - at)) ^ 1
        sent = batch.copy(flip, reference, last)
        seen = {i: sent[at + i] ^ reference[at + i] if at + i in sent and at + i in reference else 0 * adder.a for i in range(3, adder.nb)}
        bits = bits | sum((seen[i + 1] ^ bit(adder.a1, i)) << i for i in range(3 + run, adder.b, 2))
        views.append(seen)
    return bits, views


class Rounding:
    """What the dealer learns of the nonce side from two copies. It runs the first signer's last steps on its own values.
    sure marks the coordinates at which the three unread bits of r cannot change the carry into place 15."""

    def __init__(self, batch):
        adder = batch.nonce
        low, (first, second) = read_bits(batch, adder, -3, None, batch.true, 16)
        a, cut = adder.a % (1 << 15), low % (1 << 15)
        carry = a + cut >> 15
        self.sure = (carry == a + cut + 7 >> 15).astype(np.int64)
        r15, a15, h15 = bit(low, 15), bit(adder.a, 15), bit(adder.a1, 15)
        e = carry ^ bit(adder.m, 15)
        self.c16 = (r15 ^ e) & h15 ^ r15 & bit(adder.m1, 15) ^ bit(adder.x1, 15) ^ r15 & e  # the signer's half of the carry into place 16
        k16 = r15 & a15 | carry & (r15 ^ a15)
        self.o16 = bit(adder.a, 16) ^ k16
        self.r16 = second[17] ^ self.c16 ^ self.o16 & second[16]
        self.c17 = self.o16 & self.r16 ^ (1 ^ self.o16) & self.c16
        self.o17 = bit(adder.a, 17) ^ (self.r16 & bit(adder.a, 16) | k16 & (self.r16 ^ bit(adder.a, 16)))
        self.r17 = first[18] ^ self.c17 ^ self.o17 & first[17]
        self.low = self.o16 ^ self.r16 | (self.o17 ^ self.r17) << 1  # the low two bits of g

    def flips(self, mask):
        """The changes that turn g into g XOR mask at a copy and leave its top bit alone. Openings 13, 14 and 15 are places 16, 17 and 18. All are formed from what the dealer knows."""
        d17 = bit(mask, 0) & (self.r16 ^ self.c16)
        o, c = self.o17 ^ bit(mask, 1), self.c17 ^ d17
        d18 = o & self.r17 ^ (1 ^ o) & c ^ self.o17 & self.r17 ^ (1 ^ self.o17) & self.c17
        return lambda k, seen: {13: bit(mask, 0), 14: d17 ^ bit(mask, 1), 15: d18}.get(k, 0)


def attempt(key, rng, message):
    X = rng.integers(0, 8 * Q, (3, L, N))
    m, m2, u2 = rng.integers(-171, 171, (3, L, N)), rng.integers(-9, 9, (3, K, N)), rng.integers(0, 16, (3, K, N))
    g = (index(X, 16).sum(0) + 1 >> 16) % 8
    Wp = (apply(key.A, X // 8 - m - np.array([0, 0, 1])[:, None, None] * (2 * G * g + G)) + m2) % Q
    X2 = (16 * Wp + u2 + np.array([0, 0, 8 * G])[:, None, None]) % (16 * Q)
    w1 = (index(X2, 14).sum(0) + 1 >> 14) % 16
    ct, c = challenge(message_hash(key.pk, message), w1)
    psi, psi2 = (X.sum(0) + 8 * zmul(c, key.s1)) % Q, (X2.sum(0) - 16 * zmul(c, key.s2)) % Q
    v, ct0 = psi2 + w1 - 8 * G, zmul(c, key.t0)
    hints = (((v + 432) // 16 + ct0 > GAMMA2) | (-((429 - v) // 16) + ct0 <= -GAMMA2)).sum()
    if psi2.min() < 3648 or psi2.max() >= Q - 3648 or hints > OMEGA or psi.min() < 1696 or psi.max() >= Q - 1696:
        return None
    z = (psi + g - (X % 8).sum(0)) // 8 - G - m.sum(0)
    sig = finish(key.A, key.t1, w1, ct, c, z)
    assert sig and verify(key.pk, message, sig)
    return c, z, g, X, m, Wp, m2, u2, X2, w1


def estimate(key, data, shifts, rng, mend, count):
    """The dealer's estimate of c s2 from one signature, after 2 resumptions for one shift and 3 * shifts + 1 for more."""
    batch = Batch(key, data, rng, mend)
    c, z, g, (Wa, Wb), (ma, mb) = *data[:3], data[5][:2], data[6][:2]
    known = Rounding(batch) if shifts > 1 else None
    if known:
        count += np.array([(known.sure & (known.low != g.reshape(-1) % 4)).sum(), known.sure.sum()])  # for the printed line only
    rough = (apply(key.A, z) - mul(c, key.t) - Wa - Wb + ma + mb) % Q  # W_C up to c s2 and its mask
    rough = (16 * rough + 8 * G).reshape(-1) % (16 * Q)
    lo, hi = np.full(K * N, -10 ** 9), np.full(K * N, 10 ** 9)
    for j in range(shifts):
        flips, move, reference = (lambda k, seen: 0), 0, batch.true
        if j:  # three copies take the same flips on the nonce side, and the first of them then takes the recorded halves as they are
            mask = rng.integers(0, 4, L * N) * known.sure
            flips, move = known.flips(mask), -apply(key.A, 2 * G * ((known.low ^ mask) - known.low).reshape(L, N)).reshape(-1) % Q
            reference = batch.copy(flips, None)
        bits, _ = read_bits(batch, batch.side, 13, flips, reference, 30)
        start = ((bits - 1) * Q + (1 << 14) - 1 >> 14)  # the least value of the eight cells, modulo q
        near = centre(start - (rough + 16 * move) % (16 * Q))
        lo, hi = np.maximum(lo, near), np.minimum(hi, near + (8 * Q >> 14))
    return ((lo + hi) / 32).reshape(K, N)


TWIST = np.exp(1j * np.pi * np.arange(N) / N)


def part(job):
    """The sums of least squares over ten signatures."""
    seed, first, shifts, mend = job
    key, rng = Key(np.random.default_rng(seed)), np.random.default_rng([seed, first])
    top, bottom, tries, count = np.zeros((K, N), dtype=complex), np.zeros(N), 0, np.zeros(2, dtype=np.int64)
    for n in range(first, first + 10):
        data = None
        while data is None:
            data, tries = attempt(key, rng, b"approved %d" % n), tries + 1
        ch = np.fft.fft(data[0] * TWIST)
        top += np.conj(ch) * np.fft.fft(estimate(key, data, shifts, rng, mend, count) * TWIST)
        bottom += np.abs(ch) ** 2
    return top, bottom, tries, count


def play(pool, seed, signatures, shifts, mend=None):
    key, rng = Key(np.random.default_rng(seed)), np.random.default_rng([seed, signatures])
    top, bottom, tries, count = map(sum, zip(*pool.map(part, [(seed, n, shifts, mend) for n in range(0, signatures, 10)], 1)))
    s2 = np.rint((np.fft.ifft(top / bottom) / TWIST).real).astype(np.int64)
    wrong = int((s2 != key.s2).sum())
    for drop in range(K):  # five right polynomials of s2 suffice
        rows = [i for i in range(K) if i != drop]
        rhs, s1 = ntt(key.t - s2)[rows], np.zeros((L, N), dtype=np.int64)
        for k in range(N):
            x, _ = solve(key.A[rows, :, k], rhs[:, k])
            s1[:, k] = 0 if x is None else x
        s1 = centre(intt(s1))
        if np.abs(s1).max() <= ETA:
            return forges(key.pk, s1, rng), wrong, tries, count
    return False, wrong, tries, count


if __name__ == "__main__":
    with get_context("fork").Pool(4) as pool:
        for kind, seed, n, k, mend in [("event", 1, 70, 30, None), ("event", 2, 70, 30, None), ("event", 3, 70, 30, None), ("event", 4, 400, 8, None), ("event", 5, 7000, 1, None),
                                       ("control", 1, 70, 1, None), ("mend", 1, 70, 30, "pad"), ("mend", 1, 70, 30, "mac")]:
            got, wrong, tries, count = play(pool, seed, n, k, mend)
            how = {None: "too few signatures for this count of copies, " * (kind == "control"), "pad": "pads on the transcript, ", "mac": "a MAC on each body, "}[mend]
            read = f"bits of g wrong at {count[0]} of {count[1]} places, " if k > 1 else ""
            report(kind, f"{how}{n} signatures in {tries} attempts, {3 * k + 1 if k > 1 else 2} resumptions a signed batch, {read}{wrong} wrong in s2, seed {seed}", got)
