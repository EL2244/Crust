"""Frazil under a copy in a batch: Open of the check with the key in the left factors (security/randomness-seeds.md, proofs/frazil.md section 2), at full size.

Run:  python3 randomness-frazil-open.py   (about two minutes)

Three holders run a batch of one nonce. Holder 0 cheats, holder 1 is resumed on its stored keys and old bytes, and holder 2 is good.
Each resumption takes the recorded replies with another false e_u, so Open sums the same left factors and the same x_0 under new weights and coins.
Real: the sizes, seeds for all sets, points over GR(2^17, 2), salts, names, Join, the chain of digests, lifts and their squares, e_u, pads, and the check over GR(2^17, 256)
(proofs/seed-engine.md section 4, rows joined along a basis, one product for each place of the key, blocks of 8, 7, 7, 7 and 7).
Ideal: a dealer of the key, the circuit on bits with its own check (it gives the replies that are kept under lifts, for rounded normal magnitudes), and Verdict.
A resumed process leaves out its messages up to the last level, which nobody reads.
The judge holds the public key alone: the vector that was found must sign a new message for the verifier of the package cryptography.
"""
import functools
import hashlib
import sys

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from numba import njit

import _mldsa65 as M

ALL = (1 << 17) - 1
H = lambda *parts: hashlib.shake_256(b"".join(len(p).to_bytes(4, "little") + p for p in parts))
words = lambda stream, *shape: np.frombuffer(stream.digest(4 * int(np.prod(shape))), dtype=np.uint32).astype(np.int64).reshape(shape) & ALL
R = np.arange(256)


# The check ring: arrays of 256 coefficients modulo 2^17 and x^256 + x^10 + x^5 + x^2 + 1. Products in floating point stay under 2^53, so they are exact.
def cut(full):
    out = np.zeros(full.shape[:-1] + (266,), dtype=np.int64); out[..., :256] = full[..., :256]
    for s in (0, 2, 5, 10): out[..., s:s + 256] -= full[..., 256:]
    for s in (0, 2, 5, 10): out[..., s:s + 10] -= out[..., 256:]
    return out[..., :256] & ALL


mul = lambda a, b: cut(np.append(np.convolve(a, b), 0))
raised = lambda rows: cut(np.take_along_axis(np.pad(rows, ((0, 0), (256, 256))), 256 + np.arange(512) - np.arange(len(rows))[:, None] % 256, 1))      # row k times x^(k mod 256)
matrix = lambda w: raised(np.tile(w, (256, 1)))
times = lambda rows, w: (rows.astype(np.float64) @ matrix(w).astype(np.float64)).astype(np.int64) & ALL
inner = lambda x, y: cut(np.bincount((R[:, None] + R).ravel(), ((x.T @ y).astype(np.int64) & ALL).ravel(), 512).astype(np.int64))
node = lambda m: m >> np.minimum(R, 8) & 1
ONE, FIELD = node(1), 1 << 256 | 1 << 10 | 1 << 5 | 1 << 2 | 1


def inverse(a):
    u, v, g, h = int.from_bytes(np.packbits(a & 1, bitorder="little").tobytes(), "little"), FIELD, 1, 0
    while u != 1:
        if u.bit_length() < v.bit_length(): u, v, g, h = v, u, h, g
        j = u.bit_length() - v.bit_length(); u ^= v << j; g ^= h << j
    y = np.array([g >> i & 1 for i in range(256)])
    for _ in range(5): y = mul(y, (2 * ONE - mul(a, y)) & ALL)
    return y


THETA = ONE      # a root of z^2 + z + 1: x^((2^256 - 1)/3) modulo 2, lifted
for _ in range(128): THETA = mul(THETA, THETA); THETA = mul(mul(THETA, THETA), node(2)) & 1
for _ in range(5): THETA = (THETA - mul((mul(THETA, THETA) + THETA + ONE) & ALL, inverse((2 * THETA + ONE) & ALL))) & ALL
assert not ((mul(THETA, THETA) + THETA + ONE) & ALL).any()
gaps = lambda at, b, i: functools.reduce(mul, [(at - node(m)) & ALL for m in range(b) if m != i])
under = functools.cache(lambda b: [inverse(gaps(node(i), b, i)) for i in range(b)])
near = lambda at, b: [mul(under(b)[i], gaps(at, b, i)) for i in range(b)]      # Lagrange weights over the nodes under b
far = functools.cache(lambda b: [near(node(m), b) for m in range(b, 2 * b - 1)])

# Points: pairs (p0, p1) for p0 + p1 theta. Holder j sits at 1, theta or 1 + theta.
pmul = lambda a, b: np.array([a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0] - a[1] * b[1]]) & ALL
pinv = lambda a: np.array([a[0] - a[1], -a[1]]) * pow(int(a[0] ** 2 - a[0] * a[1] + a[1] ** 2), -1, ALL + 1) & ALL
AT = np.array([[1, 0], [0, 1], [1, 1]])
weight = lambda panel, j: functools.reduce(pmul, [pmul(AT[l], pinv(AT[l] - AT[j])) for l in panel if l != j])
phi = lambda u, j: pmul(AT[u] - AT[j], pinv(AT[u]))
whole = lambda p: (p[0][..., None] * ONE + p[1][..., None] * THETA) & ALL

# Lifts as (part, bit, power of two in the check ring, first lane). The last one of a part is the sign.
SIZE, LIFTS, lanes = (1280, 1536), [], 0
for part in (0, 1):
    for i in range(5 + part):
        LIFTS.append((part, i, part + (i if i < 4 + part else 0), lanes)); lanes += SIZE[part]
POWER = np.concatenate([np.full(SIZE[a], p) for a, _, p, _ in LIFTS])
SIGN = np.concatenate([np.full(SIZE[a], i == 4 + a) for a, i, _, _ in LIFTS])
PART, BLOCKS = np.repeat([0, 1], SIZE), (8, 7, 7, 7, 7)


def even_root(y):
    x = np.zeros_like(y)
    for _ in range(17): x = (y - x * x) & ALL >> POWER
    return x


class Stop(Exception):
    pass


class View:
    """The name and the replies: digests, weights and coins. All of it is public."""

    def __init__(self, request):
        self.rid = self.g = H(b"name", *request).digest(64); self.replies, self.coins = [], []

    def take(self, reply):
        self.replies.append(reply); self.g = H(b"chain", bytes([len(self.replies)]), self.g, reply.tobytes()).digest(64)
        if len(self.replies) == 1 and (reply & 1).any(): raise Stop("the squares")
        if len(self.replies) == 3: self.weights = words(H(b"coins", self.g), 62, 256)
        if 3 < len(self.replies) < 9:
            self.coins.append(words(H(b"coins", self.g), 256))
            if not (self.coins[-1][4:] & 1).any(): raise Stop("a coin")


class Holder:
    """One process. With once unset, the label of x_0 also reads the view."""

    def __init__(self, store, fresh, light=False, once=True):
        (self.j, self.seeds, self.pair, self.key), self.light, self.once = store, light, once
        self.salt = H(b"salt", fresh, bytes([self.j])).digest(64)

    def small(self, label, count): return sum(words(H(k, label, self.view.rid), count) * phi(u, self.j)[:, None] for u, k in self.seeds.items()) & ALL

    def large(self, label, count): return sum(times(words(H(k, label, self.view.rid), count, 256), whole(phi(u, self.j))) for u, k in self.seeds.items()) & ALL

    def pad(self, l, shape, view=True):
        return words(H(self.pair[l], b"pad", bytes([len(self.view.replies)]), self.view.g if view else self.view.rid), *shape) * (1 if self.j < l else -1)

    def mac(self, a, b): return int.from_bytes(H(self.pair[a + b - self.j], b"join", self.view.rid, bytes([a, b])).digest(32), "little")

    def join(self, request):
        if request[self.j] != self.salt: raise Stop("the request")
        self.view = View(request)
        return {v: self.mac(self.j, v) for v in self.pair}

    def joined(self, reply):
        if reply != functools.reduce(int.__xor__, (self.mac(v, self.j) for v in self.pair)): raise Stop("Join")
        self.rho, self.r = self.small(b"lifts", lanes), self.small(b"r", 256)

    def send(self):
        """Rounds 1 and 3, and the levels. All three send."""
        r, w = len(self.view.replies) + 1, weight(range(3), self.j)
        if r == 1: term = pmul(pmul(self.rho, self.rho) + self.rho, w)[0]
        elif r == 3:
            star = lambda a, b: sum(np.correlate(np.append(a[l], -a[l]), b[l])[:256] for l in range(11))
            x, s = self.x.reshape(2, 11, 256), (self.key << PART).reshape(2, 11, 256)
            term = pmul(np.array([star(x[0], s[0]) - star(x[1], s[1]), star(x[0], s[1]) + star(x[1], s[0]) - star(x[1], s[1])]) - self.r & ALL, w)[0]
        else:
            b = BLOCKS[r - 4]; x, y = (np.split(v.astype(np.float64), b) for v in (self.X, self.Y))
            cross = [[inner(x[i], y[k]) for k in range(b)] for i in range(b)]
            at = [cross[m][m] for m in range(1, b)] + [sum(mul(p[i], sum(mul(p[k], cross[i][k]) for k in range(b)) & ALL) for i in range(b)) for p in far(b)]
            term = times(np.array(at) - self.large(b"mask%d" % r, 2 * b - 2) & ALL, whole(w))
        return term + sum(self.pad(l, term.shape) for l in self.pair) & (ALL >> POWER if r == 1 else ALL)

    def take(self, reply):
        self.view.take(reply); r, replies = len(self.view.replies), self.view.replies
        if r == 2 and not self.light:
            root = even_root(replies[0]); slope = y = -1 - 2 * root & ALL >> POWER
            for _ in range(4): y = y * (2 - slope * y & ALL) & ALL >> POWER
            bit = (self.rho - np.array([root, 0 * root]) & ALL) * y & ALL
            bit = np.array([reply, 0 * reply]) + (1 - 2 * reply) * bit & ALL
            self.x = np.concatenate([sum(bit[:, at:at + SIZE[a]] * (1 << i if i < 4 + a else 1 - (16 << a)) for a, i, _, at in LIFTS if a == part) for part in (0, 1)], 1) & ALL
        if r == 3: self.rows()
        if 3 < r < 9:
            b, coin = BLOCKS[r - 4], self.view.coins[-1]
            fold = lambda v: sum(times(x, p) for x, p in zip(np.split(v, b), near(coin, b))) & ALL
            self.X = fold(self.X)
            if not self.light:
                kept = self.large(b"mask%d" % r, 2 * b - 2) + reply & ALL
                kept = [self.Z - kept[:b - 1].sum(0) & ALL, *kept]
                self.Y, self.Z = fold(self.Y), sum(mul(x, p) for x, p in zip(kept, near(coin, 2 * b - 1))) & ALL

    def rows(self):
        """Each block of the first level holds eight groups of 256 squares and 353 of the places of the key and x_0."""
        (squares, _, e), w = self.view.replies, self.view.weights
        X, Y, Z = np.zeros((8, 2401, 256), dtype=np.int64), np.zeros((8, 2401, 256), dtype=np.int64), 0
        for g in range(61):
            p, at = self.rho[:, 256 * g:256 * g + 256], (g // 8, slice(256 * (g % 8), 256 * (g % 8) + 256))
            a = w[g] << POWER[256 * g] & ALL; m, n = matrix(a), matrix(mul(a, THETA))
            X[at] = p[0][:, None] * m + p[1][:, None] * n & ALL
            if not self.light: Y[at] = whole(p); Z -= (p[0] - squares[256 * g:256 * g + 256] & ALL) @ m + p[1] @ n & ALL
        left = np.zeros((8 * 353, 256), dtype=np.int64); left[:2816], left[2816] = whole(self.key << PART), self.large(b"last" + (b"" if self.once else self.view.g), 1)[0]
        X[:, 2048:] = left.reshape(8, 353, 256); self.X = X.reshape(-1, 256)
        if not self.light:
            x = self.x.reshape(2, 11, 256); meets = (np.concatenate([x, -x], 2) & ALL)[:, :, R[:, None] + R].reshape(2, 2816, 256)
            right = np.zeros_like(left); right[:2816] = times(meets[0], w[61]) + times(meets[1], mul(w[61], THETA)) & ALL
            Y[:, 2048:] = right.reshape(8, 353, 256); self.Y = Y.reshape(-1, 256)
            self.Z = Z + mul(self.r[0] + e & ALL, w[61]) + mul(self.r[1], mul(w[61], THETA)) & ALL

    def open(self, panel, view):
        return mul(self.X[0], whole(weight(panel, self.j))) + sum(self.pad(l, (256,), view) for l in panel if l != self.j) & ALL


# The three forms differ in the round of Open only, so one process on each view gives its message in each form.
FORMS = {"plain": ((0, 1), True), "all send": ((0, 1, 2), True), "all send, no view": ((0, 1, 2), False)}
rng = np.random.default_rng(1); key = M.Key(rng)
slope = rng.integers(0, ALL + 1, (2, 2816)); secret = np.append(key.s1, key.s2)
seeds, pairs = [rng.bytes(32) for _ in range(3)], [rng.bytes(32) for _ in range(3)]
stores = [(j, {u: seeds[u] for u in range(3) if u != j}, {l: pairs[3 - j - l] for l in range(3) if l != j},
           np.array([secret, 0 * secret]) + pmul(slope, AT[j][:, None]) & ALL >> PART) for j in range(3)]
fresh = [rng.bytes(64) for _ in range(3)]


def batch(lie, once=True):
    """A run of all three, with lie added to e_u. Gives the record and whether the tested wires are zero."""
    holders = [Holder(s, b, False, once) for s, b in zip(stores, fresh)]; request = [h.salt for h in holders]; macs = [h.join(request) for h in holders]
    joins = [functools.reduce(int.__xor__, (macs[j][v] for j in range(3) if j != v)) for v in range(3)]; [h.joined(x) for h, x in zip(holders, joins)]
    for r in range(1, 9):
        if r == 2:      # the ideal circuit
            g, beta = np.random.default_rng(2), sum(words(H(k, b"lifts", holders[0].view.rid), lanes) for k in seeds) & 1
            size = [np.minimum(np.abs(np.rint(g.normal(0, v ** .5, n))), top).astype(np.int64) for v, n, top in ((8 / 3, 1280, 15), (8, 1536, 31))]
            sign = [beta[at:at + SIZE[a]] for a, i, _, at in LIFTS if i == 4 + a]
            reply = np.where(SIGN, 0, np.concatenate([size[a] >> i & 1 ^ sign[a] for a, i, _, _ in LIFTS]) ^ beta)
        else: reply = sum(h.send() for h in holders) & (ALL >> POWER if r == 1 else ALL)
        if r == 3: reply[0] = reply[0] + lie & ALL
        [h.take(reply) for h in holders]
    sent = {name: {j: holders[j].open(panel, view) for j in panel} for name, (panel, view) in FORMS.items()}
    x = sum(sent["plain"].values()) & ALL
    value = lambda of: sum(mul(of(h) & ALL, whole(weight(range(3), h.j))) for h in holders) & ALL
    return (request, joins, holders[0].view.replies, sent), not value(lambda h: h.X[0] - x).any() and not value(lambda h: mul(x, h.Y[0]) - h.Z).any()


def factors(view):
    """The factor of each lane, each place of the key and each coefficient of x_0 in Open, modulo 16, with the powers of two left out."""
    left = ONE[None]
    for coin in view.coins[:0:-1]: left = np.concatenate([times(left, p) for p in near(coin, 7)])
    first, up = near(view.coins[0], 8), raised(left[:2048])
    out = [times(up[256 * (g % 8):256 * (g % 8) + 256], mul(first[g // 8], view.weights[g])) for g in range(61)]
    rest = np.concatenate([times(left[2048:], p) for p in first])
    return (np.concatenate(out + [rest[:2816], matrix(rest[2816])]) & 15).astype(np.uint8)


@njit
def solve(rows, n):
    """All solutions modulo 2 of packed rows whose bit n is the right side. None of width 1 if over three bits are free, and of width 2 if the rows contradict each other."""
    one, count, width = np.uint64(1), rows.shape[0], rows.shape[1]
    pivot, free, rank = np.zeros(n, dtype=np.int64), np.zeros(4, dtype=np.int64), 0
    for c in range(n):
        w, bit, at = c >> 6, one << np.uint64(c & 63), rank
        while at < count and not rows[at, w] & bit: at += 1
        if at == count:
            if c - rank == 3: return np.zeros((0, 1), dtype=np.int64)
            free[c - rank] = c; continue
        top = rows[at].copy(); rows[at] = rows[rank]; rows[rank] = top; pivot[rank] = c; rank += 1
        for i in range(rank, count):
            if rows[i, w] & bit:
                for k in range(w, width): rows[i, k] ^= top[k]
    for i in range(rank, count):
        if rows[i, n >> 6] >> np.uint64(n & 63) & one: return np.zeros((0, 2), dtype=np.int64)
    out = np.zeros((1 << n - rank, n), dtype=np.int64)
    for guess in range(len(out)):
        x = np.zeros(width, dtype=np.uint64); x[n >> 6] = one << np.uint64(n & 63)
        for i in range(n - rank):
            if guess >> i & 1: x[free[i] >> 6] |= one << np.uint64(free[i] & 63); out[guess, free[i]] = 1
        for r in range(rank - 1, -1, -1):
            acc = np.uint64(0)
            for k in range(pivot[r] >> 6, width): acc ^= rows[r, k] & x[k]
            for s in (32, 16, 8, 4, 2, 1): acc ^= acc >> np.uint64(s)
            if acc & one: x[pivot[r] >> 6] |= one << np.uint64(pivot[r] & 63); out[guess, pivot[r]] = 1
    return out


def resumptions(record, cheater, resume, most, once=True):
    """The coordinator and the cheater, with the record, the cheater's store and bytes, and resume(), which starts a process of holder 1.
    Gives for each view its factors and, for each form, Open on this view: the change of the copy's message, less its pad with the cheater, beside the change of the cheater's point."""
    request, joins, replies, sent = record
    out = []

    def run(process, view):      # the request takes the salt that the process has sent
        process.join([process.salt if j == process.j else x for j, x in enumerate(request)]); process.joined(joins[process.j]); [process.take(x) for x in view]
        return process

    for number in range(most + 1):
        false = [x.copy() for x in replies]; false[2][0] = false[2][0] + number & ALL
        own = run(Holder(*cheater, True, once), false)
        if number == 0: true = own
        else: copy = run(resume(), false)
        sums = {}
        for name, (panel, view) in FORMS.items():
            sums[name] = sum(sent[name].values()) & ALL
            if number:
                d = copy.open(panel, view) - sent[name][1] + own.pad(1, (256,), view) - true.pad(1, (256,), view) & ALL
                sums[name] += mul(d, whole(pmul(weight((0, 1), 1), pinv(weight(panel, 1))))) + mul(own.X[0] - true.X[0] & ALL, whole(weight((0, 1), 0)))
        sums["two copies"] = copy.open((0, 1), True) + own.open((0, 1), True) if number else sums["plain"]      # from messages alone, as if holder 0 were resumed too
        out.append((factors(own.view), sums))
    return out


def unknowns(squares, views, name):
    """Solves for bits, from the lowest power of two up: the bit that a square leaves open, the four digits of s + 4 and the digits of x_0. Gives s1 or what fails."""
    root = even_root(squares)
    level = np.concatenate([POWER, PART, np.zeros(256, dtype=np.int64)]); digits = np.repeat([1, 4, 4], [lanes, 2816, 256])
    step = np.append(-1 - 2 * root, np.ones(2816 + 256, dtype=np.int64))
    less = lambda rest, c, x: rest - ((x & 15).astype(np.float32) @ c.astype(np.float32)).astype(np.int64) & 15
    rest = [less(sums[name], c, np.concatenate([root << POWER, -4 << PART, np.zeros(256, dtype=np.int64)])) for c, sums in views]

    def power(at, rest, got):
        if at == 4: return (got[lanes:lanes + 1280] - 4).reshape(5, 256)
        now = np.flatnonzero((level <= at) & (at < level + digits)); fill = np.zeros((256, -(len(now) + 1) % 64), dtype=np.uint8)
        rows = [np.packbits(np.column_stack([c[now].T & 1, (y >> at & 1).astype(np.uint8), fill]), 1, "little").view(np.uint64) for (c, _), y in zip(views, rest)]
        found = solve(np.concatenate(rows), len(now)); out = ("the rank is short", "the rows contradict each other")[found.shape[1] - 1] + " at the power %d" % at if not len(found) else None
        for x in found:      # a wrong guess of a free bit fails at a later power
            more = got.copy(); more[now] += x << at - level[now]
            out = power(at + 1, [less(y, c[now], x * step[now] << at) for (c, _), y in zip(views, rest)], more)
            if not isinstance(out, str): break
        return out

    return power(0, rest, np.zeros(len(level), dtype=np.int64))


def signs(pk, s1):
    """Whether s1 signs a new message under pk, for a stock verifier."""
    g, a, t1, mu = np.random.default_rng(0), M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, b"never approved")
    for _ in range(300):
        y = g.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)); w1 = M.high(M.apply(a, y)); ct, c = M.challenge(mu, w1)
        if sig := M.finish(a, t1, w1, ct, c, y + M.zmul(c, s1)):
            try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, b"never approved"); return True
            except InvalidSignature: return False
    return False


def play(record, views, name, count):
    s1 = unknowns(record[2][0], views[:count + 1], name)
    return s1 if isinstance(s1, str) else "the key signs" if signs(key.pk, s1) else "no signature"


record, passed = batch(0); caught = not batch(1)[1]
print("The check passes on true replies: %s; control, it refuses a false e_u: %s" % (passed, caught), flush=True)
views = resumptions(record, (stores[0], fresh[0]), lambda: Holder(stores[1], fresh[1], True), 29)
got = [play(record, views, "plain", n) for n in (27, 28, 29)]
print("Open from the cheater and the copy: 7,424 unknown bits at the power 1, 256 equations on each view, and up to three free bits guessed")
for n, x in zip((27, 28, 29), got): print("   %d resumptions: %s" % (n, x), flush=True)
both = play(record, views, "two copies", 28); print("   28 resumptions of both senders, with no store read:", both)
wide, blind = play(record, views, "all send", 29), play(record, views, "all send, no view", 29)
print("   control, all three send Open, 29 resumptions: %s; the same on pads that read no view: %s" % (wide, blind))
try: resumptions(record, (stores[0], fresh[0]), lambda: Holder(stores[1], bytes(64), True), 1); new = "it answers"
except Stop as why: new = "it stops at %s" % why
print("   control, the holder draws new bytes:", new, flush=True)
del views; record, again = batch(0, False)
fresh_mask = play(record, resumptions(record, (stores[0], fresh[0]), lambda: Holder(stores[1], fresh[1], True, False), 29, False), "plain", 29)
print("   control, a new x_0 on each view, 29 resumptions: the check passes: %s; %s" % (again, fresh_mask))
sys.exit(0 if passed and caught and again and got[1] == got[2] == both == blind == "the key signs" not in (got[0], wide, fresh_mask) and new == "it stops at Join" else 1)
