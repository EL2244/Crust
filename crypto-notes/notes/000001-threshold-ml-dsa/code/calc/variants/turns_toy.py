"""Graupel with tokens and by turns: a toy on Shamir shares of noisy phases that signs for a stock ML-DSA-65 verifier.

Run: python3 turns_toy.py
Ciphertexts are ring-LWE pairs modulo Graupel's Q in degree 256, far too small to be secure, with errors at the norms
of the specification's Table 7. A stand-in encrypts the values of a block afresh and plays the product by a lock secret.
Shares, noise, pads, commitments, the gate, the pick, the lock's matrices and tokens run as the proof file states them,
with numpy's normal draws for the exact sampler. Approval values are formed under the pair keys, with no keys ak.
OpenSSL, through python cryptography, verifies.
Controls: each attack runs with the rule in place, where it must fail, and with the rule removed, where it must work.
"""
import hashlib
from functools import lru_cache, reduce
from itertools import count
from math import ceil

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _fips204 as F

q, P = F.Q, 769
P4 = P**4
PRIMES = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
Q = reduce(lambda a, b: a * b, PRIMES)
PR = np.array(PRIMES, dtype=np.int64)
K1, K2, L, E0, GAMMA0 = 197256, 32876, 2**35.877, 7661000000, 4.2309657
ROWS = {3: (9, 39, 1447, 6), 9: (10, 46, 1632, 6), 13: (10, 49, 1711, 7)}  # bits of w, places, bound, guard on z
ZERO = 12  # places of the lock that hold no token


def enc(*parts):
    out = b""
    for x in parts:
        x = x if isinstance(x, bytes) else x.encode() if isinstance(x, str) else x.tobytes() if isinstance(x, np.ndarray) else repr(x).encode()
        out += len(x).to_bytes(4, "little") + x
    return out


G = lambda n, *parts: hashlib.shake_256(enc(*parts)).digest(n)
uniform = lambda m, n, *parts: (np.frombuffer(G(8 * n, *parts), dtype=np.uint64) % np.uint64(m)).astype(np.int64)
coins = lambda *parts: np.random.default_rng(int.from_bytes(G(16, *parts), "little"))
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))

# ---- Arithmetic modulo Q, prime by prime, on arrays of shape (6, ..., 256) ----
roots = [next(r for r in (pow(g, (p - 1) // 512, p) for g in range(2, 99)) if pow(r, 256, p) == p - 1) for p in PRIMES]
TW = np.array([[pow(r, F._brv[i], p) for i in range(256)] for r, p in zip(roots, PRIMES)], dtype=np.int64)
col = lambda v, a: np.asarray(v, dtype=np.int64).reshape((6,) + (1,) * (a.ndim - 1))


def ntt(a):
    a, p, ln, m = a.copy(), col(PR, a), 128, 1
    while ln:
        b = a.reshape(a.shape[:-1] + (128 // ln, 2, ln))
        t = b[..., 1, :] * TW[:, m : 2 * m].reshape((6,) + (1,) * (a.ndim - 2) + (m, 1)) % p[..., None]
        b[..., 1, :], b[..., 0, :] = (b[..., 0, :] - t) % p[..., None], (b[..., 0, :] + t) % p[..., None]
        ln, m = ln // 2, 2 * m
    return a


def intt(a):
    a, p, ln, m = a.copy(), col(PR, a), 1, 128
    while m:
        b = a.reshape(a.shape[:-1] + (m, 2, ln))
        s, d = (b[..., 0, :] + b[..., 1, :]) % p[..., None], (b[..., 1, :] - b[..., 0, :]) % p[..., None]
        b[..., 0, :], b[..., 1, :] = s, d * TW[:, m : 2 * m][:, ::-1].reshape((6,) + (1,) * (a.ndim - 2) + (m, 1)) % p[..., None]
        ln, m = 2 * ln, m // 2
    return a * col([pow(256, -1, x) for x in PRIMES], a) % p


def small(a):
    """Integers under 2^62, in evaluation form."""
    a = np.asarray(a, dtype=np.int64)
    return ntt(a[None] % col(PR, a[None]))


def big(a):
    return ntt(np.array([(a % p).astype(np.int64) for p in PRIMES]))


def lift(a):
    """Residues to integers in [0, Q)."""
    return sum((a[i] * pow(Q // p, -1, p) % p).astype(object) * (Q // p) for i, p in enumerate(PRIMES)) % Q


mul = lambda a, b: a * b % col(PR, a)
scaled = lambda x, m: (2 * Q * (np.asarray(x).astype(object) % m) + m) // (2 * m)
conj = lambda c: np.concatenate([c[:1], -c[:0:-1]])
centred = lambda x, m: (x + m // 2) % m - m // 2


def noisy(rng, y, m, sigma):
    c = y * (m << 20) // Q
    return ((c >> 20) + np.rint((c & 0xFFFFF).astype(float) / 2**20 + rng.normal(0, 1, y.shape) * sigma).astype(np.int64).astype(object)) % m


def times(c, a):
    """The product with a short polynomial over the integers."""
    return F.centre(F.intt(F.ntt(c) * F.ntt(a) % q))


class Dealer:
    """Keys, the table and the stand-in for the evaluator."""

    def __init__(self, n, f, t, seed, empty=False):
        rng = coins("dealer", seed)
        self.n, self.f, self.t = n, f, t
        while True:
            self.s = rng.integers(-4, 5, (11, 256))
            a = sum((1 if j < 5 else 36) * times(self.s[j], conj(self.s[j])) for j in range(11))
            if 49 * a[0] + 2 * (1250 * float((a[1:128] ** 2).sum())) ** 0.5 <= 5280**2:
                break
        rho = rng.bytes(32)
        self.A = F.expand_a(rho)
        self.t1 = F.power2round((F.intt(F.mat(self.A, F.ntt(self.s[:5]))) + self.s[5:]) % q)[0]
        self.pk = F.pk_encode(rho, self.t1)
        self.kid = G(64, "key", f + 1, n, t, self.pk)
        self.ok = small(rng.integers(0, 2, 256) - rng.integers(0, 2, 256))
        self.g = (rng.integers(0, 2, (5, 4, 256)) - rng.integers(0, 2, (5, 4, 256))) * (np.arange(256) < 240) * (not empty)
        gamma = np.zeros(256, dtype=np.int64)
        gamma[:128] = np.rint(GAMMA0 * np.concatenate([49 * a[:1], 2 * a[1:128]]) + rng.normal(0, 2, 128))
        self.ct_gamma, self.ct_s1 = self.encrypt(scaled(gamma, P4), -130, "gamma"), self.encrypt(scaled(self.s[:5], q), -150, "s1")
        poly = [rng.integers(0, 2**62, (6, 256)) % PR[:, None] for _ in range(f)]
        poly1 = [rng.integers(0, q, (5, 256)) for _ in range(f)]
        self.pair = {(i, j): rng.bytes(32) for i in range(1, n + 1) for j in range(i + 1, n + 1)}
        self.parties = {}
        for i in range(1, n + 1):
            share = (self.ok + sum(c * col([pow(i, d + 1, p) for p in PRIMES], c) % PR[:, None] for d, c in enumerate(poly))) % PR[:, None]
            self.parties[i] = Party(self, i, share, (self.s[:5] + sum(c * pow(i, d + 1, q) % q for d, c in enumerate(poly1))) % q, rng.bytes(32))
        cols = F.intt(self.A[:, :2]).transpose(1, 0, 2)
        self.first = np.array([rd(turned(cols[0], e) % q, 14).ravel() for e in range(512)], dtype=np.uint16)
        self.second = np.array([rd(turned(cols[1], e) % q, 14).ravel() for e in range(16)], dtype=np.uint16)
        self.truth = {}

    def encrypt(self, phase, error, *name):
        rng = coins("encrypt", self.kid, *name)
        e = rng.normal(0, 1, phase.shape)
        e = np.vectorize(int, otypes=[object])(e / np.sqrt((e * e).sum()) * 2.0**error * Q)
        a = rng.integers(0, 2**62, (6,) + phase.shape) % col(PR, np.empty((6,) + phase.shape))
        key = self.ok.reshape((6,) + (1,) * (phase.ndim - 1) + (256,))
        return np.array([(big(phase + e) - mul(a, key)) % col(PR, a), a])

    @lru_cache(None)
    def block(self, name):
        rng, out = coins("block", name), []
        for k in range(7):
            x = np.rint(rng.normal(0, 18268.2, (11, 256))).astype(np.int64)
            u = sum((1 if j < 5 else 6) * np.rint(np.fft.ifft(np.fft.fft(x[j] * TWIST) * np.fft.fft(conj(self.s[j]) * TWIST)) / TWIST).real.astype(np.int64) for j in range(11))
            bits = rng.integers(0, 2, 12)
            head = rng.integers(0, P4, 256)
            head[0] = (E0 + int(L * rng.exponential() + rng.normal(0, 3.47e8)) + sum(int(b) * ((P4 + 2**i) >> (i + 1)) for i, b in enumerate(bits))) % P4
            cell = int(bits[:5] @ [16, 8, 4, 2, 1])
            hot = (np.arange(256) == cell).astype(np.int64)
            out.append(dict(x=self.encrypt(scaled(x * np.repeat([K1, K2], [5, 6])[:, None], P4), -121.5, name, k, "x"), u=self.encrypt(scaled(40 * u, P4), -104.3, name, k, "u"),
                            head=self.encrypt(scaled(head, P4), -120.5, name, k, "head"), hot=self.encrypt(scaled(hot, P), -123, name, k, "hot")))
            self.truth[name, k] = x, cell
        return out

    @lru_cache(None)
    def switch(self, j, raw):
        ct = np.frombuffer(raw, dtype=np.int64).reshape(2, 6, 256)
        value = lift(intt((ct[0] + mul(ct[1], self.ok)) % PR[:, None])[:, :1])[0]
        return self.encrypt(self.g[j].astype(object) * value % Q, -110.09, "switch", j, raw)

    @lru_cache(None)
    def pick(self, mu, raw):
        w = np.frombuffer(raw, dtype=np.uint16)
        over = lambda m: np.maximum(np.abs(((m + 512) & 1023).view(np.int16) - 512) - 390, 0)
        score = np.concatenate([(over(self.first + (w + e)) ** 2).sum(1, dtype=np.int32) for e in self.second])
        for k in np.argsort(score, kind="stable")[:16]:
            w1 = ((w.astype(np.int64) + self.first[k % 512] + self.second[k // 512] + 512) % 2**14 // 1024).reshape(6, 256)
            ct = F.challenge(mu, w1)
            c = F.sample_in_ball(ct)
            a = times(c, conj(c))
            if (a[1:128] ** 2).sum() <= 1250 and abs(a[1:128]).max() <= 12 and (abs(np.fft.fft(c * TWIST)) ** 2).max() <= 392:
                return int(k), w1, ct, c, np.concatenate([[1], a[1:128], np.zeros(128, dtype=np.int64)])


TWIST = np.exp(1j * np.pi * np.arange(256) / 256)
rd = lambda x, bits: (x * 2 ** (bits + 1) + q) // (2 * q) % 2**bits
refused = lambda v: np.array([c < 32 and not 5 <= (32 * (v // P**3) // P - c) % 32 <= 25 for c in range(256)], dtype=np.int64)
score = lambda d, t: int(((32 * centred(d, 128) - t) ** 2 // (10 * t)).sum())


def turned(x, e):
    y = np.roll(x, e % 256, axis=-1)
    y[..., : e % 256] *= -1
    return -y if e % 512 >= 256 else y


class Refusal(Exception):
    pass


def need(holds, name):
    if not holds:
        raise Refusal(name)


class Party:
    """One holder. The set off names rules that a control removes. approved holds the pairs (S, msg) that the application approved."""

    def __init__(self, dealer, i, share, share1, ck):
        self.d, self.i, self.share, self.share1, self.ck = dealer, i, share, share1, ck
        self.off, self.willing, self.approved, self.sent, self.exact, self.starts = set(), True, set(), 0, False, 0

    def key(self, j):
        return self.d.pair[min(self.i, j), max(self.i, j)]

    def prf(self, j, n, label, *parts):
        return G(n, label, self.key(j), min(self.i, j), max(self.i, j), *parts)

    def pad(self, label, view, j, src, m, n):
        return sum((1 if self.i < o else -1) * uniform(m, n, label, self.key(o), min(self.i, o), max(self.i, o), view, j, src) for o in self.A if o != self.i) % m

    draw = lambda self, purpose, j, view, src=b"": coins("draw", self.ck, self.i, self.fresh, purpose, j, view, src)

    def share_of(self, ct):
        key = mul(self.share, col(self.lam, self.share)).reshape((6,) + (1,) * (ct.ndim - 3) + (256,))
        return (mul(ct[1], key) + (ct[0] if self.i == self.A[0] else 0)) % col(PR, ct[0])

    def signers(self, S):
        need(list(S) == sorted(set(S)) and 1 <= S[0] and S[-1] <= self.d.n, "form of S")
        need(len(S) >= self.d.t or "size of S" in self.off, "size of S")

    def application(self, S, msg):
        need(self.willing, "not approved")
        self.approved.add((S, msg))

    def value(self, j, bid, S, mu, to):
        return self.prf(j, 32, "approve", self.d.kid, b"" if "batch" in self.off else bid, S, mu, 0 if "receiver" in self.off else to)

    def approve(self, bid, S, A, msg):
        self.signers(S)
        need(self.i in S and self.i not in A, "role")
        self.application(S, msg)
        self.sent += 32 * len(A)
        return {i: self.value(i, bid, S, F.message_rep(self.d.pk, msg), i) for i in A}

    def p1(self, A):
        need(list(A) == sorted(set(A)) and len(A) > self.d.f and self.i in A, "C1")
        self.starts, self.step = self.starts + 1, -3  # P2, P3 and End are due at -3, -2 and -1
        self.A, self.t, self.fresh, self.tid = A, len(A), G(48, "fresh", self.ck, self.starts), G(64, "task", self.d.kid, A)
        self.bits, self.places, self.bound, self.guard = ROWS[self.t]
        weight = lambda m: reduce(lambda x, j: x * j * pow(j - self.i, -1, m) % m, (j for j in A if j != self.i), 1)
        self.lam, self.lam1 = [weight(p) for p in PRIMES], weight(q)
        self.op = self.draw("coin", 0, self.tid).bytes(48)
        self.sent += 64
        return G(64, "commit-coin", self.tid, self.i, self.op)

    def p2(self, cms):
        need(self.step == -3, "order")
        need(cms[self.i] == G(64, "commit-coin", self.tid, self.i, self.op), "C2")
        self.cms, self.step = cms, -2
        self.sent += 48
        return self.op

    def p3(self, ops):
        need(self.step == -2, "order")
        need(ops[self.i] == self.op and all(self.cms[j] == G(64, "commit-coin", self.tid, j, ops[j]) for j in self.A), "C3")
        self.name = G(48, "block", self.tid, sorted(self.cms.items()), sorted(ops.items()))
        self.bid, self.blk, self.y, self.ops, out = G(64, "batch", self.name), self.d.block(self.name), {}, {}, []
        for j, a in enumerate(self.blk):
            x = lift(intt(self.share_of(a["x"])))
            y, y2 = noisy(self.draw("y", j, self.bid), x[:5], q, 7887.62).astype(np.int64), noisy(self.draw("y-prime", j, self.bid), x[5:], q, 1315.04).astype(np.int64)
            w = (F.intt(F.mat(self.d.A, F.ntt(y))) + y2).ravel() + self.pad("pad-w", self.bid, j, b"", q, 1536)
            self.y[j], self.ops[j] = y, self.draw("opener", j, self.bid).bytes(48)
            out.append((G(64, "commit-w", self.bid, j, self.i, self.ops[j]), (rd(w % q, self.bits) + uniform(2**self.bits, 1536, "hide-w", self.bid, j, self.i, self.ops[j])) % 2**self.bits))
        self.sent += 64 + 7 * (64 + 192 * self.bits)
        self.unused, self.step = set(range(7)), -1
        return out

    def end(self, cmw, bodies):
        need(self.step == -1 or "End first" in self.off, "order")
        need(all(cmw[self.i][j] == G(64, "commit-w", self.bid, j, self.i, self.ops[j]) for j in range(7)), "C6")
        self.cmw, self.bodies, self.view0 = cmw, bodies, G(64, "view-bodies", self.bid, self.A, sorted(cmw.items()), np.array(bodies))
        self.step = max(self.step, 0)

    def r1(self, J, S, msg):
        need(self.step >= 0 or "End first" in self.off, "C8")  # End has run; a request that passes C7 and C8 abandons the open session
        self.signers(S)
        if self.i in S:
            self.application(S, msg)
        need(J and set(J) <= self.unused, "C8")
        self.unused -= set(J)
        self.J, self.mu, self.step, self.live = J, F.message_rep(self.d.pk, msg), 1, {}
        self.view = view1(self.view0, J, S, self.mu, self.off)
        key = reduce(xor, [self.prf(o, 32, "view-key", self.view, self.i) for o in self.A if o != self.i])
        akey = reduce(xor, [self.value(o, self.bid, S, self.mu, self.i) for o in S if o not in self.A], bytes(32))
        self.sent += 48 * len(J) + 32 * (self.t - 1)
        return {j: xor(self.ops[j], G(48, "view-mask", self.view, self.i, key, j, self.bid, self.A, S, self.mu, akey)) for j in J}, {o: self.prf(o, 32, "view-key", self.view, o) for o in self.A if o != self.i}

    def r2(self, ops):
        need(self.step == 1, "order")
        need(all(ops[self.i][j] == self.ops[j] and all(self.cmw[o][j] == G(64, "commit-w", self.bid, j, o, ops[o][j]) for o in self.A) for j in self.J), "C9")
        self.view, self.step, out = G(64, "view-openers", self.view, self.J, self.A, sorted((o, sorted(x.items())) for o, x in ops.items())), 2, {}
        for j in self.J:
            pick = self.d.pick(self.mu, opened(self.bid, j, self.bodies[j], ops, self.bits))
            a = self.blk[j]
            ct = (a["head"] - mul(a["u"].swapaxes(0, 1), small(conj(pick[3]))[:, None]).swapaxes(0, 1) - mul(self.d.ct_gamma.swapaxes(0, 1), small(conj(pick[4]))[:, None]).swapaxes(0, 1)) % PR[:, None]
            self.live[j] = dict(pick=pick, ct=ct, src=G(64, "ciphertext", ct))
            out[j] = int(noisy(self.draw("v", j, self.view, self.live[j]["src"]), lift(intt(self.share_of(ct))[:, :1]), 256 * P4, 2.00172)[0] + self.pad("pad-v", self.view, j, self.live[j]["src"], 256 * P4, 1)[0]) % (256 * P4)
        self.sent += 6 * len(out)
        return out

    def r3(self, vs):
        need(self.step == 2 and set(vs) == set(self.live) and all(0 <= v < P4 for v in vs.values()), "C10")
        self.view, self.step, out = G(64, "view-values", self.view, sorted(vs.items())), 3, {}
        n = self.places * self.t + ZERO
        for j, v in vs.items():
            a = self.live[j]
            delta = a["ct"].copy()
            delta[0] = (delta[0] + big(scaled(np.array([-v] + [0] * 255, dtype=object), P4))) % PR[:, None]
            hot = mul(self.blk[j]["hot"].swapaxes(0, 1), small(conj(refused(v)))[:, None]).swapaxes(0, 1)
            cts = [self.d.switch(m, np.ascontiguousarray(delta if m < 4 else hot).tobytes()) for m in range(5)]
            src, total = G(64, "lock-ciphertexts", a["src"], *[c[1] for c in cts]), 0
            for m, c in enumerate(cts):
                B = uniform(P, ceil(n / 256) * 1024, "lock", self.bid, j, a["pick"][2], m, v // P ** (3 - m) % P if m < 4 else 0).reshape(-1, 4, 256) - 384
                lines = mul(small(B), self.share_of(c)[:, None]).sum(2) % PR[:, None, None]
                total = total + mul(lines, col([P**m % p if m < 4 else 1 for p in PRIMES], lines))
            y = noisy(self.draw("lock", j, self.view, src), lift(intt(total % PR[:, None, None]).reshape(6, -1)[:, :n]), 2048, 4.250945).astype(np.int64)
            a["token"] = (self.draw("token", 0, self.view) if "fresh token" in self.off else self.draw("token", j, self.view, src)).integers(0, 128, self.places)
            at = self.A.index(self.i) * self.places
            y[at : at + self.places] += 16 * a["token"]
            out[j] = (y + self.pad("pad-lock", self.view, j, src, 2048, n) + 8) % 2048 // 16
            self.sent += ceil(7 * n / 8)
        return out

    def r4(self, j, x):
        need(self.step == 3 and j in self.live, "C11")
        a = self.live.pop(j)
        need(score(x - a["token"], self.t) <= self.bound or "token test" in self.off, "C12")
        c = a["pick"][3]
        if self.exact:
            self.sent += 3680
            return (self.y[j] + times(c, self.share1 * self.lam1 % q) + self.pad("pad-z", self.view, j, b"", q, 1280).reshape(5, 256)) % q
        ct, m = mul(self.d.ct_s1.swapaxes(0, 1), small(c)[:, None, None]).swapaxes(0, 1), q << self.guard
        src = G(64, "ciphertext", ct)
        self.sent += 160 * (23 + self.guard)
        return ((self.y[j] << self.guard) + noisy(self.draw("z", j, self.view, src), lift(intt(self.share_of(ct))), m, 2.00172).astype(np.int64) + self.pad("pad-z", self.view, j, src, m, 1280).reshape(5, 256)) % m


view1 = lambda view0, J, S, mu, off=(): G(64, "opening-view", view0, J, () if "S in view" in off else S, mu)


def opened(bid, j, body, ops, bits):
    w = (body - sum(uniform(2**bits, 1536, "hide-w", bid, j, o, x[j]) for o, x in ops.items())) % 2**bits
    return (w << (14 - bits)).astype(np.uint16).tobytes()


class Batch:
    """The coordinator's side of one batch. It holds no key."""

    def __init__(self, d, A, early=None):
        """With early, the view that the batch before has left, End is held back."""
        self.d, self.A, self.p = d, A, {i: d.parties[i] for i in A}
        cms = {i: x.p1(A) for i, x in self.p.items()}
        ops = {i: x.p2(cms) for i, x in self.p.items()}
        out = {i: x.p3(ops) for i, x in self.p.items()}
        one = self.p[A[0]]
        self.bits, self.places, self.guard, self.bid, self.name = one.bits, one.places, one.guard, one.bid, one.name
        self.bodies = [sum(o[j][1] for o in out.values()) % 2**self.bits for j in range(7)]
        self.cmw, self.view0, self.next = {i: [c for c, _ in o] for i, o in out.items()}, early, 0
        if early is None:
            self.end()
            self.view0 = one.view0

    def end(self):
        for x in self.p.values():
            x.end(self.cmw, self.bodies)

    def open(self, k, S, msg, values, told=None, between=lambda mu: None):
        """R1 and R2 on k new attempts. values[j][i] is j's approval for member i, told gives a member its signer set, and between runs after R1."""
        J, mu, told = tuple(range(self.next, self.next + k)), F.message_rep(self.d.pk, msg), told or {}
        self.next += k
        one = {i: x.r1(J, told.get(i, S), msg) for i, x in self.p.items()}
        self.ops = {}
        for i, x in self.p.items():
            key = reduce(xor, [one[o][1][i] for o in self.A if o != i])
            akey = reduce(xor, [values[o][i] for o in told.get(i, S) if o not in self.A], bytes(32))
            self.ops[i] = {j: xor(one[i][0][j], G(48, "view-mask", view1(self.view0, J, told.get(i, S), mu, x.off), i, key, j, self.bid, self.A, told.get(i, S), mu, akey)) for j in J}
        between(mu)
        two = {i: x.r2(self.ops) for i, x in self.p.items()}
        self.picks = {j: self.d.pick(mu, opened(self.bid, j, self.bodies[j], self.ops, self.bits)) for j in J}
        self.v = {j: (sum(t[j] for t in two.values()) % (256 * P4) + 128) // 256 % P4 for j in J}
        return J

    def lock(self, report=None):
        three = {i: x.r3(report or self.v) for i, x in self.p.items()}
        self.sums = {j: sum(t[j] for t in three.values()) % 128 for j in self.v}
        return {j: score(s[-ZERO:], len(self.A)) <= 800 for j, s in self.sums.items()}

    def respond(self, j, source=None):
        s = self.sums[j if source is None else source]
        parts = [x.r4(j, s[n * self.places : (n + 1) * self.places]) for n, x in enumerate(self.p.values())]
        g = 0 if self.p[self.A[0]].exact else self.guard
        z = (sum(parts) % (q << g) + (1 << g >> 1)) >> g
        k = self.picks[j][0]
        z[0] += turned(np.eye(256, dtype=np.int64)[0], k % 512)
        z[1] += turned(np.eye(256, dtype=np.int64)[0], k // 512)
        return F.centre(z)

    def finish(self, j, z, msg):
        _, w1, ct, c, _ = self.picks[j]
        h = F.high_bits(F.intt((F.mat(self.d.A, F.ntt(z)) - F.ntt(c) * F.ntt(self.d.t1 << 13)) % q)) != w1
        if h.sum() > 55 or abs(z).max() >= F.G1:
            return None
        try:
            MLDSA65PublicKey.from_public_bytes(self.d.pk).verify(F.sig_encode(ct, z, h), msg)
            return F.sig_encode(ct, z, h)
        except InvalidSignature:
            return None

    def accepted(self, j, v=None):
        return not refused(self.v[j] if v is None else v)[self.d.truth[self.name, j][1]]

    def is_response(self, j, z):
        """Whether z is the nonce of attempt j plus c s1, up to the dither. A uniform vector is not."""
        x = self.d.truth[self.name, j][0][:5]
        return bool(abs(z - times(self.picks[j][3], self.d.s[:5]) - x * (q * K1 / P4)).max() < 6 * 7887.62 * len(self.A) ** 0.5)


def sign(batch, S, msg, values=None, told=None):
    """One attempt at a time, until one signs or the batch is spent."""
    d = batch.d
    values = values if values is not None else {o: d.parties[o].approve(batch.bid, S, batch.A, msg) for o in S if o not in batch.A}
    while batch.next < 7:
        (j,) = batch.open(1, S, msg, values, told)
        seen = batch.lock()[j]
        assert seen == batch.accepted(j)
        STATS[0] += 1
        if seen:
            STATS[1] += 1
            sig = batch.finish(j, batch.respond(j), msg)
            if sig:
                STATS[2] += 1
                return sig


STATS = [0, 0, 0]


def attempt(f):
    try:
        return f()
    except Refusal as e:
        return f"refused at {e}"


def honest(n, f, t, sets, exact=False):
    """Runs one batch for each pair of a crew and a signer set, and counts bytes by role."""
    d, made, STATS[:] = Dealer(n, f, t, (n, f, t)), 0, [0, 0, 0]
    for x in d.parties.values():
        x.exact = exact
    for A, S in sets:
        b = Batch(d, A)
        while b.next < 7:
            msg = b"message %d" % made
            made += 1
            sig = sign(b, S, msg)
            assert sig is None or all((S, msg) in d.parties[i].approved for i in S)
    sent = [x.sent / STATS[2] for x in d.parties.values() if x.sent]
    print(f"   {t} of {n}, f = {f}{', exact response' if exact else ''}: {STATS[0]} attempts, {STATS[1]} passed, {STATS[2]} signatures verified;"
          f" kB sent per signature: mean {np.mean(sent) / 1e3:.1f}, least {min(sent) / 1e3:.1f}, most {max(sent) / 1e3:.1f}")
    assert STATS[2] >= STATS[1] - 2 and STATS[2] > 0
    return STATS[:2]


def setting(n, f, t, off, empty=False):
    d = Dealer(n, f, t, (n, f, t, "attack"), empty)
    for x in d.parties.values():
        x.off = {off}
    return d


def rejected(off, shift=False, empty=False):
    """The coordinator asks for the response of each attempt, on the true value or on one that is moved by half its range.
    This move takes each rejected attempt into the window. The judge reads the first attempt that the test rejects."""
    d = setting(5, 2, 3, off, empty)
    b, S = Batch(d, (1, 2, 3)), (1, 2, 3)
    while True:
        (j,) = b.open(1, S, b"m", {})
        false = (b.v[j] + P4 // 2) % P4
        b.lock({j: false} if shift else None)
        z = attempt(lambda: b.respond(j))
        if not b.accepted(j):
            assert b.accepted(j, false)
            return z if isinstance(z, str) else b.is_response(j, z)


def shared_token(off):
    """One session opens several attempts, and the sums of a passed one are returned for a rejected one."""
    d = setting(5, 2, 3, off)
    b = Batch(d, (1, 2, 3))
    J = b.open(7, (1, 2, 3), b"m", {})
    seen = b.lock()
    bad, good = next(j for j in J if not seen[j]), next(j for j in J if seen[j])
    return attempt(lambda: b.is_response(bad, b.respond(bad, good)) and not b.accepted(bad))


def reflected(off):
    """Crew 1, 2, 3 and signers 1 to 5, with 2, 3 corrupt. Party 5 never approves, and the coordinator uses party 1's own value toward 5."""
    d = setting(7, 2, 5, off)
    d.parties[5].willing = False
    S, b = (1, 2, 3, 4, 5), Batch(d, (1, 2, 3))
    values = {4: d.parties[4].approve(b.bid, S, b.A, b"m"), 5: {i: d.parties[i].value(5, b.bid, S, F.message_rep(d.pk, b"m"), i) for i in (2, 3)}}
    values[5][1] = d.parties[1].approve(b.bid, S, (5, 6, 7), b"m")[5]
    return attempt(lambda: sign(b, S, b"m", values) is not None and not d.parties[5].approved)


def split_sets(off):
    """Crew 1, 2, 3, with 3, 4 corrupt. Party 1 is told that 1, 2, 3 sign. Party 2 never approves and is told that 1, 3, 4 sign."""
    d = setting(5, 2, 3, off)
    d.parties[2].willing = False
    b = Batch(d, (1, 2, 3))
    return attempt(lambda: sign(b, (1, 2, 3), b"m", {4: d.parties[4].approve(b.bid, (1, 3, 4), b.A, b"m")}, {2: (1, 3, 4)}) is not None
                   and not d.parties[2].approved and d.parties[1].approved == {((1, 2, 3), b"m")})


def few_signers(off):
    """Crew 1, 2, 3, with 3, 4 corrupt. No honest party approves, and the request names only 3 and 4."""
    d = setting(5, 2, 3, off)
    d.parties[1].willing = d.parties[2].willing = False
    d.parties[3].off, d.parties[4].off = {"size of S"}, {"size of S"}
    return attempt(lambda: sign(Batch(d, (1, 2, 3)), (3, 4), b"m") is not None and not d.parties[1].approved | d.parties[2].approved)


def next_batch(off):
    """Crew 1, 2, 3 and signers 3 to 7, with 3 corrupt. Signers 4 to 7 approve for one batch, and then no honest application
    approves again. The coordinator uses their values on the next batch."""
    d, S = setting(7, 2, 5, off), (3, 4, 5, 6, 7)
    bid = Batch(d, (1, 2, 3)).bid
    values = {o: d.parties[o].approve(bid, S, (1, 2, 3), b"m") for o in (4, 5, 6, 7)}
    for i in (1, 2, 4, 5, 6, 7):
        d.parties[i].willing = False
    return attempt(lambda: sign(Batch(d, (1, 2, 3)), S, b"m", values) is not None)


def early(off):
    """Crew 1, 2, 3, with 2, 3 corrupt. R1 comes before End. With the openers of party 1 in hand, party 3 moves its share
    of each nonce until the challenge begins with four zero bits."""
    d, A = setting(5, 2, 3, off), (1, 2, 3)
    b = Batch(d, A, Batch(d, A).view0)

    def steer(mu):
        for j in range(7):
            for n in count():
                move = coins("move", j, n).integers(-1, 2, (5, 256))
                body = (b.bodies[j] + rd(F.intt(F.mat(d.A, F.ntt(move % q))).ravel(), b.bits)) % 2**b.bits
                pick = d.pick(mu, opened(b.bid, j, body, b.ops, b.bits))
                if pick and pick[2][0] < 16:
                    break
            b.bodies[j], b.p[3].y[j] = body, (b.p[3].y[j] + move) % q
        b.end()

    def run():
        J = b.open(7, A, b"m", {}, between=steer)
        taken = [b.p[1].live[j]["pick"][2] for j in J]
        signed = [b.finish(j, b.respond(j), b"m") for j, seen in b.lock().items() if seen]
        return all(x[0] < 16 for x in taken) and any(signed)

    return attempt(run)


def out_of_order():
    """P2, P3 and End are asked a second time, and R1 is asked after P1, P2 and P3 of a new batch."""
    d, A = setting(5, 2, 3, None), (1, 2, 3)
    b = Batch(d, A)
    again = [attempt(f) for f in (lambda: b.p[1].p2(b.p[1].cms), lambda: b.p[1].p3({i: x.op for i, x in b.p.items()}), b.end)]
    ask = lambda: attempt(lambda: b.p[1].r1((0,), A, b"m"))
    cms = {i: x.p1(A) for i, x in b.p.items()}
    soon = [ask()]
    ops = {i: x.p2(cms) for i, x in b.p.items()}
    soon += [ask()]
    b.p[1].p3(ops)
    return again, soon + [ask()]


if __name__ == "__main__":
    a, b = coins("test").integers(-9, 9, (2, 256))
    assert (centred(lift(intt(mul(small(a), small(b)))), Q) == times(a, b)).all()
    print("1. Honest runs")
    S = tuple(range(1, 18))
    counts = [honest(25, 8, 17, [(tuple(sorted((s + k) % 17 + 1 for k in range(9))), S) for s in (0, 9, 1, 10)]),
              honest(25, 12, 13, [((1,) + tuple(range(14, 26)), tuple(range(1, 14)))]),
              honest(5, 2, 3, [((1, 2, 3), (1, 2, 3)), ((3, 4, 5), (3, 4, 5))] * 4),
              honest(5, 2, 3, [((1, 2, 3), (1, 2, 3)), ((2, 4, 5), (1, 2, 3))] * 3, exact=True)]
    tries, passes = np.sum(counts, 0)
    print(f"   in all {passes} of {tries} attempts passed, beside a design rate of 0.505")
    assert abs(passes - 0.505 * tries) < 3 * (tries / 4) ** 0.5
    rng, n = coins("rate"), 400000
    bits, theta = rng.integers(0, 2, (n, 12)), rng.normal(-0.0513**2 / 2, 0.0513, n)
    v = (E0 + (L * (rng.exponential(size=n) + theta) + rng.normal(0, 3.47e8, n)).astype(np.int64) + bits @ [(P4 + 2**i) >> (i + 1) for i in range(12)]) % P4
    gap = (32 * (v // P**3) // P - bits[:, :5] @ [16, 8, 4, 2, 1]) % 32
    print(f"   the stand-in's test in the clear passes {np.mean((5 <= gap) & (gap <= 25)):.3f} of {n} draws")
    assert abs(np.mean((5 <= gap) & (gap <= 25)) - 0.505) < 0.004
    print("2. Attacks: with the rule; with the rule removed (True means that the attack works)")
    for name, run, rule in (("the response of a rejected attempt", rejected, "token test"),
                            ("the same after a false value that moves the window", lambda off: rejected(off, True), "token test"),
                            ("one token for all attempts of a session", shared_token, "fresh token"),
                            ("an approval with no receiver is reflected", reflected, "receiver"),
                            ("members of a crew are told different signer sets", split_sets, "S in view"),
                            ("a request names too few signers", few_signers, "size of S"),
                            ("an approval with no batch serves the next one", next_batch, "batch"),
                            ("R1 runs before End, and a member steers all seven challenges", early, "End first")):
        kept, dropped = run(None), run(rule)
        print(f"   {name}: {kept}; {dropped}")
        assert kept is not True and dropped is True
    empty = rejected(None, False, True)
    print(f"3. The lock still fails open: with empty secrets the response of a rejected attempt opens: {empty}")
    assert empty is True
    d, S = setting(7, 2, 5, None), (1, 2, 3, 4, 5)
    b = Batch(d, (1, 2, 3))
    values = {o: d.parties[o].approve(b.bid, S, b.A, b"m") for o in (4, 5)}
    one, two = sign(b, S, b"m", values), sign(b, S, b"m", values)
    try:
        MLDSA65PublicKey.from_public_bytes(d.pk).verify(one, b"x")
        changed = True
    except InvalidSignature:
        changed = False
    b = Batch(d, (1, 2, 3))
    false = {o: d.parties[o].approve(b.bid, S, b.A, b"m") for o in (4, 5)}
    false[5][1] = bytes(32)
    spoiled = attempt(lambda: sign(b, S, b"m", false))
    print(f"4. One approval, one batch, two different signatures: {one != two}; a changed message verifies: {changed}; a false approval value: {spoiled}")
    assert one and two and one != two and not changed and spoiled == "refused at C9"
    again, soon = out_of_order()
    assert again == ["refused at order"] * 3 and soon == ["refused at C8"] * 3
    print("5. P2, P3 and End a second time: refused at order; R1 after P1, P2 and P3 of a new batch: refused at C8")
