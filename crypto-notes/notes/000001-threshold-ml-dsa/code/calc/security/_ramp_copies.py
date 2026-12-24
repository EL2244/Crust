"""Rime on a ramp with bound sessions at 7 of 10, as processes that can be copied: the key, sessions and key generation.

The steps are those of specs/rime-wider.md, sections 4 to 7, with rules 1 to 4 of proofs/resets-glaze.md, section 3.1, on all 210 holder sets,
with SHAKE256 for each label and the ring of ML-DSA-65. Pieces, noises and nonces are rounded normals on hashed seeds. An accept bit is a coin
of the table's pass rate on token and label, a pick takes the high bits with no steering, and the key check runs in floats at the complex roots.
Approvals, and caps of a host on sessions and runs, are not modelled: a copy reveals on the message that it is given.
Identity signatures and ML-KEM are ideal tables. The one-time signatures of proofs/resets-lift-ramp.md, section 7, have no tags and no tweak here.
"""
import hashlib
from functools import lru_cache
from itertools import combinations

import numpy as np

from _mldsa65 import Q, apply, challenge, expand_a, high, message_hash, mul, pack, power2round

T, N, G, K, BITS, V, PASS = 7, 10, 4, 6, 10, 66.5e6, 0.7794
PIECE, NOISE, BETA, B, V0 = (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813), 207 / 5000, 2 * 1183**2
HOLD, TRIO, GRID = list(combinations(range(N), G)), list(combinations(range(N), 3)), pow(1024, -1, Q)
flat = lambda x: b"".join(map(flat, x)) if isinstance(x, (list, tuple)) else x if isinstance(x, bytes) else x.tobytes() if isinstance(x, np.ndarray) else repr(x).encode() + b"|"
H = lambda label, parts, size=64: hashlib.shake_256(label.encode() + b"/" + flat(parts)).digest(size)
xor = lambda a, b: (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(len(a), "little")
normal = lambda key, var: np.rint(np.random.default_rng(list(key)).standard_normal((11, 256)) * np.sqrt(np.repeat(var, [5, 6]))[:, None]).astype(np.int64)
uniform = lambda key, shape, m: np.random.default_rng(list(key)).integers(0, m, shape)
piece = lru_cache(600)(lambda seed, salt, m: normal(H("piece", [seed, salt, m], 32), PIECE))
image = lambda A, x: (apply(A, x[:5]) + x[5:]) % Q
group_key = lambda seeds, X: H("group-key", [sorted(X), [seeds[m] for m, U in enumerate(HOLD) if set(X) <= set(U)]], 32)
noise = lambda seeds, salt, m: normal(H("noise", [group_key(seeds, TRIO[m]), salt, m], 32), NOISE)
pair = lambda seeds, i, j: group_key(seeds, (i, j))
gate = lambda k, ssid, j, i: H("gate", [k, ssid, j, i], 32)
cover = lambda ssid, l, j, g: H("cover", [ssid, l, j, g], 48)
pad = lambda gid, j, sd, k: uniform(H("commit-pad", [gid, j, sd, k], 32), (6, 256), 1 << BITS)
mask = lambda key, lb, k: uniform(H("mask", [key, lb, k], 32), (5, 256), Q)


class Refused(Exception):
    """A step refuses. The argument names the test."""


def need(ok, test):
    if not ok:
        raise Refused(test)


# The key check. An item is a piece (places 0 to 209) or the noise of a triple (210 to 329), and a rest is a weighed sum of items.
def weights(i):
    """One row for each signer set that holds i: the weights of all items in the rest of i."""
    beta = lambda X, S: BETA[len(set(X) & set(S)) - 1] / 2**20
    rows = []
    for S in (S for S in combinations(range(N), T) if i in S):
        held = [1 / len(set(U) & set(S)) - sum(beta(X, S) for X in combinations(U, 3) if i in X) if i in U else 0 for U in HOLD]
        rows.append(held + [-beta(X, S) if i in X else 0 for X in TRIO])
    return np.array(rows)


W, ROOM, TWIST = [weights(i) for i in range(N)], 32 * B**2 * (V - V0), np.exp(1j * np.pi * np.arange(256) / 256)
SCALE = np.sqrt(np.repeat([1, 32], [5, 6]))[:, None] / 1024


def roots(x):
    """Values in grid steps, of shape (..., 11, 256), at one root of each conjugate pair: (..., 128, 22) real numbers, weighed as in wt."""
    f = np.fft.ifft(x * SCALE * TWIST)[..., :128] * 256
    return np.moveaxis(np.stack([f.real, f.imag], -1), -2, -3).reshape(x.shape[:-2] + (128, 22))


def items(seeds, salt, i, meets=range(N)):
    """The places and values of the items of party i, as far as their sets meet the parties in meets."""
    at = [m for m, U in enumerate(HOLD + TRIO) if i in U and set(U) & set(meets)]
    return at, np.array([piece(seeds[m], salt, m) if m < len(HOLD) else noise(seeds, salt, m - len(HOLD)) for m in at])


def key_check(seeds, salt, i):
    """KeyCheck on all rests of i. With E the weighed squares at the roots, a_0 is their mean and 2 (a_1^2 + .. + a_127^2) their variance."""
    at, x = items(seeds, salt, i)
    E = (roots((W[i][:, at] @ x.reshape(len(at), -1)).reshape(-1, 11, 256))**2).sum(2)
    return bool((49 * E.mean(1) + 50 * E.std(1) <= ROOM).all())


# A one-time signature (Winternitz, 32-byte chains, w = 16) on a digest of 48 bytes. The handle is the digest of its public key.
def digits(ssid):
    d = [x for b in H("once", [ssid], 48) for x in (b >> 4, b & 15)]
    c = sum(15 - x for x in d)
    return d + [c >> 8, c >> 4 & 15, c & 15]


def chain(x, n, a, b):
    for s in range(a, b):
        x = H("chain", [n, s, x], 32)
    return x


once_sign = lambda v, ssid: [chain(H("once-key", [v, n], 32), n, 0, d) for n, d in enumerate(digits(ssid))]
once_handle = lambda ends: H("handle", ends, 48)
once_public = lambda v: once_handle([chain(H("once-key", [v, n], 32), n, 0, 15) for n in range(99)])
once_check = lambda hd, ssid, sig: once_handle([chain(x, n, d, 15) for n, (x, d) in enumerate(zip(sig, digits(ssid)))]) == hd


class Group:
    def __init__(self, rng):
        self.seeds, self.salt, self.rho = [rng.bytes(32) for _ in HOLD], rng.bytes(64), rng.bytes(32)
        self.A, self.p = expand_a(self.rho), [piece(s, self.salt, m) for m, s in enumerate(self.seeds)]
        total = sum(self.p)
        self.s, self.phi = total >> 10, total & 1023
        self.pk = self.rho + pack(power2round(image(self.A, self.s))[0], 10)
        self.gid = H("group", [self.pk, self.phi, self.salt])

    def store(self, i):
        return {m: s for m, s in enumerate(self.seeds) if i in HOLD[m]}


def share(grp, seeds, i, S):
    return sum(piece(s, grp.salt, m)[:5] % Q * pow(len(set(HOLD[m]) & set(S)), -1, Q) % Q for m, s in seeds.items() if i in HOLD[m]) % Q * GRID % Q


def picks(grp, S, mu, ssid, sds, total):
    out = []
    for k in range(K):
        x = (total[k] - sum(pad(grp.gid, j, sds[j], k) for j in S)) % (1 << BITS)
        out.append(challenge(mu, high(((2 * x + T) * Q >> (BITS + 1)) % Q)))
    return H("label", [ssid, [ct for ct, _ in out]]), [c for _, c in out]


class Signer:
    """One process. Each step uses up the state of the step before it."""

    def __init__(self, grp, i, once, test=True):
        self.g, self.i, self.once, self.test, self.seeds, self.at = grp, i, once, test, grp.store(i), 0

    def step(self, n):
        need(self.at == n, "(V8)")
        self.at = n + 1

    def key(self, j):
        return pair(self.seeds, self.i, j)

    def offer(self, name, fresh):
        self.step(0)
        out = H("offer", [self.g.gid, self.i, H("own-key", [self.i, list(self.seeds.values())], 32), name, fresh], 112)
        self.v, self.hd = out[:64], once_public(out[:64]) if self.once else out[64:]
        return self.hd

    def commit(self, S, hds, fresh):
        self.step(1)
        need(hds[self.i] == self.hd, "(V12)")
        self.S, self.hds, self.tk = S, hds, H("token", [self.g.gid, self.i, self.v, S, [hds[j] for j in S], fresh])
        self.sd = H("seed", [self.tk], 48)
        self.y = [normal(H("nonce", [self.tk, k], 32), (32 * V, V)) for k in range(K)]
        w = [image(self.g.A, y) for y in self.y]
        self.cm = H("commit", [self.g.gid, self.i, self.sd])
        return self.cm, np.array([((x + (x >> 10) >> (23 - BITS)) + pad(self.g.gid, self.i, self.sd, k)) % (1 << BITS) for k, x in enumerate(w)])

    def reveal(self, cms, total, msg):
        self.step(2)
        need(cms[self.i] == self.cm, "(V9)")
        self.cms, self.total, self.mu = cms, total, message_hash(self.g.pk, msg)
        self.ssid = session(self.g, self.mu, self.S, cms, total, self.hds)
        sd = self.sd
        for l in self.S:
            sd = xor(sd, cover(self.ssid, l, self.i, gate(self.key(l), self.ssid, l, self.i))) if l != self.i else sd
        sig, self.v = once_sign(self.v, self.ssid) if self.once else None, None
        return sd, {l: gate(self.key(l), self.ssid, self.i, l) for l in self.S if l != self.i}, sig

    def flag(self, sds, total, sigs):
        self.step(3)
        for l in self.S:
            total = xor(total, gate(self.key(l), self.ssid, l, self.i)) if l != self.i else total
        need(not any(total) or not self.test, "(V13)")
        need(not self.once or all(once_check(self.hds[l], self.ssid, sigs[l]) for l in self.S if l != self.i), "the one-time signatures")
        need(all(H("commit", [self.g.gid, j, sds[j]]) == self.cms[j] for j in self.S), "(V10)")
        self.lb, self.c = picks(self.g, self.S, self.mu, self.ssid, sds, self.total)
        self.b = [int.from_bytes(H("coin", [self.tk, self.lb, k], 8), "little") < PASS * 2**64 for k in range(K)]
        return self.b

    def respond(self, ks):
        self.step(4)
        need(1 <= len(ks) <= 2 and all(0 <= k < K and self.b[k] for k in ks), "(V11)")
        x, out = share(self.g, self.seeds, self.i, self.S), {}
        for k in ks:
            z = self.y[k][:5] + mul(self.c[k], x)
            for j in self.S:
                z = z + (0 if j == self.i else (1 if j > self.i else -1) * mask(self.key(j), self.lb, k))
            out[k] = z % Q
        return out


session = lambda grp, mu, S, cms, total, hds: H("session", [grp.gid, mu, S, [cms[j] for j in S], total, [hds[j] for j in S]])


# Key generation, rounds 1 to 8 of the specification with rule 4.
class World:
    """Ideal signatures and encapsulations: only the holder of an identity key signs, and only the two ends read a shared key."""

    def __init__(self, rng):
        self.seed, self.ss, self.did = [rng.bytes(64) for _ in range(N)], {}, rng.bytes(64)
        self.identity = [H("sub-seed", [seed, "identity"], 32) for seed in self.seed]

    def sign(self, key, view, r, j, body):
        return body, H("sig", [key, H("entry", [self.did, view, r, j, body])], 32)

    def good(self, view, r, entries):
        return len(entries) == N and all(self.sign(self.identity[j], view, r, j, e[0]) == e for j, e in enumerate(entries))


values = lambda op: (np.frombuffer(op[:11 * 256 * 8], np.int64).reshape(11, 256), np.frombuffer(op[11 * 256 * 8:-32], np.int64).reshape(6, 256))


def padded(w, view, j, op):
    """The entry of round 5: a digest of the seed that ends op, and the two values under its pad."""
    return H("contribution", [w.did, view, j, op[-32:]]) + xor(op[:-32], H("contribution-pad", [w.did, view, j, op[-32:]], len(op) - 32))


def unpad(w, view, fifth, seventh):
    need(all(H("contribution", [w.did, view, j, e[0]]) == b[:64] for j, (b, e) in enumerate(zip(fifth, seventh))), "(V5)")
    return [xor(b[64:], H("contribution-pad", [w.did, view, j, e[0]], len(b) - 64)) + e[0] for j, (b, e) in enumerate(zip(fifth, seventh))]


def sums(rho, ops):
    """The fraction and the whole of t, which the record publishes."""
    phi = sum(values(o)[0] for o in ops) % 1024
    return phi, (sum(values(o)[1] for o in ops) - image(expand_a(rho), phi * GRID % Q)) % Q


def record(w, views, rho, salt, ops):
    phi, t = sums(rho, ops)
    pk = rho + pack(power2round(t)[0], 10)
    return pk, H("key-identifier", [w.did, views[1], rho, H("group", [pk, t, phi, salt, [H("opening", [o]) for o in ops]])])


class Run:
    def __init__(self, w, i, fresh):
        self.w, self.i, self.run, self.views, self.r = w, i, H("run", [w.seed[i], w.did, fresh]), [w.did], 0

    def draw(self, name, x):
        return H("draw", [self.run, name, x], 32)

    def take(self, entries):
        """Takes the entries of the round before, and sends the next entry."""
        w, i, r = self.w, self.i, self.r + 1
        self.r = -9
        if r > 1:
            need(len(entries) == N and w.good(self.views[-1], r - 1, entries) and entries[i][0] == self.body, "(V2)")
            self.views = self.views + [H("view", [self.views[-1], r - 1, entries])]
        view, body = self.views[-1], b""
        if r == 1:
            self.dealt = {m: self.draw("seed", m) for m, U in enumerate(HOLD) if U[0] == i}
            self.cts = [H("ct", [j, self.draw("kem-coins", j)], 32) for j in range(N)]
            w.ss.update({(j, c): H("ss", [j, self.draw("kem-coins", j)], 32) for j, c in enumerate(self.cts)})
            body = H("coin-commitment", [w.did, i, self.cts, self.draw("coin", 0)]) + flat(self.cts)
        if r == 2:
            self.first = [e[0] for e in entries]
            ss = lambda a, b: w.ss[b, self.first[a][64 + 32 * b:96 + 32 * b]]
            self.k = {j: H("pair", [w.did, view, min(i, j), max(i, j), ss(min(i, j), max(i, j)), ss(max(i, j), min(i, j))], 32) for j in range(N) if j != i}
            body = flat([xor(seed, H("seal", [self.k[l], m], 32)) for m, seed in self.dealt.items() for l in HOLD[m][1:]])
        if r == 3:
            self.seeds, at = {}, [0] * N
            for m, U in enumerate(HOLD):
                if i in U:
                    a = at[U[0]] + 32 * (U.index(i) - 1)
                    self.seeds[m] = self.dealt[m] if U[0] == i else xor(entries[U[0]][0][a:a + 32], H("seal", [self.k[U[0]], m], 32))
                at[U[0]] += 96
            body = flat([H("seed-digest", [w.did, self.views[1], m, s]) for m, s in self.seeds.items()])
        if r == 4:
            listed = [dict(zip([m for m, U in enumerate(HOLD) if j in U], [e[0][a:a + 64] for a in range(0, len(e[0]), 64)])) for j, e in enumerate(entries)]
            need(all(listed[j][m] == listed[i][m] for m in self.seeds for j in HOLD[m]), "(V3)")
            body = self.draw("coin", 0)
        if r == 5:
            need(all(H("coin-commitment", [w.did, j, self.first[j][64:], e[0]]) == self.first[j][:64] for j, e in enumerate(entries)), "(V4)")
            out = H("salt", [w.did, self.views[1], [e[0] for e in entries]], 96)
            self.salt, self.rho = out[:64], out[64:]
            sigma = sum((piece(s, self.salt, m) for m, s in self.seeds.items() if HOLD[m][0] == i), np.zeros((11, 256), np.int64))
            frac, img = sigma % 1024, image(expand_a(self.rho), sigma % Q * GRID % Q)
            for j, k in self.k.items():
                mk, sign = H("keygen-mask", [k, self.salt]), 1 if i < j else -1
                frac, img = (frac + sign * uniform(mk[:32], (11, 256), 1024)) % 1024, (img + sign * uniform(mk[32:], (6, 256), Q)) % Q
            self.op = flat([frac, img, self.draw("commit-fresh", view)])
            body = padded(w, view, i, self.op)
        if r == 6:
            self.coms = [e[0] for e in entries]
        if r == 7:
            body = self.op[-32:]
        if r == 8:
            self.pk, view = record(w, self.views, self.rho, self.salt, unpad(w, self.views[4], self.coms, entries))
            need(key_check(self.seeds, self.salt, i), "(V7)")
        self.r, self.body = r, body
        return w.sign(w.identity[i], view, r, i, body)


def public(w, log):
    """What anyone forms from the entries of a run: the views, rho, the salt and the openings."""
    views = [w.did]
    for r in range(1, 8):
        views.append(H("view", [views[-1], r, log[r]]))
    out = H("salt", [w.did, views[1], [e[0] for e in log[4]]], 96)
    return views, out[64:], out[:64], unpad(w, views[4], [e[0] for e in log[5]], log[7])
