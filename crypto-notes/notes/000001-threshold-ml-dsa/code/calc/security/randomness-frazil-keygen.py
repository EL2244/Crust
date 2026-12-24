"""Frazil's key generation under a salt that repeats (security/randomness-seeds.md, specs/frazil.md section 3), played on messages.

Run:  python3 randomness-frazil-keygen.py   (about three minutes)

A recorded key generation is resumed at one honest holder: a new process on its stored keys and its old 64 bytes, which takes the recorded request.
The coordinator and f cheaters hand it eight times the true cubes in the first resumption and another rho in each, and solve for s1.
Real: the sizes, both moduli, salts, names, Join, the chain of digests, panels, pieces, terms, pads, trits and steps 1, 2 and 6.
Ideal: a name gives each drawn value a polynomial of degree f, where the specification sums pieces of seeds. Rho is a hash of six opened residues.
Left out: the key test (steps 3 to 5), whose tests read replies only, so that recorded replies pass them, and the check, which comes after t has opened.
The judge holds the public key alone: the vector that was found must sign a new message for the verifier of the package cryptography.
"""
import functools
import hashlib
import sys
from itertools import product
from math import comb

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from numba import njit

import _mldsa65 as M

np.seterr(over="ignore")      # mul wraps on purpose
Q = M.Q
P, ROOT, SCALE = 60392640 * Q + 1, 112470112651307, 142677775827555
H = lambda *parts: hashlib.shake_256(b"".join(len(p).to_bytes(4, "little") + p for p in parts))
num = lambda *x: b"".join(int(v).to_bytes(2, "little") for v in x)
below = lambda stream, count, m: (np.frombuffer(stream.digest(8 * count), dtype=np.uint64) % np.uint64(m)).astype(np.int64)


def mul(a, b, m):
    """a b modulo m < 2^50. The quotient in floating point is off by one at most, and the rest is exact modulo 2^64."""
    a, b = np.asarray(a, dtype=np.int64), np.asarray(b, dtype=np.int64)
    return (a * b - (a.astype(np.float64) * b / m).astype(np.int64) * m) % m


def power(a, e):
    out = np.ones_like(a)
    for bit in bin(e)[2:]:
        out = mul(out, out, P)
        if bit == "1": out = mul(out, a, P)
    return out


@functools.cache
def roots(cubes):
    """1/c for c = y^ROOT, and whether each y is a nonzero cube."""
    y = np.frombuffer(cubes, dtype=np.int64); c = power(y, ROOT)
    return power(c, P - 2), bool((y != 0).all() and (mul(mul(c, c, P), c, P) == y).all())


trit = lambda a, a2, inv: mul((mul(a, inv, P) - mul(a2, mul(inv, inv, P), P)) % P, pow(SCALE, -1, P), P)
expand = functools.cache(M.expand_a)


class SetUp:
    """Pair keys, and the points of drawn values. A holder's store reaches its own keys and points only."""

    def __init__(self, n, f):
        self.n, self.f, self.secret = n, f, H(b"set-up", num(n, f)).digest(32)
        arc = lambda k, c: [(k + i) % n for i in range(c)]
        cut = lambda size, c: [(arc(k, c), slice(size * k // n, size * (k + 1) // n)) for k in range(n)]
        # For each round the modulus and the places, each a panel and the lanes that it sends.
        self.rounds = {1: (P, cut(5632, 2 * f + 1)), 2: (P, cut(5632, 2 * f + 1)), 3: (P, cut(2816, f + 1)), 14: (P, [(arc(0, f + 1), slice(0, 6))]), 15: (Q, cut(1536, f + 1))}

    @functools.cache
    def point(self, j, rid, label, count, m):
        rows = below(H(self.secret, rid, label, num(m == Q)), count * (self.f + 1), m).reshape(-1, count)
        if label == b"r":      # one integer under both moduli, in the range of a sum of pieces of 26 bits over all sets
            rows[0] = below(H(self.secret, rid, b"value of r"), count, comb(self.n, self.f) << 26) % m
        out = rows[-1]
        for row in rows[-2::-1]: out = (mul(out, j + 1, m) + row) % m
        return out

    def store(self, j):
        pair = {l: H(self.secret, b"pair", num(min(j, l), max(j, l))).digest(32) for l in range(self.n) if l != j}
        return j, pair, functools.partial(self.point, j)


class Stop(Exception):
    pass


class Holder:
    """One process. Pads read the newest digest, or only the name and the round if the rule on the view is dropped."""

    def __init__(self, shape, store, fresh, view=True):
        (self.n, self.rounds), (self.j, self.pair, self.drawn), self.view = shape, store, view
        self.salt = H(b"salt", fresh, num(self.j)).digest(64)

    def mac(self, a, b): return int.from_bytes(H(self.pair[a + b - self.j], b"join", self.rid, num(a, b)).digest(32), "little")

    def join(self, request):
        if request[self.j] != self.salt: raise Stop("the request")
        self.rid = self.g = H(b"name", *request).digest(64)
        return {v: self.mac(self.j, v) for v in self.pair}

    def joined(self, reply):
        if reply != functools.reduce(int.__xor__, (self.mac(v, self.j) for v in self.pair)): raise Stop("Join")
        self.a = self.drawn(self.rid, b"a", 5632, P)

    def form(self, r):
        """Its point of the form of round r, less the mask of a kept place."""
        if r == 1: return (mul(self.a, self.a, P) - self.drawn(self.rid, b"mask", 5632, P)) % P
        if r == 2: return mul(self.a, self.a2, P)
        if r == 3: return (self.s + self.drawn(self.rid, b"r", 2816, P)) % P
        if r == 14: return self.drawn(self.rid, b"rho", 6, P)
        return (M.apply(expand(self.rho), self.sq[:1280].reshape(5, 256)).reshape(-1) + self.sq[1280:]) % Q

    def pad(self, l, r, k, count):
        return below(H(self.pair[l], b"pad", num(r, k), self.g if self.view else self.rid), count, self.rounds[r][0]) * (1 if self.j < l else -1)

    def send(self, r, only=None):
        """The message of round r, by place. The parts that nobody reads need not be formed, and only names the others."""
        (m, places), form, out = self.rounds[r], self.form(r), {}
        for k, (panel, lanes) in enumerate(places):
            if self.j in panel and (only is None or k in only):
                weight = M.lagrange([x + 1 for x in panel], 0, m)[panel.index(self.j)]
                out[k] = (mul(form[lanes], weight, m) + sum(self.pad(l, r, k, lanes.stop - lanes.start) for l in panel if l != self.j)) % m
        return out

    def take(self, r, reply):
        self.g = H(b"chain", num(r), self.g, reply.tobytes()).digest(64)
        if r == 1: self.a2 = (self.drawn(self.rid, b"mask", 5632, P) + reply) % P
        if r == 2:
            inv, cubes = roots(reply.tobytes())
            if not cubes: raise Stop("the cubes")
            t = trit(self.a, self.a2, inv); self.s = (3 * t[:2816] + t[2816:]) % P
        if r == 3: self.sq = (np.where(reply >= P - 4, reply - P, reply) - self.drawn(self.rid, b"r", 2816, Q)) % Q
        if r == 14: self.rho = H(b"rho", reply.tobytes()).digest(32)


@functools.cache
def generate(n, f, view):
    """An honest run. Gives the set-up, the bytes of the holders, the record and the public key."""
    su, fresh = SetUp(n, f), [H(b"bytes", num(n, f, j)).digest(64) for j in range(n)]
    holders = [Holder((n, su.rounds), su.store(j), fresh[j], view) for j in range(n)]
    request = [h.salt for h in holders]; macs = [h.join(request) for h in holders]
    joins = [functools.reduce(int.__xor__, (macs[j][v] for j in range(n) if j != v)) for v in range(n)]
    [h.joined(x) for h, x in zip(holders, joins)]
    sent, replies = {}, {}
    for r, (m, places) in su.rounds.items():
        sent[r] = [h.send(r) for h in holders]
        replies[r] = np.concatenate([sum(sent[r][j][k] for j in panel) % m for k, (panel, _) in enumerate(places)])
        [h.take(r, replies[r]) for h in holders]
    pk = holders[0].rho + M.pack(M.power2round(replies[15])[0], 10)
    return su, fresh, (request, joins, sent, replies), pk


def rows(rho, lanes):
    """Rows of the matrix of rho over the integers modulo q."""
    a, c = M.intt(expand(rho)), np.arange(256)
    return np.array([np.concatenate([a[i // 256, l][(i - c) % 256] * np.where(c <= i % 256, 1, -1) for l in range(5)]) for i in lanes]).reshape(-1, 1280) % Q


@njit
def solve(m, n):
    """The solutions modulo q of the first independent rows, for the right sides from column n on. Empty if the rank is short."""
    for c in range(n):
        at = c
        while at < len(m) and m[at, c] == 0: at += 1
        if at == len(m): return np.zeros((0, 0), dtype=np.int64)
        top = m[at].copy(); m[at] = m[c]
        inv, base, e = 1, top[c], Q - 2
        while e:
            if e & 1: inv = inv * base % Q
            base = base * base % Q; e >>= 1
        top = top * inv % Q; m[c] = top
        for i in range(c + 1, len(m)):
            x = Q - m[i, c]
            if x != Q:
                for k in range(c, m.shape[1]): m[i, k] = (m[i, k] + x * top[k]) % Q
    x = np.zeros((m.shape[1] - n, n), dtype=np.int64)
    for i in range(len(x)):
        for r in range(n - 1, -1, -1): x[i, r] = (m[r, n + i] - (m[r, r + 1:n] * x[i, r + 1:] % Q).sum()) % Q
    return x


def candidate(found, guesses):
    """s1 from the equations. If up to so many are missing, it tries all values in [-4, 4] for the first coefficients and keeps the shortest vector."""
    missing = max(0, 1280 - len(found))
    if missing > guesses: return None
    m = np.zeros((len(found) + missing, 1281 + missing), dtype=np.int64); m[:len(found), :1281] = found
    for i in range(missing): m[len(found) + i, [i, 1281 + i]] = 1
    x = solve(m, 1280)
    return min((M.centre(x[0] + np.array(g, dtype=np.int64) @ x[1:]) for g in product(range(-4, 5), repeat=missing)), key=lambda v: np.abs(v).max()) if len(x) else None


def attack(shape, f, record, cheaters, hit, resume, view, cubes, most):
    """The coordinator and the cheaters. They hold the record and the cheaters' stores and bytes, and resume() starts a process of the hit holder.
    Yields, after each resumption, the equations on s1 so far."""
    request, joins, sent, replies = record
    rounds, known = shape[1], [h[0][0] for h in cheaters]
    rho = H(b"rho", replies[14].tobytes()).digest(32)
    held = [k for k, (panel, _) in enumerate(rounds[3][1]) if hit in panel]
    places = [k for k in held if set(rounds[3][1][k][0]) <= set(known + [hit])] or held      # filled panels, or else all that hold the copy

    def run(process, view_of):
        process.join([process.salt if j == process.j else x for j, x in enumerate(request)])      # the request takes the salt that the process has sent
        process.joined(joins[process.j]); out = {}
        for r in rounds:
            if r in (3, 15):
                out[r] = process.send(r, places) if process.j == hit else (process.form(r), {k: process.pad(hit, r, k, x.stop - x.start) for k, (_, x) in enumerate(rounds[r][1]) if k in places})
            process.take(r, view_of[r])
        return out

    true = [run(Holder(shape, *c, view), replies) for c in cheaters]
    omega = pow(31, (P - 1) // 3, P); units = np.array([1, omega, omega * omega % P])
    value = trit(units, mul(units, units, P), 1)
    moved = (trit(units, mul(units, units, P), pow(pow(8, ROOT, P), -1, P)) - value) % P      # a cube times 8 moves the root by the root of 8
    table = {int(3 * moved[x] + moved[y]) % P: int(M.centre(3 * value[x] + value[y], P)) for x in range(3) for y in range(3)}
    found = []
    for again in range(most):
        false = dict(replies); false[14] = (replies[14] + again + 1) % P
        if cubes and again == 0: false[2] = mul(replies[2], 8, P)
        copy, own = run(resume(), false), [run(Holder(shape, *c, view), false) for c in cheaters]

        def change(r, k):
            """The change of the value at place k: the change of the copy's message, less its pads with cheaters, beside the changes of f points."""
            m, (panel, lanes) = rounds[r][0], rounds[r][1][k]
            d = copy[r][k] - sent[r][hit][k] + sum(x[r][1][k] - y[r][1][k] for j, x, y in zip(known, own, true) if j in panel)
            d = mul(d % m, pow(M.lagrange([x + 1 for x in panel], 0, m)[panel.index(hit)], -1, m), m)
            w = M.lagrange([x + 1 for x in [hit] + known], 0, m)
            return (mul(d, w[0], m) + sum(mul((x[r][0][lanes] - y[r][0][lanes]) % m, v, m) for v, x, y in zip(w[1:], own, true))) % m

        for k in places:
            if cubes and again == 0:
                for i, d in enumerate(change(3, k), rounds[3][1][k][1].start):
                    if int(d) in table:
                        s = table[int(d)]
                        found.append(np.append(np.arange(1280) == i, s % Q) if i < 1280 else np.append(rows(rho, [i - 1280]), (replies[15][i - 1280] - s) % Q))
            lanes = range(1536)[rounds[15][1][k][1]]
            found += list(np.column_stack([(rows(H(b"rho", false[14].tobytes()).digest(32), lanes) - rows(rho, lanes)) % Q, change(15, k)]))
        yield found


def signs(pk, s1):
    """Whether s1 signs a new message under pk, for a stock verifier."""
    g, a, t1, mu = np.random.default_rng(0), expand(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, b"never approved")
    for _ in range(300):
        y = g.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)); w1 = M.high(M.apply(a, y)); ct, c = M.challenge(mu, w1)
        if sig := M.finish(a, t1, w1, ct, c, y + M.zmul(c, s1)):
            try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, b"never approved"); return True
            except InvalidSignature: return False
    return False


def play(n, f, cheaters, hit, cubes=True, repeat=True, view=True, guesses=0, most=22):
    """The number of resumptions after which the key signs, 0, or the step at which the holder stops."""
    su, fresh, record, pk = generate(n, f, view)
    shape = (n, su.rounds)
    resume = lambda: Holder(shape, su.store(hit), fresh[hit] if repeat else H(b"new bytes").digest(64), view)
    try:
        for times, found in enumerate(attack(shape, f, record, [(su.store(j), fresh[j]) for j in cheaters], hit, resume, view, cubes, most), 1):
            if (x := candidate(found, guesses)) is not None: return times if signs(pk, x.reshape(5, 256)) else 0
    except Stop as why:
        return "it stops at %s" % why
    return 0


def count(n, k, cubes):
    piece = lambda c: c * (k + 1) // n - c * k // n
    return max(1, -(-(1280 - cubes * piece(2816)) // piece(1536)))


ok = True
print("f cheaters and the copy fill the arc of f + 1 from k. Resumptions until the key signs, on the arcs with the least and the largest count of equations")
for n, f in ((3, 1), (4, 1), (5, 2), (7, 2), (9, 4), (10, 3), (13, 4), (13, 6), (17, 8), (19, 6), (25, 8)):
    by = sorted(range(n), key=lambda k: count(n, k, True)); arcs = (by[0], by[-1])
    on = lambda k, cubes: play(n, f, [(k + i) % n for i in range(f)], (k + f) % n, cubes)
    got, alone = [on(k, True) for k in arcs], on(arcs[1], False)
    ok &= got == [count(n, k, True) for k in arcs] and alone == count(n, arcs[1], False)
    print("   N = %d, f = %d: %d at k = %d and %d at k = %d; on a false rho alone %d" % (n, f, got[0], arcs[0], got[1], arcs[1], alone), flush=True)
got = [play(n, f, [(k + i) % n for i in range(f)], (k + f) % n, guesses=2) for n, f, k in ((7, 2, 5), (13, 4, 11))]; ok &= got == [4, 9]
print("   with up to two coefficients guessed: %d at N = 7, k = 5 and %d at N = 13, k = 11" % tuple(got))
print("Controls. A count of 0 means that no key signed")
for n, f in ((4, 1), (5, 2), (7, 2), (13, 4), (25, 8)):
    new, apart = play(n, f, range(f), f, repeat=False), range(2, f + 2)
    good, blind = play(n, f, apart, 0), play(n, f, apart, 0, view=False)
    ok &= new == "it stops at Join" and good == 0 and blind > 0
    print("   N = %d, f = %d: control, the holder draws new bytes: %s; control, a good holder on each side of the copy: %d; the same on pads that read no view: %d" % (n, f, new, good, blind), flush=True)
sys.exit(0 if ok else 1)
