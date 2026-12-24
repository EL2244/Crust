"""Parties for more_room_inputs.py: the verifier and the lone signer. They take messages and make the tests of the rows."""
import functools
import hashlib

import numpy as np

import _fips204 as F
import _room as R
import _room_verify as V
from _inputs_kit import Party, Refused, rising, step

Q, TWIST, matrix = F.Q, np.exp(1j * np.pi * np.arange(256) / 256), functools.cache(F.expand_a)
NAMES = dict(zip(("0", "1", "2a", "2b", "3a", "3b", "4", "5"), R.LADDER))
TABLE = {0: "0", 2: "1", 3: "2a", 4: "2b", 5: "3a", 6: "3b", 7: "4", 8: "5"}  # the public table: one format for each byte


def shake(n, *parts): return hashlib.shake_256(b"".join(parts)).digest(n)
def framed(fmt, ctx, msg): return bytes([fmt, len(ctx) % 256]) + ctx + msg
def rep(pk, mp): return shake(64, shake(64, pk), mp)
def mul(c, x): return np.rint((np.fft.ifft(np.fft.fft(c * TWIST) * np.fft.fft(x * TWIST)) / TWIST).real).astype(np.int64)  # c times short polynomials, over the integers
def image(A, x): return (F.intt(F.mat(A, F.ntt(x[..., :5, :]))) + x[..., 5:, :]) % Q
def short(net, *lead): return net.rng.integers(-4, 5, lead + (11, 256))


class Key:
    """A whole key, which plays and ideal parts hold."""

    def __init__(k, net, s=None, rho=None):
        k.rho, k.s = rho or net.rng.bytes(32), short(net) if s is None else s
        k.A = matrix(k.rho)
        k.t = image(k.A, k.s)

    def pk(k, f): return V.key_bytes(k.rho, k.t, f)


def moved(pk, z, ct, f):
    """The value v of the verifier."""
    t1 = V.unpack(pk[32:], 23 - f.d).reshape(6, 256)
    return F.intt((F.mat(matrix(pk[:32]), F.ntt(z)) - F.ntt(F.sample_in_ball(ct)) * F.ntt(t1 << f.d)) % Q)


def loose(y, omega):
    """A reader of the list that makes no test."""
    h, n = np.zeros((6, 256), np.int64), 0
    for i in range(6):
        h[i, list(y[n:min(y[omega + i], omega)])] = 1
        n = max(n, min(y[omega + i], omega))
    return h


def quotient(z, y, c, e):
    """(z - y)/(c - e) modulo q, or None."""
    d = F.ntt(c - e)
    return F.centre(F.intt(F.ntt(z - y) * np.array([pow(int(x), -1, Q) for x in d]) % Q)) if d.all() else None


def opens(k, s1):
    """True if s1 is the first part of a short key under the public vector of k. It reads public values only."""
    return s1 is not None and np.abs(s1).max() <= 200 and np.abs(F.centre(k.t - F.intt(F.mat(k.A, F.ntt(s1))))).max() <= 200


class Relier(Party):
    """A verifier. Its record is one key with a list of pairs of byte and format."""

    @step("key", "pairs")
    def take(s, key, pairs):
        s.need(table=all(TABLE.get(b) == n for b, n in pairs), key_length=all(len(key) == NAMES[n].key for _, n in pairs))
        if getattr(s, "key", None) is None:
            s.key, s.pairs = key, pairs
        elif not s.keeps("sources apart") and key == s.key:  # the record of a second source serves only calls that name this source
            s.pairs += pairs
        return True

    def formats(s, fmt, numbers):
        s.need(listed=any(b == fmt for b, _ in s.pairs))
        if not s.keeps("numbers"):  # without this rule it reads the numbers of the message, or the formats that its pairs name
            named = [R.Format("named by the message", **numbers)] if numbers else [NAMES[n] for b, n in s.pairs if b == fmt]
            if named:
                return named
        if fmt not in TABLE:
            raise Refused("no format for this byte")
        return [NAMES[TABLE[fmt]]]

    def accepts(s, mp, sig, f):
        """Verify of the format (ideas/walls/more-room.md, The modified formats) on the string that follows H(pk)."""
        s.need(length=len(sig) == f.sig)
        cut = 48 + 160 * V.zbits(f)
        if len(sig) < f.sig or len(s.key) < f.key:
            raise Refused("does not decode")
        ct, z, tail = sig[:48], ((1 << V.zbits(f) - 1) - V.unpack(sig[48:cut], V.zbits(f))).reshape(5, 256), sig[cut:f.sig]
        s.need(list=not f.omega or V.read_list(tail, f.omega) is not None)
        h = loose(tail, f.omega) if f.omega else V.unpack(tail, V.hbits(f)).reshape(6, 256)
        s.need(bound_on_z=np.abs(z).max() <= f.bz, bound_on_u=not f.whole or h.max() < f.L,
               hash=lambda: V.challenge(rep(s.key, mp), V.use_hint(h, moved(s.key[:f.key], z, ct, f), f), f) == ct)
        return True

    def under(s, mp, sig, fs):
        for i, f in enumerate(fs):
            try:
                return s.accepts(mp, sig, f)
            except Refused:
                if i == len(fs) - 1:
                    raise

    @step("ctx", "msg", "fmt", "sig", "numbers?")
    def verify(s, ctx, msg, fmt, sig, numbers=None):
        fs = s.formats(fmt, numbers)
        s.need(context=len(ctx) <= 255)
        return s.under(framed(fmt, ctx, msg), sig, fs)


def centres(f, count): return tuple(round(i * f.m / count) for i in range(count))


def mask(seed, n, f, wide, more):
    """The nonce at the counter n: ExpandMask of FIPS 204, or a wider box at step 5, which a build may widen by more."""
    if f.bz > 2 ** 19 and wide:
        x = V.unpack(shake(6300, seed, n.to_bytes(2, "little")), 21)
        return (x[x <= 2 * (f.bz + 196 + more)][:1280] - f.bz - 196 - more).reshape(5, 256)
    return np.stack([2 ** 19 - V.unpack(shake(640, seed, (5 * n + r).to_bytes(2, "little")), 20) for r in range(5)])


class Lone(Party):
    """A lone signer with no fresh coins. Its record holds the key, and for each byte a set of centres, or None for the standard's four tests."""

    def __init__(s, net, key):
        super().__init__(net, "signer")
        s.k, s.K, s.sets, s.more = key, s.fresh(), {}, 0

    @step("sets")
    def make(s, sets):
        fs = {b: NAMES[TABLE[b]] for b in sets}
        if len({f.d for f in fs.values()}) != 1 or not all(cs is None or 2 <= len(cs) <= 64 and rising(cs) and cs[-1] < fs[b].m <= 256 for b, cs in sets.items()):
            raise Refused("one d, and the form of a set")
        s.need(no_step_4=not any(f.whole for f in fs.values()), kind_of_test=all(b in (0, 2) for b, cs in sets.items() if cs is None))
        s.sets = sets
        return True

    def loop(s, mu, f, seed, cs):
        """With no centres it makes the standard's four tests, on the standard's 16 cells, and hashes and hints on the grid of f."""
        k, pk = s.k, s.k.pk(f)
        if cs:
            index = np.array((cs[-1] - f.m,) + cs + (cs[0] + f.m,))
            edges = (index[:-1] + index[1:]) * f.alpha // 2
            place = lambda x: index[np.searchsorted(edges, x % Q)] % f.m
        for n in range(300):
            y = mask(seed, n, f, s.keeps("box of the nonce"), 0 if s.keeps("one radius") else s.more)
            w = F.intt(F.mat(k.A, F.ntt(y)))
            w1 = place(w) if cs else V.high(w, f)
            ct = V.challenge(mu, w1, f)
            c = F.sample_in_ball(ct)
            z, r = y + mul(c, k.s[:5]), w - mul(c, k.s[5:])
            inside = (place(r - 196) == place(r + 196)).all() if cs else np.abs(V.decompose(r, R.F0)[1]).max() < F.G2 - 196
            if (np.abs(z).max() <= f.bz or not s.keeps("z at release")) and (inside or not s.keeps("cell at release")):
                v = moved(pk, z, ct, f)
                h = V.make_hint(w1, v, f)
                few = not f.omega or h.sum() <= f.omega if cs else (V.high(v, R.F0) != V.high(w, R.F0)).sum() <= 55
                if h.max() < f.L and few and (cs or np.abs(mul(c, V.split_key(k.t, f.d)[1])).max() < F.G2):
                    return V.sig_bytes(ct, z, h, f)

    @step("ctx", "msg", "fmt", "mu?", "centres?", "kind?")
    def sign(s, ctx, msg, fmt, mu=None, centres=None, kind=None):
        s.need(own_byte=fmt in s.sets, own_context=len(ctx) <= 255)
        f = NAMES[TABLE[fmt if fmt in s.sets else min(s.sets)]]
        cs = s.sets.get(fmt, s.sets[min(s.sets)]) if s.keeps("centres") or centres is None else centres
        cs = cs if s.keeps("stored kind") or kind != "standard" else None
        if cs is not None and not cs:
            raise Refused("no centre")
        mu = rep(s.k.pk(f), framed(fmt, ctx, msg)) if s.keeps("own mu") or mu is None else mu
        K = shake(32, s.K, bytes([fmt, len(cs)]), bytes(cs)) if cs is not None and s.keeps("seed") else s.K
        return s.loop(mu, f, shake(64, K, bytes(32), mu), cs)

    @step("mu")
    def stock(s, mu):
        """The standard's signer on an external mu."""
        s.need(length_of_mu=len(mu) == 64)
        return s.loop(mu, R.F0, shake(64, s.K, bytes(32), mu), None)
