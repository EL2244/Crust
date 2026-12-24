"""Values for robust_lots_inputs.py. Ring holds the vectors of ML-DSA-65. Forms holds linear forms over a small field, with 5 in place of X."""
import functools
import hashlib
import itertools

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _fips204 as F
from _inputs_kit import PRIME, H, Lin, Net, flow, plain


@functools.lru_cache(None)
def lag(xs, at, m):
    """Weights that take values at xs to values at the points at."""
    out = np.zeros((len(at), len(xs)), np.int64)
    for j, x in enumerate(xs):
        rest = [y for y in xs if y != x]
        den = pow(functools.reduce(lambda u, y: u * (x - y) % m, rest, 1), -1, m)
        out[:, j] = [functools.reduce(lambda u, y: u * (a - y) % m, rest, den) for a in at]
    return out


def draws(n, m, *label): return np.random.default_rng(list(flow(32, *label))).integers(0, m, n)


class World(Net):
    """The net with ideal boxes on links, ideal locks for the votes, and the test of what the view fixes."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.boxes, n.opens, n.lots, n.votes, n.shut, n.vouched, n.lock = {}, [], {}, {}, {}, {}, n.rng.bytes(32)

    def box(n, key, value):
        name = n.rng.bytes(32)
        n.boxes[name] = (key, value)
        return name

    def unbox(n, key, name): return n.boxes[name][1] if name in n.boxes and n.boxes[name][0] == key else None
    def move(n, xs, at, v): return n.mix(lag(tuple(x % n.m for x in xs), tuple(x % n.m for x in at), n.m), v)
    def pad(n, m, *label): return draws(n.shape, m, "pad", label)
    def zero(n, nu): return n.values(np.zeros(n.width(nu), np.int64))
    def phi(n, dig): return flow(32, "phi", n.lock, dig)


class Ring(World):
    m, shape, short = F.Q, (6, 256), 17

    def start(n, rho): n.A = F.expand_a(rho); n.a1 = F.intt(n.A[:, :2])
    def width(n, nu): return (-(-5 // nu), 256)
    def values(n, x): return x
    def hidden(n, key, shape, *label): return draws(shape, n.m, key, label)
    def form(n, x, shape): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype != object and bool(((0 <= x) & (x < n.m)).all())
    def image(n, v): return F.intt(F.mat(n.A, F.ntt(v % n.m)))
    def times(n, c, v): return F.intt(F.ntt(c) * F.ntt(v % n.m) % n.m)
    def unpack(n, s): return F.centre(s.transpose(1, 0, 2).reshape(-1, 256)[:5])
    def dec(n, w, b): return (2 * n.m * w + (1 << b)) >> (b + 1)
    def pk(n, rho, t): return F.pk_encode(rho, F.power2round(t % n.m)[0])

    def mix(n, W, v):
        flat, out = np.asarray(v).reshape(len(v), -1) % n.m, 0
        for part, up in ((W & 0xFFF, 1), (W >> 12, 1 << 12)):
            out = (out + (part @ flat) % n.m * up) % n.m
        return out.reshape((len(W),) + np.shape(v)[1:])

    def spin(n, v, g):
        r = np.roll(v, g % 256, -1).copy()
        r[..., :g % 256] *= -1
        return -r if g >= 256 else r

    turn = spin

    def lot(n, sid, i, a, sd, widths, nu, bw, change=None):
        """Slots, opening and image of a lot. A key lot has bw = 0."""
        g = np.random.default_rng(list(flow(32, "draw", sid, i, a, sd)))
        x, y = (np.rint(g.normal(0, d, (k, 256))).astype(np.int64) for d, k in zip(widths, (5, 6)))
        x, y = change(x, y) if change else (x, y)
        w, full = (n.image(x) + y) % n.m, np.zeros((nu * n.width(nu)[0], 256), np.int64)
        full[:5] = x % n.m
        slots = full.reshape(-1, nu, 256).transpose(1, 0, 2)
        return (slots, g.bytes(48), ((w << (bw + 1)) + n.m) // (2 * n.m) % (1 << bw)) if bw else (slots, g.integers(0, n.m, 17), w)

    def mu(n, pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
    def point(n, mu, w1): return F.sample_in_ball(F.challenge(mu, w1))

    def steer(n, w, shifts, radius):
        moved = [(w + s) % n.m for s in shifts]
        cost = [(np.maximum(0, radius + np.abs(F.centre(x - 2 * F.G2 * F.high_bits(x))) - F.G2).astype(float) ** 2).sum() for x in moved]
        k = int(np.argmin(cost))
        return k, F.high_bits(moved[k])

    def challenge(n, w, mu, seed, radius, bw):
        b = np.frombuffer(flow(4096, seed), np.uint8)
        delta = (b[b < 255][:1280] % 3).astype(np.int64).reshape(5, 256) - 1
        k, w1 = n.steer(n.dec(w, bw) + n.image(delta), [n.spin(n.a1[:, 0], x) for x in range(16)], radius)
        delta[0, k] += 1
        return n.point(mu, w1), (delta, w1)

    def entry(n, w, radius, bw):
        """The shift and w1 of an entry for a view. The toy tries 64 of the 8,192 shifts."""
        pairs = list(itertools.product(range(0, 512, 64), range(8)))
        k, w1 = n.steer(n.dec(w, bw), [n.spin(n.a1[:, 0], a) + n.spin(n.a1[:, 1], b) for a, b in pairs], radius)
        return (*pairs[k], w1)

    def shift(n, a, b):
        y = np.zeros((5, 256), np.int64)
        y[0, 0] = y[1, 0] = 1
        y[0], y[1] = n.spin(y[0], a), n.spin(y[1], b)
        return y

    def finish(n, slots, pk, mu, c, shift, w1, ctx, msg):
        """The signature from the slots of a response, if the stock verifier takes it."""
        z, t1 = n.unpack(slots) + shift, (np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64) << np.arange(10)).sum(1).reshape(6, 256)
        h = (F.high_bits((n.image(z) - n.times(c, t1 << F.D)) % n.m) != w1).astype(np.int64)
        if np.abs(z).max() >= F.G1 - F.BETA or h.sum() > F.OMEGA:
            return None
        sig = F.sig_encode(F.challenge(mu, w1), z, h)
        return sig if n.verify(pk, sig, ctx, msg) else None

    def verify(n, pk, sig, ctx, msg):
        try:
            MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg, ctx or None)
            return True
        except Exception:
            return False


class Forms(World):
    m, shape, short = PRIME, (4,), 1

    def start(n, rho): pass
    def width(n, nu): return (1, 1)
    def values(n, x): return np.array([Lin(v) for v in x.flat], object).reshape(x.shape)
    def hidden(n, key, shape, *label): return n.stream(key, int(np.prod(shape)), *label).reshape(shape)
    def form(n, x, shape): return isinstance(x, np.ndarray) and x.shape == shape and all(isinstance(v, Lin) for v in x.flat)
    def mix(n, W, v): return np.tensordot(W.astype(object), np.array(v, object), 1)
    def spin(n, v, g): return v * pow(5, int(g), PRIME)
    def turn(n, v, g): return v
    def times(n, c, v): return v * c
    def pk(n, rho, t): return rho + H("pk", t % n.m)
    def mu(n, pk, ctx, msg): return H("mu", pk, ctx, msg)
    def point(n, mu, w1): return 1 + int.from_bytes(H("c", mu, w1), "big") % (PRIME - 1)
    def challenge(n, w, mu, seed, radius, bw): return n.point(mu, H(w, seed, radius)), None
    def entry(n, w, radius, bw): return 0, 0, H("w1", w)

    def lot(n, sid, i, a, sd, widths, nu, bw, change=None):
        key = H("draw", sid, i, a, sd)
        n.opens.append((sd[0], key))
        n.lots[sid, i, a] = slots = n.hidden(key, (nu, 1, 1), "x")
        return slots, n.F(key, "op", size=48) if bw else n.hidden(key, (1,), "op"), draws(n.shape, 1 << bw if bw else n.m, "image", key)

    def fixed(n, forms):
        """The number of independent sums on these forms that the view fixes. A seed that the view fixes opens its lot."""
        seen, pivots, done, gone = set(), {}, set(), set()

        def cut(form, keep):
            """Gives True if the form is new, and then keeps it if asked."""
            r = {k: v for k, v in form.c.items() if k and k not in first}
            while r:
                lead = max(r)
                if lead not in pivots:
                    if keep:
                        inv = pow(r[lead], -1, PRIME)
                        pivots[lead] = {k: v * inv % PRIME for k, v in r.items()}
                    return True
                t = r[lead]
                for k, v in pivots[lead].items():
                    x = (r.get(k, 0) - t * v) % PRIME
                    if x:
                        r[k] = x
                    else:
                        del r[k]
            return False
        known = n.close()
        first = {v for (k, _, _), v in n.var.items() if k in known}
        while True:
            known = n.close()
            for name in [b for b in n.boxes if b in known and b not in seen and n.boxes[b][0] in known]:
                seen.add(name)
                n.show(n.boxes[name][1])
            told = {v for (k, _, _), v in n.var.items() if k in known} - first - gone
            gone |= told
            for form in sorted(set(n.forms) - done | {Lin({v: 1}) for v in told}, key=lambda x: (len(x.c), sorted(x.c.items()))):
                done.add(form)
                cut(form, True)
            new = [key for sd, key in n.opens if key not in known and not cut(sd, False)]
            if not new:
                return sum(not cut(x, True) for x in forms)
            n.tell(*new)
