"""The standard's tests in secret: what follows when an engine leaves out one duty of specs/exact-circuit.md, section 3.

Run: python3 attacks-exact-tests-duties.py        (about a minute)
Four holders run Algorithms 2 to 5 at full size on points of degree 1 modulo q, each on the replies that it was told. Here f = 1 and T = 3, so an attempt can go on without holder 4.
Holder 1 and the coordinator are corrupt. Agreement is by echoes: a holder goes on only if T holders have echoed its view, and the cheater echoes all views.
Ideal: the headers that bind dealt points, the engine's check, echoes, and the dealing of the key. Values open one by one. The moves read messages, public values and the points of holder 1, and the last one also a point of an older sharing at another place.
Each move runs with one duty left out and under all duties. The judge signs a new message with the s1 that the move gives, and OpenSSL verifies it.
"""
import hashlib
import sys

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

import _mldsa65 as M

Q, X, HALF, bad = M.Q, np.arange(1, 5)[:, None], (M.Q + 1) // 2, []
ROOT = pow(10, 1023, Q); POWERS = np.array([pow(ROOT, i, Q) for i in range(8192)]); ORDER = np.argsort(POWERS)


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    if not holds: bad.append(text)


def root(g):
    """A square root modulo q that follows from g alone. For other values it gives a number that all form alike."""
    log = ORDER[np.searchsorted(POWERS[ORDER], M.power(g, 1023)) % 8192]
    return M.power(g, 512) * POWERS[-(log // 2) % 8192] % Q


def at(points, x, who=(0, 1, 2)):
    """The value at x of the polynomial through the points of these holders."""
    weight = lambda j: int(np.prod([(x - l - 1) * pow(j - l, -1, Q) % Q for l in who if l != j], dtype=object) % Q)
    return sum(weight(j) * points[j] % Q for j in who) % Q


class Stop(Exception):
    """The attempt ends."""


class Attempt:
    """Row j of an array is what holder j + 1 holds. A move changes replies and dealings by name, and seen keeps the messages."""

    def __init__(s, rng, key, shares, drop, move):
        s.rng, s.key, s.shares, s.drop, s.move = rng, key, shares, drop, move
        s.view, s.fourth, s.true, s.fooled, s.seen, s.after = [b""] * 4, True, True, False, {}, False
        s.take(shares["name"], drop == "view, echoes and approvals name the sharing")

    def take(s, told, unnamed=False):
        """Each holder adds what it was told to its view. Then all echo."""
        for j in range(4): s.view[j] = s.view[j] if unnamed else hashlib.sha256(s.view[j] + np.asarray(told[j]).tobytes()).digest()
        if s.drop != ("one view after the message" if s.after else "one view ahead") and not unnamed: s.fourth &= s.view[3] == s.view[1]

    def dealt(s, name, n, degree=1, zero=None):
        """The sum of all dealings. Holder 1 may move the points of holder 4, and show it another header."""
        poly = s.rng.integers(0, Q, (degree + 1, n)); poly[0] = poly[0] if zero is None else zero
        points = sum(poly[i] * X ** i for i in range(degree + 1)) % Q
        shift, header = s.move(s, "deal " + name, None) or (0, False)
        if name: s.take(np.array([0, 0, 0, header]), s.drop == "headers are echoed")
        if shift and not header and s.drop != "dealt points are tested": s.fourth = False
        points[3] = (points[3] + shift) % Q
        return points

    def send(s, name, points, degree):
        """All holders that go on send their points, and the coordinator replies. The check will see a false reply."""
        s.seen[name] = points[:4 if s.fourth else 3].copy()
        true = at(points, 0, range(degree + 1)); told = s.move(s, name, true); told = np.tile(true, (4, 1)) if told is None else told
        s.true &= bool((told[:3] == true).all()); s.fooled |= bool((told[3] != true).any()); s.take(told)
        return told

    def check(s):
        """It fails on a false reply to holders 1 to 3, and it stops holder 4 alone on a false reply to it."""
        if not s.true: raise Stop("check")
        s.fourth &= not s.fooled

    def times(s, x, y):
        r = s.dealt("", x.shape[-1]); wide = s.dealt("", x.shape[-1], 2, at(r, 0))
        return (r + s.send("", (x * y - wide) % Q, 2)) % Q

    def bits(s, name, count, n):
        a = s.dealt(name, count * n); s.seen["own " + name] = a[0]
        pad = 0 if s.drop == "squares under a sharing of zero" else s.dealt("", count * n, 2, 0)
        g = s.send("squares " + name, (a * a + pad) % Q, 2)
        if not g.all(): raise Stop("a zero")
        return ((a * M.inverse(root(g)) % Q + 1) * HALF % Q).reshape(4, count, n).swapaxes(0, 1)

    def at_least(s, R, thr):
        bits, pairs, parts = R[:23], R[23:], []
        for j in range(11):
            lo, hi, p, t = bits[2 * j], bits[2 * j + 1], pairs[j], thr >> 2 * j & 3
            is_ = np.stack([1 - lo - hi + p, lo - p, hi - p, p])
            parts.append((sum(is_[v] * (v > t - (j == 0)) for v in range(4)) % Q, np.choose(t, is_) % Q))
        t = thr >> 22; parts.append((bits[22] * (1 - t), np.where(t, bits[22], 1 - bits[22]) % Q))
        def join(a, b):
            if b - a == 1: return parts[a]
            m = (a + b + 1) // 2; low, high = join(a, m), join(m, b)
            return (high[0] + s.times(high[1], low[0])) % Q, s.times(high[1], low[1]) if a else None
        return join(0, 12)[0]

    def masks(s):
        """Algorithm 2. It gives the bits and their products in pairs."""
        R = s.bits("masks", 23, 4376); R = np.concatenate([R, [s.times(R[2 * j], R[2 * j + 1]) for j in range(11)]])
        flags = s.send("flags", s.at_least(R, np.full((4, 4376), Q)), 1)
        kept = [np.flatnonzero(flags[j] != 1)[:4352] for j in range(4)]
        if min(map(len, kept)) < 4352: raise Stop("too few masks")
        s.seen["own masks"], s.seen["kept"] = number(R[:23, 0]), kept
        return np.stack([R[:, j, kept[j]] for j in range(4)], 1)

    def ahead(s):
        """Algorithm 4. An engine without the last duty keeps the nonce after a failed check."""
        y = (number(s.bits("nonce", 20, 1280)) - M.GAMMA1 + 1) % Q
        v = (Q // 2 - 16 * M.apply(s.key.A, y.reshape(4, 5, 256)).reshape(4, -1)) % Q
        while True:
            nonce = s.true; R = s.masks(); r = R[..., :1536]; D = s.send("D", (v - number(r[:23])) % Q, 1); wrap = s.at_least(r, Q - D)
            B = s.times(wrap, s.times((1 - r[0] - r[1] + r[23]) % Q, (1 - r[2] - r[3] + r[24]) % Q))
            if s.true or not nonce or s.drop != "a failed check voids the nonce": break
            s.true, s.fooled = True, False
        s.check_late()
        s.y, s.v, s.R, s.D, s.E = y, v, R, D, (number(r[:4]) - wrap + 16 * B) % Q

    def between(s, R, o, *ends):
        """For ends i and j, whether the value under the mask lies from end i up to end j."""
        th = [(o - x + 1) % Q for x in ends]; above = [s.at_least(R, t) for t in th]
        return lambda i, j: (above[j] - above[i] + (th[j] > th[i])) % Q

    def respond(s, mu):
        """Algorithm 5. Gives the signature."""
        s.after = True; mu = s.move(s, "message", mu) or [mu] * 4; s.take([np.frombuffer(x, np.uint8) for x in mu])
        w1 = (s.D + s.send("E", s.E, 1)) % 16; s.check_late()
        ct, s.c = zip(*map(M.challenge, mu, w1)); s.w1 = w1[0]
        e = np.stack([M.mul(s.c[j], s.shares["points"][j]).ravel() for j in range(4)]); z = (s.y + e[:, :1280]) % Q
        low, high = s.R[..., 1536:3072], s.R[..., 3072:]
        o = s.send("o", np.concatenate([s.v - w1 + 16 * e[:, 1280:] + number(low[:23]), z + number(high[:23])], 1) % Q, 1); s.check()
        e0 = np.stack([M.zmul(c, s.key.t0).ravel() for c in s.c]); a, b = 3152, Q - 3152
        g = np.clip(np.where(e0 > 0, 16 * e0, 16 * (2 * M.GAMMA2 + e0 + (w1 == 0))), a, b)
        inside = s.between(low, o[:, :1536], a, b, g); marks = (inside(0, 1) + np.where(e0 > 0, inside(0, 2), inside(2, 1))) % Q
        fits = s.between(high, o[:, 1536:], -524091, 524092)(0, 1); s.check()
        told = s.send("marks", np.concatenate([marks, fits], 1), 1)[0]; s.check()
        if not told.all() or (told == 2).sum() > M.OMEGA: raise Stop("rejected")
        s.z = M.centre(s.send("z", z, 1)[0]).reshape(5, 256)
        return M.sig_encode(ct[0], s.z, (told[:1536] - 1).reshape(6, 256))

    def check_late(s):
        """The checks that come before the values o."""
        if s.drop != "the check comes before E and o": s.check()


def number(bits): return sum(b * (1 << i) % Q for i, b in enumerate(bits)) % Q


def verifies(key, message, sig):
    try: mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, message)
    except Exception: return False
    return True


def signs(key, s1, rng):
    """The judge. It signs a new message from s1 and the public values rho and t."""
    if s1 is None: return False
    s2 = M.centre(key.t - M.apply(key.A, s1))
    if max(abs(s1).max(), abs(s2).max()) > 4: return False
    own = M.Key(rng, s1, s2); own.A, own.t1 = key.A, key.t1
    while not (sig := M.stock_attempt(own, M.message_hash(key.pk, b"never approved"), rng.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)))): pass
    return verifies(key, b"never approved", sig)


def preimage(key, w):
    """x with A x = w on the first five rows."""
    h = M.ntt(w.reshape(6, 256)); return M.centre(M.intt(np.array([M.solve(key.A[:5, :, i], h[:5, i])[0] for i in range(256)]).T))


def from_nonce(s, y): return M.divide(s.z - y.reshape(5, 256), s.c[0])
def from_low(s, e): return preimage(s.key, s.key.t - M.divide(e.reshape(6, 256), s.c[0]))
def extra(s, name): return (s.seen[name][3] - at(s.seen[name], 4)) % Q if len(s.seen[name]) == 4 else None      # the point of holder 4 less the one that fits the others
def value(own, fourth): return at({0: own, 3: fourth}, 0, (0, 3))
def to_fourth(true, other): return np.stack([true, true, true, other])


# Each move gives its lie, the step after which it reads, and the way to s1.
def false_flag():
    """Holder 4 is told that the first mask that stands falls, so it sends its points of D under the next masks."""
    def lie(s, name, true):
        if name == "flags": other = true.copy(); other[np.flatnonzero(true != 1)[0]] = 1; return to_fourth(true, other)
        if name == "D": s.gap, s.fourth = extra(s, "D"), False
    def key(s):
        if s.gap is None: return None
        own = s.seen["own masks"][s.seen["kept"][0][:1537]]; steps = value(own[:-1] - own[1:], s.gap)
        w = (Q // 2 - s.D[0] + np.concatenate([[0], np.cumsum(steps[:-1])])) * pow(16, -1, Q) % Q      # A y, up to one number in all places
        h, one = M.ntt(w.reshape(6, 256))[:, 0], M.ntt(np.ones((6, 256), np.int64))[:, 0]
        first = M.solve(np.concatenate([s.key.A[:, :, 0], one[:, None]], 1), h)[0][5]
        return from_nonce(s, preimage(s.key, w - first))
    return lie, "z", key


def moved_points(header):
    """Holder 1 adds one to the points that it deals to holder 4 under the bits of the nonce, beside the common header or one that fits them."""
    def lie(s, name, true):
        if name == "deal nonce": return 1, header
        if name == "squares nonce": s.gap, s.g, s.fourth = extra(s, name), true, False
    def key(s):
        if s.gap is None: return None
        a = value(s.seen["own nonce"], (s.gap - 1) * HALF % Q)
        return from_nonce(s, number(((a * M.inverse(root(s.g)) % Q + 1) * HALF % Q).reshape(20, 1280)) - M.GAMMA1 + 1)
    return lie, "z", key


def bare_squares():
    """No lie. Three points of a square fix its polynomial, and the own point of the root fixes the sign."""
    def key(s):
        p = s.seen["squares nonce"]; g, up, down = at(p, 0), at(p, 1), at(p, -1)
        a = (g + (up - down) * pow(4, -1, Q)) % Q * M.inverse(s.seen["own nonce"]) % Q
        return from_nonce(s, number(((a * M.inverse(root(g)) % Q + 1) * HALF % Q).reshape(20, 1280)) - M.GAMMA1 + 1)
    return lambda s, name, true: None, "z", key


STEP = 16 * 400      # under false squares a mask is a known number plus STEP or 24 STEP times a count from 0 to 23
def false_squares(s, true, steps):
    """All holders get the square of bit i over (step / 2^i)^2."""
    by = np.array([[pow(int(u) * pow(2, -i, Q), -2, Q) for u in (STEP, 24 * STEP)] for i in range(23)])[:, steps]
    return np.tile(true * by.ravel() % Q, (4, 1))
def known(step): return ((1 << 23) - 1 - 23 * step) * HALF % Q
def small(x):
    """e from 16 e plus STEP times a count."""
    return M.centre((x + 16 * 200) % Q % STEP - 16 * 200) // 16


def unchecked_masks():
    """False squares under all masks, and flags that keep each. D and o then show c s2, with no release."""
    def lie(s, name, true):
        if name == "squares masks": return false_squares(s, true, (np.arange(4376) >= 1536) * 1)
        if name == "flags": return np.zeros((4, 4376), np.int64)
        if name == "o": s.o = true
    return lie, "o", lambda s: from_low(s, small(s.o[:1536] - s.D[0] + s.w1 - known(STEP) - known(24 * STEP)))


def kept_nonce():
    """False squares under the first masks. D opens, the check fails, and new masks are made."""
    def lie(s, name, true):
        if name == "squares masks" and "D" not in s.seen: return false_squares(s, true, np.zeros(4376, int))
        if name == "flags" and "D" not in s.seen: return np.zeros((4, 4376), np.int64)
        if name == "D" and not hasattr(s, "first"): s.first = true
    def key(s):
        rest = (M.apply(s.key.A, s.z) - M.mul(s.c[0], s.key.t)).ravel()      # A y - c s2
        return from_low(s, small(Q // 2 - 16 * rest - s.first - known(STEP)))
    return lie, "z", key


def other_challenge():
    """Holder 4 runs the attempt on another approved message, and so forms another challenge under the same masks."""
    def lie(s, name, true):
        if name == "message": return [true] * 3 + [M.message_hash(s.key.pk, b"also approved")]
    def key(s):
        gap = extra(s, "o")
        return None if gap is None else M.centre(value(s.shares["points"][0][:5], M.divide(gap[1536:].reshape(5, 256), s.c[3] - s.c[0]) % Q))
    return lie, "o", key


def other_sharing():
    """Holder 4 also holds a point of an older sharing and is told to use it. A cheater of the older committee holds the point at 2."""
    def key(s):
        gap = extra(s, "o")
        if gap is None: return None
        slopes = M.divide(gap[1536:].reshape(5, 256), s.c[0]) * pow(4, -1, Q)
        return M.centre(2 * (slopes + s.shares["points"][0][:5]) - s.shares["old"][:5])
    return lambda s, name, true: None, "o", key


def play(move, drop, seed, old=False):
    """Attempts on an approved message, until the step at which the move reads, or six attempts that the check has ended."""
    rng = np.random.default_rng(seed); key = M.Key(rng); whole = np.concatenate([key.s1, key.s2])
    line = lambda: (whole + rng.integers(0, Q, whole.shape) * np.arange(1, 5)[:, None, None]) % Q
    new, older = line(), line(); shares = dict(points=np.stack([*new[:3], older[3] if old else new[3]]), old=older[1], name=np.array([0, 0, 0, old]))
    (lie, last, way), ends = move, []
    while ends.count("check") < 6:
        s = Attempt(rng, key, shares, drop, lie)
        try: s.ahead(); sig = s.respond(M.message_hash(key.pk, b"approved")); ends.append("signed")
        except Stop as e: ends.append(e.args[0])
        if last in s.seen:
            return ends, (ends[-1] != "signed" or verifies(key, b"approved", sig)), way and signs(key, way(s), rng), s.fourth
    return ends, True, False, s.fourth


runs = [play((lambda s, name, true: None, "z", None), None, seed) for seed in range(4)]
check("honest runs: OpenSSL accepts %d signatures of 4, after %d attempts" % (sum(r[1] for r in runs), sum(len(r[0]) for r in runs)), all(r[1] and r[3] for r in runs))
for drop, move, old in (("one view ahead", false_flag, 0), ("dealt points are tested", lambda: moved_points(False), 0), ("headers are echoed", lambda: moved_points(True), 0),
                        ("squares under a sharing of zero", bare_squares, 0), ("the check comes before E and o", unchecked_masks, 0), ("a failed check voids the nonce", kept_nonce, 0),
                        ("one view after the message", other_challenge, 0), ("view, echoes and approvals name the sharing", other_sharing, 1)):
    for left in (drop, None):
        out = [play(move(), left, seed, old) for seed in (1, 2)]
        text = "; ".join("%d attempts, last %s, key %s" % (len(r[0]), r[0][-1], r[2]) for r in out)
        check(("without the duty '%s': %s" % (drop, text)) if left else "control, all duties: " + text, all(r[1] and r[2] == bool(left) for r in out))
sys.exit(bool(bad))
