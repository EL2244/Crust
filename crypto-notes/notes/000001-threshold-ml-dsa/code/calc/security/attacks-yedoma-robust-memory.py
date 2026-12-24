"""Robust Yedoma: points from memory in step 4 of an account (proofs/exact-robust.md, sections 1 and 2), with one field left out of the description.

Run: python3 attacks-yedoma-robust-memory.py        (a few seconds)
Holders keep seeds for all sets of f holders, their points of each key, and the wires of a closed run with their descriptions. They answer a signed summary under its veil,
from memory if the bytes of a description are those that they keep, and else from seeds and store. Sizes are those of ML-DSA-65, with 11 or 26 values in a row.
Ideal: key generation, batches and runs (each value is a mask from the seeds plus a public term), and signatures on summaries. Rows have degree one, and their weight, a public unit, is left out.
The moves read answers, public values and the seeds of the cheaters. Only the judges read true values, and OpenSSL verifies each forgery.
"""
import hashlib
import sys
from itertools import combinations

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

import _mldsa65 as M

Q, P = M.Q, 1021
MOD, WIDTH, bad = {"q": Q, "p": P}, {"q": 11, "p": 26}, []


def check(text, holds):
    print("ok  " if holds else "FAIL", text, flush=True)
    if not holds: bad.append(text)


def stream(seed, label, count, m):
    return np.frombuffer(hashlib.shake_256(seed + repr(label).encode()).digest(8 * count), "<u8").astype(object).__mod__(m).astype(np.int64)


def phi(U, slot, x, m):
    """The polynomial that is zero on U and one at the slot. Holder l has the point l, and slot s the point 1 - s."""
    out = 1
    for u in U: out = out * (x - u) * pow(1 - slot - u, -1, m) % m
    return out


def pieces(seeds, label, count, drawn, slot, x, m):
    """The sum of the pieces of these seeds at the point x. A piece is drawn modulo 'drawn' and read modulo m."""
    return sum(stream(k, label, count, drawn) % m * phi(U, slot, x, m) % m for U, k in seeds.items() if x not in U) % m


def times(c, a, m): return M.zmul(c, M.centre(a, m) if m == P else a) % m if m == P else M.mul(c, a)


class Holder:
    def __init__(s, l, seeds, drop): s.l, s.seeds, s.drop, s.store, s.kept, s.formed = l, seeds, drop, {}, {}, {}

    def wire(s, kid, ring, slot, form):
        """The points of a vector, less its public term, from seeds and store."""
        if (kid, ring, slot, form) not in s.formed:
            m, src = MOD[ring], lambda label, n, drawn: pieces(s.seeds, label, n, drawn, slot, s.l, MOD[ring])
            if form[0] == "source": x = src(*form[1:])
            if form[0] == "z": x = src("y", 1280, Q) + times(np.array(form[1]), s.store[kid][ring, slot][:5], m).ravel()
            if form[0] == "V": x = src("gate", 1536, Q) - M.apply(M.expand_a(form[2]), src("y", 1280, Q).reshape(5, 256)).ravel() + times(np.array(form[1]), s.store[kid][ring, slot][5:], m).ravel()
            s.formed[kid, ring, slot, form] = x % m
        return s.formed[kid, ring, slot, form]

    def keep(s, kid, ring, slot, form):
        """A wire of a run stays in memory with its description."""
        s.kept[describe(s.drop, kid, ring, slot, form)] = s.wire(kid, ring, slot, form)

    def answer(s, summary, signed):
        kid, j, ring, slot, text, places = summary
        d = dict(text); form = d["form"]
        if not signed or kid not in s.store or d.get("key", kid) != kid or d.get("ring", ring) != ring: return None
        m, slot = MOD[ring], d.get("slot", slot)
        x = s.kept[text] if text in s.kept else s.wire(kid, ring, slot, form)
        return (x[list(places)] + veil(s.seeds, summary, s.l)) % m


def describe(drop, kid, ring, slot, form):
    return tuple((k, v) for k, v in (("key", kid), ("ring", ring), ("slot", slot), ("form", form)) if k not in drop and (k != "key" or form[0] != "source"))


def veil(seeds, summary, l):
    return pieces({U: k for U, k in seeds.items() if summary[1] in U}, ("veil", hashlib.sha256(repr(summary).encode()).digest()), len(summary[5]), MOD[summary[2]], 1, l, MOD[summary[2]])


class World:
    def __init__(w, f, drop, seed):
        w.f, w.rng, w.all = f, np.random.default_rng(seed), range(1, 3 * f + 2)
        w.seeds = {U: w.rng.bytes(32) for U in combinations(w.all, f)}
        w.h = {l: Holder(l, {U: k for U, k in w.seeds.items() if l not in U}, drop) for l in w.all}

    def term(w, label, values, m):
        """The public term that makes the source with this label hold these values."""
        return (values - sum(stream(k, label, values.size, m) for k in w.seeds.values())) % m

    def key(w, kid, slot):
        k = M.Key(w.rng); s = np.concatenate([k.s1, k.s2]).ravel(); e = w.term(kid, s, Q)
        for l, h in w.h.items(): h.store[kid] = {("q", slot): ((pieces(h.seeds, kid, s.size, Q, slot, l, Q) + e) % Q).reshape(11, 256)}
        return k


def signs(key, s1, rng):
    """The judge. It signs a new message from s1 and the public values rho and t."""
    s2 = M.centre(key.t - M.apply(key.A, s1))
    if max(abs(s1).max(), abs(s2).max()) > 4: return False
    own = M.Key(rng, s1, s2); own.A, own.t1 = key.A, key.t1
    while not (sig := M.stock_attempt(own, M.message_hash(key.pk, b"never approved"), rng.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)))): pass
    try: mldsa.MLDSA65PublicKey.from_public_bytes(key.pk).verify(sig, b"never approved")
    except Exception: return False
    return True


def two_keys(f, drop, written):
    """Holders keep z and V of a run under key 2. Holder 1 signs summaries under key 1, which are answered before and after the run is forgotten."""
    w = World(f, drop, f); one, two = w.key("key 1", 2), w.key("key 2", 2)
    c = M.sample_in_ball(w.rng.bytes(48)); forms = [(("z", tuple(c)), 1280), (("V", tuple(c), two.rho), 1536)]
    for h in w.h.values(): [h.keep("key 2", "q", 2, form) for form, _ in forms]
    rows = [("key 1", 1, "q", 2, describe(drop, written, "q", 2, form), tuple(range(a, min(a + 11, n)))) for form, n in forms for a in range(0, n, 11)]
    asked = list(w.all)[1:f + 2]
    first = {l: [w.h[l].answer(x, True) for x in rows] for l in asked}
    if any(x is None for l in asked for x in first[l]): return "refused"
    for l in asked: w.h[l].kept.clear()
    gap = {l: (np.concatenate(first[l]) - np.concatenate([w.h[l].answer(x, True) for x in rows])) % Q for l in asked}
    at = lambda l: phi([u for u in asked if u != l], 1 - l, -1, Q)
    d = M.divide(sum(at(l) * gap[l] % Q for l in asked).reshape(11, 256) % Q, c)      # the second key less the first
    if not d.any(): return "equal answers"
    right, left = M.ntt(two.t - one.t - M.apply(two.A, d[:5]) - d[5:]), (two.A - one.A) % Q
    s1 = M.centre(M.intt(np.array([M.solve(left[:, :, i], right[:, i])[0] for i in range(256)]).T))
    return "%d summaries, key 1 signs: %s, key 2 signs: %s" % (len(rows), signs(one, s1, w.rng), signs(two, s1 + d[:5], w.rng))


def blind(C, rest, m):
    """The cheaters lack one seed, that of their own set C. Answers less all known pieces show nothing if they are a multiple of phi_C, since the veil adds a uniform one."""
    a = min(rest)
    return np.all([(rest[b] * phi(C, 1, a, m) - rest[a] * phi(C, 1, b, m)) % m == 0 for b in rest], 0)


def other_slot(f, drop):
    """The masks of 26 replies to Fetch lie in slot 1. Holders 1 to f cheat and name slot 2. The last holder was not online, and answers from seeds."""
    w = World(f, drop, 10 + f); w.key("key", 1); C, a, b = tuple(range(1, f + 1)), f + 1, w.all[-1]
    Y = w.rng.integers(-196, 197, 26); e = w.term("mask", Y, P); form = ("source", "mask", 26, P)
    for l in w.all[:-1]: w.h[l].keep("key", "p", 1, form)
    x = ("key", 1, "p", 2, describe(drop, "key", "p", 2, form), tuple(range(26))); got = {l: w.h[l].answer(x, True) for l in w.all[f:]}
    mine = {U: k for U, k in w.seeds.items() if U != C}; rest = lambda l, slot: got[l] - veil(mine, x, l) - pieces(mine, "mask", 26, P, slot, l, P)
    if blind(C, {l: rest(l, 2) for l in got}, P).all(): return NOTHING
    r = phi(C, 1, b, P) * pow(phi(C, 1, a, P), -1, P) % P
    piece = (rest(b, 2) - r * rest(a, 1)) * pow(phi(C, 2, b, P) - r * phi(C, 1, a, P), -1, P)
    return "%d of 26 replies lose their mask" % ((piece + sum(stream(k, "mask", 26, P) for k in mine.values()) + e - Y) % P == 0).sum()


def other_ring(f, C, drop, named):
    """A coefficient of a ready nonce, modulo q, is read by a row modulo p. The answers cut its 2^20 values."""
    w = World(f, drop, 20 + f); w.key("key", 1); good = [l for l in w.all if l not in C]
    y = w.rng.integers(0, 1 << 20, 1); e = w.term("y", y, Q); form = ("source", "y", 1, Q)
    for h in w.h.values(): h.keep("key", "q", 1, form)
    x = ("key", C[0], "p", 1, describe(drop, "key", named, 1, form), (0,)); got = {l: w.h[l].answer(x, True) for l in good}
    if None in got.values(): return "refused"
    mine = {U: k for U, k in w.seeds.items() if U != C}
    if named == "p": return NOTHING if blind(C, {l: got[l] - veil(mine, x, l) - pieces(mine, "y", 1, Q, 1, l, P) for l in good}, P).all() else "off"
    piece = (np.arange(1 << 20) - e - sum(stream(k, "y", 1, Q) for k in mine.values())) % Q
    fits = blind(C, {l: (got[l] - veil(mine, x, l) - (pieces(mine, "y", 1, Q, 1, l, Q) + piece * phi(C, 1, l, Q)) % Q) % P for l in good}, P)
    return int(fits.sum()) if fits[y[0]] else "the true value is lost"


NOTHING = "the answers fit and show nothing"
for f in (1, 2):
    n, won = 3 * f + 1, "257 summaries, key 1 signs: True, key 2 signs: True"
    out = two_keys(f, {"key"}, "key 2"); check("among %d, the key left out, one cheater: %s" % (n, out), out == won)
    out = [two_keys(f, set(), x) for x in ("key 2", "key 1")]; check("control, all fields, the description names key 2 or key 1: %s" % out, out == ["refused", "equal answers"])
    out = other_slot(f, {"slot"}); check("among %d, the slot left out, f cheaters, one summary: %s" % (n, out), out.startswith("26"))
    out = other_slot(f, set()); check("control, all fields: %s" % out, out == NOTHING)
    out = sorted(other_ring(f, C, {"ring"}, "q") for C in combinations(range(1, n + 1), f))
    check("among %d, the ring left out, one summary: values left of 1,048,576, over all sets of f cheaters: least %d, median %d, most %d" % (n, out[0], out[len(out) // 2], out[-1]), out[0] <= 1 << 19)
    out = [other_ring(f, tuple(range(2, f + 2)), set(), x) for x in "qp"]; check("control, all fields, the description names the ring of q or of p: %s" % out, out == ["refused", NOTHING])
sys.exit(bool(bad))
