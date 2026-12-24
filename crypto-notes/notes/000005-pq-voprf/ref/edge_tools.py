"""Overrides for vectors/edge.json: a programmed SHAKE256 and changed bounds. ref/sylv itself is not changed."""
import contextlib
import hashlib
import numpy as np
from sylv import client, core, hashing, keyproof, params, protocol as pr, samplers
from sylv.hashing import *

RULES = []
hexw = lambda ws: b"".join(map(le64, ws)).hex()


def rule(tag, words, seed=None, sid=None, start=0, to=None, period=None):
    r = {"tag": le64(tag).hex()}
    if seed is not None:
        r["seed"] = seed.hex()
    if sid is not None:
        r["sid"] = str(sid)
    r["from"] = start
    if to is not None:
        r["to"] = to
    if period is not None:
        r["period"] = period
    r["words"] = None if words is None else hexw(words)
    return r


def put(tag, seed, sid, start, words):
    return rule(tag, words, seed, sid, start, start + len(words))


def hash_rule(tag, fields, value):
    m = le64(tag) + b"".join(le64(len(f)) + f for f in fields)
    assert len(m) < 136
    return {"hash": m.hex(), "out": value.to_bytes(NW, "little").hex()}


def matching(tag, seed, sid):
    return [r for r in RULES if r.get("tag") == le64(tag).hex() and r.get("seed", seed.hex()) == seed.hex()
            and (sid is None or r.get("sid", str(sid)) == str(sid))]


def program(rules, first, real):
    """The words first.. of a stream, given its real words."""
    out, i = real.copy(), np.arange(first, first + len(real))
    for r in rules:
        hit = (i >= r["from"]) & (i < r.get("to", 1 << 62))
        if r["words"] is None:
            out[hit] = real[hit]
            continue
        w = np.frombuffer(bytes.fromhex(r["words"]), "<u8")
        u = (i - r["from"]) % r.get("period", len(w))
        hit &= u < len(w)
        out[hit] = w[u[hit]]
    return out


_init, _bytes, _grind = Stream.__init__, Stream.bytes, core.grind


def init(self, tag, seed, sid):
    _init(self, tag, seed, sid)
    self.rules, self.at = matching(tag, seed, sid), 0


def read(self, n):
    data = _bytes(self, n)
    if self.rules:
        data = program(self.rules, self.at, np.frombuffer(data, "<u8")).tobytes()
    self.at += n // 8
    return data


def hp(p, tag, *fields):
    m = (le64(tag) + b"".join(le64(len(f)) + f for f in fields)).hex()
    for r in RULES:
        if r.get("hash") == m:
            return int.from_bytes(bytes.fromhex(r["out"]), "little") % p
    return HP(p, tag, *fields)


def grind(tag, h, gr):
    """Grind. If a rule fixes a failing first word for every nonce, only the nonces that other rules name are tried."""
    rules = [r for r in matching(tag, h, None) if r["from"] == 0]
    if not rules:
        return _grind(tag, h, gr)
    assert "sid" not in rules[0] and "to" not in rules[0] and int.from_bytes(bytes.fromhex(rules[0]["words"])[:8], "little") % 2**gr
    for n in sorted(int(r["sid"]) for r in rules[1:]):
        if n < 2**32 and Stream(tag, h, n).word() % 2**gr == 0:
            return n
    raise SampleFail("Grind")


Stream.__init__, Stream.bytes, core.grind, pr.HP = init, read, grind, hp


@contextlib.contextmanager
def oracle(rules):
    global RULES
    old, RULES = RULES, list(rules)
    try:
        yield
    finally:
        RULES = old


@contextlib.contextmanager
def patch(name, new, mods=(core, client, keyproof, pr)):
    old = [(m, getattr(m, name)) for m in mods if hasattr(m, name)]
    for m, _ in old:
        setattr(m, name, new)
    try:
        yield
    finally:
        for m, f in old:
            setattr(m, name, f)


def suite(name, over):
    """The suite with some bounds replaced; the keys are those of params/suites.json."""
    P = params.load(name)
    for k, x in over.items():
        x, path = int(x), k.split(".")
        if k in ("t1_sq", "t2_sq"):
            P.T2 = (x, P.T2[1]) if k == "t1_sq" else (P.T2[0], x)
        elif len(path) == 1:
            setattr(P, {"b_sq": "Bd2", "w_sq": "Wd2", "lc_sq": "CL2", "fh_sq": "Fh2"}[k], x)
        elif k == "pk.tg2":
            P.key.Tg2 = x
        elif path[3] == "f2":
            P.key.groups[int(path[2])].F2 = x
        else:
            g = P.key.groups[int(path[2])]
            g.bd = list(g.bd)
            g.bd[int(path[4])] = x
    return P


def unif_run(P, tag, seed, sid, n, tries):
    """Puts "tries" rejected words before the word that gives element n - 1 of Unif; all elements keep their values."""
    st, have, at = Stream(tag, seed, sid), 0, 0
    while have < n:
        w = st.words(n - have)
        have += int(((w & U64(2**P.qb - 1)) < U64(P.q)).sum())
        at += len(w)
    return [rule(tag, [P.q], seed, sid, at - 1, at - 1 + tries), put(tag, seed, sid, at - 1 + tries, [int(w[-1])])]


def query_words(tag, h, nonce, C):
    st, seen = Stream(tag, h, nonce), set()
    ws = [st.word()]
    while len(seen) < C.l:
        ws.append(st.word())
        seen.add(ws[-1] % C.D)
    return ws


def query_run(tag, h, nonce, C, tries):
    """The same for the last position of Query. The rule names no sid, so it starts after word 0."""
    ws = query_words(tag, h, nonce, C)
    at = len(ws) - 1
    return [rule(tag, [ws[1] ^ (1 << 63)], h, None, at, at + tries), put(tag, h, None, at + tries, [ws[at]])]


def lenient_unif(st, q, n):
    out, mask = [np.zeros(0, U64)], U64(2**q.bit_length() - 1)
    while n:
        w = st.words(n) & mask
        out.append(w[w < U64(q)])
        n -= len(out[-1])
    return np.concatenate(out)


def lenient_query(tag, h, nonce, gr, D, l):
    st, seen = Stream(tag, h, nonce), set()
    assert st.word() % 2**gr == 0
    while len(seen) < l:
        seen.add(st.word() % D)
    return sorted(seen)


def digits(lad, y, lim):
    """Base samples of size at most lim that the ladder turns into y, or None."""
    if not lad:
        return [y] if abs(y) <= lim else None
    z1, z2 = lad[-1]
    top = lim
    for a, b in lad[:-1]:
        top = a * top + lim * b
    for x in sorted(range(-lim, lim + 1), key=lambda x: abs(y - z2 * x)):
        if (y - z2 * x) % z1 == 0 and abs(y - z2 * x) <= z1 * top:
            d = digits(lad[:-1], (y - z2 * x) // z1, lim)
            if d:
                return d + [x]


def gauss_words(lad, values):
    """Words from which Gauss returns the given values."""
    pool, xs = [], []
    for y in values:
        for x in digits(lad, y, 95) or digits(lad, y, 255):
            m = abs(x)
            if m >= 96:
                pool.append(samplers.SLOW[m - 1])
            u = 2**31 - 1 if m >= 96 else samplers.FAST[m - 1] if m else 0
            xs.append(2 * u + (x < 0))
    assert len(pool) <= 16
    pool += [0] * (16 - len(pool))
    xs += [0] * (len(xs) % 2)
    return [w for u in pool for w in (2 * u % 2**64, 2 * u >> 64)] + [xs[i] + (xs[i + 1] << 32) for i in range(0, len(xs), 2)]


def sparse(tag, seed, sid, words):
    """Rules for a stream that has these words and then zeros."""
    out, i = [rule(tag, [0], seed, sid)], 0
    while i < len(words):
        j = i
        while j < len(words) and words[j]:
            j += 1
        if j > i:
            out.append(put(tag, seed, sid, i, words[i:j]))
        i = j + 1
    return out
