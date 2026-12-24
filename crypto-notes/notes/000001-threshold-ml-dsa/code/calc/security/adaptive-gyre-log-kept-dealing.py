#!/usr/bin/env python3
"""Three moves on a dealing that is kept (security/machinery.md, section 5.3, and "The lasting dealing" in proofs/adaptive-gyre.md).

Run: python3 adaptive-gyre-log-kept-dealing.py   (about three minutes on four cores)

N = 3f + 1 positions hold shares of s1 at degree f + a, with a = f, as in specs/gyre-async.md. A dealing has degree f, a salted leaf for each position, and a header with
one masked combination over F_q[X]/(X^e - 10) under the weights of rule D5. Real: a key of ML-DSA-65, all 1,280 values, SHAKE256 and OpenSSL's verifier.
Ideal: private links, and the uniform values of a session, which come from a box. A root hashes the list of its leaves. Left out: streams, repair, the log, the commitments of the
specified form, and of the lasting dealing the digest, step 3 and the test of step 4. In parts 1 and 2 two members test each dealing.

Parts 1 and 2 play the variant in which a new party brings its own mask. It deals the mask to the members, and they show its share less the mask. A position whose dealing
has not come has its share shown, up to a of them. The adversary holds f machines, which are members and new parties, and the network. The counts of headers in part 2 are the
least that elimination alone can use, (1,280 + e) / e. Since s1 is short, a search on the last few unknowns needs fewer.
Part 3 plays the lasting dealing, in which a party deals its share once and sends the same points in each session. There the adversary reads memories and holds no machine.
"""
from multiprocessing import get_context

import numpy as np

import _mldsa65 as stock
from _adaptive_plays import H, Q, at, read, report, the_key, uniform

D = 1280


def times(a, b):
    """The product in F_q[X]/(X^e - 10) of one element a with each row of b."""
    e, out = len(a), np.zeros((len(b), 2 * len(a)), dtype=np.int64)
    for i in range(e):
        out[:, i:i + e] = (out[:, i:i + e] + a[i] * b) % Q
    return (out[:, :e] + 10 * out[:, e:]) % Q


def products(count, e, digest):
    """Row u is the product of the challenges at the one bits of u."""
    rows = np.eye(1, e, dtype=np.int64)
    for c in uniform((count.bit_length(), e), "challenges", digest):
        rows = np.concatenate([rows, times(c, rows)])
    return rows[:count]


def first_call(f, e, h):
    """Call 0 and the weights of the columns. Column 0 holds the mask of the combination, and the values fill the columns from 1 on, f + 1 to each."""
    call = H("call 0", h["sid"], h["j"], H("root", *h["leaves"]))
    return call, products(-(-D // (f + 1)) + 1, e, call)[1:]


def matrix(f, e, h):
    """The e x 1,280 matrix of the combination of a header."""
    call, columns = first_call(f, e, h)
    places = products(f + 1, e, H("call 1", call, H("totals", *h["sums"])))
    return np.stack([times(b, columns) for b in places], 1).reshape(-1, e)[:D].T


def total(f, columns, chi, point):
    """The weighted sum of the columns of one position."""
    out = columns.T @ np.append(point, np.zeros(-D % (f + 1), dtype=np.int64)).reshape(-1, f + 1) % Q
    out[:, 0] = (out[:, 0] + chi) % Q
    return out


def deal(n, f, e, sid, j, value, chi0, source, salt):
    """A dealing of value under the mask chi0. source gives the upper coefficients, and salt the salts of the leaves. Returns the header and the private part of each position."""
    poly = np.concatenate([[value], uniform((f, D), source, "values")])
    chi = np.concatenate([[chi0], uniform((f, e), source, "combination")])
    part = {l: (at(poly, l), at(chi, l), H(salt, l)) for l in range(1, n + 1)}
    h = dict(sid=sid, j=j, leaves=[H("leaf", sid, j, l, s, c, x) for l, (x, c, s) in part.items()])
    columns = first_call(f, e, h)[1]
    h["sums"] = [H("total", s, total(f, columns, c, x)) for x, c, s in part.values()]
    return h | dict(sigma=(chi + poly @ matrix(f, e, h).T) % Q), part


def passes(f, e, sid, j, h, l, part):
    """The test of member l on its part, under the names that it holds."""
    (x, c, s), h = part, h | dict(sid=sid, j=j)
    w = matrix(f, e, h)
    return (H("leaf", sid, j, l, s, c, x) == h["leaves"][l - 1] and len(h["sigma"]) == f + 1 and (at(h["sigma"], l) == (c + w @ x) % Q).all()
            and H("total", s, total(f, first_call(f, e, h)[1], c, x)) == h["sums"][l - 1])


class Committee:
    """The machines, their seeds and the key. off names the rules that are dropped."""

    def __init__(g, f, seed, off=()):
        g.f, g.n, g.d, g.off, g.rng = f, 3 * f + 1, 2 * f, off, np.random.default_rng(seed)
        g.e = 12 if g.n <= 26 else 16
        g.key, g.all = stock.Key(g.rng), range(1, g.n + 1)
        g.seed = {j: g.rng.bytes(64) for j in g.all}

    def box(g, value=None):
        """The points of a sharing at degree f, of a uniform value if none is given."""
        poly = g.rng.integers(0, Q, (g.f + 1, D))
        poly[0] = poly[0] if value is None else value
        return {l: at(poly, l) for l in g.all}

    def shares(g):
        """Step 1 of a resharing: each member's point of the share of each position."""
        values = [g.box(g.key.s1.reshape(-1) % Q)] + [g.box() for _ in range(g.d)]
        return {l: {j: at(np.array([v[l] for v in values]), j) for j in g.all} for l in g.all}

    def own_mask(g, j, sid):
        """A start of new party j in the variant. Mask, polynomials and salts come from its seed."""
        salt = H(g.seed[j], sid, "salts") if "same bytes" not in g.off else g.rng.bytes(64)
        chi = uniform(g.e, g.seed[j], sid, "chi", salt if "chi reads the salt" in g.off else b"")
        mask = uniform(D, g.seed[j], sid if "session" not in g.off else b"", "mask")
        return deal(g.n, g.f, g.e, sid, j, mask, chi, H(g.seed[j], sid, "polynomials", chi), salt), mask

    def reshare(g, sid, held_back, corrupt):
        """One resharing of the variant. Returns what the adversary sees: offsets, headers, and the shares that are shown or its own."""
        assert len(held_back) <= g.d - g.f and len(corrupt) <= g.f
        points, offset, header, known = g.shares(), {}, {}, {}
        for j in g.all:
            if j in held_back:
                known[j] = read({l: points[l][j] for l in g.all[:g.f + 1]})
                continue
            (header[j], part), mask = g.own_mask(j, sid)
            assert all(passes(g.f, g.e, sid, j, header[j], l, part[l]) for l in (1, g.n))
            shown = {l: (points[l][j] - part[l][0]) % Q for l in g.all}
            offset[j] = read(dict(list(shown.items())[:g.f + 1]))
            if j in corrupt:
                known[j] = (offset[j] + mask) % Q
        return offset, header, known


def two_resharings(f, seed, off, change):
    g = Committee(f, seed, off)
    order = [int(j) for j in g.rng.permutation(g.all)]
    corrupt, first, h = order[:f], order[f:2 * f], order[-1]
    second = first[1:] + [order[2 * f]] if change else first
    (x1, _, k1), (x2, _, k2) = g.reshare(b"session 1", first, corrupt), g.reshare(b"session 2", second, corrupt)
    a, b = stock.lagrange([0] + list(k1), h), stock.lagrange([0] + list(k2), h)
    if a[0] == b[0]:
        return False        # the difference does not read the value at 0
    rest = sum(w * v % Q for w, v in zip(a[1:], k1.values())) - sum(w * v % Q for w, v in zip(b[1:], k2.values()))
    return the_key(g.key, (x1[h] - x2[h] - rest) % Q * pow(a[0] - b[0], -1, Q) % Q)


def headers(f, seed, off, count):
    g = Committee(f, seed, off)
    order = [int(j) for j in g.rng.permutation(g.all)]
    seen = [g.own_mask(order[-1], b"session 1")[0][0] for _ in range(count - 1)]
    offset, last, known = g.reshare(b"session 1", order[f:2 * f], order[:f])
    seen = list({H(*h["leaves"]): h for h in seen + [last[order[-1]]]}.values())
    rows = np.concatenate([np.concatenate([matrix(f, g.e, h), np.eye(g.e, dtype=np.int64)], 1) for h in seen])
    x, _ = stock.solve(rows, np.concatenate([h["sigma"][0] for h in seen])) if len(rows) >= D + g.e else (None, None)
    return len(seen), x is not None and the_key(g.key, read(known | {order[-1]: (offset[order[-1]] + x[:D]) % Q}))


def images(f, seed, lasting, reads, sessions, shown=0):
    """reads memories of distinct machines, taken in so many sessions. A memory holds the own share and the points that all dealers sent in its session."""
    g = Committee(f, seed)
    points, order = g.shares(), [int(j) for j in g.rng.permutation(g.all)]
    share = {j: read({l: points[l][j] for l in g.all[:f + 1]}) for j in g.all}
    chi = {j: g.rng.integers(0, Q, g.e) for j in g.all}
    public, dealers = {j: share[j] for j in order[:shown]}, order[shown:]

    def session(sid):
        if lasting:
            return {j: deal(g.n, f, g.e, b"the resharing", j, share[j], chi[j], *[H(g.seed[j], "the resharing", share[j], chi[j], k) for k in "ab"]) for j in dealers}
        return {j: deal(g.n, f, g.e, sid, j, share[j], g.rng.integers(0, Q, g.e), *[H(g.seed[j], sid, g.rng.bytes(32), k) for k in "ab"]) for j in dealers}

    names = [b"session %d" % s for s in range(sessions)]
    runs, own, got = [session(sid) for sid in names], {}, {j: {} for j in dealers}
    for i, l in enumerate(order[::-1][:reads]):
        own[l] = share[l]
        for j, (header, part) in runs[i % sessions].items():
            assert passes(f, g.e, b"the resharing" if lasting else names[i % sessions], j, header, l, part[l])
            got[j][l] = part[l][0]
    known = public | own
    more = {j: read(p) for j, p in got.items() if j not in known}
    return the_key(g.key, read(dict(list((known | more).items())[:g.d + 1])))


def call(job): return job[0](*job[1:])


if __name__ == "__main__":
    pool = get_context("fork").Pool(4)
    count = lambda fn, f, *a, runs=3: sum(pool.map(call, [(fn, f, 100 * f + s, *a) for s in range(runs)]))
    print("1. Two resharings to one committee; the adversary takes the difference of the two offsets of one honest party")
    for f in (1, 4, 8, 33):
        report("event", f"f = {f}: the mask reads the seed alone, and one shown position changes", count(two_resharings, f, ("session",), True), 3)
        report("control", f"f = {f}: the mask reads the name of the session too", count(two_resharings, f, (), True), 3)
        report("control", f"f = {f}: the mask reads the seed alone, and the same positions are shown, so the value at 0 cancels", count(two_resharings, f, ("session",), False), 3)
    print("2. One honest party is started again and again in one session; the adversary solves for its mask from the headers")
    jobs = [(kind, text, f, off, need) for f, need in ((8, 108), (33, 81)) for kind, text, off in (
        ("event", "fresh salts, and the mask of the combination repeats", ("same bytes",)), ("control", "salts from the seed", ()),
        ("control", "fresh salts, and the mask of the combination reads them", ("same bytes", "chi reads the salt")))]
    for (kind, text, f, _, starts), (seen, won) in zip(jobs, pool.map(call, [(headers, f, 7, off, k) for _, _, f, off, k in jobs], 1)):
        report(kind, f"f = {f}, degree {12 if f < 9 else 16}, {starts} starts, distinct headers {seen}: {text}", int(won), 1)
    print("3. Memories of machines, read in sessions on one output")
    for f in (1, 4, 8):
        report("event", f"f = {f}: lasting dealing, f + 1 memories from f + 1 sessions", count(images, f, True, f + 1, f + 1), 3)
        report("control", f"f = {f}: lasting dealing, f memories", count(images, f, True, f, f), 3)
        report("control", f"f = {f}: a fresh dealing in each session, f + 1 memories from f + 1 sessions", count(images, f, False, f + 1, f + 1), 3)
        report("event", f"f = {f}: a fresh dealing in each session, f + 1 memories from one session", count(images, f, False, f + 1, 1), 3)
        report("event", f"f = {f}: a fresh dealing in each session, f + 1 memories from f + 1 sessions, beside a shown shares", count(images, f, False, f + 1, f + 1, f), 3)
