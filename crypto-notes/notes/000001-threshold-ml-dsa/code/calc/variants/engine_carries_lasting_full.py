#!/usr/bin/env python3
"""Three plays on Multiply of the session on a lasting engine key, at the constants of the late form at degree 1,024 (proofs/glaze-lasting-pool.md, Table 3).

Run: python3 engine_carries_lasting_full.py
Party 0 is honest. The coordinator and 16 further signers of a key for 17 are corrupt. They read their own stores and the messages of party 0, and only the judge
reads its state. Multiply runs with carries or without. With carries a party keeps its padded term and sends its top digit in base 17, by steps 3 to 5 in section 1 of
proofs/engine-carries.md with Q for Q1. All slots are hidden.
1. A long shift with K4 dropped. Q is 1 modulo 2,048, so X^1024 + 1 has 64 factors X^16 - eta. The shift is the cofactor of one of them. Then 64 coefficients of the
   term are known multiples of one residue, and their top digits fix it, by one lattice of dimension 64. A sample gives 16 exact equations on the key.
2. A short shift that passes K3 and K4, with the mask pm dropped. Digits near the edge of a cell tell on which side of a threshold a known linear form in the phase lies.
3. Copies of party 0, made after Upload, under all tests. The first branch shows G, so cheaters fit their masks to it and long shifts pass.
Real: steps 0 to 6 of party 0 on _lasting_full.py, with rows, column tests, K2, K3 and K4. Ideal: the dealt store and the hashes. Digits of columns have 3 bits
in place of 11, which no play uses, since the cheaters open true rows.
"""
import copy
from math import log2
from multiprocessing import Pool

import numpy as np
from numba import njit

from _inputs_kit import Net, step
from _lasting_full import *

T, R, M = 17, 16, 64  # signers; the degree of a factor; multiples of one residue
F = Form("late 1024")
Q, DEG, RANK, CUT, OF = F.Q, F.deg, F.rank, F.t, F.Q // (2 * T)
PSI = next(y for y in (pow(a, (Q - 1) // (2 * DEG), Q) for a in range(2, 99)) if pow(y, DEG, Q) == Q - 1)  # a root of X^1024 + 1
ZETA = pow(PSI, R, Q)  # a root of Y^64 + 1
ring = F.ring


def times(x, y): return ring.back(ring.mul(ring.to(F.cut(x)), ring.to(F.cut(y))), Q).reshape(-1)
def inner(a, x): return ring.back(ring.add(ring.mul(a, x[:, None, :RANK]), 2), Q).reshape(-1)
def ds(p, x): return (ring.back(ring.add(ring.mul(F.squares(p.disk.name, p.sid, p.n), x[:, None, RANK:]), 2), Q).reshape(-1) - 2 * times(p.sum, inner(p.a, x))) % Q


class Signer(Engine):
    """Each party has a net of its own, so that all draws of a session follow from its start."""

    def __init__(s, i, disk, samples, carries, seed, drop=(), corrupt=False):
        super().__init__(Net([seed, i], drop), i, disk)
        s.net.room, s.corrupt, s.carries = {}, corrupt, carries
        s.task, s.n, s.G, s.opened = ("late", samples, carries), samples * DEG, 1, []

    def upload(s, **m):
        s.nz = chain(copy.deepcopy(s.net.rng), F.r["nz"], s.n)  # the first draw of Upload, kept for the judge
        return super().upload(**m)

    @step("hand")
    def multiply(s, hand):
        if not s.carries:
            return Engine.multiply(s, hand=hand)
        s.turn(5)
        if not s.corrupt:
            s.need(K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z) - s.g.dot(s.sum - s.ct + s.pad), "early test"))
        ph, of = ring.to(F.cut(s.ph), 80), Q // (2 * len(s.S)) * (s.i == s.S[0])
        ow, pm = ring.exact(ring.mul(ph, ph)).reshape(-1), chain(s.net.rng, F.r["pm"], s.n) * s.keeps("mask")
        pf = s.lam * ds(s, s.own[0]) - ow + pm + times(s.sum, s.sum) * (s.i == s.S[0]) + s.zs(s.n, "product", s.dg)
        X = (pf + of) % Q - of
        s.ps, s.at = X - pm + ow, 6
        return len(s.S) * (X + of) // Q

    def twin(s):
        t = copy.copy(s)
        t.net, t.marks, t.sent = copy.deepcopy(s.net), set(s.marks), s.sent.copy()
        t.at = None if s.keeps("no copy") else s.at
        return t


class Session:
    """Party 0 and the cheaters, who pad and commit toward party 0 only. The coordinator picks the sum of samples so that delta of section 4 is its shift, up to the grid."""

    def __init__(x, disk, samples, carries, seed, drop=()):
        F.memo.clear()
        x.p = [Signer(i, disk, samples, carries, seed, drop, i > 0) for i in range(T)]
        x.bad, S = x.p[1:], list(range(T))
        nonces = {p.i: p.start(S=S, task=p.task) for p in x.p}
        for p in x.bad:
            p.o = [0]
        x.up = [p.upload(nonces=nonces) for p in x.p]
        x.bare = ((x.up[0]["ct"] << CUT) + (1 << CUT - 1) + sum(p.pad for p in x.bad)) % Q  # the sample of party 0 without its pad
        x.ax, x.y = sum(p.ax for p in x.bad) % Q, x.p[1].y

    def run(x, shift, how="short", G=None, until="multiply"):
        """how: the projection that the coordinator returns, short (as if there were no shift) or true. With G party 1 fits its masks to the shift."""
        h, one, bad = x.p[0], x.p[1], x.bad
        ct = ((x.bare + x.ax + shift - (T << CUT - 1) + (1 << CUT - 1)) % Q) >> CUT
        x.delta = cen(((ct << CUT) + (T << CUT - 1) - x.bare - x.ax) % Q, Q)
        long = x.delta - cen((x.delta - shift) % Q, Q)
        hand = {p.i: x.up[p.i]["hand"][0] for p in bad}
        if G is not None:
            one.y = cen((x.y - G.astype(object).dot(long)) % Q, Q)
            one.vals = np.concatenate([one.y % Q, one.vals[F.m:]])
            rows = F.rows(one.vals)
            diff, more, tag, cov = one.commit(0, rows, [one.toward(0, 1, ("cover", 0))[0]], "rows")
            one.fresh_rows[0], hand[1] = (one.vals, rows, tag, cov), (diff, more, one.tag(1, 0, 1, one.sid, diff, more))
        cm = {i: u["cm"] for i, u in enumerate(x.up)}
        for p in bad:
            p.at, p.dg, p.ph, p.y = 1, p.sid, 0 * p.ph, p.y if G is None or p is not one else x.y
        echo = lambda out: lambda p: {j: (o[0], o[1], o[2].get(p.i)) for j, o in out.items()}

        def each(name, msg):
            out = {p.i: getattr(p, name)(**msg(p)) for p in x.p}
            return None if out[0] is None else out
        out = each("toss1", lambda p: dict(ct=ct, cm=cm, hand=hand if p is h else {}, more=None))
        out = out and each("project", lambda p: dict(got=echo(out)(p)))
        if out is None or until == "project":
            return out
        rest = x.delta if how == "true" else x.delta - long
        z = out[0] + sum(p.y for p in bad) + one.gm.astype(object).dot(rest)
        out = each("toss2", lambda p: dict(z=z))
        out = out and each("early", lambda p: dict(got=echo(out)(p)))
        return out and h.multiply(hand={p.i: out[p.i][0] for p in bad})

    def known(x, joint):
        """All of the term of party 0 but 2 delta ph and its mask. joint is the sum of the cheaters' weighted shares."""
        p = x.p[1]
        return (times(x.delta % Q, x.delta % Q) - ds(p, joint) - sum(b.zs(p.n, "product", p.dg) for b in x.bad)) % Q

    def middle(x, sent):
        """The term of party 0 that the message points to."""
        return ((2 * sent + 1) * Q // (2 * T) - OF) % Q if x.p[1].carries else (P * sent * Q >> bt(T)) % Q

    def why(x): return x.p[0].net.refused[-1][2] + (", with a mark" if x.p[0].marks else ", with no mark")


@njit
def lll(b):
    n = b.shape[0]
    u, mu, r, c, k = np.eye(n), np.zeros((n, n)), np.zeros(n), np.zeros(n), 1
    c[0] = b[0] @ b[0]
    while k < n:
        moved = True
        while moved:
            moved = False
            for j in range(k):
                r[j] = b[k] @ b[j] - mu[j, :j] @ r[:j]
                mu[k, j] = r[j] / c[j]
            for j in range(k - 1, -1, -1):
                if abs(mu[k, j]) > 0.51:
                    x, moved = np.rint(mu[k, j]), True
                    b[k] -= x * b[j]
                    u[k] -= x * u[j]
                    mu[k, :j] -= x * mu[j, :j]
                    mu[k, j] -= x
        c[k] = b[k] @ b[k] - mu[k, :k] @ r[:k]
        if c[k] + mu[k, k - 1] ** 2 * c[k - 1] < 0.99 * c[k - 1]:
            for a in (b, u):
                t = a[k].copy()
                a[k] = a[k - 1]
                a[k - 1] = t
            k = max(k - 1, 1)
            c[0] = b[0] @ b[0]
        else:
            k += 1
    return u


def lattice():
    """A reduced basis of the vectors (v / ZETA^k modulo Q, k < 64). The weight of the first coordinate falls in steps, so that double precision serves."""
    B = np.zeros((M, M), object)
    B[range(M - 1), range(1, M)] = Q
    B[-1] = [pow(ZETA, -k, Q) for k in range(M)]
    for up in range(130, -1, -10):
        B = np.array([obj(row) for row in lll(np.array([[(int(v) << up * (j == 0)) / Q for j, v in enumerate(row)] for row in B]))]).dot(B)
    return B[:, 0], *np.linalg.qr(np.array([[int(v) / Q for v in row] for row in B]).T)


def residues(t):
    """For each row of t, which lies near a lattice vector, the residue v. A row that nearest planes miss is turned, which multiplies v by a power of ZETA, and tried again."""
    first, q, r = LATTICE
    out, missed = [None] * len(t), np.arange(len(t))
    for turn in range(M):
        y = np.concatenate([t[missed, turn:], -t[missed, :turn]], 1) @ q
        c = np.zeros(y.shape)
        for i in range(M - 1, -1, -1):
            c[:, i] = np.rint(y[:, i] / r[i, i])
            y[:, :i + 1] -= c[:, i:i + 1] * r[:i + 1, i]
        near = np.linalg.norm(y, axis=1) < 0.25
        for k, row in zip(missed[near], c[near]):
            out[k] = obj(row).dot(first) * pow(ZETA, turn, Q) % Q
        missed = missed[~near]
        if not len(missed):
            return out


def solve(A, b):
    rows = [list(a) + [y] for a, y in zip(A, b)]
    for c in range(len(rows)):
        inv = pow(int(rows[c][c]), -1, Q)
        rows[c] = [v * inv % Q for v in rows[c]]
        rows = [r if r is rows[c] else [(v - r[c] * w) % Q for v, w in zip(r, rows[c])] for r in rows]
    return [r[-1] for r in rows]


def fold(v, e):
    """Polynomials modulo X^16 - ZETA^e, at the 16 roots of this factor. The roots are PSI^(e + 128 k)."""
    low = v.reshape(-1, M, R).transpose(0, 2, 1).dot(obj(pow(ZETA, e * q, Q) for q in range(M))) % Q
    return at_roots(low, e)


def at_roots(low, e): return low.dot(np.array([[pow(PSI, (e + 2 * M * k) * i, Q) for k in range(R)] for i in range(R)], object)) % Q


def cofactor(e):
    v = obj([0] * DEG)
    v[::R] = [pow(ZETA, e * (M - 1 - q), Q) for q in range(M)]
    return v


def long_shift(number, carries=True, drop=("K4",), how="short"):
    """One session of 16 samples, eight on each of two factors. It gives the weighted share of party 0 at 32 roots, or the reason for a refusal."""
    es = [4 * number + 1] * RANK + [4 * number + 3] * RANK
    x = Session(DISK, len(es), carries, number, drop)
    sent = x.run(np.concatenate([cofactor(e) for e in es]), how)
    if sent is None:
        return x.why()
    assert not x.p[0].marks
    y, t = cen((x.middle(sent) - x.known(JOINT)) % Q, Q).reshape(len(es), M, R), np.zeros((len(es), R, M))
    for j, e in enumerate(es):
        for q in range(M):
            t[j, :, e * q % M] = (y[j, q] / Q).astype(float) * (-1) ** (e * q // M)
    v = residues(t.reshape(-1, M))
    if v is None:
        return "a residue is not fixed"
    a, out = F.res(x.p[1].n * RANK, "vec", DISK.name, x.p[1].sid).reshape(len(es), -1), {}
    for first in (0, RANK):
        e, rows = es[first], range(first, first + RANK)
        ph = at_roots(obj(v).reshape(len(es), R)[first:first + RANK] * pow(2 * pow(ZETA, e * (M - 1), Q), -1, Q) % Q, e)
        A, b = [fold(a[j], e) for j in rows], fold(x.bare.reshape(len(es), -1)[first:first + RANK], e) - ph
        out.update({e + 2 * M * k: solve([m[:, k] for m in A], b[:, k]) for k in range(R)})
    return out


def backward(values):
    """Coefficients from the values at PSI^1, PSI^3, ..."""
    power = obj(pow(PSI, -k, Q) for k in range(2 * DEG))
    return np.array([values.dot(power[(2 * np.arange(DEG) + 1) * i % (2 * DEG)]) * pow(DEG, -1, Q) % Q for i in range(DEG)], object).T


def edges(seed, drop, used=16):
    """A shift by one constant on each sample that is used, at three quarters of the length that K3 allows. For each digit with an edge within reach, the cheaters name the side on which the cross term 2 delta ph lies.
    The phase is the noise less the residue res, which Lemma 4 hands out, so the judge also counts what res alone would tell."""
    n, c = 16, int(0.75 * (16 * F.r["b1"] / (used * F.m * 128**2)) ** 0.5)
    x = Session(DISK, n, True, seed, drop)
    sent = x.run(obj((np.arange(n * DEG) % DEG == 0) & (np.arange(n * DEG) < used * DEG)) * c, "true")
    if sent is None:
        return [0] * 8
    at = (x.known(JOINT) + OF) % Q * T
    edge = (at + Q // 2) // Q
    gap = edge * Q - at
    named = {k: sent[k] == edge[k] % T for k in range(used * DEG) if abs(gap[k]) < T * c << CUT}
    whole, noise = (cen(times(2 * x.delta % Q, v % Q), Q)[:used * DEG] for v in (x.p[0].ph, x.p[0].nz))
    true = {k: T * whole[k] >= gap[k] for k in named}
    guesses = named, {k: gap[k] <= 0 for k in named}, {k: T * (whole[k] - noise[k]) >= gap[k] for k in named}  # by the digit, with no message, and by res alone
    sizes = [log2(y * T / Q) for v in (noise, whole) for y in (v.astype(float).std(), abs(v).max())]
    return len(named), *(sum(g[k] == true[k] for k in named) for g in guesses), *sizes


def branches(drop, base=8, count=5):
    """Multiply without carries. Two branches on short shifts give the phase modulo P, and each further one three bits more, against the first, where the masks cancel."""
    x = Session(DISK, RANK, False, 99, drop)
    twins, unit = [x.p[0].twin() for _ in range(count + 1)], obj(np.arange(RANK * DEG) % DEG == 0)
    sent = x.run(0 * unit, "true")
    G, first, known, delta = x.p[1].gm, sent, x.known(JOINT), x.delta
    x.p[0] = twins.pop()
    sent = x.run(unit << CUT, "true")
    if sent is None:
        return x.why()
    b, k = bt(T), (x.known(JOINT) - known) * pow(P, -1, Q) % Q
    gap = -Q * ((2 * P * ((sent - first - ((k << b + 1) + Q) // (2 * Q)) % (1 << b)) + (1 << b)) >> b + 1)
    low = gap * pow(2 * int((x.delta - delta)[0]), -1, P) % P
    for e in range(count):
        x.p[0], scale = twins.pop(), P * base**e
        sent = x.run(unit * (Q // (2 * scale * base)), G=G)
        if sent is None:
            return x.why()
        rest = (x.middle(sent) - x.known(JOINT) - x.middle(first) + known - Q * low // (scale * base)) % Q
        low = low + scale * ((2 * base * rest + Q) // (2 * Q) % base)
    ax = (x.bare - cen(low, P * base**count)).reshape(RANK, -1)
    a, out = F.res(RANK * DEG * RANK, "vec", DISK.name, x.p[1].sid).reshape(RANK, -1), {}
    for e in range(1, 2 * M, 2):
        A, b = [fold(row, e) for row in a], fold(ax, e)
        out.update({e + 2 * M * k: solve([m[:, k] for m in A], b[:, k]) for k in range(R)})
    return out


def exact():
    """All 17 parties of a Session run Multiply with carries, on no shift. The kept terms less Q times the carry add up to the square of the total phase."""
    x = Session(DISK, 2, True, 7)
    for p in x.bad:
        p.keeps = lambda rule: rule == "mask"
    cy = x.run(obj([0] * 2 * DEG), "true") + sum(p.multiply(hand=None) for p in x.bad)
    ph = ring.to(F.cut(x.p[0].ph + x.delta), 80)
    own = sum(p.ps for p in x.p) - Q * -(-cy // T)
    return all(own == ring.exact(ring.mul(ph, ph)).reshape(-1))


def key_from(values): return cen((backward(np.array([values[k] for k in range(1, 2 * DEG, 2)], object).T).reshape(-1) + OTHERS) % Q, Q)


DISK = Disk(F, Net(1), T, T)
SUM = sum(F.weight(list(range(T)), j) * ring.back(DISK.share(j)[0], Q) for j in range(1, T)) % Q
JOINT, OTHERS, LATTICE = ring.to(SUM), SUM[:RANK].reshape(-1), lattice()
DISK.share(0)


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    check("Decode with carries: on two samples with no shift the 17 kept terms, less Q times the carry, add up to the square of the total phase", exact())
    print("bits of a message for one coefficient, outside the class modulo P: %.2f with carries and %.2f without; the phase is spread over 2^%d values" % (log2(T), bt(T) - log2(P), CUT))
    with Pool(4) as pool:
        jobs = [pool.apply_async(f, a) for f, a in [(long_shift, (0, True, ())), (long_shift, (0, True, (), "true")), (long_shift, (0, False, ())), (long_shift, (0, False)),
                                                    (branches, ((),)), (branches, (("no copy",),))] + [(edges, (s, d)) for d in (("mask",), ()) for s in (1, 2, 3)] + [(edges, (4, (), 1))]]
        got = pool.map(long_shift, range(M // 2), 1)
        out = [j.get() for j in jobs]
    true = {e + 2 * M * k: list(v) for e in (1, 3) for k, v in enumerate(fold((DISK.sk - OTHERS) % Q, e).T)}
    check("control, a long shift under all rules: a short projection ends at %s, and the true one at %s; without carries the first ends at %s" % tuple(out[:3]), out[:3] == ["K4, with no mark", "K3, with no mark", "K4, with no mark"])
    check("K4 dropped, no carries: one session of 16 samples gives 256 exact equations, which fix the key at 32 of 1,024 roots", out[3] == true)
    check("K4 dropped, carries: the same", got[0] == true)
    check("K4 dropped, carries: 32 such sessions, none with a mark, give all 8,192 entries of the key", all(isinstance(g, dict) for g in got) and all(key_from({k: v for g in got for k, v in g.items()}) == DISK.sk))
    check("control, no copy: a second branch ends at %s" % out[4], out[4] == "order, with no mark")
    check("copies after Upload, all tests on, no carries: seven branches of one session of eight samples give all 8,192 entries of the key", isinstance(out[5], dict) and all(key_from(out[5]) == DISK.sk))
    for name, runs, want in (("mask dropped", out[6:9], True), ("control, mask kept", out[9:12], False)):
        n, right, blind, by_res = (sum(r[k] for r in runs) for k in range(4))
        check("%s: three sessions of 16 samples pass K3 and K4, and the digits name the right side of a threshold in %d of %d cases (a guess with no message in %d, one from res in %d)" % (name, right, n, blind, by_res),
              all(r[0] for r in runs) and (right == n > by_res + 5 if want else right < blind))
    for name, r in (("on 16 samples", out[6]), ("on one sample", out[12])):
        check("cross term over a cell, for a shift %s that passes K3 and K4: deviation 2^%.1f and largest 2^%.1f on the noise, 2^%.1f and 2^%.1f on the phase" % (name, *r[4:]), r[0] > 0)
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
