#!/usr/bin/env python3
"""Counts and plays for proofs/glaze-lasting-repeats.md: what a repeated start or a clone shows on the lasting engine key, late form at degree 256.

Run: python3 glaze_lasting_repeats.py
1. The conditions that the propositions read.
2. Proposition 4 on the steps 0 to 6 of _lasting_full.py: party 0 is honest, 16 signers cheat, and three runs on one name give the engine key.
   The store is dealt, hashes are ideal, and digits have 3 bits in place of 11, which the play does not use, since the cheaters open true rows.
3. Proposition 5, first part, on the true Q: what two calls of Check on one group show to a reader of the handed messages, with all pads hidden.
4. Proposition 5, second part, on a model with primes of 13 and 14 bits for P and Q: the rank of these equations on the 8,192 values of a share, on the layout of row 142 with the tree.
5. The share of the link: two calls on two attempts of one block, on the true P.
"""
import copy
from math import ceil, log2
from multiprocessing import Pool

import numpy as np
from numba import njit

from _inputs_kit import Net
from _lasting_full import *

T = 17
F = Form("late 256")
Q, DEG, RANK, CUT = F.Q, F.deg, F.rank, F.t
ring = F.ring
BAD = []


def check(text, ok):
    print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
    BAD.extend([text] * (not ok))


def bits(s): return 40 + ceil(log2(15 * s + 1)) + (s in (2, 4))


def part_one():
    print("Part 1, conditions")
    weights = [1, 6]
    while len(weights) < 18:
        weights.append(7 * weights[-1] - weights[-2])
    phase = 2**56 + 155 * (sum(weights) + 185 * 2**42)
    check("Proposition 4: the table of the sampler ends at 155, so each phase lies under 2^%.2f" % log2(phase), phase < 2**57.7)
    worst = max((Q / 2**bits(s) + 2**58 * phase / P) / (Q / (2 * P)) for s in range(2, 33))
    check("Proposition 4, the short shift: error of a reading over half a step Q/P, at 2 to 32 signers: at most %.3f" % worst, worst < 1)
    worst = max(Q / 2**bits(s) / 2**58 / (P / 2) for s in range(2, 33))
    check("Proposition 4, the long shift: error on a phase over P/2: at most 2^%.1f; no wrap, 2^58 times a phase over Q/2: 2^%.1f" % (log2(worst), log2(2**58 * phase / (Q / 2))), worst < 1 and 2**58 * phase < Q / 2)
    check("Proposition 4: the long shift adds P to a sum of 75 bits: 2^%.1f" % (log2(P) - 75), P < 2**75)
    check("Proposition 4: 32 samples are singular at some root with chance 2^%.1f" % log2(256 / (Q - 1)), 256 / (Q - 1) < 2**-123.9)
    check("Proposition 5: a uniform matrix of 2l by 2l is singular with chance 2^%.1f, and two values of beta meet with 2^%.0f at l = 3" % (log2(1 / (Q - 1)), -3 * log2(Q)), 1 / (Q - 1) < 2**-131.9 and 3 * log2(Q) > 395.9)
    for name, w, rows in (("plain", 25, 53), ("tossed", 26, 52)):
        miss = rows * 2**w * ((w - 1 + 5 - 5) / (P - 2**20 - 10)) ** 5
        check("Proposition 6, %s: a second list of bits fits a row with chance 2^%.1f in all; two points meet with 2^%.1f" % (name, log2(miss), log2(25 / (P - 2**20 - 5))), miss < 2**-160)
    print("  equations on a share after k runs of a pool whose g groups are all called, g (23 l k - 2 l), and the least k for 8,192, on the layout with the tree:")
    for l in (5, 3):
        for B, g in ((5, 2), (18, 18)):
            k = next(k for k in range(2, 99) if g * (23 * l * k - 2 * l) >= 8192)
            print("    l = %d, %d blocks, %d groups, %d slots: %d at k = 2, so %d pools with one repeat each; k = %d on one pool" % (l, B, g, 604 * B + 300 * g, g * 44 * l, ceil(8192 / (g * 44 * l)), k))


def times(x, y): return ring.back(ring.mul(ring.to(F.cut(x)), ring.to(F.cut(y))), Q).reshape(-1)
def inner(a, x): return ring.back(ring.add(ring.mul(a, x[:, None, :RANK]), 2), Q).reshape(-1)
def ds(p, x): return (ring.back(ring.add(ring.mul(F.squares(p.disk.name, p.sid, p.n), x[:, None, RANK:]), 2), Q).reshape(-1) - 2 * times(p.sum, inner(p.a, x))) % Q


class Signer(Engine):
    """Each party has a net of its own, so that all draws of a run follow from its start."""

    def __init__(s, i, disk, samples, seed):
        super().__init__(Net([seed, i], ()), i, disk)
        s.net.room, s.corrupt = {}, i > 0
        s.task, s.n, s.G, s.opened = ("late", samples), samples * DEG, 1, []

    def twin(s):
        t = copy.copy(s)
        t.net, t.marks, t.sent = copy.deepcopy(s.net), set(s.marks), s.sent.copy()
        return t


class Session:
    """Party 0 and the cheaters, who pad and commit toward party 0 only. The coordinator picks the sum of samples."""

    def __init__(x, disk, samples, seed):
        x.p = [Signer(i, disk, samples, seed) for i in range(T)]
        x.bad, S = x.p[1:], list(range(T))
        nonces = {p.i: p.start(S=S, task=p.task) for p in x.p}
        for p in x.bad:
            p.o = [0]
        x.up = [p.upload(nonces=nonces) for p in x.p]
        x.bare = ((x.up[0]["ct"] << CUT) + (1 << CUT - 1) + sum(p.pad for p in x.bad)) % Q
        x.ax, x.y = sum(p.ax for p in x.bad) % Q, x.p[1].y
        x.base = ((x.bare + x.ax - (T << CUT - 1) + (1 << CUT - 1)) % Q) >> CUT

    def run(x, step, G=None, fit=True):
        """step is added to the first sum of each sample. With G the projection hides the shift, and party 1 fits its masks to it if fit holds."""
        h, one, bad = x.p[0], x.p[1], x.bad
        shift = obj(np.arange(h.n) % DEG == 0) * step
        ct = x.base + shift
        x.delta = ((ct << CUT) + (T << CUT - 1) - x.bare - x.ax) % Q
        near_part = cen((x.delta - (shift << CUT) * (G is not None)) % Q, Q)
        hand = {p.i: x.up[p.i]["hand"][0] for p in bad}
        if G is not None:
            one.vals = np.concatenate([(x.y - fit * G.astype(object).dot(shift << CUT)) % Q, one.vals[F.m:]])
            rows = F.rows(one.vals)
            diff, more, tag, cov = one.commit(0, rows, [one.toward(0, 1, ("cover", 0))[0]], "rows")
            one.fresh_rows[0], hand[1] = (one.vals, rows, tag, cov), (diff, more, one.tag(1, 0, 1, one.sid, diff, more))
        cm = {i: u["cm"] for i, u in enumerate(x.up)}
        for p in bad:
            p.at, p.dg, p.ph = 1, p.sid, 0 * p.ph
        echo = lambda out: lambda p: {j: (o[0], o[1], o[2].get(p.i)) for j, o in out.items()}

        def each(name, msg):
            out = {p.i: getattr(p, name)(**msg(p)) for p in x.p}
            return None if out[0] is None else out
        out = each("toss1", lambda p: dict(ct=ct, cm=cm, hand=hand if p is h else {}, more=None))
        out = out and each("project", lambda p: dict(got=echo(out)(p)))
        z = out[0] + sum(p.y for p in bad) + one.gm.astype(object).dot(near_part)
        out = each("toss2", lambda p: dict(z=z))
        out = out and each("early", lambda p: dict(got=echo(out)(p)))
        return out and h.multiply(hand={p.i: out[p.i][0] for p in bad})

    def known(x, joint):
        """All of the term of party 0 but twice delta times its phase and its mask."""
        return (times(x.delta, x.delta) - ds(x.p[1], joint) - sum(b.zs(b.n, "product", x.p[1].dg) for b in x.bad)) % Q


PSI = pow(5, (Q - 1) // 512, Q)


def roots(v, back=False):
    """Values at PSI^(2i + 1) along the last axis, or coefficients from them."""
    w = pow(PSI, -1, Q) if back else PSI
    if not back:
        v = v * obj(pow(w, i, Q) for i in range(DEG)) % Q
    rev = [int(format(i, "08b")[::-1], 2) for i in range(DEG)]
    v, half = v[..., rev], 1
    while half < DEG:
        tw = obj(pow(w, 2 * (DEG // (2 * half)) * k, Q) for k in range(half))
        v = v.reshape(v.shape[:-1] + (-1, 2, half))
        a, b = v[..., 0, :], v[..., 1, :] * tw % Q
        v = np.stack([(a + b) % Q, (a - b) % Q], -2).reshape(v.shape[:-3] + (DEG,))
        half *= 2
    return v * obj(pow(w, i, Q) * pow(DEG, -1, Q) % Q for i in range(DEG)) % Q if back else v


def solve_all(A, b):
    """256 systems side by side. A is rows by columns by roots."""
    M = np.concatenate([A, b[:, None]], 1)
    for c in range(len(M)):
        M[c] = M[c] * obj(pow(int(v), -1, Q) for v in M[c, c]) % Q
        rest = [r for r in range(len(M)) if r != c]
        M[rest, c:] = (M[rest, c:] - M[rest, c:c + 1] * M[c, c:]) % Q
    return M[:, -1]


def part_two(_):
    disk = Disk(F, Net(1), T, T)
    total = sum(F.weight(list(range(T)), j) * ring.back(disk.share(j)[0], Q) for j in range(1, T)) % Q
    joint, x, b, inv = ring.to(total), Session(disk, RANK, 5), bt(T), pow(P, -1, Q)
    twins = [x.p[0].twin() for _ in range(3)]
    first = x.run(0)
    G, known, out = x.p[1].gm, x.known(joint), {}
    reading = lambda sent: cen((((sent - first) * Q >> b) - (x.known(joint) - known) * inv) % Q, Q)
    x.p[0] = twins.pop()
    low = -Q * ((2 * P * reading(x.run(1, G)) + Q) // (2 * Q)) * pow(2 << CUT, -1, P) % P
    out["low"] = int(sum(low == x.p[0].ph % P))
    x.p[0] = twins.pop()
    out["control"] = x.run(P, G, fit=False) is None and x.p[0].net.refused[-1][2]
    x.p[0] = twins.pop()
    rough = reading(x.run(P, G)) >> CUT + 1
    phase = rough + cen((low - rough) % P, P)
    out["phase"], out["marks"] = int(sum(phase == x.p[0].ph)), len(x.p[0].marks)
    a = F.res(RANK * DEG * RANK, "vec", disk.name, x.p[1].sid).reshape(RANK, RANK, DEG)
    share = roots(solve_all(roots(a), roots(((x.bare - phase) % Q).reshape(RANK, DEG))), True)
    out["key"] = int(sum(cen((share.reshape(-1) + total[:RANK].reshape(-1)) % Q, Q) == disk.sk))
    return out


def rank_mod(M, p):
    M, r = M.copy(), 0
    for c in range(M.shape[1]):
        piv = next((i for i in range(r, len(M)) if M[i, c]), None)
        if piv is None:
            continue
        M[[r, piv]] = M[[piv, r]]
        M[r] = M[r] * pow(int(M[r, c]), -1, p) % p
        M[r + 1:, c:] = (M[r + 1:, c:] - M[r + 1:, c:c + 1] * M[r, c:]) % p
        r += 1
        if r == len(M):
            break
    return r


def basis(p):
    """L[c, q]: the weight of the value at the point q + 1 in the value of a row at column c, for 23 columns; and the sum over the 12 points from 23 columns."""
    pts, col = range(1, 13), range(13, 36)
    mod = lambda x: [a * pow(b, -1, p) % p for a, b in x]
    return np.array([mod(lag(pts, c)) for c in col], object), sum(obj(mod(lag(col, a))) for a in pts) % p


def times_beta(beta, l, p):
    """The matrix of the product by beta modulo X^l - X - 4."""
    out, v = [], list(beta)
    for _ in range(l):
        out.append(v)
        v = [4 * v[-1] % p, (v[0] + v[-1]) % p] + v[1:-1]
    return np.array(out, object).T


def part_three(job):
    """One group, two calls, c receivers. Unknown to the reader: 23 values for each lane and call, and the fresh values and covers toward each receiver."""
    l, c, same = job
    g = np.random.default_rng([l, c])
    draw = lambda *shape: np.array([int.from_bytes(g.bytes(20), "little") % Q for _ in range(int(np.prod(shape)))], object).reshape(shape)
    L, total = basis(Q)
    x = draw(683, 12).dot(L.T) % Q
    O = [[((draw(683, 12).dot(L.T) % Q) * x).sum(0) % Q for _ in range(l)] for _ in range(2)]
    beta = [times_beta(draw(l), l, Q) for _ in range(2)]
    weights = [[np.concatenate([obj(np.arange(l) == i), m[i], obj([0] * (12 - 2 * l))]).dot(L.T) % Q for i in range(l)] for m in beta]
    n, rows, holds = 46 * l + 2 * l * c, [], True
    for h in range(c):
        fresh = draw(2 * l)
        row = np.concatenate([fresh, obj([0] * (12 - 2 * l))]).dot(L.T) % Q
        xi = draw(2, 2, l)
        full = lambda first: np.append(first, -total[:22].dot(first) * pow(int(total[22]), -1, Q) % Q)
        covers = [[full(draw(22)) for _ in range(2)] for _ in range(1 if same else 2)]
        R = [[(covers[k * (not same)][e] + sum(xi[k, e, i] * (O[k][i] + weights[k][i] * row) for i in range(l))) % Q for e in range(2)] for k in range(2)]
        true = np.concatenate([np.concatenate(O[0] + O[1]), obj([0] * (2 * l * h)), fresh, obj([0] * (2 * l * (c - 1 - h)))])
        for k in range(2):
            for i in range(l):
                eq = obj([0] * n)
                eq[23 * (l * k + i):23 * (l * k + i + 1)] = total
                eq[46 * l + 2 * l * h + i] = 1
                eq[46 * l + 2 * l * h + l:46 * l + 2 * l * (h + 1)] = beta[k][i]
                rows.append(eq)
        for e in range(2):
            for col in range(22):
                eq = obj([0] * n)
                for k, sign in ((0, 1), (1, -1)):
                    for i in range(l):
                        eq[23 * (l * k + i) + col] = sign * xi[k, e, i] % Q
                        eq[46 * l + 2 * l * h:46 * l + 2 * l * (h + 1)] += sign * xi[k, e, i] * weights[k][i][col] * L[col, :2 * l]
                rows.append(eq % Q)
                holds &= eq.dot(true) % Q == (R[0][e][col] - R[1][e][col]) % Q
    return bool(holds), rank_mod(np.array(rows, object), Q) - 2 * l * c if same else 0


SP, SQ = 7681, 12289


@njit(cache=False)
def panel(A, r, c0, c1, p, inv):
    """Elimination inside the columns c0 to c1, with swaps of whole rows. It gives the number of pivots, and stops at a column with none."""
    m = A.shape[0]
    for c in range(c0, c1):
        piv = -1
        for i in range(r, m):
            if A[i, c] != 0:
                piv = i
                break
        if piv < 0:
            return c - c0
        if piv != r:
            for j in range(A.shape[1]):
                t = A[r, j]
                A[r, j] = A[piv, j]
                A[piv, j] = t
        u = inv[A[r, c]]
        for i in range(r + 1, m):
            f = np.int64(A[i, c]) * u % p
            A[i, c] = f
            if f:
                for j in range(c + 1, c1):
                    A[i, j] = (A[i, j] - f * A[r, j]) % p
        r += 1
    return c1 - c0


@njit(cache=False)
def forward(A, c0, c1, p):
    for i in range(c0 + 1, c1):
        for k in range(c0, i):
            f = np.int64(A[i, k])
            if f:
                for j in range(c1, A.shape[1]):
                    A[i, j] = (A[i, j] - f * A[k, j]) % p


def full_columns(A, p, nb=128):
    """The number of columns before the first one that depends on earlier ones."""
    inv = np.array([0] + [pow(v, -1, p) for v in range(1, p)], np.int64)
    for c0 in range(0, min(A.shape), nb):
        c1 = min(c0 + nb, A.shape[1])
        got = panel(A, c0, c0, c1, p, inv) if c0 < len(A) else 0
        if got < c1 - c0:
            return c0 + got
        forward(A, c0, c1, p)
        U = A[c0:c1, c1:].astype(np.float64)
        for i in range(c1, len(A), 1024):
            A[i:i + 1024, c1:] = (A[i:i + 1024, c1:] - (A[i:i + 1024, c0:c1].astype(np.float64) @ U).astype(np.int64)) % p
    return min(A.shape)


def part_four(job):
    """Pools with B blocks and g groups, each run k times with all groups called, under tossed lanes on the g blocks whose call secrets have left.
    Columns: the fresh values of the groups, then the 8,192 values of the share."""
    l, B, g, k, pools = job
    rng = np.random.default_rng(list(job))
    power = lambda p: (lambda w: np.array([[pow(w, (2 * i + 1) * j, p) for j in range(256)] for i in range(256)], np.float64))(next(y for y in (pow(a, (p - 1) // 512, p) for a in range(2, 99)) if pow(y, 256, p) == p - 1))
    VP, VQ = power(SP), power(SQ)
    back = VQ[::-1].T * pow(256, -1, SQ) % SQ
    L = basis(SQ)[0].astype(np.float64)
    n, extra = -(-(604 * B + 300 * g) // 256), 2 * l * g
    A = np.zeros((pools * k * g * l * 23, pools * extra + 8192), np.int32)
    at = 0
    for pool in range(pools):
        a = rng.integers(0, SQ, (n, 32, 256)).astype(np.float64)
        for run in range(k):
            for group, block in enumerate(rng.permutation(B if l == 5 else g)[:g]):
                coin, mu, lanes = 60 * (10 * block + rng.integers(10)), 600 * B + 4 * block, 604 * B + 300 * group
                claims = np.zeros((304, 256 * n))
                for lane in range(5):
                    spare = lanes + 60 * lane + rng.permutation(59)
                    claims[59 * lane + np.arange(59), coin + np.arange(59)] = rng.integers(1, SP, 59)
                    claims[59 * lane + np.arange(59), spare] = SP - 1
                    claims[299 + lane, coin:coin + 60] = rng.integers(0, SP, 60)
                    claims[299 + lane, spare] = rng.integers(0, SP, 59)
                    claims[299 + lane, lanes + 60 * lane + 59] = SP - 1
                claims[295 + np.arange(4), mu + np.arange(4)] = 1
                claims[295 + np.arange(4), coin + 59] = rng.integers(0, SP, 4)
                w = (rng.integers(0, SP, (l, 304)).astype(np.float64) @ claims % SP).reshape(l, n, 256)
                used = np.flatnonzero(w.any((0, 2)))
                phi = w[:, used] @ VP % SP
                phi = (phi - SP * (phi > SP // 2)) % SQ
                hat = (((phi @ VQ.T) % SQ)[:, :, None] * a[used][None, :, :, ::-1] % SQ).sum(1) % SQ
                weights = np.concatenate([((hat @ back.T) % SQ).reshape(l, 8192), np.zeros((l, 4))], 1).reshape(l, 683, 12)
                beta = times_beta(rng.integers(0, SQ, l).tolist(), l, SQ).astype(np.float64)
                fresh = np.zeros((l, -(-extra // 12) * 12))
                fresh[np.arange(l), 2 * l * group + np.arange(l)] = 1
                fresh[:, 2 * l * group + l:2 * l * (group + 1)] = beta
                for part, first, count in ((weights, pools * extra, 8192), (fresh.reshape(l, -1, 12), pool * extra, extra)):
                    at_columns = part @ L.T % SQ
                    A[at:at + 23 * l, first:first + count] = (at_columns.transpose(0, 2, 1)[..., None] * L[None, :, None, :] % SQ).reshape(23 * l, -1)[:, :count]
                at += 23 * l
    return A.shape, full_columns(A, SQ)


def part_five():
    """l = mu + lambda' E on two attempts under one mu: four equations in the two padded shares."""
    g = np.random.default_rng(5)
    draw = lambda n: [int.from_bytes(g.bytes(8), "little") % P for _ in range(n)]
    found = 0
    for _ in range(100):
        mu, (e0, e1), a, b = draw(4), draw(2), draw(4), draw(4)
        d = [((m + x * e0) - (m + y * e1)) % P for m, x, y in zip(mu, a, b)]
        det = pow((b[0] * a[1] - a[0] * b[1]) % P, -1, P)
        found += ((b[0] * d[1] - b[1] * d[0]) * det % P, (a[0] * d[1] - a[1] * d[0]) * det % P) == (e0, e1)
    return found


def main():
    part_one()
    fours = [(5, 18, 18, 2, 3), (3, 18, 18, 2, 4), (5, 18, 18, 5, 1), (5, 5, 2, 2, 19), (5, 5, 2, 36, 1), (3, 18, 18, 7, 1), (3, 5, 2, 2, 32), (3, 5, 2, 60, 1)]
    threes = [(5, 5, True), (5, 4, True), (5, 1, True), (3, 3, True), (3, 1, True), (5, 1, False)]
    with Pool(4) as pool:
        two, four, three = pool.map_async(part_two, [0]), pool.map_async(part_four, fours, 1), pool.map_async(part_three, threes, 1)
        two, four, three = two.get()[0], four.get(), three.get()
    print("Part 2, three runs on one name, 32 samples, 17 signers")
    check("the short shift on fitted masks gives the phase modulo P at %d of 8,192 coefficients" % two["low"], two["low"] == 8192)
    check("control, the long shift with no fitted masks ends at %s" % two["control"], two["control"] == "K4")
    check("the long shift on fitted masks gives the phase at %d of 8,192 coefficients, with %d marks" % (two["phase"], two["marks"]), two["phase"] == 8192 and not two["marks"])
    check("256 systems of 32 equations and 16 stores give %d of 8,192 entries of the engine key" % two["key"], two["key"] == 8192)
    print("Part 3, two calls of Check on one group")
    for (l, c, same), (holds, got) in zip(threes, three):
        if same:
            check("l = %d, receivers: %d; all equations hold, and %d are left on the share once the fresh values are taken out" % (l, c, got), holds and got == min(44 * c, 44 * l))
        else:
            check("control, new covers in the second call: the equations do not hold", not holds)
    print("Part 4, the rank on the model")
    rng = np.random.default_rng(0)
    low = (rng.integers(0, SQ, (700, 400)).astype(np.float64) @ rng.integers(0, SQ, (400, 600)).astype(np.float64) % SQ).astype(np.int32)
    check("control, a product of rank 400 with 600 columns: the elimination stops at column %d" % full_columns(low.copy(), SQ), full_columns(low, SQ) == 400)
    for (l, B, g, k, pools), (shape, got) in zip(fours, four):
        check("l = %d, pools: %d, blocks: %d, groups: %d, runs of each pool: %d; %d equations, %d unknowns, rank %d" % (l, pools, B, g, k, *shape, got), got == shape[1])
    print("Part 5, two shares of the link under one mask")
    check("both padded shares show in %d of 100 pairs of calls" % part_five(), part_five() == 100)
    print("all conditions hold" if not BAD else "conditions missed: %d" % len(BAD))


if __name__ == "__main__":
    main()
