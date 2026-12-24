"""Serac for outside signers (proofs/outside-serac.md): a one-process toy at full size, under a stock verifier.

Run:  python3 outside_serac_toy.py   (about a minute and a half)

Batches and key generation are ideal: table, cores on a matrix, cells, kits and coin are computed on values as in moulin_cores_toy.py, makers get
additive shares modulo 2^17, floats stand for exact Gaussians, and outputs are dealt as points of degree h modulo q, modulo P and over GF(32).
Enrolment, all rows of the hand-off with their bundles, verdicts, Take, commitments, seeds, screens, factors, tokens, wraps, pads, marks, records
and steps 1 to 6 are real, with the binary top in slot 1. A vouch is played as its tests and locks, with no MAC, and so is the name, with no test on
salts. Places of makers are positions in one stream, and a short bundle is filled with zeros. Each attack runs with its rule dropped and kept.
"""
import sys
from functools import lru_cache
from math import comb
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _stored_value import *

SC = {"__file__": str(Path(__file__).resolve().parent / "moulin_cores_toy.py"), "__name__": "toy"}
exec(Path(SC["__file__"]).read_text().split("def run(")[0], SC)
P, star, rng = SC["P"], SC["star"], np.random.default_rng(17)
NR = next(g for g in range(2, 99) if pow(g, P // 2, P) != 1)      # X^4 - NR is irreducible modulo P
MOD, BITS, SHAPE, TOK = dict(q=Q, P=P), {"q": 23, "P": 49, "2": 5, "n": 4, "b": 8}, {"q": (11,), "P": (4,), "2": (52,)}, {"q": 11, "P": 6, "2": 52}
MUL = np.zeros((32, 32), dtype=np.int64)
for a_ in range(32):
    for b_ in range(32):
        v_ = 0
        for i_ in range(5): v_ ^= (a_ << i_) * (b_ >> i_ & 1)
        for i_ in range(8, 4, -1): v_ ^= (37 << (i_ - 5)) * (v_ >> i_ & 1)
        MUL[a_, b_] = v_
INV = [0] + [int(np.nonzero(MUL[x] == 1)[0][0]) for x in range(1, 32)]
D_, TABLES = 13, {k: SC["coin_tables"](SC["mpf"](2 ** 17) / (9 * SC["mpf"](k) * Q / 2 ** 17) / 2 ** 41) for k in (384, 480)}
class Refused(Exception): pass


def mp(a, b):
    a, b = np.broadcast_arrays(np.atleast_1d(np.asarray(a, np.int64)), np.atleast_1d(np.asarray(b, np.int64)))
    return (a * b - (a.astype(float) * b / P).astype(np.int64) * P) % P
def m4(a, b):
    o = mp(a[..., :, None], b[..., None, :]); out = np.zeros(o.shape[:-1], np.int64)
    for i in range(4):
        out[..., i:] += o[..., i, :4 - i]; out[..., :i] += NR * o[..., i, 4 - i:]
    return out % P
def inv4(a):
    r, e = np.array([1, 0, 0, 0]), P ** 4 - 2
    while e: r, a, e = (m4(r, a) if e & 1 else r), m4(a, a), e >> 1
    return r
def circ(X, f, y):
    """Factors times one element: in F_q[X]/(X^11 - 2), in F_P[X]/(X^4 - NR) cut to six coordinates, in GF(32)[X]/(X^52 + X^3 + 1)."""
    if X == "q": return fold(f[:, :, None] * y[None, None, :] % Q)
    if X == "P": return m4(f, y).reshape(-1, 8)[:, :6]
    m, p = MUL[f[:, :, None], y[None, None, :]], np.zeros((len(f), 103), np.int64)
    for i in range(52): p[:, i:i + 52] ^= m[:, i]
    for i in range(102, 51, -1): p[:, i - 52] ^= p[:, i]; p[:, i - 49] ^= p[:, i]
    return p[:, :52]
@lru_cache(maxsize=None)
def expand(kind, shape, lab):
    n = int(np.prod(shape))
    if kind in MOD: return ((np.frombuffer(hashlib.shake_256(lab).digest(8 * n), np.uint64) >> np.uint64(1)).astype(np.int64) % MOD[kind]).reshape(shape)
    return (np.frombuffer(hashlib.shake_256(lab).digest(n), np.uint8).astype(np.int64) & (1 << BITS[kind]) - 1).reshape(shape)
raw = lambda kind, shape, *lab: expand(kind, shape, enc(lab))
plus = lambda kind, xs: sum(xs) % MOD[kind] if kind in MOD else np.bitwise_xor.reduce(np.array(list(xs)), axis=0)
neg = lambda kind, x: -x if kind in MOD else x
times = lambda kind, l, v: l * v % Q if kind == "q" else mp(l, v) if kind == "P" else MUL[v, l]
fresh = lambda kind, shape: rng.integers(0, MOD.get(kind, 32), shape)
slots = lambda v: np.concatenate([ntt(v), np.zeros((5, 256), np.int64)]).T
same = lambda x, y: bool((np.asarray(x) == np.asarray(y)).all())
@lru_cache(maxsize=None)
def weights(kind, A, at=0):
    if kind in MOD: return [int(np.prod([(at - y) * pow(x - y, -1, MOD[kind]) for y in A if y != x] + [1], dtype=object)) % MOD[kind] for x in A]
    out = []
    for x in A:
        l = 1
        for y in A:
            if y != x: l = MUL[l, MUL[at ^ y, INV[x ^ y]]]
        out.append(int(l))
    return out
at_slot = lambda kind, s: -s if kind in MOD else (32 - s) % 32
def bundles(v, n):
    """Entries go round n slots, which become the first axis. The last bundle is filled with zeros."""
    v = np.concatenate([v, np.zeros((-len(v) % n, *v.shape[1:]), np.int64)]); return v.reshape(-1, n, *v.shape[1:]).swapaxes(0, 1)
flat = lambda v, size: v.swapaxes(0, 1).reshape(-1, *v.shape[2:])[:size]
def new_key():
    while True:
        k = Key(rng); k.gam = star(k.s1.ravel(), k.s1.ravel())
        if k.gam[0] <= SC["CAPS"][0] and (k.gam[1:128] ** 2).sum() <= SC["CAPS"][1]: return k


class World:
    def __init__(w, M, h, T, k, r, r2, E, blocks, stages, key, off=""):
        w.M, w.h, w.T, w.k, w.r, w.r2, w.E, w.nb, w.stages, w.key, w.off, w.b = M, h, T, k, r, r2, np.array(E), blocks, stages, key, off, 18
        step = k * Q / 2 ** 17; w.L = 2 ** 17 / (9 * step); w.V1, w.g, w.om = 1.7 * step ** 2 + 32 * 1183 ** 2, 330 * 2 ** 16 // k, (Q - 1) >> r
        w.level = int(np.ceil(9.05 * 843 / (3 * step) / w.L * 2 ** 41)); w.tables, w.cap = TABLES[k]
        pos, minus, kap = np.maximum(w.E, 0).sum(1), np.maximum(-w.E, 0).sum(1), 2 ** (23 - w.b)
        line = lambda v: np.tile(v, 1536 // len(v)).reshape(6, 256)
        w.lo, w.hi = line(pos * kap + minus - Q // 2 ** w.b) + 16 * BETA, Q - line(pos + minus * kap + 16) - 16 * BETA
        w.kap, w.wide = M - 2 * h, M - h
        w.kid, w.S, w.H = rng.bytes(64), tuple(range(T)), range(1, M + 1); names = [("a", a) for a in w.H] + [("j", j) for j in range(T)]
        w.lk = {(u, v): hashed("F", rng.bytes(32), "layer", w.kid, n=32) for u in names for v in names if u < v}
        w.hb = w.sb = w.gb = 0; w.kept = {}; w.items, w.att, w.mem, w.n = {}, {}, {a: set() for a in w.H}, dict.fromkeys("att blk non kit rel bad asked no".split(), 0)
        w.lock = dict(K=fresh("q", (256, 11)), lam=fresh("P", 4), lam2=fresh("2", 52))
        w.pt = {x: w.share(kd, np.array([v] * n)) for x, kd, v, n in (("s1", "q", key.s1 % Q, 1), ("Gam", "P", key.gam[:128] % P, 1), ("K", "q", w.lock["K"], 1), ("lam", "P", w.lock["lam"], w.kap), ("lam2", "2", w.lock["lam2"], w.kap))}
        w.en = w.enrol(w.S); w.enrolled = w.hb; w.hb = 0; w.restart()
    def restart(w): w.st, w.rec, w.live = [{} for _ in w.S], [{} for _ in w.S], [set() for _ in w.S]
    def share(w, kind, v):
        """Points of degree h, with entry s of the first axis as the value at slot s."""
        co, out = [fresh(kind, v.shape) for _ in range(w.h)], {}
        for a in w.H:
            y = np.zeros_like(v)
            for c in co: y = (y * a + c) % MOD[kind] if kind in MOD else MUL[y, a] ^ c
            out[a] = np.array([(x + (a + s) * z) % MOD[kind] if kind in MOD else x ^ MUL[z, a ^ at_slot(kind, s)] for s, (x, z) in enumerate(zip(v, y))])
        return out
    def rule(w, n, at): return tuple(1 + (at + i) % w.M for i in range(n))
    def sets(w, name, n=1): return w.rule(w.h + n, hashed(name)[0]), w.rule(2 * w.h + n, hashed(name)[1])
    def makers(w, nonce): return w.rule(w.h + 1, nonce[2])
    def rs(w, a, j, kind, shape, lab): return raw(kind, shape, "F", w.lk[("a", a), ("j", j)], *lab, kind, a, j)
    def lab(w, name, vec): return ("hand", name[0], name[1:] if w.off != "item" else 0, vec if w.off != "vector" else 0)
    def mac(w, a, j, *x): return np.frombuffer(hashed("F", w.lk[("a", a), ("j", j)], *x, a, j, n=32), np.uint8)
    def hand(w, kind, pts, A, lab, S=None):
        n = len(pts[A[0]]); sl = tuple(at_slot(kind, s) for s in range(n)); w.hb += len(A) * pts[A[0]][0].size * BITS[kind]
        rows = [plus(kind, [times(kind, l, v) for l, v in zip(weights(kind, sl, a), pts[a])] + [neg(kind, w.rs(a, j, kind, pts[a][0].shape, lab)) for j in S or w.S]) for a in A]
        return np.array([plus(kind, [times(kind, l, r) for l, r in zip(weights(kind, A, x), rows)]) for x in sl])
    def mine(w, j, kind, shape, A, lab, s=0): return plus(kind, [times(kind, l, w.rs(a, j, kind, shape, lab)) for l, a in zip(weights(kind, A, at_slot(kind, s)), A)])
    def all_mine(w, j, kind, size, rest, A, lab, n): return flat(np.array([w.mine(j, kind, (-(-size // n), *rest), A, lab, s) for s in range(n)]), size)
    def pad(w, role, u, group, kind, shape, *lab):
        return plus(kind, [(lambda x: x if u < v else neg(kind, x))(raw(kind, shape, "F", w.lk[(role, min(u, v)), (role, max(u, v))], "pad", *lab, kind, min(u, v), max(u, v))) for v in group if v != u])
    def G(w, kind, shape, use, al, a, *x): return raw(kind, shape, "G", use, w.kid, al, a, *x)
    ENROL = dict(s1=("q", (5, 256), 0), Gam=("P", (128,), 0), K=("q", (256, 11), 0), lam=("P", (4,), 0), lam2=("2", (52,), 0), sig=("q", (256, 11), 1), lamGam=("P", (128, 4), 1))
    def enrol(w, S):
        if (len(set(S)) != w.T or len(S) != w.T) and w.off != "list": raise Refused
        p, A = {x: {a: v[a][:1] for a in w.H} for x, v in w.pt.items()}, w.sets(S)
        p["sig"], p["lamGam"] = {a: slotwise(p["K"][a][0], slots(16 * w.key.mul(p["s1"][a][0])))[None] for a in w.H}, {a: mp(p["lam"][a], p["Gam"][a][0][:, None])[None] for a in w.H}
        return {x: w.hand(kd, p[x], A[i], ("enrol", hashed(S), x), S)[0] for x, (kd, _, i) in w.ENROL.items()}
    def own(w, j, x):
        kd, sh, i = w.ENROL[x]
        if (j, x) not in w.kept: w.kept[j, x] = w.mine(j, kd, sh, w.sets(w.S)[i], ("enrol", hashed(w.S), x))
        return w.kept[j, x]

    def close(w, j, al):
        r = w.rec[j].get(al)
        if r: r["step"] = 9
        for n, s in w.st[j].items():
            if s == ("bound", al): w.st[j][n] = ("free",)
    def start(w, kind, named):
        """Request and vouches. Gives the name of the batch."""
        if len(set(named)) != len(named): raise Refused
        rid = hashed(w.kid, kind, w.S, named, *[rng.bytes(64) for _ in range(w.M + w.T)])
        for j in w.S:
            for n in named:
                s = w.st[j].get(n, ("spent",))
                if s[0] == "bound": w.close(j, s[1])
                elif s[0] != "free": raise Refused
                w.st[j][n] = ("locked", rid)
            w.live[j].add(rid)
        w.sb += 512 + 256 * w.M; w.gb += 512 * (w.M + w.T)
        for a in w.H:
            if any(n not in w.mem[a] for n in named if n[1] == "blk" or a in w.makers(n)): raise Refused
        return rid
    def verdicts(w, rid, voids, cms): return [plus("b", [w.mac(a, j, "verdict", rid, voids, hashed([c[a] for c in cms if a in c]) if w.off != "mac" else 0) for a in w.H]) for j in w.S]
    def take(w, j, rid, new, atts, voids, cms, tag):
        if rid not in w.live[j] and w.off != "live": raise Refused
        w.live[j].discard(rid)
        if not same(tag, w.verdicts(rid, voids, cms)[j]):
            for n in [*new, *(n for x in atts for n in x)]: w.st[j][n] = ("dropped",)
            raise Refused
        for n in new: w.st[j][n] = ("free",)
        for i, names in enumerate(atts):
            held = [n for n in names if n[0] == rid or w.st[j].get(n) == ("locked", rid)]; w.rec[j][rid, i] = dict(step=0, items=names, cm=cms[i])
            for n in held: w.st[j][n] = ("dropped",) if i in voids and n[1] == "blk" else ("bound", (rid, i))
            if i in voids or held != names: w.close(j, (rid, i))
    def end(w, rid, new, atts=(), voids=(), cms=(), told=None):
        tags = w.verdicts(rid, voids, cms); w.hb += w.M * (512 + 256 * w.T); w.gb += 256 + 512 * sum(len(c) for c in cms)
        w.log = (rid, new, atts, voids, cms, tags)
        for j in w.S: w.take(j, rid, new, atts, voids, told or cms, tags[j])

    def nonces(w, count):
        rid, n0 = w.start("nonces", []), comb(w.M, w.h); new = [(rid, "non", i) for i in range(count)]
        near = lambda v: (P >> 17) * v + (v + 2 ** 16 >> 17)
        for n in new:
            x = SC["draw"](rng, 1280); a = rng.integers(0, 2 ** 17, (w.h + 1, 1280)); a[-1] = (w.k * x - a[:-1].sum(0)) % 2 ** 17
            m = rng.integers(0, 2 ** 17, (n0, 256)); u = (near(m).sum(0) + near((star(x, w.key.s1.ravel()) - m.sum(0)) % 2 ** 17)) % P
            pt, (R, Pn) = w.share("P", bundles(u, w.kap)), w.sets(n, w.kap)
            w.items[n] = dict(x=x, a=a, u=u, u0=flat(w.hand("P", pt, R, w.lab(n, "u")), 256), lu0=flat(w.hand("P", {i: mp(w.pt["lam"][i][:, None], pt[i][:, :, None]) for i in Pn}, Pn, w.lab(n, "lam u")), 256))
            for i in w.makers(n): w.mem[i].add(n)
        w.end(rid, new); return new
    def pool(w, count):
        """count bundles of kits, one kit in each slot."""
        rid = w.start("kits", []); new = [(rid, "kit", i, s) for i in range(count) for s in range(w.kap)]
        for n in new[::w.kap]:
            n, r, cell = n[:3], [], []
            for _ in range(w.kap):
                m, E = [int(v) for v in rng.integers(0, P, comb(w.M, w.h))], 0
                for i, (keep, to) in enumerate(w.tables):
                    j = int(rng.integers(16)); E += (j if rng.integers(2 ** 47) < keep[j] else to[j]) << 4 * i
                if rng.integers(2 ** 47) < w.cap: E = 2 ** 40 + E % 2 ** 29
                r.append(sum(m) % P); cell.append((sum((v << 41) // P for v in m) + E) % 2 ** 41 >> 35)
            (R, Pn), rp, cp = w.sets(n, w.kap), w.share("P", np.array(r)[:, None]), w.share("2", (np.arange(64) == np.array(cell)[:, None]).astype(np.int64))
            it = dict(cell=cell, r=r, r0=w.hand("P", rp, R, w.lab(n, "r")), lr0=w.hand("P", {i: mp(w.pt["lam"][i], rp[i]) for i in Pn}, Pn, w.lab(n, "lam r")),
                      lc0=w.hand("2", {i: MUL[w.pt["lam2"][i][:, None, :], cp[i][:, :, None]] for i in Pn}, Pn, w.lab(n, "cells")))
            if w.off != "factor" or not hasattr(w, "f"): w.f = {X: w.share(X, fresh(X, (w.kap, w.h + 1, 2, 4) if X == "P" else (w.kap, w.h + 1, *SHAPE[X]))) for X in "qP2"}
            for X in "qP2":
                ap = w.share(X, fresh(X, (w.kap, *SHAPE[X]))) if w.off != "screen" else {i: np.zeros((w.kap, *SHAPE[X]), np.int64) for i in w.H}
                it["a" + X], it["f" + X] = w.hand(X, ap, R, w.lab(n, "a")), w.hand(X, w.f[X], R, w.lab(n, "f"))
                it["fa" + X] = w.hand(X, {i: np.array([circ(X, f, a) for f, a in zip(w.f[X][i], ap[i])]) for i in Pn}, Pn, w.lab(n, "f a"))
            for s in range(w.kap): w.items[(*n, s)] = {x: v[s] for x, v in it.items()}
        w.end(rid, new); return new
    def lines(w, v): return v.T.reshape(-1, 256)      # lines of the matrix to places
    def token(w, a, j, X, al): return w.rs(a, j, X, (TOK[X],), ("hand", al[0], al[1] if w.off != "token" else 0, "token"))
    def attempts(w, plan, told=None):
        """plan: for each attempt a nonce and, for each position, a carried block or None."""
        rid = w.start("attempts", [n for x in plan for n in x if n]); atts, voids, cms, g = [], [], [], 1536 // w.nb // len(w.E)
        for i, x in enumerate(plan):
            al, names = (rid, i), [x[0]] + [n or (rid, "blk", i, p) for p, n in enumerate(x[1:])]; atts.append(names)
            for n in names[1:]:
                if n in w.items: continue
                xi = rng.integers(0, Q, (w.E.shape[1], g)); I = w.E @ ((((-xi) % 16) << w.b) + (np.minimum(xi + xi // 1023, 2 ** 23 - 1) >> (23 - w.b))) % 2 ** (w.b + 4)
                xi = w.lines(w.E @ xi % Q); rows = w.hand("q", w.share("q", bundles(xi.ravel(), w.wide)), tuple(w.H), w.lab(n, "xi"))
                w.items[n] = dict(xi=xi, top=w.lines(I >> (w.b + 4 - w.r2)), xi0=flat(rows, xi.size).reshape(-1, 256), pt={a: v[0] for a, v in w.share("q", xi[None]).items()})
                for a in w.H: w.mem[a].add(n)
            no, bl, R, Pn = w.items[x[0]], [w.items[n] for n in names[1:]], w.makers(x[0]), w.sets(al)[1]; cat = lambda key: np.concatenate([t[key] for t in bl])
            y = np.rint(Q * no["a"] / 2 ** 17 + rng.normal(0, w.V1 ** .5, no["a"].shape)).astype(np.int64).reshape(-1, 5, 256) % Q
            yp, U = np.rint(rng.normal(0, 1200, (w.h + 1, 6, 256))).astype(np.int64).sum(0), rng.integers(0, 16, (w.h + 1, 6, 256)).sum(0)
            d = rng.integers(0, Q, (w.h + 1, 6, 256)); d[-1] = (w.key.mul(y.sum(0)) + yp + (U - cat("xi")) * pow(16, -1, Q) - d[:-1].sum(0)) % Q
            if (d == Q - 1).any(): voids.append(i); cms.append({}); continue
            s = w.r - w.r2; J = (((d // w.om).sum(0) + 2 ** (w.r - 5) + (w.h + 1 + 2 ** s) // 2) >> s << s) % 2 ** w.r
            w1 = (((cat("top") + (J >> s)) >> (w.r2 - 4)) + U) % 16; W = (w1 - (J >> (w.r - 4))) % 16; Wp = w.share("2", (W[None] >> np.arange(4)[:, None, None] & 1)[None])
            xp = {a: (np.concatenate([t["pt"][a] for t in bl]) + 16 * w.om * J) % Q for a in w.H}
            sd = {a: plus("b", [w.rs(a, j, "b", (32,), ("hand", *al, "seed")) for j in w.S]) for a in R}; tk = {a: [plus(X, [w.token(a, j, X, al) for j in w.S]) for X in "qP2"] for a in R}
            cms.append({a: hashed("G", "commit", w.kid, al, a, sd[a]) for a in R}); on = w.off != "wrap"
            term = {a: (l * xp[a] - 16 * w.key.mul(y[t]))[:5] % Q for t, (l, a) in enumerate(zip(weights("q", R), R))}
            w.att[al] = dict(names=names, R=R, J=J, jt=J >> (w.r - 4), w1=w1, y=y, yp=yp, U=U, e=d.sum(0) - w.om * J, xp=xp, tk=tk, sd=sd, cm=cms[-1],
                             tau=w.hand("q", {a: inner(w.pt["K"][a][0], slots(xp[a]))[None] for a in Pn}, Pn, ("hand", *al, "tau"))[0],
                             om=plus("n", [((MUL[Wp[a][0], l] & 1) << np.arange(4)[:, None, None]).sum(0) ^ w.pad("a", a, R, "n", (6, 256), *al, "W") ^ w.G("n", (6, 256), "top", al, a, sd[a]) for l, a in zip(weights("2", R), R)]),
                             V=sum(term[a] + w.pad("a", a, R, "q", (5, 256), *al, "V") - w.G("q", (5, 256), "V", al, a, *tk[a][:2 + (w.off != "third")]) for a in R) % Q,
                             wr=on * plus("2", [w.G("2", (w.h + 1, 52), "wrap", al, a, *tk[a][:2]) ^ plus("2", [w.rs(a, j, "2", (w.h + 1, 52), ("hand", *al, "wrap")) for j in w.S]) for a in R]))
            w.hb += (w.h + 1) * (512 + 6144 + 23 * 1280 + 260 * (w.h + 1))
        w.end(rid, [], atts, voids, cms, told and told(rid, cms)); return [(rid, i) for i in range(len(plan)) if i not in voids]

    def need(w, j, al, ok):
        if not ok: w.close(j, al); raise Refused
    def step1(w, j, al, msg, om, jt):
        r = w.rec[j].get(al)
        if not r or r["step"]: raise Refused
        r.update(step=1, msg=msg, om=om, jt=jt, d1=hashed(al, msg, om if w.off != "late" else 0, jt, *r["cm"].values())); R = w.makers(r["items"][0])
        return np.array([w.rs(a, j, "b", (32,), ("hand", *al, "seed")) for a in R]) ^ w.pad("j", j, w.S, "b", (w.h + 1, 32), r["d1"], "top")
    def top(w, al, om, jt, sd): return ((om ^ plus("n", [w.G("n", (6, 256), "top", al, a, s) for a, s in sd.items()])) + jt) % 16
    def fix(w, j, al, sd, om=None):
        r = w.rec[j][al]; w.need(j, al, r["step"] == 1 and len(sd) == len(r["cm"]) and (w.off == "commit" or all(hashed("G", "commit", w.kid, al, a, sd[a]) == c for a, c in r["cm"].items())))
        c = sample_in_ball(challenge(message_rep(w.key.pk, r["msg"]), w.top(al, om if w.off == "late" and om is not None else r["om"], r["jt"], sd))); cc = star(c, c)
        w.need(j, al, (cc[1:128] ** 2).sum() <= SC["GMAX"]); r.update(step=2, c=c, wt=w.g * np.append(49, 2 * cc[1:128]) % P, kit=None)
    def step2(w, j, al, p):
        r = w.rec[j][al]; n = r["items"][1 + p]; m = 6 // w.nb
        if not 0 <= p < w.nb or r["step"] not in (2, 4) or w.st[j][n] not in (("bound", al), ("spent", al)): raise Refused
        if w.off != "mark2": w.st[j][n] = ("spent", al)
        if ("low", p) not in r:
            xi = w.all_mine(j, "q", 256 * m, (), tuple(w.H), w.lab(n, "xi"), w.wide).reshape(m, 256)
            r["low", p] = (xi + 16 * mul(r["c"], w.key.mul(w.own(j, "s1"))[m * p:m * p + m]) + w.pad("j", j, w.S, "q", (m, 256), r["d1"], "low", p)) % Q
        return r["low", p]
    def number(w, c, wt, u, gam, r): return (c @ u + mp(wt[:, None], gam.reshape(128, -1)).sum(0) + r) % P
    def part(w, j, kit, kind, shape, i, vec): return w.mine(j, kind, shape, w.sets(kit[:3], w.kap)[i], w.lab(kit[:3], vec), kit[3])
    def step3(w, j, al, kit):
        r = w.rec[j][al]
        if r["step"] != 2 or r["kit"] or w.st[j].get(kit) != ("free",): raise Refused
        if w.off != "kit": w.st[j][kit] = ("spent", al)
        r.update(kit=kit, d2=hashed(r["d1"], kit)); n = r["items"][0]
        return (w.number(r["c"], r["wt"], w.all_mine(j, "P", 256, (), w.sets(n, w.kap)[0], w.lab(n, "u"), w.kap), w.own(j, "Gam"), w.part(j, kit, "P", (1,), 0, "r")) + w.pad("j", j, w.S, "P", (1,), r["d2"], "mask")) % P
    def cells(w, D): return (np.arange(64) + (-((D << 41) + w.level * P) // (P << 35))) % 64 < 33
    def forms(w, c, wt, ps, D, tau, sig, K, lu, lg, lr, lam, lam2, lc, a):
        return [(tau + ntt(c) @ sig - inner(K, slots(ps + 16 * mul(c, w.key.t))) - a[0]) % Q, (w.number(c, wt, lu, lg, lr) - mp(D, lam) - a[1]) % P, lam2 ^ plus("2", lc[w.cells(D)]) ^ a[2]]
    def step4(w, j, al, ps, D):
        r = w.rec[j][al]; n, kit = r["items"][0], r.get("kit")
        if r["step"] != 2 or not kit: raise Refused
        w.need(j, al, ps.min() >= 0 and ps.max() < Q and 0 <= D < P and (w.off == "window" or ((ps >= w.lo) & (ps < w.hi)).all()) and w.st[j][n] == ("bound", al)
               and all(w.st[j][x] in (("bound", al), ("spent", al)) for x in r["items"][1:]))
        for x in r["items"][(w.off == "nonce"):]: w.st[j][x] = ("spent", al)
        r.update(step=4, vw=hashed(r["d2"], ps, D))
        f = w.forms(r["c"], r["wt"], ps, D, w.mine(j, "q", (11,), w.sets(al)[1], ("hand", *al, "tau")), w.own(j, "sig"), w.own(j, "K"), w.all_mine(j, "P", 256, (4,), w.sets(n, w.kap)[1], w.lab(n, "lam u"), w.kap),
                    w.own(j, "lamGam"), w.part(j, kit, "P", (4,), 1, "lam r"), w.own(j, "lam"), w.own(j, "lam2"), w.part(j, kit, "2", (64, 52), 1, "cells"), [w.part(j, kit, X, SHAPE[X], 0, "a") for X in "qP2"])
        return [plus(X, [v, w.pad("j", j, w.S, X, SHAPE[X], r["vw"], "open")]) for X, v in zip("qP2", f)]
    def step5(w, j, al, e):
        r = w.rec[j][al]
        if r["step"] != 4: raise Refused
        vw, kit, R, out = hashed(r["vw"], *e), r["kit"], w.makers(r["items"][0]), []
        for X, v in zip("qP2", e):
            sh = (w.h + 1, TOK[X]); f = w.part(j, kit, X, (w.h + 1, 2, 4) if X == "P" else sh, 0, "f")
            out.append(plus(X, [np.array([w.token(a, j, X, al) for a in R]), circ(X, f, v), w.part(j, kit, X, sh, 1, "f a"), w.pad("j", j, w.S, X, sh, vw, "answer")]
                            + [w.rs(a, j, X, sh, ("hand", *al, "wrap")) for a in R if X == "2" and w.off != "wrap"]))
        w.close(j, al); return out

    # the coordinator
    def free(w, kind, p=None): return [n for n, s in w.st[0].items() if s == ("free",) and n[1] == kind and (p is None or n[3] == p)]
    def ready(w, size=4):
        if not any(r["step"] == 0 for r in w.rec[0].values()):
            expand.cache_clear()
            if len(w.free("non")) < size: w.nonces(size)
            old = [w.free("blk", p) + [None] * size for p in range(w.nb)]; w.attempts([[n] + [o[i] for o in old] for i, n in enumerate(w.free("non")[:size])])
        return next(al for al, r in w.rec[0].items() if r["step"] == 0)
    def kit(w): return (w.free("kit") or w.pool(-(-4 // w.kap)))[0]
    def seeds(w, al, msg, om, jt): w.sb += 256 * (w.h + 1); w.gb += 2 * 6144 + 256 * (w.h + 1); return dict(zip(w.att[al]["R"], plus("b", [w.step1(j, al, msg, om, jt) for j in w.S])))
    def told(w, al, sd, om=None):
        for j in w.S:
            try: w.fix(j, al, sd, om)
            except Refused: pass
        if w.rec[0][al]["step"] != 2: raise Refused
        return w.rec[0][al]["c"]
    def public(w, al, c): B = w.att[al]; return (np.concatenate([w.items[n]["xi0"] for n in B["names"][1:]]) + 16 * mul(c, w.key.mul(w.en["s1"]) - w.key.t) + 16 * w.om * B["J"]) % Q
    def low(w, al, c): return (np.concatenate([sum(w.step2(j, al, p) for j in w.S) for p in range(w.nb)]) + w.public(al, c)) % Q
    def mask(w, al, kit): r, n = w.rec[0][al], w.items[w.att[al]["names"][0]]; w.sb += 49; return int((sum(w.step3(j, al, kit) for j in w.S) + w.number(r["c"], r["wt"], n["u0"], w.en["Gam"], w.items[kit]["r0"]))[0] % P)
    def open(w, al, ps, D):
        r, B, en = w.rec[0][al], w.att[al], w.en; it, got = w.items[r["kit"]], []
        for j in w.S:
            try: got.append(w.step4(j, al, ps, D))
            except Refused: pass
        if len(got) < w.T: raise Refused
        w.sb += 253 + 196 + 260; w.gb += 23 * 1536 + 49 + 709
        f = w.forms(r["c"], r["wt"], ps, D, B["tau"], en["sig"], en["K"], w.items[B["names"][0]]["lu0"], en["lamGam"], it["lr0"], en["lam"], en["lam2"], it["lc0"], [it["a" + X] for X in "qP2"])
        return [plus(X, [f[i]] + [x[i] for x in got]) for i, X in enumerate("qP2")]
    def answer(w, al, e):
        B, it = w.att[al], w.items[w.rec[0][al]["kit"]]; got = [w.step5(j, al, e) for j in w.S]; w.sb += (w.h + 1) * (253 + 294 + 260)
        s = [plus(X, [circ(X, it["f" + X], e[i]), it["fa" + X]] + [x[i] for x in got]) for i, X in enumerate("qP2")]
        if w.off != "wrap": s[2] = s[2] ^ B["wr"] ^ plus("2", [w.G("2", (w.h + 1, 52), "wrap", al, a, *(B["tk"][a][:2] if a <= w.h else (s[0][i], s[1][i]))) for i, a in enumerate(B["R"])])
        return s
    def opened(w, al, s, fields=(0, 1, 2)): return all(same(s[x][i], w.att[al]["tk"][a][x]) for x in fields for i, a in enumerate(w.att[al]["R"]) if a > w.h)
    def response(w, al, s, ps, c):
        B = w.att[al]; V = (B["V"] + sum(w.G("q", (5, 256), "V", al, a, *[x[i] for x in s[:2 + (w.off != "third")]]) for i, a in enumerate(B["R"]))) % Q
        return V, centre(solve(w.key.inv, ((ps + 16 * mul(c, w.key.t))[:5] - V) * pow(16, -1, Q) % Q))
    def release(w, al, msg, c, w1, ps, D, s):
        """After a true opening: the signature, and the values that the simulator forms from z, y', e, U', c, t and the points of helpers 1 to h."""
        B, k = w.att[al], w.key; V, z = w.response(al, s, ps, c); L = dict(zip(B["R"], weights("q", B["R"]))); bad = [(t, a) for t, a in enumerate(B["R"]) if a <= w.h]
        Z = sum(y for t, y in enumerate(B["y"]) if B["R"][t] > w.h) + mul(c, k.s1)
        sim = (ps + 16 * mul(c, k.t) - 16 * k.mul(Z) - sum(L[a] * B["xp"][a] % Q for _, a in bad))[:5] - V + sum((L[a] * B["xp"][a] - 16 * k.mul(B["y"][t]))[:5] % Q for t, a in bad)
        xq = (16 * (k.mul(z) - mul(c, k.t) + B["yp"] - B["e"]) + B["U"]) % Q; X = xq + Q * ((B["U"] - xq) % 16)
        w.n["rel"] += 1; w.n["bad"] += int((sim % Q).any()) + int(((X // Q != B["w1"]) | (X % Q != ps)).sum())
        hint = high_bits((k.mul(z) - mul(c, k.t1 << D_)) % Q) != w1
        if np.abs(z).max() >= G1 - BETA or hint.sum() > OMEGA: return False
        w.n["asked"] += 1
        try: MLDSA65PublicKey.from_public_bytes(k.pk).verify(sig_encode(challenge(message_rep(k.pk, msg), w1), z, hint), msg); return True
        except InvalidSignature: w.n["no"] += 1; return False
    def begin(w, msg, delta=0):
        """The next ready attempt, up to an admitted challenge."""
        while True:
            al = w.ready(); B = w.att[al]; w.n["att"] += 1; sd = w.seeds(al, msg, B["om"] ^ delta, B["jt"])
            try: return al, w.told(al, sd), w.top(al, B["om"] ^ delta, B["jt"], sd)
            except Refused: pass
    def finish(w, al, msg, c, w1, ps):
        """Mask, Open, Answer and the end. None if nothing is released."""
        w.n["kit"] += 1; D = w.mask(al, w.kit())
        try: e = w.open(al, ps, D)
        except Refused: return None
        w.n["non"] += 1; s = w.answer(al, e)
        return w.release(al, msg, c, w1, ps, D, s) if w.opened(al, s) else None
    def drop(w, al):
        for j in w.S: w.close(j, al)
    def sign(w, msg):
        while True:
            al, c, w1 = w.begin(msg); pub, m, have = w.public(al, c), 6 // w.nb, np.zeros((6, 256), np.int64)
            for p in range(w.nb):
                s = slice(m * p, m * p + m); go, have[s], n = staged(lambda b: [w.step2(j, al, p) >> (23 - b) for j in w.S], w.T, pub[s], w.lo[s], w.hi[s], w.stages, 2.5)
                w.n["blk"] += 1; w.gb += 256 * m * (n - 1)
                if not go: break
            w.sb += have.sum() + go * (23 - have).sum()
            if go and w.finish(al, msg, c, w1, w.low(al, c)): return
            w.drop(al)


E2, E4 = [[0, 1, 1, 1], [1, -1, 0, 1]], [[0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 1, 1, 1, -1, -1, 0, 0, 0], [1, -1, -1, 0, 0, 0, 0, 1, 1]]
KEY = new_key()
def run(count, *par):
    w = World(*par, new_key())
    for i in range(count): w.sign(b"m%d" % i)
    n = {x: v / count for x, v in w.n.items()}
    print("%d helpers, %d corrupt, %d signers, %d block(s): %d of %d verify; attempts %.2f, cores %.2f, kits %.2f, nonces %.2f | kB a signature, with the stock that is unused at the end: hand-off %.1f (mean over helpers), signer %.1f sent, %.1f received; enrolment %.1f | %d releases, %d values off the simulator's"
          % (w.M, w.h, w.T, w.nb, w.n["asked"] - w.n["no"], w.n["asked"], n["att"], n["blk"] / w.nb, n["kit"], n["non"], w.hb / w.M / 8e3 / count, w.sb / 8e3 / count, w.gb / 8e3 / count, w.enrolled / w.M / 8e3, w.n["rel"], w.n["bad"]), flush=True)
    return w.n["bad"] == w.n["no"] == 0
small = lambda off: World(3, 1, 3, 480, 10, 9, [[1, 1]], 1, (4, 18), KEY, off)
inside = lambda w, ps: bool(((ps >= w.lo) & (ps < w.hi)).all())
steered = lambda w, msg, w1: challenge(message_rep(w.key.pk, msg), w1)[0] == 0
s2_from = lambda w, a, b, c, c2: same(centre(intt(ntt(a - b) * inverse(ntt(16 * (c2 - c))) % Q)), w.key.s2)
def upto(w, want, msg=b"x", maker=None):
    """An attempt whose low part has opened and lies in the window, or does not, with this helper as its first maker."""
    while True:
        al, c, w1 = w.begin(msg); ps = w.low(al, c)
        fit = maker is None or w.att[al]["R"][0] == maker
        if inside(w, ps) == want and fit: return al, c, w1, ps
        w.drop(al)
        for j in w.S[:w.T * (not fit)]: w.st[j][w.att[al]["names"][0]] = ("dropped",)
def steer(off, how, runs):
    """Releases under a challenge whose first byte the adversary has set to zero."""
    w, won, msg, tries = small(off), 0, b"x", 0
    while won < runs and tries < 12 * runs:
        tries += 1
        try:
            if how == "mac":      # the coordinator's own seeds and commitments at Take, and a top that is ground ahead
                mine = {}
                def told(rid, cms):
                    for i, c in enumerate(cms): mine[rid, i] = {a: rng.integers(0, 256, 32) for a in c}
                    return [{a: hashed("G", "commit", w.kid, (rid, i), a, s) for a, s in mine[rid, i].items()} for i in range(len(cms))]
                al = (w.attempts([[w.nonces(1)[0], None]], told) or [None])[0]
                if al is None: continue
                B, sd = w.att[al], mine[al]; om = next(o for o in (rng.integers(0, 16, (6, 256)) for _ in range(9999)) if steered(w, msg, w.top(al, o, B["jt"], sd)))
                w.seeds(al, msg, om, B["jt"])
            else:
                al = w.ready(); B = w.att[al]; om = B["om"]; sd = w.seeds(al, msg, om, B["jt"])
                if how == "commit":      # helper 1 names another seed after the honest ones have opened
                    if 1 not in sd: w.drop(al); continue
                    sd = next(x for x in ({**sd, 1: rng.integers(0, 256, 32)} for _ in range(9999)) if steered(w, msg, w.top(al, om, B["jt"], x)))
                else: om = next(o for o in (rng.integers(0, 16, (6, 256)) for _ in range(9999)) if steered(w, msg, w.top(al, o, B["jt"], sd)))
            c = w.told(al, sd, om); w1 = w.top(al, om, B["jt"], sd); ps = w.low(al, c)
            r = w.rec[0][al]; true = same(c, sample_in_ball(challenge(message_rep(w.key.pk, msg), w1)))
            won += w.finish(al, msg, c, w1, ps) is not None and true; w.drop(al)
        except Refused: [w.drop(x) for x in list(w.rec[0])]
    return won
def ahead(runs):
    w, rel, ok, zero = small(""), 0, 0, 0
    while rel < runs:
        al, c, w1 = w.begin(b"x", rng.integers(0, 16, (6, 256))); r = w.finish(al, b"x", c, w1, w.low(al, c)); w.drop(al)
        if r is not None: rel, ok, zero = rel + 1, ok + r, zero + steered(w, b"x", w1)
    return rel, w.n["asked"], zero, w.n["bad"]
def verdict(off, runs):
    """A corrupt maker reads its own token in K after a false D. Counts by the true verdict on that D."""
    w, seen = small(off), [[0, 0], [0, 0]]
    for _ in range(runs):
        al, c, w1, ps = upto(w, True, maker=1); kit = w.kit(); D = (w.mask(al, kit) + int(rng.integers(1, P))) % P; s = w.answer(al, w.open(al, ps, D)); i = w.att[al]["R"].index(1)
        b = int(w.cells(D)[w.items[kit]["cell"]]); seen[b][0] += same(s[2][i], w.att[al]["tk"][1][2]); seen[b][1] += 1
    return "%d of %d passes and %d of %d refusals read as passes" % (*seen[1], *seen[0])
def screen(off, runs):
    w, won = small(off), 0
    for _ in range(runs):
        al, c, w1, ps = upto(w, False); e = w.open(al, np.clip(ps, w.lo, w.hi - 1), w.mask(al, w.kit())); s = w.answer(al, [0 * e[0], e[1], e[2]])
        won += w.opened(al, s) and same(w.response(al, s, ps, c)[1] % Q, (w.att[al]["y"].sum(0) + mul(c, w.key.s1)) % Q)
    return won
def third(off, runs):
    w, won, n = small(off), 0, 0
    while n < runs:
        al, c, w1, ps = upto(w, True); kit = w.kit(); D = w.mask(al, kit)
        if w.cells(D)[w.items[kit]["cell"]]: w.drop(al); continue
        n += 1; won += same(w.response(al, w.answer(al, w.open(al, ps, D)), ps, c)[1] % Q, (w.att[al]["y"].sum(0) + mul(c, w.key.s1)) % Q)
    return won
def factor(off, runs):
    won = 0
    for _ in range(runs):
        w, got = small(off), []
        for lie in (1, 0):      # a false D with the true e, and then the true D with e moved by 1
            al, c, w1, ps = upto(w, True, maker=1); D = w.mask(al, w.kit()); e = w.open(al, ps, (D - lie) % P); e[1] = (e[1] + np.array([1 - lie, 0, 0, 0])) % P
            got.append((w.answer(al, e)[1][0] - w.att[al]["tk"][1][1])[:4] % P)
        lam = m4(got[0], inv4(got[1])); al, c, w1, ps = upto(w, True); D = w.mask(al, w.kit()); e = w.open(al, ps, (D - 12345) % P); e[1] = (e[1] - mp(12345, lam)) % P
        won += same(lam, w.lock["lam"]) and w.opened(al, w.answer(al, e), (1,))
    return won
def token(off, runs):
    w, won, n = small(off), 0, 0
    while n < runs:
        new = w.nonces(4); als = w.attempts([[new[0], None], [new[3], None]])
        try:
            (a1, c1, p1), (a2, c2, p2) = ((al, c, w.low(al, c)) for al in als for c in [w.told(al, w.seeds(al, b"x", w.att[al]["om"], w.att[al]["jt"]))])
            if inside(w, p2): a1, c1, p1, a2, c2, p2 = a2, c2, p2, a1, c1, p1
            if inside(w, p2): raise Refused
            s = w.answer(a1, w.open(a1, p1, w.mask(a1, w.kit())))
            if w.opened(a1, s): n += 1; won += same(w.response(a2, s, p2, c2)[1] % Q, (w.att[a2]["y"].sum(0) + mul(c2, w.key.s1)) % Q)
        except (Refused, ValueError): pass
        [w.drop(x) for x in list(w.rec[0])]
    return won
def twice(off, how, runs):
    won = 0
    for _ in range(runs):
        w = small(off); shift = lambda al: 16 * w.om * w.att[al]["J"]
        try:
            if how == "block":      # a block that has opened is carried into the next batch
                al, c, _ = w.begin(b"x"); ps = w.low(al, c); n = w.att[al]["names"]; a2 = w.attempts([n])[0]; c2 = w.told(a2, w.seeds(a2, b"x", w.att[a2]["om"], w.att[a2]["jt"]))
                won += s2_from(w, ps - shift(al), w.low(a2, c2) - shift(a2), c, c2)
            if how == "live":       # all signers restart, the recorded Take frees an opened block, and it is carried
                al, c, _ = w.begin(b"x"); log, ps = w.log, w.low(al, c); w.restart()
                for j in w.S: w.take(j, *log[:5], log[5][j])
                a2 = w.attempts([[w.nonces(1)[0], w.att[al]["names"][1]]])[0]; c2 = w.told(a2, w.seeds(a2, b"x", w.att[a2]["om"], w.att[a2]["jt"]))
                won += s2_from(w, ps - shift(al), w.low(a2, c2) - shift(a2), c, c2)
            if how == "item":       # two new blocks of one batch, and the rows of their dealers
                (a1, c1, _), (a2, c2, _) = w.begin(b"x"), w.begin(b"x"); x1, x2 = (w.items[w.att[a]["names"][1]]["xi0"] for a in (a1, a2))
                won += s2_from(w, w.low(a1, c1) - shift(a1) - x1, w.low(a2, c2) - shift(a2) - x2, c1, c2)
            if how == "kit":        # one kit under two attempts
                (a1, c1, _), (a2, c2, _), kit = w.begin(b"x"), w.begin(b"x"), w.kit(); T_ = lambda al: w.number(w.rec[0][al]["c"], w.rec[0][al]["wt"], w.items[w.att[al]["names"][0]]["u"], w.key.gam[:128] % P, 0)[0]
                won += (w.mask(a1, kit) - w.mask(a2, kit) - T_(a1) + T_(a2)) % P == 0
            if how == "nonce":      # after a release the nonce is named again, until a new attempt on it lies inside the window (40 tries at most)
                while True:
                    al, c, w1, ps = upto(w, True)
                    if w.finish(al, b"x", c, w1, ps) is not None: break
                n = w.att[al]["names"][0]
                for _ in range(40):
                    a2 = w.attempts([[n, None]])[0]
                    try: c2 = w.told(a2, w.seeds(a2, b"y", w.att[a2]["om"], w.att[a2]["jt"]))
                    except Refused: continue
                    p2 = w.low(a2, c2)
                    if inside(w, p2): won += w.finish(a2, b"y", c2, w.att[a2]["w1"], p2) is not None; break
                    w.drop(a2)
            if how == "vector":     # the rows of the kit's mask and of a screen share their streams, and a true Open shows the screen
                al, c, w1, ps = upto(w, True); kit = w.kit(); D = w.mask(al, kit); e = w.open(al, ps, D); it = w.items[kit]
                won += (it["r0"][0] - it["aP"][0] - e[1][0] - it["r"]) % P == 0
            if how == "list":       # the two corrupt holders alone, or one of them twice
                for S in ((1, 2), (1, 2, 2)):
                    try: won += same(centre(w.enrol(S)["s1"] + sum(w.mine(j, "q", (5, 256), w.sets(S)[0], ("enrol", hashed(S), "s1")) for j in S)), w.key.s1) / 2
                    except Refused: pass
        except (Refused, IndexError): pass
    return int(won)
def window(off, runs):
    w, rel = small(off), 0
    for _ in range(runs):
        al, c, w1, ps = upto(w, False); rel += w.finish(al, b"x", c, w1, ps) is not None; w.drop(al)
    return rel, w.n["bad"]


good = [run(40, 3, 1, 3, 480, 10, 9, [[1, 1]], 1, (4, 18)), run(24, 7, 2, 5, 480, 10, 10, E2, 2, (5, 18)), run(12, 13, 4, 17, 384, 11, 10, E4, 1, (6, 18))]
print("Three helpers with helper 1 corrupt, and three signers with two corrupt. Rule dropped; rule kept:")
def show(text, a, b, holds): print("  %s: %s; %s" % (text, a, b), flush=True); good.append(holds)
for how, text in (("commit", "no test of commitments, releases under eight chosen bits of the challenge"), ("late", "the sum of the top told after the seeds, the same"), ("mac", "commitments outside the verdict, the same")):
    a, b = steer(how, how, 4), steer("", how, 4); show(text, a, b, a == 4 and b == 0)
x = ahead(12); print("  all rules kept, a top moved at random ahead: %d releases, %d within the format, %d with eight zero bits, %d values off the simulator's" % x, flush=True); good.append(x[1:] == (0, 0, 0))
a, b = verdict("wrap", 16), verdict("", 16); show("no wrap, a false D", a, b, not a.startswith("0") and b.startswith("0"))
for f, off, text, n in ((screen, "screen", "no screen, responses of attempts outside the window", 8), (third, "third", "V under two tokens only, responses that the test refuses", 3), (factor, "factor", "one factor for all kits, the key lambda and an opening on a false D", 4), (token, "token", "tokens that name no attempt, responses of refused attempts", 4)):
    a, b = f(off, n), f("", n); show(text + " in %d runs" % n, a, b, a >= n - 2 > 0 and b == 0)
for off, how, text in (("mark2", "block", "no mark on a block, all of s2"), ("live", "live", "Take on a batch that is not live, all of s2"), ("item", "item", "rows that name no item, all of s2"), ("kit", "kit", "a kit twice, a difference of two numbers T"),
                       ("nonce", "nonce", "no mark on a nonce, two releases on it"), ("vector", "vector", "rows that name no vector, the mask of D"), ("list", "list", "a short or repeating list, all of s1")):
    a, b = twice(off, how, 6), twice("", how, 6); show(text + " in 6 runs", a, b, a >= 4 and b == 0)
a, b = window("window", 40), window("", 40); show("no test of the window, releases and false lifts in 40 runs", a, b, a[1] > 0 and b == (0, 0))
print("the runs hold and each dropped rule shows:", all(good))
sys.exit(0 if all(good) else 1)
