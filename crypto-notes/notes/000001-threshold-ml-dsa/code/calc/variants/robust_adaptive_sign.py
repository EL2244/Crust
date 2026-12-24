"""A reduction with no key sends the bare points of robust Yedoma at full size (proofs/robust-seeds-adaptive.md, Theorem 1).

Run:  python3 robust_adaptive_sign.py          (about a minute)
Seven holders keep pieces of a dummy key, of lines on a code and of gates, modulo q. A stock signer holds the key. The game raises held points at Low,
Band and Release, the coordinator reads each value from three points, and OpenSSL tests the signature. Two parties fall at random times, and a checker
forms their points again from the pieces that show. Pieces are uniform entries of tables, with no seeds behind them. Top, marks, checks and batches are left out, and Band runs on each attempt.
"""
import sys
from itertools import combinations

import numpy as np
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import *

N, f, G, R, bad = 7, 2, 2 * G2, 3 * 1023, []
H, SLOT = tuple(range(1, N + 1)), (0, Q - 1, Q - 2)
SETS = list(combinations(H, f))
E = [[pow(J, i, Q) for J in H] for i in range(3)]      # three rows, seven dealers, rank 3 on any five
inv = lambda a: pow(int(a) % Q, -1, Q)
phi = lambda U, s, l: (l - U[0]) * (l - U[1]) * inv((SLOT[s] - U[0]) * (SLOT[s] - U[1])) % Q
times = lambda c, v: intt(ntt(c % Q) * ntt(v.reshape(-1, 256) % Q) % Q).ravel()


def check(text, ok):
    print(("ok   " if ok else "FAIL ") + text, flush=True)
    if not ok: bad.append(text)


def solve(M, b):
    """One solution of M x = b modulo q, for columns b, or None if the rows of M are dependent."""
    M, b, piv = np.array(M, np.int64) % Q, np.array(b, np.int64).reshape(len(M), -1) % Q, []
    for r in range(len(M)):
        c = np.nonzero(M[r])[0]
        if not len(c): return None
        c = c[0]; u = inv(M[r, c]); M[r], b[r] = M[r] * u % Q, b[r] * u % Q; piv.append(c)
        for o in range(len(M)):
            t = M[o, c]
            if o != r and t: M[o], b[o] = (M[o] - t * M[r]) % Q, (b[o] - t * b[r]) % Q
    x = np.zeros((M.shape[1], b.shape[1]), np.int64); x[piv] = b
    return x


def play(seed, drop=()):
    rng = np.random.default_rng(seed); uni = lambda n: rng.integers(0, Q, n)
    A = expand_a(rho := rng.bytes(32)); mv = lambda v: intt(mat(A, ntt(v.reshape(5, 256) % Q))).ravel()
    row = lambda k: np.concatenate([np.where(np.arange(256) <= k % 256, 1, -1) * a[(k % 256 - np.arange(256)) % 256] for a in intt(A[k // 256])]) % Q
    s1, s2 = rng.integers(-4, 5, 1280), rng.integers(-4, 5, 1536); t = (mv(s1) + s2) % Q
    t1, t0 = power2round(t.reshape(6, 256)); pk = pk_encode(rho, t1)
    T = {("xi", J): {U: uni(1280) for U in SETS if J not in U} for J in H} | {("mu", i): {U: uni(1536) for U in SETS} for i in range(3)}
    T |= {"k1": {U: uni(1280) for U in SETS}, "k2": {U: uni(1536) for U in SETS}}
    total = lambda k: sum(T[k].values()) % Q
    pub = {"k1": (rng.integers(-4, 5, 1280) - total("k1")) % Q, "k2": (rng.integers(-4, 5, 1536) - total("k2")) % Q}      # a dummy key
    gate = [rng.integers(0, 1024, (3, 1536)).sum(0) for _ in range(3)]
    pub |= {("m", i): (gate[i] - total(("mu", i))) % Q for i in range(3)}
    sl, C, seen, sent = (0, 0, 1), [], {}, []
    def point(w, s, l, tab=T):
        at = (lambda k: sum(x * (1 if l is None else phi(U, s, l)) % Q for U, x in tab[k].items()) % Q)
        if w[0] == "y": return sum(E[w[1]][J - 1] * at(("xi", J)) % Q for J in H) % Q
        return (pub[w] + at(("mu", w[1]) if w[0] == "m" else w)) % Q
    shar = [(("y", i), sl[i]) for i in range(3)] + [(("m", i), sl[i]) for i in range(3)] + [("k2", s) for s in (0, 1)]
    off = {x: {l: 0 for l in H + (None,)} for x in shar}
    held = lambda w, s, l=None: (point(w, s, l) + (off[w, s][l] if (w, s) in off else 0)) % Q
    over = lambda *no, has=(): [U for U in SETS if set(C) | set(has) <= set(U) and not set(no) & set(U)]
    def lift(w, s, d):
        for l in H + (None,): off[w, s][l] = (off[w, s][l] + d * (1 if l is None else phi(over()[0], s, l))) % Q
    def fall(j):
        for ks, rows in [([("xi", J) for J in H if J != j and J not in C], shar[:3])] + [([("mu", i)], [shar[3 + i]]) for i in range(3)] + [(["k2"], shar[6:])]:
            if "moves" in drop: break
            C1 = tuple(C) or ([h for h in H if h != j][-1],); V = tuple(sorted(C1 + (j,)))
            cols = [(k, U) for k in ks for U in over(j, has=C1) if U in T[k] and V in T[k]]
            sol = solve([[(E[x[0][1]][k[1] - 1] if k[0] == "xi" else 1) * phi(U, x[1], j) % Q for k, U in cols] for x in rows], [off[x][j] + 0 * pub["k2" if x[0][0] != "y" else "k1"] for x in rows])
            old = {x: {l: point(*x, l) for l in H} for x in rows}
            for (k, U), e in zip(cols, sol):
                T[k][U], T[k][V] = (T[k][U] + e) % Q, (T[k][V] - e) % Q
            for x in rows:
                for l in H: off[x][l] = (off[x][l] - point(*x, l) + old[x][l]) % Q
        for k in T: seen.setdefault(k, {}).update({U: T[k][U].copy() for U in over(j) if U in T[k]})
        C.append(j)
    def send(form, s):      # all honest parties send, fallen ones follow the code on what has shown, and three points give the value
        pts = {l: form(lambda w: point(w, s, l, seen) if l in C else held(w, s, l)) % Q for l in H}
        sent.extend((l, s, form, pts[l]) for l in H if l not in C)
        val = lambda P: sum(pts[l] * (np.prod([(SLOT[s] - x) % Q * inv(l - x) % Q for x in P if x != l], dtype=object) % Q) % Q for l in P) % Q
        a, b = val(tuple(rng.choice(H, 3, replace=False))), val((1, 4, 7))
        return a.astype(np.int64), bool((a == b).all())
    when = dict(zip(sorted(rng.choice(10, 2, replace=False)), rng.choice(H, 2, replace=False))); step, out = 0, dict(signed=0, fit=True, band=0)
    def tick():
        nonlocal step
        if step in when: fall(int(when[step]))
        step += 1
    d = (t - mv(held("k1", 0)) - held("k2", 0)) % Q
    for s in (0, 1):
        if "key" not in drop: lift("k2", s, d)
    for i in range(3):
        s, msg = sl[i], b"message %d" % i; mu = message_rep(pk, msg); release = i != 1
        while True:      # the stock signer, or for the attempt that is refused a low part that no nonce gives
            y = rng.integers(-G1 + 1, G1 + 1, 1280); w = mv(y) if release else uni(1536); w1 = high_bits(w); ct = challenge(mu, w1.reshape(6, 256)); c = sample_in_ball(ct)
            z, r = y + centre(times(c, s1)), (w - times(c, s2)) % Q if release else w
            h = high_bits(r + times(c, t0)) != high_bits(r)
            if abs(centre(r - G * w1)).max() < G2 - BETA and (not release or abs(z).max() < G1 - BETA and h.sum() <= 55): break
        u = G2 - centre((mv(z) - times(c, t) if release else r) - G * w1)      # read off Az - ct, with no key
        const = ((Q - 1) // 2 - w1) * inv(16) % Q
        low = lambda at, c=c, i=i, const=const: const - mv(at(("y", i))) + times(c, at("k2")) + at(("m", i))
        tick(); lift(("m", i), s, (u + gate[i] - low(lambda x: held(x, s))) % Q)
        V, ok = send(low, s); out["fit"] &= ok and bool((V == u + gate[i]).all())
        e = centre(times(c, t0)); hint = lambda v: np.where(e > 0, v < e, v >= G + e + (w1 == 0)) & (e != 0)
        Dn = np.nonzero(hint(np.maximum(V - R, 197)) != hint(np.minimum(V, G - 197)))[0]; out["band"] += len(Dn)
        tick(); dy = solve([row(k) for k in Dn], (gate[i] - held(("m", i), s))[Dn]).ravel() if len(Dn) else np.zeros(1280, np.int64)
        lift(("y", i), s, dy); lift(("m", i), s, mv(dy))
        m, ok = send(lambda at, i=i, Dn=Dn: at(("m", i))[Dn], s); out["fit"] &= ok and bool((m == gate[i][Dn]).all())
        tick()
        if not release: continue
        dy = (z - held(("y", i), s) - times(c, held("k1", s))) % Q; lift(("y", i), s, dy); lift(("m", i), s, mv(dy))
        zz, ok = send(lambda at, c=c, i=i: at(("y", i)) + times(c, at("k1")), s); out["fit"] &= ok
        zz = centre(zz); hh = high_bits(mv(zz) - times(c, t1 << D)) != w1
        try: mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig_encode(ct, zz.reshape(5, 256), hh.reshape(6, 256)), msg); out["signed"] += 1
        except Exception: pass
    tick()
    mine = [(l, s, fm, p_) for l, s, fm, p_ in sent if l in C]
    out["told"], out["true"] = len(mine), sum(bool((fm(lambda w: point(w, s, l, seen)) % Q == p_).all()) for l, s, fm, p_ in mine)
    out["key"] = bool(((mv(point("k1", 0, None)) + point("k2", 0, None)) % Q != t).mean() > .9)
    return out


runs = [play(k) for k in range(8)]
tot = lambda rs, k: sum(r[k] for r in rs)
check(f"8 games of three attempts: OpenSSL accepts {tot(runs, 'signed')} of 16 releases, all points fit, Band opened {tot(runs, 'band')} places, and the shared key does not fit t",
      tot(runs, "signed") == 16 and all(r["fit"] and r["key"] for r in runs))
check(f"fallen parties: {tot(runs, 'true')} of {tot(runs, 'told')} messages follow from the pieces that showed", tot(runs, "true") == tot(runs, "told") > 0)
for name, text in (("moves", "no move at a fall"), ("key", "no offset on the key")):
    rs = [play(k, (name,)) for k in range(8)]
    check(f"control, {text}: {tot(rs, 'true')} of {tot(rs, 'told')} messages follow", tot(rs, "true") < tot(rs, "told"))
print("%d checks failed" % len(bad))
sys.exit(1 if bad else 0)
