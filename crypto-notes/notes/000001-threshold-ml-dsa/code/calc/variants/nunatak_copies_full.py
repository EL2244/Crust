"""Nunatak's key generation under copies at full size: three moves on proof 2 (proofs/nunatak-resets.md, section 5).

Run: python3 nunatak_copies_full.py   (five to ten minutes and 1.3 GB)
Real: the steps, tags, pads, salts and tests of nunatak_copies_inputs.py on keys of ML-DSA-65, values in 23 bits, and proofs of 16 lanes and five levels over the field of q^11 elements.
Ideal: KEM and signatures of round 1. Hashes are those of _inputs_kit.py, with digests of 32 bytes, and draws reduce modulo q or 3. The digest of the dealing reads the bytes as they came.
Each move runs under all rules and then with one rule dropped. It reads messages and the state of the corrupt party, and solves 11,275 linear equations modulo q.
It wins if its key is the one that the honest parties store and signs a new message for OpenSSL's verifier. It uses neither t nor the small range of the unknowns, so fewer copies may serve.
"""
import sys
from itertools import permutations
from math import comb

from _nunatak_copies_full import *

U, ROOM = 4 * Full.n + E, (1 << 23) - Q      # unknowns: a table of proof 2 and one mask; values with a second form in 23 bits


def wins(r, digits, *good):
    s, x = lift(digits % 3), r.p[good[0]].stored
    return bool((s == whole(*(r.p[i] for i in good))).all()) and forges(x["rho"], x["t"], s, r.net.rng)


def finals(net, how):
    """The dealer is corrupt. It leads copies of both signers onto new chains of proof 2, by false dealings or by other forms of the true one. Each final of the first signer gives 11 equations."""
    r, starts, need = Run(net, bad={0}, stop=2, make=Full), 1, U // E
    while how == "forms" and 1 << (r.p[0].o2 < ROOM).sum() < need:      # the dealer starts again until its dealing has enough forms
        r, starts = Run(net, bad={0}, who=r.who, stop=2, make=Full), starts + 1
    r.go(3, 9)
    o, m = r.p[0].o2, np.empty((U, U + 1))
    low = np.flatnonzero(o < ROOM)
    for n in range(need):
        d, from2, from1 = r.p[0], r.out[3][2], r.out[4][1]
        if n:
            st = o.copy()
            st[low if how == "forms" else 0] += Q * (n >> np.arange(len(low)) & 1) if how == "forms" else n
            d, x, y = (twin(z) for z in r.snap[2])
            out = d.deal(pack23(st if how == "forms" else st % Q))
            from2 = y.r3(m={0: out[2], 1: r.inp[3][2]["m"][1]})
            if from2 is None or x.r3(m={0: out[1]}) is None or (from1 := x.r4(m={2: from2[1]})) is None:
                return False, "copy %d refuses: %s" % (n, net.refused[-1][2])
        b = d.unpad({2: from2[0]}, 2, 3, d.DG + d.FIN)
        dg = [b[i:i + 32] for i in range(0, d.DG, 32)]
        w = lage(0, CUT[2][3], coin(d.sid, dg, 5))
        m[E * n:E * n + E] = centred(np.concatenate([back(w[1:], 5, d.sid, dg), mat(w[0]).T, raw24(d.unpad({1: from1[0]}, 1, 4, d.FIN))[:E, None]], 1).astype(float))
    v = solve(m)
    if v is None:
        return False, "the equations are not independent"
    xc = (v[:-E].reshape(-1, 1, 2) == arr(ELL[:, 1:])).all(2).argmax(1)
    return wins(r, r.p[0].x[1] + r.p[0].x[2] + xc, 1, 2), "%d copies of each signer" % (need - 1) + (", on %d of the %d values with a second form, at start %d" % ((need - 1).bit_length(), len(low), starts) if how == "forms" else "")


def sent(e, frame):
    """What the first signer reads from the levels of proof 2: rows on the table of the prover and its mask, with the sent values last. Of level 5 it takes five of the ten values."""
    e.dg[0] = 0
    d2, M, _ = e.signer({2: frame}, 2, 3, 2, e.FIN)
    dg, G, out = e.chain(2, d2, M), parts(raw24(M).reshape(-1, E), 2), []
    wt, v, X = weigh(e.sid, dg, 2), e.v(2).reshape(16, -1), ext(1, 16, SENT[2][0])
    row = lambda k, mask, g: out.append(np.concatenate([k, mat(mask).T, g[:, None]], 1))
    for x, g in zip(X, G[0]):
        row((wt.repeat(4, 0).T[:, None] * (x @ v % Q) % Q * x[:, None] % Q).reshape(E, -1), 0 * g, g)
    V = v.T @ lage(1, 16, coin(e.sid, dg, 1)) % Q
    for i, L in enumerate(CUT[2][:3], 2):
        V = blocks(V, L)
        for x, g in zip(ext(1, L, SENT[2][i - 1]), G[i - 1]):
            row(back((x[:, None, None] * (np.tensordot(x, V, 1) % Q) % Q).reshape(-1, E), i, e.sid, dg, wt), 0 * g, g)
        V = fold(V, coin(e.sid, dg, i))
    V = np.concatenate([e.mask(2), blocks(V, CUT[2][3])[:, 0]])
    for x, g in list(zip(ext(0, CUT[2][3], SENT[2][4]), G[4]))[1:6]:
        k = x[:, None] * (x @ V % Q) % Q
        row(back(k[1:], 5, e.sid, dg, wt), k[0], g)
    return np.concatenate(out)


def levels(net):
    """The first signer is corrupt and sends copies of the second other digests of its dealing. Levels under one stream differ by equations in the dealt values.
    Those of level 1 reach their full rank after 16 copies."""
    r = Run(net, bad={1}, make=Full)
    true, m, n, top = sent(twin(r.snap[2][1]), r.out[3][2][1]), np.empty((U, U + 1)), 0, 0
    rows, cols = net.rng.permutation(U), np.append(net.rng.permutation(U - E), np.arange(U - E, U + 1))      # some rows are sparse, so both orders are mixed
    while top < U:
        e, n = twin(r.snap[2][1]), n + 1
        e.lie = dict(delta=H("other", n))
        x = sent(e, twin(r.snap[2][2]).r3(m={0: r.inp[3][2]["m"][0], 1: e.deal()[2]})[1]) - true
        x = x[15 * E * (n > 16):][:U - top]
        m[rows[top:top + len(x)]], top = centred(x[:, cols].astype(float)), top + len(x)
    if not m.any():
        return False, "%d copies repeat the levels of the true run" % n
    got, u = solve(m), np.zeros(U, np.int64)
    if got is None:
        return False, "the equations are not independent"
    u[cols[:-1]] = got
    o = arr(u[:-E] * np.tile([inv(x) for x in W], Full.n) + e.o1).reshape(-1, 2)
    return wins(r, o[:, 0] + 2 * o[:, 1] + e.x[0], 0, 2), "%d copies of the second signer" % n


def honest(roles):
    net = Links(sum(roles[:2]) + roles[0])
    r = Run(net, roles=roles, make=Full)
    s, x = whole(*r.p), r.p[0].stored
    return s is not None and (s == r.key()).all() and np.abs(fips.centre(s)).max() == 4 and (x["t"] == stock(x["rho"], s)).all() and forges(x["rho"], x["t"], s, net.rng) and not net.refused


bad = []


def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    bad.extend([] if ok else [text])


check("honest runs in all six orders of the roles store a key in range that signs for OpenSSL's verifier", all(honest(x) for x in permutations(range(3))))
check("blocks of the levels: %s and %s; bytes of the levels: %d and %d" % (CUT[0], CUT[2], Full.levels(None, 0), Full.levels(None, 2)), (Full.levels(None, 0), Full.levels(None, 2)) == (2145, 1683))
for rule, why, text, play in (("test 0 at E1", "refuses: test 0 at E1", "the first signer tests proof 0 before its final leaves", lambda net: finals(net, "false")),
                              ("range", "refuses: range", "values lie below q", lambda net: finals(net, "forms")), ("salt apart", "repeat", "proof 2 reads nothing from the first signer", levels)):
    got, how = play(Links(1))
    check("%s, rule kept: no key; %s" % (text, how), not got and why in how)
    got, how = play(Links(1, [rule]))
    check("%s, rule dropped: the key; %s" % (text, how), got)
n, p = 4 * Full.n, ROOM / Q
print("dealt values with a second form: %.2f of %d in the mean; 11 or more with chance %.2f" % (n * p, n, 1 - sum(comb(n, k) * p ** k * (1 - p) ** (n - k) for k in range(11))))
sys.exit(bool(bad))
