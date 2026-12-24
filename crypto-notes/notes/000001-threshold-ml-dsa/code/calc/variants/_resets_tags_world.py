"""The adversary of resets_tags_inputs.py: a lying coordinator that copies processes, supplies seeds and reads runs."""
import struct

import numpy as np

from _resets_tags_parties import *

TW = np.exp(1j * np.pi * np.arange(256) / 256)
ev = lambda v: np.fft.fft(v * TW)
back = lambda V: np.rint((np.fft.ifft(V) / TW).real).astype(np.int64)
TERMS = struct.pack("<QQB", 1, 900, 0)


def pairing(net, d, hosts, hold=(), change=lambda i, cts: cts):
    """Claim, Pair and Join. The places in hold get no Join, and change alters what a Join is sent."""
    lid = lid_of(net, d)
    claims = {i: h.claim(lid=lid) or b"" for i, h in hosts.items() if i > 1}
    made = {i: h.pair(lid=lid, claims={j: c for j, c in claims.items() if j > i}) or {} for i, h in hosts.items()}
    for i, h in hosts.items():
        if i not in hold: h.join(lid=lid, cts=change(i, {j: made[j][i] for j in hosts if j < i and i in made[j]}))
    return made


class World:
    def __init__(w, net, N=3, T=3, bad=(3,), pair=True, key=True, hosts=None, eks=None, domain=bytes(32), **par):
        w.net, w.fresh, w.n, w.links, w.mine, w.spent = net, lambda n=32: net.rng.bytes(n), 0, {}, {}, {}
        w.H = hosts or {i: Host(net, i, i in bad) for i in range(1, N + 1)}
        w.d = describe(T, [h.sk.pk for h in w.H.values()], eks or [h.ek for h in w.H.values()], domain, **par)
        for h in w.H.values(): h.descs.append(w.d)
        w.lid, w.S, w.form = lid_of(net, w.d), list(w.H)[:T], w.d.form
        if pair and w.form == "tags": w.made = pairing(net, w.d, w.H)
        if key: w.keygen()

    def keygen(w, run="k", before=lambda: None, **extra):
        w.run, d = run, w.d
        got = {i: w.H[i].offer(name=run, by="adv", lid=w.lid, rho=rho_of(d.domain)) for i in w.S}
        F, salt = [got[i][0] for i in w.S], w.fresh()
        w.kid = kid_of(d, w.lid, w.S, F, salt, TERMS); w.a = dict(zip(w.S, R.exponents(G("turn", w.kid), d.T)))
        total = sum(X(w.a[i], got[i][1]) for i in w.S) % Q
        before()
        ops = [w.H[i].open(run=run, by="adv", terms=TERMS, S=w.S, F=F, salt=salt, total=total, **extra.get("at%d" % i, {})) for i in w.S]
        w.ok = None not in ops
        if not w.ok: return False
        w.pk = key_of(d, w.lid, w.S, F, ops, w.kid, total)
        w.cert = dict(S=w.S, pk=w.pk, terms=TERMS, vouch=[w.H[i].finish(run=run, by="adv", ops=ops) for i in w.S])
        for i in w.S:
            if w.H[i].corrupt and w.form == "tags": w.read(i, w.H[i].runs[run].link)
        return True

    def read(w, i, link):
        for j, k in link.items(): w.links[i, j] = w.links[j, i] = k
    def share(w, i): return w.H[i].runs[w.run].s1
    def handles(w, who): return [(who[i].handle(run=w.run, by="adv") if i in who else None) or w.fresh(w.d.size) for i in w.S] if w.form == "tags" else []
    def lab(w, hs): return label(w.kid, hs) if w.form == "tags" else b""
    def asked(w): return {} if w.form == w.d.form else {"form": w.form}

    def commit(w, who, hs):
        """Tokens on the list hs. At a place that is missing or refuses, the adversary makes its own."""
        w.n += 1; out = {}
        for i in w.S:
            if i in who and (got := who[i].commit(run=w.run, by="adv", name=w.n, hs=hs, **w.asked())): out[i] = (w.n, *got)
            else: op, _, cm, body = draw_nonce(w.net, w.d, G("own", w.fresh()), w.kid, i, w.lab(hs)); w.mine[cm], out[i] = op, (None, cm, body)
        return out

    def mu(w, M): return R.mu_of(H(w.pk, 64), b"", M)
    def request(w, made, M=b"m", salt=None, total=None):
        F, salt = [made[i][1] for i in w.S], salt or w.fresh()
        if total is None: total = sum(X(e, made[i][2]) for e, i in zip(spin(w.kid, w.mu(M), salt, F), w.S)) % (1 << w.d.row.bw)
        return dict(F=F, salt=salt, total=total, M=M)

    def bind(w, who, made, rq, **extra):
        rep = {}
        for i, h in who.items():
            if made[i][0] is None or w.run not in h.runs: continue
            h.approve(w.run, b"", rq["M"])
            if got := h.reveal(run=w.run, by="adv", name=made[i][0], ctx=b"", **rq, **extra, **w.asked()): rep[i] = got
        return rep

    def unseal(w, rq, lab, rep, ops=None, keys=None):
        """The keys and openings that follow from replies, known links, own tokens and old values."""
        cd = content(w.net, w.kid, w.mu(rq["M"]), lab, rq["F"], rq["salt"], rq["total"], w.d.row.bw)
        one = lambda j, i: rep[j][1][i] if j in rep and rep[j][1] else tag(w.net, w.links[j, i], w.kid, cd, j, i) if (j, i) in w.links else w.fresh()
        key = {i: fold(one(j, i) for j in w.S if j != i) for i in w.S} | (keys or {})
        got = {i: w.mine[f] for i, f in zip(w.S, rq["F"]) if f in w.mine}
        got |= {i: xor(r[0], seal(w.net, cd, i, key[i])) if r[1] else r[0] for i, r in rep.items()}
        return got | (ops or {}), key, cd

    def answers(w, who, made, rq, lab, ops, key):
        ops, out = [ops.get(i, bytes(48)) for i in w.S], {}
        seen = challenge(w.net, w.d, w.kid, w.S, w.mu(rq["M"]), lab, rq["F"], rq["salt"], rq["total"], ops)
        for i, h in who.items():
            if made[i][0] is None or w.run not in h.runs: continue
            z = h.answer(run=w.run, by="adv", name=made[i][0], ops=ops, key=key[i])
            if z is not None and seen:
                out[i] = (z, seen[0][w.S.index(i)], seen[1][3])
                w.spent[i] = w.spent.get(i, 0) + np.abs(ev(seen[1][3])) ** 2
        return out

    def session(w, who, made, rq, hs, ops=None, keys=None, false=(), **extra):
        rep = w.bind(who, made, rq, **extra)
        ops, key, _ = w.unseal(rq, w.lab(hs), rep, ops, keys)
        return w.answers(who, made, rq, w.lab(hs), ops, key | {i: w.fresh() for i in false}), ops, key

    def plain(w, who=None, M=b"plain"):
        who = who or w.H; hs = w.handles(who); made = w.commit(who, hs)
        return w.session(who, made, w.request(made, M), hs)[0]

    def first(w):
        """A session on the empty list, so that this label is open no more."""
        made = w.commit(w.H, []); w.session(w.H, made, w.request(made, b"first"), [])
        return w

    def solve(w, one, two, v):
        """The share of v from two responses on one nonce, or None."""
        if v not in one or v not in two: return None
        (z, g, c), (z2, g2, c2) = one[v], two[v]
        den = ev(X(g2, c) - X(g, c2))
        return None if np.abs(den).min() < 1e-9 else back(ev(X(g2, z) - X(g, z2)) / den)
    def reads(w, one, two, v): s = w.solve(one, two, v); return s is not None and bool((s == w.share(v)).all())
    def over(w, i): return i in w.spent and w.spent[i].max() > w.d.row.B

    def forge(w, shares, M=b"nobody approved this"):
        stmt = w.lid + b(w.d.T) + bytes(w.S) + w.pk + TERMS  # the key must carry all vouches
        if any(s is None for s in shares) or not all(R.MLDSA_Verify(w.d.key[j], stmt, v or b"", R.VOUCH) for j, v in zip(w.S, w.cert["vouch"])): return False
        s1, t1, mu = sum(shares), R.unpack(w.pk[32:], 10), w.mu(M)
        for _ in range(100):
            y = w.net.rng.integers(-2 ** 18, 2 ** 18, (L, 256))
            w1 = R.HighBits(matvec(A(w.d.domain), y)); ct = H(mu + pack(w1, 4), 48); c = R.SampleInBall(ct); z = y + mul(c, s1)
            v = (matvec(A(w.d.domain), z) - mul(c, t1 << 13)) % Q; h = (R.HighBits(v) != w1).astype(np.int64)
            if R.size(z) < R.GAMMA1 - R.BETA and h.sum() <= 55 and (R.UseHint(h, v) == w1).all(): return bool(R.MLDSA_Verify(w.pk, M, R.sigEncode(ct, z, h), b""))
        return False


ROOT = np.array([pow(1753, 2 * k + 1, Q) for k in range(256)])
EVAL = np.ones((256, 256), np.int64)
for j in range(1, 256): EVAL[:, j] = EVAL[:, j - 1] * ROOT % Q
inv = lambda v: np.array([pow(int(x), -1, Q) if x else 0 for x in v])


def two_matrices(D, rhs):
    """Solves D s = rhs modulo q for five polynomials s, root by root, from the first five rows."""
    M = [[EVAL @ (D[r, c] % Q) % Q for c in range(L)] + [EVAL @ (rhs[r] % Q) % Q] for r in range(L)]
    for c in range(L):
        t = inv(M[c][c]); M[c] = [x * t % Q for x in M[c]]
        for r in range(L):
            if r != c: f = M[r][c]; M[r] = [(x - f * y) % Q for x, y in zip(M[r], M[c])]
    back_ = np.array([[pow(int(x), -1, Q) for x in EVAL[:, 1]]]).T
    V = np.ones((256, 256), np.int64)
    for j in range(1, 256): V[:, j] = V[:, j - 1] * back_[:, 0] % Q
    return R.centre(np.array([V.T @ M[c][L] % Q * pow(256, -1, Q) % Q for c in range(L)]), Q)
