#!/usr/bin/env python3
"""Plays against Table 1 and the rules at the end of section 4 of proofs/glaze-lasting-pool.md, on the small model of _lasting_session.py.

Run: python3 lasting_pool_toy.py
The coordinator and parties 4 and 5 are corrupt. A play works if the adversary gets an honest party marked, has a false value passed, gets an exact relation on
honest noise, masks or pads, or computes a value that the judge compares with the true one (a phase, its class modulo a small number, or the lasting key).
In the plays that end in leak() the judge hands the adversary the true phase and a decoy in the same class modulo P L, and the play works if only the true one fits.
This shows that the message reads the part of the noise that Lemma 4 hides. It does not compute the phase. engine_carries_lasting_full.py takes the step from a
long shift of the cheaters' choice to the key, at the constants of Table 3.
Real: ring arithmetic, samples, rows, digits, column tests, tags, tosses, pads, lanes and Check. Ideal: the dealt store and the hashes. The model holds no hard
instance (the key has 16 entries), so the plays that compute the key use exact linear equations only. It tests no range and no cap, and has no tossed lanes.
"""
import copy
from fractions import Fraction

import numpy as np

import _lasting_session
from _inputs_kit import H, Net, controls, flow, xor
from _lasting_session import *

BAD = (4, 5)
LONG = O([Q // 7 + 12345 * i for i in range(NS)])  # a shift of the sums that no fraction with d <= 3 makes short


class Strict(Net):
    strict = True


class Run:
    """One session. Hooks change replies or the messages of corrupt parties. The run stops at the first refusal of an honest party, and log keeps what was sent."""

    def __init__(r, net, S, form="main", stores=None, until=None, **hook):
        r.net, r.S, r.hook, r.log, r.form = net, list(S), hook, {}, form
        net.world, net.reading = getattr(net, "world", None) or deal(net), getattr(net, "reading", "count")
        net.ps = getattr(net, "ps", None) or [Signer(net, i, net.world[0][i], i in BAD) for i in range(N)]
        r.p, r.ok = {i: net.ps[i] for i in S}, False
        try:
            r.go(until)
        except StopIteration:
            pass

    def all(r, name, msg, until=None):
        out = r.log[name] = {}
        for i in sorted(r.S, key=lambda i: i in BAD):
            m = r.hook.get("to " + name, lambda r, i, m: m)(r, i, msg(i))
            out[i] = getattr(r.p[i], name)(**m)
        r.hook.get(name, lambda r, o: None)(r, out)
        if name == until or any(v is None for i, v in out.items() if i not in BAD):
            raise StopIteration
        return out

    def go(r, until):
        A = lambda name, msg: r.all(name, msg, until)
        hand = lambda out, i: {j: out[j][i] for j in r.S if j != i}
        echo = lambda out: lambda i: dict(rnd={j: out[j][0] for j in r.S}, tags={j: out[j][1][i] for j in r.S if j != i})
        no = A("start", lambda i: dict(S=r.S, form=r.form))
        up = A("upload", lambda i: dict(nonces=no))
        t1 = A("toss1", lambda i: dict(ct=sum(u["ct"] for u in up.values()), cm={j: up[j]["cm"] for j in r.S}, hand={j: up[j]["hand"][i] for j in r.S if j != i}))
        z = A("project", echo(t1))
        t2 = A("toss2", lambda i: dict(z=sum(z.values())))
        e = A("early", echo(t2))
        pf = A("multiply", lambda i: dict(hand=hand(e, i)))
        r.dec = slots(-Q * ((P * (sum(pf.values()) % 2**BT) + 2 ** (BT - 1)) >> BT))
        op = r.p[r.S[0]].opened
        o1 = A("program1", lambda i: dict(squares=[r.dec[x] for x in op], hidden={x: r.dec[x] for x in range(NS) if x not in op and r.S[x % len(r.S)] == i}))
        o2 = A("program2", lambda i: dict(t=sum(o1.values()) % P))
        t3 = A("toss3", lambda i: dict(t=sum(o2.values()) % P))
        if r.form == "main":
            c = A("lanes", echo(t3))
            t4 = A("toss4", lambda i: dict(cl=sum(c.values()) % Q))
            f = A("final", echo(t4))
            A("done", lambda i: dict(hand=hand(f, i)))
        r.ok = True

    def check(r, group, claims):
        try:
            c = r.all("check", lambda i: dict(group=group, claims=claims))
            return bool(r.all("accept", lambda i: dict(group=r.p[i].ck[0], hand={j: c[j][i] for j in r.S if j != i})))
        except StopIteration:
            return False

    def values(r): return sum(slots(p.ph) for p in r.p.values()) % P
    def sent(r, name, i=0): return r.log.get(name, {}).get(i)

    def true(r):
        a, p = r.values(), r.p[r.S[0]]
        return all((wa.dot(a) + ws.dot(a * a) + c - t) % P == 0 for (wa, ws, c), t in zip(formulas(p.inv, p.t), (p.t, p.t2))) and all((a[x] ** 2 - v) % P == 0 for x, v in zip(p.opened, p.squares))


def known(net, i):
    """f_i = alpha v + kappa, from the stores of the corrupt parties."""
    w = lag([0] + [j + 1 for j in BAD], i + 1)
    return w[0], (w[1] * net.world[0][BAD[0]]["f"] + w[2] * net.world[0][BAD[1]]["f"] + getattr(net, "fault", 0) * (i == 0)) % Q


def shared(p, count, m, *label): return sum((1 if j > p.i else -1) * res(count, m, "zs", p.st["k"][j], label) for j in p.o if j in BAD)  # the part of a pad that cheaters know


def fits(r, i, ph, total=None):
    """Does the product share of i fit this phase? The adversary forms <a, sk> from it, or from the total phase."""
    p, (al, ka) = r.p[i], known(r.net, i)
    ct, a = p.sum, p.a
    pad = shared(p, NS, Q, "upload", p.sid)
    A = (ct - total) % Q if total is not None else (p.ct - pad - ph - p.lam * inner(a, ka[:RANK * DEG])) * pow(int(p.lam * al), -1, Q) % Q
    pf = p.lam * (al * (times(A, A) - 2 * times(ct, A)) + ds(a, ct, ka)) - times(ph, ph) + times(ct, ct) * (i == r.S[0])
    off = lambda y: [(P * (int(m) * Q - (int(x) * pow(P, -1, Q) % Q << BT))) % (Q << BT) / (Q << BT) for m, x in zip(r.sent("multiply", i), y % Q)]
    return any(max(min(x, 1 - x) for x in off(pf + pad)) < 0.1 for pad in (shared(p, NS, Q, "product", p.dg0), 0))  # with the pad that cheaters know, or with none


def leak(r, i=0, step=P * L):
    if r.sent("multiply", i) is None:
        return False
    return fits(r, i, r.p[i].ph) and not fits(r, i, r.p[i].ph + step * O(r.net.rng.integers(1, 4, NS)))


def keep_dg(r, i, m):
    r.p[i].dg0 = r.p[i].dg
    return m


def shift(by=LONG):
    """Party 4 uploads samples whose phase is long."""
    def up(r, out):
        p = r.p[4]
        sa = (p.ct + by) % Q
        new = (sa >> CUT << CUT) + 2 ** (CUT - 1)
        p.ph, p.ct, p.off = p.ph + cen(new - p.ct, Q), new, cen(new - p.ct, Q)
        out[4]["ct"] = sa >> CUT
    return up


def short_z(r, out): out[4] = out[4] - r.p[4].G.dot(r.p[4].off)  # the projection of the phase with no shift


def retag(p, h, x): return x, p.tag(h, p.i, h, p.dg, x)


def false_sum(name, err, how="plain", cols=None):
    """Party 4 moves the sum of its R toward 0 by err(r). plain moves the last value, long adds a multiple of the polynomial that vanishes on all columns, and guess moves three columns."""
    def hook(r, out):
        p, (R, dg) = r.p[4], out[4][0][0]
        e = err(r) % Q
        if how == "long":
            Zc = O([1])
            for c in COL:
                Zc = np.convolve(Zc, O([1, -c]))
            base = O(np.zeros(len(Zc)))
            for x, v in zip(COL[:2 * K - 1], R):  # coefficients of R, by interpolation
                n = O([1])
                for y in COL[:2 * K - 1]:
                    if y != x:
                        n = np.convolve(n, O([1, -y])) * pow(x - y, -1, Q) % Q
                base[-len(n):] = (base[-len(n):] + v * n) % Q
            R = (base + Zc * e * pow(sum(horner(Zc, a) for a in MSG), -1, Q)) % Q
        else:
            at = [2 * K - 2, 2 * K - 1, 2 * K]
            dR = O([0] * (2 * K - 2) + [e * pow(int(SUM[-1]), -1, Q) % Q])
            R = (R + dR) % Q
            if how == "guess":
                W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
                tags = (W * np.concatenate([p.st["p"][0][1], p.rows[0][1]])).sum(0) + p.cover[0][name == "final"][1]
                dig = O([cols.get(c, 0) for c in range(COLS)])
                dg = H("tags", (p.dg,), (tags + dig * EXT.dot(dR)) % Q)
        out[4][0] = retag(p, 0, (R, dg))
    return hook


early_err = lambda r: -r.p[4].chi.dot(r.p[4].G.dot(r.p[4].off))
one = lambda **h: lambda n: leak(Run(n, [0, 4, 5], until="multiply", **{"to multiply": keep_dg}, **h))


def late_rows(n):
    """Party 4 sends its masks after toss 1 and fits them to G."""
    def to1(r, i, m):
        if i == 0:
            m["hand"] = {5: m["hand"][5]}
        return m

    def to2(r, i, m):
        if i == 0:
            p = r.p[4]
            p.y = p.y - gmat(toss(p.sid, 0, m["rnd"])).dot(p.off)
            m["late"] = {4: p.commit(0, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)}
        return m
    return leak(Run(n, [0, 4, 5], until="multiply", upload=shift(), **{"to toss1": to1, "to project": to2, "to multiply": keep_dg}))


def digits(n, crash=False):
    """Party 4 learns three digits, one guess in a session, and then passes a long shift."""
    cols = {}
    for c in (2 * K - 2, 2 * K - 1, 2 * K):
        for g in range(2**B):
            def test(r, out):
                p = r.p[4]
                W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
                tags = (W * np.concatenate([p.st["p"][0][1], p.rows[0][1]])).sum(0) + p.cover[0][0][1]
                tags[c] -= g * W[10][c]
                out[4][0] = retag(p, 0, (out[4][0][0][0], H("tags", (p.dg,), tags % Q)))

            def up(r, out):
                d = out[4]["hand"][0][0]
                d[0][0][c] = (d[0][0][c] + 1) % Q
                out[4]["hand"][0] = d, r.p[4].tag(0, 4, 0, r.p[4].sid, d)
            r = Run(n, [0, 4, 5], until="multiply", upload=up, early=test)
            if crash:
                r.p[0].crash()
            if r.sent("multiply") is not None:
                cols[c] = g
                break
            if r.sent("start") is None:
                return False
    return one(upload=shift(), project=short_z, early=false_sum("early", early_err, "guess", cols))(n)


def outlive(n, drop=True, race=False):
    """Sessions are opened up to step 5, one for each guess of three digits. Then the caller of party 0 drops its store, or the sessions go on with one list of marks.
    After a drop each process keeps a list of its own. In a race all replies come at one time, and a reply with true openings writes its list last."""
    n.world, n.reading, tries, cols, make = deal(n), "count", [], {}, wider() if race else Signer

    def opened(**hook):
        while True:
            n.ps = [make(n, i, n.world[0][i], i in BAD) for i in range(N)]
            r = Run(n, [0, 4, 5], until="early", **hook)
            if r.sent("early") is not None:
                return r
    for c in (2 * K - 2, 2 * K - 1, 2 * K):
        for g in range(2**B):
            def up(r, out, c=c):
                d = out[4]["hand"][0][0]
                d[0][0][c] = (d[0][0][c] + 1) % Q
                out[4]["hand"][0] = d, r.p[4].tag(0, 4, 0, r.p[4].sid, d)

            def test(r, out, c=c, g=g):
                p = r.p[4]
                W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
                tags = (W * np.concatenate([p.st["p"][0][1], p.rows[0][1]])).sum(0) + p.cover[0][0][1]
                tags[c] -= g * W[10][c]
                out[4][0] = retag(p, 0, (out[4][0][0][0], H("tags", (p.dg,), tags % Q)))
            tries.append((c, g, opened(upload=up, early=test)))
    last = opened(upload=shift(), project=short_z)
    for r in [t[2] for t in tries] + [last] if drop else []:
        r.p[0].drop()
    reply = lambda r: r.p[0].multiply(hand={j: r.log["early"][j][0] for j in (4, 5)})
    batch = [t[2] for t in tries] + [opened()] if race else []
    for r in batch:
        r.p[0].read()
    for c, g, r in tries:
        if (race or c not in cols) and reply(r) is not None:
            cols[c] = g
    for r in batch[-1:]:
        reply(r)
    for r in batch:
        r.p[0].write()
    if len(cols) < 3:
        return False
    false_sum("early", early_err, "guess", cols)(last, last.log["early"])
    last.p[0].dg0 = last.p[0].dg
    last.log["multiply"] = {0: reply(last)}
    return leak(last)


def twice(n, what):
    """Two sessions whose labels, vectors or names repeat."""
    keep = {}

    def up(r, i, m):
        if what == "nonces":
            m["nonces"] = keep.setdefault("n", dict(m["nonces"]))
        if what == "vectors":
            m["a"] = vec(b"fixed", 0)
        return m
    a = Run(n, [0, 4, 5], until="upload", **{"to upload": up})
    y, ph, pad, A = a.p[0].y, a.p[0].ph, a.p[0].pad, a.sent("upload")
    b = Run(n, [0, 4, 5], until="upload", **{"to upload": up})
    if A is None or b.sent("upload") is None:
        return False
    if what == "vectors":
        return all((((A["ct"] - b.sent("upload")["ct"]) << CUT) - pad + b.p[0].pad - ph + b.p[0].ph) % Q == 0)
    return all((A["hand"][4][0][0][0] - b.sent("upload")["hand"][4][0][0][0] - ENC.dot((y - b.p[0].y)[:K])) % Q == 0)


def marked(n, form="main", **h):
    r = Run(n, [0, 1, 4], form, **h)
    if form == "late":
        r.hook["to check"] = lambda r, i, m: dict(m, group=int(i == 1))
        r.check(0, claims(r))
    return bool((n.ps[0].st["marks"] | n.ps[1].st["marks"]) & {0, 1})


def bend(name, path):
    def hook(r, i, m):
        if i == 0:
            x = m["hand"][1][0]
            for k in path:
                x = x[k]
            x[0] = (x[0] + 1) % Q
        return m
    return {"to " + name: hook}


def split(n, lists=True):
    """Two honest parties get two lists of commitments, or on one list two pieces of party 4 for toss 2, each under a valid tag.
    So they read two tosses, and their sums toward party 4 give a sum on the pad of the samples."""
    alt = res(32, 256, "other piece").astype(np.uint8).tobytes()

    def to1(r, i, m):
        if i == 1:
            m["cm"] = m["cm"] | {4: [H("cm", r.p[4].sid, 4, e, alt) for e in range(4)]}
        return m

    def to(e):
        def f(r, i, m):
            if i == 1:
                m["rnd"] = m["rnd"] | {4: alt}
            if i != 4:
                m["tags"][4] = r.p[4].tag(i, 4, i, r.p[i].dg, e, m["rnd"][4])
            return m
        return f
    own = lambda r, i, m: dict(z=r.log["project"][i]) if i != 4 else m
    return sum_on_pad(Run(n, [0, 1, 4], until="early", **{"to toss1": to1, "to project": to(0), "to toss2": own} if lists else {}, **{"to early": to(1)}))


def sum_on_pad(r):
    if r.sent("early") is None or r.sent("early", 1) is None:
        return False
    a, b, c = r.p[0], r.p[1], r.p[4]
    got = sum(SUM.dot(r.sent("early", p.i)[4][0][0]) - p.chi.dot(p.z - p.G.dot(p.ct)) for p in (a, b)) + c.toward(4, 1, ("cover", 0))[0] + b.chi.dot(b.G).dot(c.pad)
    w = a.chi.dot(a.G) - b.chi.dot(b.G)
    return any(w % Q) and (got - w.dot(a.pad)) % Q == 0


def two(n, what):
    """Parties 0 and 1 are honest, and a pad is missing."""
    r = Run(n, [0, 1, 4], until={"samples": "upload", "toward": "early"}[what])
    a, b = r.p[0], r.p[1]
    (al, ka), (be, kb) = known(n, 0), known(n, 1)
    if what == "samples":
        x, y = a.lam * al % Q, b.lam * be % Q
        return all((y * (a.ct - a.lam * inner(a.a, ka[:RANK * DEG])) - x * (b.ct - b.lam * inner(a.a, kb[:RANK * DEG])) - y * a.ph + x * b.ph) % Q == 0)
    zeta = -res(1, Q, "zs", b.st["k"][4], (b.sid, 0, ("cover", 0)))[0]
    return (SUM.dot(r.sent("early", 1)[0][0][0]) + zeta - b.chi.dot(b.z - b.G.dot(b.ct)) - b.chi.dot(b.G).dot(b.pad)) % Q == 0


def bare_lanes(n):
    """Parties 2 and 3 are honest, and the weighted share of 2 holds 8/5 of the key. Its claims fit the total phase and no decoy."""
    r = Run(n, [2, 3, 5], until="lanes")
    a, (al, ka), total = r.p[2], known(n, 2), sum(p.ph for p in r.p.values())
    A = lambda t: (a.sum - t) % Q
    c = lambda t: O(a.lam * (al * const(d, times(A(t), A(t)) - 2 * times(a.sum, A(t))) + const(d, ds(a.a, a.sum, ka))) % Q for d in a.di)[1::2]
    small = lambda t: all(abs(cen(r.sent("lanes", 2)[1::2] - c(t), Q)) < 2 * HL)
    return r.sent("lanes", 2) is not None and small(total) and not small(total + P * L * O(n.rng.integers(1, 4, NS)))


def products(n):
    """Parties 2 and 3 are honest, and the weighted share of 2 holds 8/5 of the key."""
    r = Run(n, [2, 3, 5], until="multiply", **{"to multiply": keep_dg})
    total = sum(p.ph for p in r.p.values())
    return fits(r, 2, r.p[2].ph, total) and not fits(r, 2, r.p[2].ph, total + P * L * O(n.rng.integers(1, 4, NS)))


def false_value(n, **h):
    """The coordinator adds 1 to the last opening."""
    r = Run(n, [0, 4, 5], **{"to toss3": lambda r, i, m: dict(t=(m["t"] + 1) % P)}, **h)
    return r.ok and not r.true()


def fix_cl(r, out):
    p = r.p[4]
    ls = cen(sum(out.values()) + lane_public(p.sum, p.di, p.lnw), Q)
    p.err = O([0] * 6)
    p.err[0::2] = cen(p.tot - ls[0::2] - RADIX * ls[1::2], P)
    out[4] = (out[4] + p.err) % Q


def claims(r, off=0): return [(O(np.arange(NS) == 3), int(r.values()[3] + off) % P), (O(np.arange(NS) == 2), int(r.values()[2]))]


def false_claim(n, how):
    r = Run(n, [0, 4, 5], "late")

    def hook(r, out):
        p = r.p[4]
        e = cen(res(LANES * 2, P, "lanes", p.call_view(p.ck[1]), p.ck[0], p.ck[1]).reshape(LANES, -1)[:, 0], P)
        om = (out[4][0][0][0] + e) % Q
        out[4][0] = p.claim(0, om, e if how == "fit" else None)
    if how:
        r.hook["check"] = hook
    return r.ok and r.check(0, claims(r, 1))


def group_twice(n):
    r = Run(n, [0, 4, 5], "late")
    got = []
    for c in (claims(r), claims(r)[:1]):
        r.check(0, c)
        if r.sent("check") is None:
            return False
        p = r.p[0]
        own = p.ck[2][1][:, M:].dot(np.concatenate([p.toward(4, 6, "zeta"), p.toward(4, 6, "zeta'")]))
        got.append((r.sent("check")[4][0][0] - own + p.ck[2][2].dot(p.ct - p.pad), p.ck[2][2]))
    return all((got[0][0] - got[1][0] - (got[0][1] - got[1][1]).dot(r.p[0].ph)) % Q == 0)


def ready(n, S):
    for _ in range(8):
        r = Run(n, S, "late")
        if r.ok:
            return r


def lone_call(n):
    """No party is corrupt. Party 1 alone is called on group 0, its message is dropped, and all are called on group 1. Covers take the next free rows at each end."""
    r = ready(n, [0, 1, 2])
    r.p[1].check(group=0, claims=claims(r))
    r.check(1, claims(r))
    return any(n.ps[i].st["marks"] for i in (0, 1, 2))


def fixed_covers(n):
    """All calls take the same rows for their covers, so two polynomials R differ by a sum on shares and masks at the first 2K - 2 columns."""
    n.reading = "fixed"
    r, got = ready(n, [0, 4, 5]), []
    p = r.p[0]
    for g, c in ((0, claims(r)), (1, claims(r)[:1])):
        r.check(g, c)
        om, diff, R = r.sent("check")[4][0]
        xi, (Wl, Wf, _, _) = second(p, 0, 4, om, diff), p.ck[2]
        got.append((R[0][0], np.concatenate([p.lam * xi[0].dot(Wl) % Q, xi[0].dot(Wf) % Q]).reshape(-1, K).dot(ENC.T) % Q))
    val = np.concatenate([p.st["f"].reshape(-1, K).dot(ENC.T), p.rows[4][0]])
    return all(((got[0][0] - got[1][0]) % Q == (((got[0][1] - got[1][1]) * val).sum(0) % Q)[:2 * K - 1])[:2 * K - 2])


def kernel(n):
    """Four false claims whose errors lie in the kernel of three lanes that were known first."""
    r = ready(n, [0, 1, 4])
    X = [[int(v) for v in row] for row in lanes_of(r.p[0].dg, 0, [0] * 4, False)]
    det = lambda m: sum(m[0][i] * (m[1][(i + 1) % 3] * m[2][(i + 2) % 3] - m[1][(i + 2) % 3] * m[2][(i + 1) % 3]) for i in range(3))
    e = [(-1) ** c * det([[x[j] for j in range(4) if j != c] for x in X]) % P for c in range(4)]
    return any(e) and r.check(0, [(O(np.arange(NS) == s), int(r.values()[s] + x) % P) for s, x in zip((2, 3, 4, 5), e)])


def two_views(n):
    """Two honest parties are called on one group with other claims. With no beta their vectors toward party 4 lose their pads."""
    r = ready(n, [0, 1, 4])
    out, (a, b, d) = {i: r.p[i].check(group=0, claims=claims(r)[:1 + (i != 1)]) for i in r.S}, (r.p[i] for i in r.S)
    got = out[0][4][0][0] + out[1][4][0][0] + d.toward(4, 6, "zeta")[:3] + a.ck[2][1][:, M + 6:].dot(d.toward(4, 6, "zeta'"))
    return all((got - a.Y[:3] - b.Y[:3] - a.ck[2][0].dot(a.f) - b.ck[2][0].dot(b.f)) % Q == 0)


def own_piece(n):
    """The coordinator lists commitments and then pieces of its own at the place of party 0, so it knows G before Upload, and party 4 fits its masks."""
    alt = [b"piece %d" % e for e in range(4)]

    def up(r, out):
        shift()(r, out)
        p = r.p[4]
        p.y = p.y - gmat(toss(p.sid, 0, {0: alt[0], 4: p.rnd[0], 5: r.p[5].rnd[0]})).dot(p.off)
        out[4]["hand"][0] = p.commit(0, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)
    listed = lambda r, i, m: dict(m, cm=m["cm"] | {0: [H("cm", r.p[4].sid, 0, e, alt[e]) for e in range(4)]})
    to = lambda e: lambda r, i, m: dict(m, rnd=m["rnd"] | {0: alt[e]})
    return leak(Run(n, [0, 4, 5], until="multiply", upload=up, **{"to toss1": listed, "to project": to(0), "to early": to(1), "to multiply": keep_dg}))


def two_stores(n):
    """Two stores on one set of pair keys. Party 1 holds the second one."""
    a, b = deal(n), deal(n)
    for i in range(N):
        b[0][i]["k"] = a[0][i]["k"]
    n.world, n.ps = a, [Signer(n, i, (b if i == 1 else a)[0][i]) for i in range(N)]
    Run(n, [0, 1, 2], until="multiply")
    return any(n.ps[i].st["marks"] for i in (0, 1, 2))


def fault(n):
    """One word of the share of party 0 changes on its disk, by a value that the cheaters guess."""
    n.world = deal(n)
    n.fault = O(np.arange(5 * DEG) == 0)
    n.world[0][0]["f"] = (n.world[0][0]["f"] + n.fault) % Q
    return one()(n)


def open_mask(n):
    r = Run(n, [0, 4, 5], until="program1", **{"to start": lambda r, i, m: dict(m, opened=[0, 1, 2])})
    return r.sent("multiply") is not None and (r.dec[2] - r.values()[2] ** 2) % P == 0


def honest(S, form):
    def play(n):
        for _ in range(6):  # C7 refuses a zero square, and K6 fails now and then
            r = Run(n, S, form)
            if r.ok:
                return r.true() and (form == "main" or r.check(0, claims(r)) and r.check(1, claims(r)[:1])) and not any(p.st["marks"] for p in n.ps)
        return False
    return play


class Extra:
    """Rules that the model of _lasting_session.py always keeps. A class from wider() can drop them."""

    def start(s, **m):
        s.mine = np.random.default_rng(list(s.net.rng.bytes(32) if s.keeps("new bytes") else s.st["seal"]))  # all draws of a session follow from its start; in specs/glaze-lasting.md a repeat needs equal bytes and an equal count
        return super().start(**m)

    def fresh(s, size=32): return s.mine.bytes(size)
    def gauss(s, w, n): return O(np.rint(s.mine.normal(0, w, n)))
    def more(s): return [cut(res(RANK * DEG, Q, "vec", s.st["name"], s.sid, NC + j)) for j in range(M // DEG)]

    def upload(s, **m):
        out = super().upload(**m)
        if out and not s.uses("masks in fresh rows"):  # the masks y are the noise of three further samples
            out["more"] = (inner(s.more(), s.f[:RANK * DEG]) + s.y + s.zs(M, Q, "more", s.sid)) % Q
        return out

    def test(s, e, wl, wf): return super().test(e * s.uses("one cover for each test"), wl, wf)
    def verify(s, e, hand, target): return super().verify(e * s.uses("one cover for each test"), hand, target)

    def read(s):
        if not s.keeps("serial act"):  # a reply works on a copy of the list, and writes this copy back
            s.list, s.st = s.st["marks"], dict(s.st, marks=set(s.st["marks"]))

    def write(s):
        if not s.keeps("serial act"):
            s.list.clear()
            s.list.update(s.st["marks"])
            s.st = dict(s.st, marks=s.list)

    def twin(s):
        t = copy.copy(s)
        t.__dict__.update(copy.deepcopy({k: v for k, v in vars(s).items() if k not in ("net", "st")}))
        t.at = None if s.keeps("no copy") else s.at
        return t


class Padded:
    """Commitments as in section 3 of specs/moulin-unaided.md: a hash of the opening, and the piece under a pad from the opening. A party adds its own piece from memory."""

    def cover_of(s, j, e, rnd): return flow(32, "pad", s.sid, j, e, rnd)

    def upload(s, **m):
        out = super().upload(**m)
        if out:
            s.piece = [s.fresh() for _ in s.rnd]
            out["cm"] = s.listed = [(fp, xor(s.cover_of(s.i, e, s.rnd[e]), s.piece[e])) for e, fp in enumerate(out["cm"])]
        return out

    def toss1(s, ct, cm, hand):
        if s.keeps("own commitment") and cm.get(s.i) != s.listed:
            return s.net.refused.append((s.i, "toss1", "own commitment"))
        s.padded = {j: [x for _, x in c] for j, c in cm.items()}
        s.view(cm)
        return super().toss1(ct=ct, cm={j: [fp for fp, _ in c] for j, c in cm.items()}, hand=hand)

    def total(s, e, rnd, tags):
        super().total(e, rnd, tags)
        pieces = [s.piece[e] if j == s.i else xor(s.padded[j][e], s.cover_of(j, e, rnd[j])) for j in s.S]
        return H("toss", s.sid, e, sum(int.from_bytes(x, "little") for x in pieces) % 2**256)


def wider(*more): return type("Wider", (*more, Extra, Signer), {})


def widen(n, *more):
    n.world = deal(n)
    n.ps = [wider(*more)(n, i, n.world[0][i], i in BAD) for i in range(N)]
    return n


def second(s, j, h, om, diff, hashed=_lasting_session.second): return hashed(s, j, h, om if not isinstance(s, Extra) or s.uses("omega hashed") else 0, diff)


_lasting_session.second = second  # the same hash, but for parties from wider() that drop omega


def solve(A, b, m=Q):
    """The x with A x = b modulo a prime, from the first independent rows, or None if the columns are dependent."""
    rows, out = [[int(v) % m for v in a] + [int(y) % m] for a, y in zip(A, b)], []
    for c in range(len(rows[0]) - 1):
        p = next((r for r in rows if r[c]), None)
        if p is None:
            return None
        rows.remove(p)
        p = [v * pow(p[c], -1, m) % m for v in p]
        rows, out = ([[(v - r[c] * w) % m for v, w in zip(r, p)] for r in x] for x in (rows, out))
        out.append(p)
    return O(r[-1] for r in out)


def reduced(B):
    """LLL on a few short rows of integers."""
    dot = lambda u, v: sum(x * y for x, y in zip(u, v))

    def ortho():
        G = []
        for b in B:
            G.append([x - sum(Fraction(dot(b, g)) / dot(g, g) * g[c] for g in G) for c, x in enumerate(b)])
        return G
    k = 1
    while k < len(B):
        G = ortho()
        for j in range(k - 1, -1, -1):
            x = round(Fraction(dot(B[k], G[j])) / dot(G[j], G[j]))
            B[k] = [u - x * v for u, v in zip(B[k], B[j])]
        mu = Fraction(dot(B[k], G[k - 1])) / dot(G[k - 1], G[k - 1])
        if dot(G[k], G[k]) < (Fraction(3, 4) - mu * mu) * dot(G[k - 1], G[k - 1]):
            B[k - 1], B[k], k = B[k], B[k - 1], max(k - 1, 1)
        else:
            k += 1
    return B


def over(a): return matrix(lambda x: inner(a, x), RANK * DEG)
def bare_ct(r): return (r.sent("upload")["ct"] << CUT) + 2 ** (CUT - 1) + r.p[4].pad + r.p[5].pad  # the sample of party 0 without its pad, in the set 0, 4, 5
def whole(r, x): return None if x is None else cen((x + (r.p[4].f + r.p[5].f)[:RANK * DEG]) % Q, Q)  # the key, from the weighted share of party 0
def rest(r): return (r.p[4].sum - bare_ct(r) - inner(r.p[4].a, (r.p[4].f + r.p[5].f)[:RANK * DEG])) % Q  # delta of section 4


def beside(r):
    """What the cheaters know of the term of party 0 in the set 0, 4, 5: all but 2 delta ph and the mask."""
    p, d = r.p[4], rest(r)
    return times(d, d) - ds(p.a, p.sum, p.f + r.p[5].f) + shared(r.p[0], NS, Q, "product", p.dg0)


def place(r, i):
    """Where the message of Multiply puts the term of i, as a share of Q: the middle for each coefficient, and the half width."""
    return [Fraction(P * int(m), 2**BT) for m in r.sent("multiply", i)], Fraction(P, 2**BT) * 3 / 4


def classes(r, i, known_part, d):
    """For each coefficient the j such that the term is its known part plus j Q / d and a short value, or None if the message does not fix it."""
    (mid, half), out = place(r, i), []
    for x, k in zip(mid, known_part % Q):
        out.append([j for j in range(d) if abs((x - Fraction(int(k), Q) - Fraction(j, d) + Fraction(1, 2)) % 1 - Fraction(1, 2)) <= half])
    return O(j for j, in out) if all(len(x) == 1 for x in out) else None


def modulo(n, d):
    """Party 4 shifts its samples by 1/d and sends the true projection. The cheaters compute the phase of party 0 modulo d."""
    r = Run(n, [0, 4, 5], until="multiply", upload=shift(O([pow(d, -1, Q)] * NS)), **{"to multiply": keep_dg})
    if r.sent("multiply") is None:
        return False
    j, w = classes(r, 0, beside(r), d), cen(d * rest(r) % Q, Q)
    got = None if j is None else solve(matrix(lambda x: 2 * times(w, x), NS), -j * Q, d)
    return got is not None and all(got == r.p[0].ph % d)


def square_mod5(n):
    """Four parties are honest, and the weighted share of party 2 holds 8/5 of the key. The cheaters compute the square of the total phase modulo 5."""
    r = Run(n, [0, 1, 2, 3, 5], until="multiply")
    p, (al, ka), total = r.p[5], known(n, 2), sum(x.ph for x in r.p.values())
    lam = weight(r.S, 2)
    j = classes(r, 2, lam * (ds(p.a, p.sum, ka) - al * times(p.sum, p.sum)), 5)
    return j is not None and all((8 * times(total, total) + j * Q) % 5 == 0)


def lanes_mod5(n):
    """Parties 2 and 3 are honest, and the weighted share of 2 holds 8/5 of the key. From its six claims the cheaters compute six sums on the total phase modulo 5."""
    for _ in range(8):
        r = Run(n, [2, 3, 5], until="lanes")
        if r.sent("lanes", 2) is not None:
            break
    p, (al, ka), total = r.p[5], known(n, 2), sum(x.ph for x in r.p.values())
    left = (r.sent("lanes", 2) - weight(r.S, 2) * (p.A.dot(ka) - al * lane_public(p.sum, p.di, p.lnw))) % Q
    j = (10 * left + Q) // (2 * Q)
    return all(abs(5 * left - j * Q) < Q // 100) and all((8 * cen(lane_public(total, p.di, p.lnw) % Q, Q) + j * Q) % 5 == 0)


def zero_weight(n):
    r = Run(n, [0, 4, 5], until="upload", **{"to upload": lambda r, i, m: dict(m, lam=0) if i == 0 else m})
    return all(cen(bare_ct(r) % Q, Q) == r.p[0].ph)


def noise_masks(n):
    """The projection is an exact equation on the key if its mask is the noise of a sample."""
    r = Run(widen(n), [0, 4, 5], until="project")
    p, more = r.p[4], r.sent("upload").get("more", O([0] * M))
    pad = -p.zs(M, Q, "more", p.sid) - r.p[5].zs(M, Q, "more", p.sid)
    key = whole(r, solve(over(p.more()) + p.G.dot(over(p.a)), more - pad + p.G.dot(bare_ct(r)) - r.sent("project")))
    return key is not None and all(key == n.world[1])


def one_cover(n):
    """The two polynomials R of party 0 toward party 4 differ by a sum on shares and masks."""
    keep = {}
    widen(n)
    for _ in range(8):
        r = Run(n, [0, 4, 5], until="final", early=lambda r, out: keep.update(w=r.p[4].w))
        if r.sent("final") is not None:
            break
    p, W = r.p[0], lambda w: np.concatenate([weight(r.S, 0) * w[0] % Q, w[1]]).reshape(-1, K).dot(ENC.T) % Q
    val = np.concatenate([p.st["f"].reshape(-1, K).dot(ENC.T), p.rows[4][0]])
    return all((r.sent("early")[4][0][0] - r.sent("final")[4][0][0]) % Q == (((W(keep["w"]) - W(r.p[4].w)) * val).sum(0) % Q)[:2 * K - 1])


def split_error(n):
    """Both cheaters move omega by a vector that their two combinations miss. The sum of the two moves is short and has the classes modulo P that a false claim needs."""
    r = ready(widen(n), [0, 4, 5])
    cross = lambda u, v: O((u[(c + 1) % 3] * v[(c + 2) % 3] - u[(c + 2) % 3] * v[(c + 1) % 3]) % Q for c in range(3))

    def hook(r, out):
        p = r.p[4]
        e0 = lanes_of(p.call_view(p.ck[1]), p.ck[0], p.ck[1])[:, 0]
        k = [cross(*second(r.p[j], j, 0, *out[j][0][0][:2])) for j in BAD]
        nrm, big, unit = cross(*k), 2**40, 2**20
        c = -nrm.dot(e0) * pow(P, -1, Q) % Q
        B = reduced([[int(x == y) for y in range(3)] + [0, big * int(nrm[x])] for x in range(3)] + [[0, 0, 0, unit, -big * int(c)], [0, 0, 0, 0, big * Q]])
        w = next(b for b in B if b[4] == 0 and abs(b[3]) == unit)
        e = e0 + P * O(w[:3]) * (w[3] // unit)
        for j, v, t in zip(BAD, k, solve(np.array(k, object).T, e)):
            out[j][0] = r.p[j].claim(0, (out[j][0][0][0] + t * v) % Q)
    r.hook["check"] = hook
    return r.check(0, claims(r, 1))


def bent_piece(n):
    """The coordinator changes one bit of the padded piece of party 0 for toss 2, in the list for all. Parties 0 and 1 hold one digest and read two tosses."""
    def to1(r, i, m):
        cm = list(m["cm"][0])
        cm[1] = cm[1][0], xor(cm[1][1], b"\1" + bytes(31))
        return dict(m, cm=m["cm"] | {0: cm})
    return sum_on_pad(Run(widen(n, Padded), [0, 1, 4], until="early", **{"to toss1": to1}))


def repeat(n, how, until, **hook):
    """Two runs of party 0 in the set 0, 4, 5, on repeated bytes or on a copy made after Upload. The cheaters repeat their nonces, and hook changes their second run."""
    keep = {}
    a = Run(n, [0, 4, 5], until=until, upload=lambda r, out: keep.update(t=r.p[0].twin()) if how == "copy" else None, **{"to multiply": keep_dg})
    n.ps = [type(p)(n, p.i, p.st, p.corrupt) for p in n.ps]
    if how == "copy":
        n.ps[0] = keep["t"]
        n.ps[0].start, n.ps[0].upload = lambda **m: a.sent("start"), lambda **m: a.sent("upload")
    return a, Run(n, [0, 4, 5], until=until, **{"to multiply": keep_dg}, **hook)


def other_toss(n, how):
    """Two projections on one mask give the phase, so the key, so the slots of a recorded session of another set."""
    seen = Run(widen(n), [1, 2, 3], until="toss1")
    sid, ct, true = seen.p[1].sid, seen.p[1].sum, seen.values()

    def up(r, out):
        r.p[4].rnd[0] = b"another piece"
        out[4]["cm"][0] = H("cm", r.p[4].sid, 4, 0, r.p[4].rnd[0])
    a, b = repeat(n, how, "project", upload=up)
    if b.sent("project") is None:
        return False
    ph = solve(a.p[4].G - b.p[4].G, a.sent("project") - b.sent("project"))
    key = None if ph is None else whole(b, solve(over(b.p[4].a), bare_ct(b) - ph))
    return key is not None and all(key == n.world[1]) and all(slots(cen((ct - inner(vec(b.p[4].st["name"], sid), key)) % Q, Q)) == true)


def moved(a, b):
    """The slots of the short difference between the terms of party 0 in two runs, where the messages show them."""
    k = (beside(a) - beside(b)) * pow(P, -1, Q) % Q
    d = (a.sent("multiply") - b.sent("multiply") - ((k << BT) + Q // 2) // Q) % 2**BT
    return dict(enumerate(slots(-Q * ((P * d + 2 ** (BT - 1)) >> BT))))


def other_sum(n, how):
    """Two product messages on one mask, under sums that differ by a short shift which passes all tests, give shares of party 0 modulo P."""
    a, b = repeat(widen(n), how, "multiply", upload=shift(O(np.arange(NS) % DEG == 0) << CUT))
    if a.sent("multiply") is None or b.sent("multiply") is None:
        return False
    by, true = slots(2 * cen((rest(a) - rest(b)) % Q, Q)), slots(b.p[0].ph)
    return all(by) and all(v * pow(int(by[x]), -1, P) % P == true[x] for x, v in moved(a, b).items())


def branches(n, base=32, count=4):
    """Copies of party 0, made after Upload. The first branch shows G. In each later one party 4 fits its masks to G, so a long shift passes all tests,
    and the message of Multiply shows one more digit of the phase. The phase gives the key."""
    keep, low = {}, O([0] * NS)
    a = Run(widen(n), [0, 4, 5], until="project", upload=lambda r, out: keep.update(t=[r.p[0].twin() for _ in range(count)]))
    for e, t in enumerate(keep["t"]):
        def up(r, out):
            shift(O(np.arange(NS) % DEG == 0) * (Q // (2 * base ** (e + 1))))(r, out)
            p = r.p[4]
            p.y = p.y - a.p[4].G.dot(p.off)
            out[4]["hand"][0] = p.commit(0, np.concatenate([p.y, p.lm, O([0, 0])]) % Q)
        n.ps = [t] + [type(p)(n, p.i, p.st, p.corrupt) for p in n.ps[1:]]
        t.start, t.upload = lambda **m: a.sent("start"), lambda **m: a.sent("upload")
        r = Run(n, [0, 4, 5], until="multiply", upload=up, **{"to multiply": keep_dg})
        j = None if r.sent("multiply") is None else classes(r, 0, beside(r) + Q * low // base ** (e + 1), base)
        if j is None:
            return False
        low = low + base**e * j
    key = whole(r, solve(over(r.p[4].a), bare_ct(r) - cen(low, base**count)))
    return key is not None and all(key == n.world[1])


TABLE = [
    ("tag on the store", "a changed word of the own share shows the phase", [fault]),
    ("drop ends sessions", "sessions that outlive their marks give digits and the phase", [outlive]),
    ("unmarked now", "the same with no drop, if marks are read at the start only", [lambda n: outlive(n, False)]),
    ("size", "a set under T shows the phase", [lambda n: leak(Run(n, [0, 4], until="multiply", **{"to multiply": keep_dg}))]),
    ("task", "a layout from the coordinator opens the square of a mask", [open_mask]),
    ("store in the task", "two stores in one session mark honest provers", [two_stores]),
    ("own nonce", "a replayed list of nonces shows a difference of masks", [lambda n: twice(n, "nonces")]),
    ("labels", "labels with no sid show a difference of masks", [lambda n: twice(n, "labels")]),
    ("vectors", "one vector in two sessions shows a difference of phases", [lambda n: twice(n, "vectors")]),
    ("weights", "a weight from a message shows the phase", [one(**{"to upload": lambda r, i, m: dict(m, lam=2 * weight(r.S, 0) % Q) if i == 0 else m})]),
    ("pad on samples", "two samples with no pad give a relation on two phases", [lambda n: two(n, "samples")]),
    ("tag on differences", "a changed difference marks an honest prover", [lambda n: marked(n, **bend("toss1", (0, 0)))]),
    ("differences first", "masks that follow toss 1 pass a long shift", [late_rows]),
    ("own commitment, own opening", "foreign commitments and pieces at the own place pass a long shift", [own_piece]),
    ("commitments", "two pieces for one commitment give two tosses and a sum on a pad", [lambda n: split(n, False)]),
    ("echo", "two views give a sum on a pad", [split]),
    ("K3", "a long shift with its true projection shows the phase", [one(upload=shift())]),
    ("K4", "a long shift with a short projection shows the phase", [one(upload=shift(), project=short_z)]),
    ("column test", "a moved sum passes a long shift", [one(upload=shift(), project=short_z, early=false_sum("early", early_err))]),
    ("count", "a longer polynomial fits all columns with any sum", [one(upload=shift(), project=short_z, early=false_sum("early", early_err, "long"))]),
    ("order", "a product share before the test shows the phase", [lambda n: leak(Run(n, [0, 4, 5], until="multiply", upload=shift(), project=short_z, **{"to multiply": lambda r, i, m: keep_dg(r, i, dict(hand=None))}))]),
    ("tag on opening", "a changed R marks an honest prover", [lambda n: marked(n, **bend("multiply", (0,)))]),
    ("mark", "guesses of digits go on and pass a long shift", [digits]),
    ("unmarked, unmarked now", "the same, if marks are not read", [digits]),
    ("write first", "the same, with a crash after each verdict", [lambda n: digits(n, True)]),
    ("pad over all", "a pad that leaves out the verifier shows a sum on a pad", [lambda n: two(n, "toward")]),
    ("pad on products", "one product share of two shows the total phase", [products]),
    ("pad on lanes", "one claim of two shows sums on the total phase modulo 5", [bare_lanes]),
    ("K7 class", "a false opening passes", [false_value]),
    ("K8", "a false opening passes with moved lanes", [lambda n: false_value(n, lanes=fix_cl)]),
    ("group", "two calls on one group give a sum on the phase", [group_twice]),
    ("tag names the group", "two groups under one view mark an honest prover", [lambda n: marked(n, "late")]),
    ("covers by group", "covers by a count of calls mark honest provers, and fixed ones show sums on shares", [lone_call, fixed_covers]),
    ("claims hashed, claims in vw", "lanes that are known before the claims pass four false ones", [kernel]),
    ("beta", "two views of one group lose their pads", [two_views]),
    ("differences hashed", "covers that follow the second hash pass a false claim", [lambda n: false_claim(n, "fit")]),
    ("sum of R", "a moved omega passes a false claim", [lambda n: false_claim(n, "move")]),
    ("K9 class", "a false claim passes", [lambda n: false_claim(n, None)]),
]
MORE = [
    ("masks in fresh rows", "masks that are the noise of samples give 24 exact equations on 16 unknowns, so the key, from one projection", [noise_masks] * 3),
    ("one cover for each test", "two openings under one cover show a sum on masks and shares", [one_cover] * 3),
    ("omega hashed", "a second hash without omega passes a false claim", [split_error] * 3),
    ("serial act", "replies at one time lose their marks, give digits and pass a long shift", [lambda n: outlive(n, False, True)]),
    ("weights", "the weight 0 from a message gives the phase from Upload", [zero_weight] * 3),
    ("pad on products", "one product share of four gives the square of the total phase modulo 5", [square_mod5] * 3),
    ("K3", "a shift by 1/3 gives the phase modulo 3", [lambda n: modulo(n, 3)] * 3),
    ("own commitment", "a changed bit in the own padded piece gives two tosses on one digest and a sum on a pad", [bent_piece] * 3),
    ("new bytes", "a repeated start and another toss give 24 exact equations on 16 unknowns, so the key and the slots of a recorded session", [lambda n: other_toss(n, "bytes")] * 3),
    ("no copy", "the same on a copy of a live process", [lambda n: other_toss(n, "copy")] * 3),
    ("new bytes", "a repeated start and another sum of samples give shares modulo P (all slots, or with carries the opened ones)", [lambda n: other_sum(n, "bytes")] * 3),
    ("no copy", "the same on a copy of a live process", [lambda n: other_sum(n, "copy")] * 3),
    ("pad on lanes", "the claims of one party of two give six sums on the total phase modulo 5", [lanes_mod5] * 3),
]
LAST = [("K3", "a shift by 1/5 gives the phase modulo 5", [lambda n: modulo(n, 5)] * 3),
        ("no copy", "five branches of one process, four with a long shift that passes all tests, give the key", [branches] * 3)]
IDLE = [(x, "the test " + x, [false_value, one(upload=shift(), project=short_z), lambda n: false_claim(n, "move")]) for x in ("K1", "K2", "C7", "K5", "K6", "K7 bound", "K9 bound")]
IDLE += [("own commitment", "the own commitment alone, on foreign pieces", [own_piece]), ("own opening", "the own opening alone", [own_piece]),
         ("claims hashed", "the claims in the first hash alone", [kernel]), ("claims in vw", "the claims in vw alone", [kernel])]


HONEST = [honest(S, f) for f in ("main", "late") for S in ([0, 1, 2], [0, 4, 5], [1, 2, 3, 5], range(6))]
HONEST += [lambda n, f=f, c=c: honest([0, 1, 4], f)(widen(n, *c)) for f in ("main", "late") for c in ((), (Padded,))]


def fraction(n, d, step):
    n.drop = {"K3"}
    return leak(Run(n, [0, 4, 5], until="multiply", upload=shift(O([pow(d, -1, Q)] * NS)), **{"to multiply": keep_dg}), step=step)


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text))
        bad.extend([text] * (not ok))
    controls(check, TABLE + MORE + LAST, IDLE, HONEST, Strict)
    for d in (2, 3, 5):
        a, b = (sum(fraction(Strict(i), d, s) for i in range(5)) for s in (P * L, P))
        check("a shift by 1/%d, with K3 off: a decoy modulo P L is told apart in %d of 5, and one modulo P in %d of 5" % (d, a, b), (a, b) == {2: (0, 0), 3: (0, 5), 5: (5, 5)}[d])
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
