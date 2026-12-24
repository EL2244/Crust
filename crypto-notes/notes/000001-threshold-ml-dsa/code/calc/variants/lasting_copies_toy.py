#!/usr/bin/env python3
"""Plays for proofs/glaze-lasting-copies.md (its Table 2 and Limits 1 to 3) and for the sealed form of ideas/test-hidden/glaze-lasting-hardened.md, on the model of _lasting_copies.py, whose head says what is real and what is ideal.

Run: python3 lasting_copies_toy.py   (about three minutes)
The coordinator and parties 4 and 5 are corrupt, and they copy, halt and restart honest processes. Plays read messages, silence and the stores of the corrupt parties.
Where a play forms a pad or a weight through an honest process, it reads only digests, public values and keys toward corrupt parties.
A judge compares what they compute with the true engine key, noise, nonce, share, row or digits, tests an exact relation on honest masks or shares, or sees a false value pass.
Product shares are judged as in lasting_pool_toy.py: where a line says that digits or a long shift give a phase, the share tells the true phase from a decoy in its class modulo P L.
Eight rows of TABLE and one of IDLE hand the digits of party 0 to the adversary.
A nonce is one residue here, so two scores under one share give it, and a guess of a score takes at most 8191 copies. Each play runs on one seed.
"""
from fractions import Fraction

import lasting_pool_toy as pool
from _inputs_kit import controls
from _lasting_copies import *
from lasting_pool_toy import BAD, Run, claims, early_err, keep_dg, known, leak, retag, shift, short_z

CORE.update(x for row in pool.TABLE + pool.IDLE for x in row[0].split(", "))
LONE, PAIR, TOP, FIXED = [0, 4, 5], [0, 1, 4], (2 * K - 2, 2 * K - 1, 2 * K), bytes(32)


def parties(n, kind): n.ps = [Core(n, i, True) if i in BAD else kind(n, i) for i in range(N)]
def echo(out, i): return dict(rnd={j: x[0] for j, x in out.items()}, tags={j: x[1][i] for j, x in out.items() if j != i})


class Log_(Run):
    """A session in the logged form. req keeps the requests to each party, for a resume."""

    def __init__(r, n, S, form="late", **kw):
        r.req = {i: [] for i in S}
        hasattr(n, "ps") or parties(n, Logged)
        super().__init__(n, S, form, **kw)

    def all(r, name, msg, until=None):
        def kept(i):
            r.req[i].append((name, msg(i)))
            return r.req[i][-1][1]
        return super().all(name, kept, until)

    def block(r, b=0, c=7, until=None):
        try:
            cms = r.all("commit_", lambda i: dict(b=b), until)
            r.all("reveal", lambda i: dict(b=b, cms=cms, m="m"), until)
            o = r.all("score", lambda i: dict(b=b, c=c), until)
            r.all("prove", lambda i: dict(b=b, scores=o), until)
            z = r.all("answer", lambda i: dict(b=b), until)
            return (sum(z.values()) - sum(p.nonce_ + c * p.st["s"] for p in r.p.values())) % PR == 0
        except StopIteration:
            return False


class Seal_(Log_):
    """A session in the sealed form. The coordinator opens a reply only from gates that it has seen and keys of corrupt parties."""

    def __init__(r, n, S, form="late", strings=None, **kw):
        hasattr(n, "ps") or parties(n, Sealed)
        r.r, r.tau, r.K, r.strings = 0, None, {}, strings or {i: n.rng.bytes(32) if i in BAD else n.ps[i].draw() for i in S}
        super().__init__(n, S, form, **kw)

    def request(r, name, ms):
        parts = {i: {k: v for k, v in m.items() if k in PRIVATE} for i, m in ms.items()}
        path = {i: H("part", x) for i, x in parts.items()}
        make = lambda i: dict(r=r.r, K=r.K.get(i), name=name, common={k: v for k, v in ms[i].items() if k not in PRIVATE} | (dict(strings=r.strings) if r.r == 0 else {}), root=H("root", path), part=parts[i], path=path)
        return {i: make(i) for i in ms}

    def give(r, p, q, begun=False):
        """One request to one process. It gives the node and whether the process stepped."""
        tau, x = node(r.net, r.tau, q["r"], q["name"], q["common"], q["root"]), p.finish() if begun else p.round(**q)
        if x is not None:
            for h, g in x[0].items():
                r.net.seen.setdefault(frozenset((p.i, h)), []).append(g)
            r.net.sealed.setdefault((p.i, tau), []).append(x[1])
        return tau, x is not None

    def open(r, i, tau):
        """All replies of i at this node that the adversary can read, and the sum of gates that served."""
        got, key, raws, rest = [], None, r.net.sealed.get((i, tau), []), [j for j in r.S if j != i and j not in BAD]
        own = total(gate(r.net, r.net.world[0][j], tau, j, i) for j in r.S if j in BAD)
        for raw in raws:
            tries = [(None, raw)] + [(None, xor(raw, x)) for x in raws if len(x) == len(raw) and x != raw]
            keys = [own]
            for j in rest:
                seen, due = r.net.seen.get(frozenset((i, j)), []), gate(r.net, r.net.world[0][j], tau, j, i)
                keys = [xor(k, g) for k in keys for g in [due] * (due in seen) + seen[-4:]]  # the gate that is due serves only if it has been sent
            for k, x in [(k, xor(raw, stream(r.S, tau, i, k, len(raw)))) for k in keys] + tries:
                if read(x) is not None:
                    got, key = got + [read(x)], key if k is None else k
                    break
        return got, key

    def sums(r, tau): return {i: total(gate(r.net, r.net.world[0][j], tau, j, i) for j in r.S if j != i) for i in r.S}

    def all(r, name, msg, until=None):
        ms = {i: r.hook.get("to " + name, lambda r, i, m: m)(r, i, msg(i)) for i in sorted(r.S, key=lambda i: i in BAD)}
        qs = r.last = r.request(name, ms)
        for i in ms:
            r.req[i].append((name, ms[i]))
        r.hook.get("try " + name, lambda r, ms: None)(r, ms)
        went = {i: r.give(r.p[i], qs[i]) for i in ms if i not in BAD}
        out = r.log[name] = {i: (r.open(i, t)[0] or [None])[-1] if ok else None for i, (t, ok) in went.items()}
        out.update({i: getattr(r.p[i], name)(**ms[i]) for i in ms if i in BAD})
        r.hook.get(name, lambda r, o: None)(r, out)
        whole = all(ok for _, ok in went.values()) and len({t for t, _ in went.values()}) == 1
        r.before = r.r, r.tau, r.K
        r.r, r.tau = r.r + 1, next(iter(went.values()))[0]
        r.K = r.sums(r.tau) if whole else {}  # on a complete node the coordinator holds all gates
        if name == until or not whole or any(v is None for i, v in out.items() if i not in BAD):
            raise StopIteration
        return out

    def side(r, p, name, ms):
        """A request for another view, to one copy. It gives all that opens, and whether the copy stepped."""
        tau, ok = r.give(p, r.request(name, ms)[p.i])
        return r.open(p.i, tau)[0], ok


def ready(kind, n, S, **kw):
    for _ in range(8):
        r = kind(n, S, **kw)
        if r.ok:
            return r


def project(ps, up, other=0):
    """Toss 1 and Project on the given uploads. With other, party 4 lists another piece. It gives the projection of party 0 and the matrix of the toss."""
    ps = {i: clone(p) if i in BAD else p for i, p in ps.items()}
    up = dict(up)
    if other:
        ps[4].rnd[0] = b"another piece %d" % other
        up[4] = dict(up[4], cm=[H("cm", ps[4].sid, 4, e, x) for e, x in enumerate(ps[4].rnd)])
    t = {i: p.toss1(ct=sum(u["ct"] for u in up.values()), cm={j: up[j]["cm"] for j in ps}, hand={j: up[j]["hand"][i] for j in ps if j != i}) for i, p in ps.items()}
    z = None if t[0] is None else ps[0].project(**echo(t, 0))
    return None if z is None else (z, gmat(toss(ps[4].sid, 0, {j: x[0] for j, x in t.items()})))


def solve(A, b):
    """x with A x = b modulo Q, or None if the rank is short."""
    R, n = [[int(v) % Q for v in row] + [int(t) % Q] for row, t in zip(A, b)], len(A[0])
    for c in range(n):
        at = next((k for k in range(c, len(R)) if R[k][c]), None)
        if at is None:
            return None
        R[c], R[at] = R[at], R[c]
        R[c] = [v * pow(R[c][c], -1, Q) % Q for v in R[c]]
        R = [x if k == c else [(v - x[c] * w) % Q for v, w in zip(x, R[c])] for k, x in enumerate(R)]
    return O(R[c][n] for c in range(n))


def engine_key(r, views, rows=4):
    """Each further projection on the masks of party 0 gives one exact equation on the engine key for each row of G.
    The model has 24 rows for 16 unknowns. The adversary reads four rows of each view, so that it must join views, as at full size."""
    views = [x for x in views if x is not None]
    if len(views) < 2:
        return False
    c, (al, ka), lam, (z0, G0) = r.p[4], known(r.net, 0), weight(r.S, 0), views[0]
    pad = sum(res(NS, Q, "zs", r.p[j].st["k"][0], ("upload", c.sid)) for j in BAD)
    rest = (r.sent("upload")["ct"] << CUT) + 2 ** (CUT - 1) - pad - lam * inner(c.a, ka[:RANK * DEG])
    A = matrix(lambda x: inner(c.a, x), RANK * DEG) * (lam * al % Q) % Q
    x = solve(np.concatenate([(G - G0)[:rows].dot(A) for _, G in views[1:]]), np.concatenate([(G - G0)[:rows].dot(rest) - (z - z0)[:rows] for z, G in views[1:]]))
    return x is not None and all(x == r.net.world[1] % Q)


def masks(a, b, p, q, to=4):
    """Two uploads under one label show a difference of masks."""
    return a is not None and b is not None and any(p.y != q.y) and all((a["hand"][to][0][0][0] - b["hand"][to][0][0][0] - ENC.dot((p.y - q.y)[:K])) % Q == 0)


def again(n, between=lambda: None, fixed=True, starts=5, rows=4):
    """Several starts, each on a new process, and the cheaters repeat the nonces of the first one."""
    if fixed:
        n.supply = lambda: FIXED
    keep, got = {}, []
    for other in range(starts):
        parties(n, Logged)
        other and between()
        r = Log_(n, LONE, until="upload", **{"to upload": lambda r, i, m: dict(nonces=keep.setdefault("n", dict(m["nonces"])))})
        if r.sent("upload") is None:
            return False
        got.append(project(r.p, r.log["upload"], other))
    return engine_key(r, got, rows)


def swapped(n):
    return again(n, lambda: setattr(n.ps[0], "log", n.logs[1]), starts=2, rows=M)


def no_key(n, kind):
    """The adversary knows the bytes. It forms the coins of the start and the draws of Upload from public values, with empty strings for the root key and the own key."""
    n.supply = lambda: FIXED
    r = kind(n, LONE, until="upload")
    task = r.req[0][0][1]
    if kind is Log_:
        coins, count = H("coins", H("root", b"", KEY, 0, 1, 1, FIXED), H("chain", 1, task, 1, FIXED)), 1
    else:
        coins, count = H("coins", flow(64, "string", b"", KEY, 0, 0, 1, FIXED)[:32], r.before[1]), 0
    seed = H("draws", H("hedge", b"", KEY, 0, "start", (task, count), coins), r.log["start"], "upload")
    return all(O(np.rint(np.random.default_rng(list(H("stream", seed))).normal(0, SIG, NS))) == r.p[0].nz)


def row_shown(a, b, p):
    """Two openings of the row of block 0 at different places give the share under the score."""
    return a is not None and b is not None and a[0] != b[0] and (a[1] * b[0] - b[1] * a[0]) * pow(b[0] - a[0], -1, PR) % PR == next(p.row(0))


def inside(n, at):
    """A copy falls between the take and the call."""
    r = Log_(n, LONE, until="start") if at == "upload" else ready(Log_, n, LONE)
    at == "upload" or r.block(until="score")
    p = r.p[0]
    p.take(at, dict(nonces=r.log["start"]) if at == "upload" else dict(b=0, scores=r.log["score"]))
    q = clone(p)
    p.compute(), q.compute()
    return masks(p.write(), q.write(), p, q) if at == "upload" else row_shown(p.write(), q.write(), p)


def refit(p, h, G, y):
    p.y = y - G.dot(p.off)
    return p.commit(h, np.concatenate([p.y, p.Y + p.toward(h, 6, "zeta"), p.toward(h, 6, "zeta'")]) % Q)


def rows_late(n):
    def to(r, i, m):
        if i == 0 and (x := clone(r.p[0]).toss1(**m)):
            m["hand"][4] = refit(r.p[4], 0, gmat(toss(r.p[4].sid, 0, {0: x[0], 4: r.p[4].rnd[0], 5: r.p[5].rnd[0]})), r.p[4].y)
        return m
    return leak(Log_(n, LONE, until="multiply", upload=shift(), **{"to toss1": to, "to multiply": keep_dg}))


def near_(chi, t, d=4):
    """A short w with <chi, w> = t modulo Q, by the textbook reduction and rounding in four places."""
    inv, dot = pow(int(chi[0]), -1, Q), lambda a, b: sum(x * y for x, y in zip(a, b))
    B = [[Q] + [0] * (d - 1)] + [[-int(chi[k]) * inv % Q] + [int(k == j) for j in range(1, d)] for k in range(1, d)]

    def gs():
        out = []
        for b in B:
            v = list(map(Fraction, b))
            for u in out:
                c = dot(b, u) / dot(u, u)
                v = [x - c * y for x, y in zip(v, u)]
            out.append(v)
        return out
    k = 1
    while k < d:
        G = gs()
        for j in range(k - 1, -1, -1):
            c = round(dot(B[k], G[j]) / dot(G[j], G[j]))
            B[k] = [x - c * y for x, y in zip(B[k], B[j])]
        if dot(G[k], G[k]) >= (Fraction(3, 4) - (dot(B[k], G[k - 1]) / dot(G[k - 1], G[k - 1])) ** 2) * dot(G[k - 1], G[k - 1]):
            k += 1
        else:
            B[k], B[k - 1], k = B[k - 1], B[k], max(k - 1, 1)
    w, G = [int(t) * inv % Q] + [0] * (d - 1), gs()
    for j in range(d - 1, -1, -1):
        c = round(dot(w, G[j]) / dot(G[j], G[j]))
        w = [x - c * y for x, y in zip(w, B[j])]
    return O(w + [0] * (M - d))


def moved(r, pieces):
    p = r.p[4]
    chi = res(M, Q, toss(p.sid, 1, pieces | {j: r.p[j].rnd[1] for j in r.S if j in BAD}))
    return near_(chi, chi.dot(p.G.dot(p.off)) % Q)


def z_late(n):
    def to(r, i, m):
        if i == 0:
            x = clone(r.p[0]).toss2(**m)
            r.w = moved(r, {0: x[0]}) if x else 0
        return dict(z=m["z"] + r.w)
    return leak(Log_(n, LONE, until="multiply", upload=shift(), project=short_z, **{"to toss2": to, "to multiply": keep_dg}))


def mask_shown(a, b, p, q, to):
    """Two replies on the sums t and t + 1 differ by the share of the mask, once the pads toward the named parties are off."""
    off = lambda x, s: x - s.zs(1, P, "prep", 8, s.dg, over=to)[0]
    return a is not None and b is not None and (off(b, q) - off(a, p) - p.sh[2] - p.t * (p.i == p.S[0])) % P == 0


def sums_twice(n):
    for _ in range(8):
        r = Log_(n, LONE, until="program1")
        if r.sent("program1") is not None:
            p, q, t = r.p[0], clone(r.p[0]), sum(r.log["program1"].values()) % P
            return mask_shown(p.program2(t=t), q.program2(t=(t + 1) % P), p, q, BAD)


def squares_twice(n):
    """Two lists of opened squares, v and 4 v at slot 0. The two replies differ by a known multiple of the share of this slot."""
    root = lambda v: next(x for x in range(1, P // 2 + 1) if x * x % P == v)
    for _ in range(8):
        r = Log_(n, LONE, until="multiply")
        p, dec = r.p[0], slots(-Q * ((P * (sum(r.log["multiply"].values()) % 2**BT) + 2 ** (BT - 1)) >> BT))
        q, m = clone(p), lambda e: dict(squares=[e * dec[0] % P, dec[1]], hidden={2: dec[2]})
        a = p.program1(**m(1))
        if a is not None:
            b, off = q.program1(**m(4)), lambda x, s: x - s.zs(1, P, "prep", 7, s.dg, over=BAD)[0]
            by = pow(2 * root(4 * dec[0] % P), -1, P) - pow(2 * root(dec[0]), -1, P)
            return b is not None and ((off(b, q) - off(a, p)) * pow(by, -1, P) - p.sh[0]) % P == 0


def covers(a, b, p, q, to=4):
    """Two calls of Check under one pair of covers show a sum on shares and masks."""
    got = []
    for x, s in ((a, p), (b, q)):
        if x is None:
            return False
        (om, diff, R), (Wl, Wf, _, _) = x[to][0], s.ck[2]
        xi = second(s, s.i, to, om, diff)
        got.append((R[0][0], np.concatenate([s.lam * xi[0].dot(Wl) % Q, xi[0].dot(Wf) % Q]).reshape(-1, K).dot(ENC.T) % Q))
    val = np.concatenate([p.st["f"].reshape(-1, K).dot(ENC.T), p.rows[to][0]])
    return any(got[0][0] != got[1][0]) and all(((got[0][0] - got[1][0]) % Q == (((got[0][1] - got[1][1]) * val).sum(0) % Q)[:2 * K - 1])[:2 * K - 2])


def check_twice(n):
    r = ready(Log_, n, LONE)
    p, q = r.p[0], clone(r.p[0])
    return covers(p.check(group=0, claims=claims(r)), q.check(group=0, claims=claims(r)[:1]), p, q)


def answer_twice(n, start=False, restore=False):
    """With start the copy first gets a start that fails on the size of its set, after the write that opens an entry. With restore the log comes back with the copy."""
    r = ready(Log_, n, LONE)
    r.block(until="commit_")
    got, c4, was = [], r.p[4], n.logs[0].save()
    for s, m, c in ((r.p[0], "m", 3), (clone(r.p[0]), "m'", 5)):
        if start and c == 5:
            s.start(S=[0, 4], form="late")
        if restore:
            n.logs[0].restore(was)
        if s.reveal(b=0, cms=r.log["commit_"], m=m) is None:
            return False
        s.prove(b=0, scores={0: s.score(b=0, c=c)})
        got.append(s.answer(b=0) - sum(res(1, PR, "zs", r.p[j].st["k"][0], ("mask", H("content", c4.dg, 0, r.log["commit_"], m), c))[0] for j in BAD))
    return (got[1] - got[0]) * pow(2, -1, PR) % PR == r.p[0].st["s"]


def tagsum(p, h):
    W = np.concatenate([p.lam * p.w[0] % Q, p.w[1]]).reshape(-1, K).dot(ENC.T) % Q
    return W, (W * np.concatenate([p.st["p"][h][1], p.rows[h][1]])).sum(0) + p.cover[h][0][1]


def spoil(h, c):
    """Party 4 moves one column of a fresh row toward h."""
    def up(r, out):
        d = out[4]["hand"][h][0]
        d[0][0][c] = (d[0][0][c] + 1) % Q
        out[4]["hand"][h] = d, r.p[4].tag(h, 4, h, r.p[4].sid, d)
    return up


def guess(r, out, h, c, g):
    p = r.p[4]
    W, tags = tagsum(p, h)
    tags[c] -= g * W[10][c]
    return retag(p, h, (out[4][h][0][0], H("tags", (p.dg,), tags % Q)))


def lie(cols):
    """Party 4 moves its sums toward each h in cols on three columns, with the digits that it holds."""
    def hook(r, out):
        p = r.p[4]
        dR = O([0] * (2 * K - 2) + [early_err(r) % Q * pow(int(SUM[-1]), -1, Q) % Q])
        for h, dig in cols.items():
            out[4][h] = retag(p, h, ((out[4][h][0][0] + dR) % Q, H("tags", (p.dg,), (tagsum(p, h)[1] + O(dig.get(c, 0) for c in range(COLS)) * EXT.dot(dR)) % Q)))
    return hook


def true_digits(n, h): return {c: n.world[0][h]["v"][4][1][c] for c in TOP}


def read_digits(n, kind=Log_, S=LONE, h=0, verdict=None):
    """One guess in a session. n.after runs on h after each session."""
    cols = {}
    for c in TOP:
        for g in range(2**B):
            for _ in range(8 if verdict else 1):  # a public test may end the session before the guess
                r = kind(n, S, until="early" if verdict else "multiply", upload=spoil(h, c), early=lambda r, out: out[4].update({h: guess(r, out, h, c, g)}))
                if r.sent("upload", h) is None:
                    return None
                if r.sent("early", h) is not None:
                    break
            ok = verdict(r) if verdict else r.sent("multiply", h) is not None
            n.after(r.p[h])
            if ok:
                cols[c] = g
                break
    return cols


def then_lie(n, cols): return bool(cols) and leak(Log_(n, LONE, until="multiply", upload=shift(), project=short_z, early=lie({0: cols}), **{"to multiply": keep_dg}))


def opened(n, **hook):
    parties(n, Logged)
    return Log_(n, LONE, until="early", **hook)


def ahead(n, how):
    """Sessions are opened up to step 5, one for each guess. side: all test, then all write, and a session that passed writes last. drop: the caller drops after each failure. late: the drops fall between test and write, and the store file then serves a new session."""
    tries = [(c, g, opened(n, upload=spoil(0, c), early=lambda r, out: out[4].update({0: guess(r, out, 0, c, g)}))) for c in TOP for g in range(2**B)]
    held, last, cols = opened(n), opened(n, upload=shift(), project=short_z), {}
    msg = lambda r: dict(hand={j: r.log["early"][j][0] for j in BAD})
    if how != "drop":
        for _, _, r in tries + [(0, 0, held)]:
            r.p[0].take("multiply", msg(r)) and r.p[0].compute()
    for c, g, r in tries:
        if c not in cols:
            if (r.p[0].multiply(**msg(r)) if how == "drop" else r.p[0].write()) is not None:
                cols[c] = g
            elif how != "side":
                r.p[0].drop()
    if len(cols) < 3:
        return False
    if how == "late":
        parties(n, Logged)
        return then_lie(n, cols)
    if how == "side":
        held.p[0].write()  # it passed, and it writes the list that it read
    lie({0: cols})(last, last.log["early"])
    last.p[0].dg0 = last.p[0].dg
    last.log["multiply"] = {0: last.p[0].multiply(**msg(last))}
    return leak(last)


def old_store(n):
    """After each failure the caller drops the store and another one stands. The old file comes back from a backup."""
    def after(p):
        if p.log.d["marks"]:
            p.drop()
            p.setup() and p.stand(n.rng.bytes(16))
    n.after = after
    return then_lie(n, read_digits(n))


def stand_again(n):
    """After each failure the caller drops the store, and a copy from inside the last step of the set-up sets its name again."""
    parties(n, Logged)
    q = Logged(n, 0)
    q.drop()
    q.setup()
    late = clone(q)
    q.stand(q.st["name"])
    n.after = lambda p: p.log.d["marks"] and (p.drop(), clone(late).stand(q.st["name"]))
    return then_lie(n, read_digits(n))


def after_retire(n):
    r = ready(Log_, n, LONE)
    r.block(until="prove")
    q = clone(r.p[0])
    return r.p[0].retire(0) and q.answer(b=0) is not None


class Replayed:
    """Each request goes to a new process, as the last one of a list for a resume."""

    def __init__(x, n, c, requests): x.n, x.c, x.req = n, c, list(requests)

    def __getattr__(x, name):
        def run(**msg):
            x.req = x.req + [(name, msg)]
            return Logged(x.n, 0).resume(x.c, x.req)
        return run


def resumed(n, build=1, restore=False):
    """A run goes on to Project. Then new processes resume it on lists with other requests after Upload, or with restore on the requests up to Upload, each time on the log as it stood there."""
    n.resume = True
    r = Log_(n, LONE, until="upload")
    p, was = r.p[0], n.logs[0].save()
    if build == 2:
        q = Logged(n, 0, build=build)
        return masks(r.sent("upload"), q.resume(p.num, r.req[0]), p, q)
    c, views = p.num, [project(r.p, r.log["upload"])]
    for other in range(1, 5):
        q = Replayed(n, c, r.req[0])
        if restore:
            n.logs[0].restore(was)
            q = Logged(n, 0)
            q.resume(c, r.req[0])
        views.append(project(r.p | {0: q}, r.log["upload"], other))
    return engine_key(r, views)


def crash_then_resume(n):
    """The process takes the step with the column tests and dies. A new one resumes the run and shows the verdict."""
    n.resume = True

    def verdict(r):
        m = dict(hand={j: r.log["early"][j][0] for j in BAD})
        return r.p[0].take("multiply", m) and Logged(n, 0).resume(r.p[0].num, r.req[0] + [("multiply", m)]) is not None
    return then_lie(n, read_digits(n, verdict=verdict))


def word_between(n):
    """A word of the caller is taken between the take of step 6 and its write of marks. A new process then replays step 6 as an earlier step, and its reply to the next request shows the verdict."""
    n.resume = True

    def verdict(r):
        m, p, q = dict(hand={j: r.log["early"][j][0] for j in BAD}), r.p[0], Logged(n, 0)
        p.take("multiply", m)
        more = [("retire", dict(b=0))] if p.take("retire", dict(b=0)) else []
        q.resume(p.num, r.req[0] + [("multiply", m)] + more)
        return q.program1(squares=[1, 1], hidden={}) is not None
    return then_lie(n, read_digits(n, verdict=verdict))


def second_take(n, start=False):
    """The process takes step 6 and tests the columns. It is given the next request before its write of marks, and the reply shows the verdict. With start a start that fails on size comes between."""
    def verdict(r):
        p = r.p[0]
        p.take("multiply", dict(hand={j: r.log["early"][j][0] for j in BAD})) and p.compute()
        start and p.start(S=[0, 4], form="late")
        return p.program1(squares=[1, 1], hidden={}) is not None
    return then_lie(n, read_digits(n, verdict=verdict))


def offered(p, g):
    """The write of marks, on the log g in place of the own one."""
    own, p.log = p.log, g
    out, p.log = p.write(), own
    return out


def swapped_inside(n):
    """Party 4 fills its log with the fields of the log of party 0 and tags it with its own root key. This log is offered between the column tests and their write."""
    def verdict(r):
        p, g = r.p[0], n.logs[4]
        p.take("multiply", dict(hand={j: r.log["early"][j][0] for j in BAD})) and p.compute()
        g.d = copy.deepcopy(n.logs[0].d)
        g.tag = log_tag(n, n.world[0][4], 4, g.d)
        return offered(p, g) is not None
    return then_lie(n, read_digits(n, verdict=verdict))


def refused_write(n, resume=True):
    """The write of step 6 is refused on the log of another party, and the process is given the next request. Its reply shows the verdict, or with resume it dies after the take, and a new process replays step 6 as an earlier step."""
    n.resume = resume

    def verdict(r):
        p, m, more = r.p[0], dict(hand={j: r.log["early"][j][0] for j in BAD}), dict(squares=[1, 1], hidden={})
        c = p.num
        p.take("multiply", m) and p.compute()
        offered(p, n.logs[1])
        if not resume:
            return p.program1(**more) is not None
        return p.take("program1", more) and Logged(n, 0).resume(c, r.req[0] + [("multiply", m), ("program1", more)]) is not None
    return then_lie(n, read_digits(n, verdict=verdict))


class Lapsing(set):
    """The caller says yes to m once, and no from then on."""

    def __contains__(x, m):
        yes = set.__contains__(x, m)
        m == "m" and x.discard(m)
        return yes


def unapproved(n, lapse=False, several=False):
    """A block is answered on m. A new process resumes with an approval for m' only, or with one for m that lapses after the first ask. If Reveal and the later steps change nothing, the block is revealed again.
    With several, Reveal shares its round with Commit on another block."""
    n.resume = True
    r = ready(Log_, n, LONE)
    cms = r.all("commit_", lambda i: dict(b=0))
    reveal = dict(b=0, cms=cms, m="m")
    r.all(*(("several", lambda i: dict(calls=[("reveal", reveal), ("commit_", dict(b=1))])) if several else ("reveal", lambda i: reveal)))
    o = r.all("score", lambda i: dict(b=0, c=7))
    r.all("prove", lambda i: dict(b=0, scores=o)), r.all("answer", lambda i: dict(b=0))
    p, q = r.p[0], Logged(n, 0)
    q.approved = Lapsing({"m", "m'"}) if lapse else {"m'"}
    q.resume(p.num, r.req[0])
    q.reveal(b=0, cms=cms, m="m'")
    q.prove(b=0, scores={0: q.score(b=0, c=8)})
    z = q.answer(b=0)
    if z is None:
        return False
    bare = lambda x, m, c: x - p.zs(1, PR, "mask", H("content", p.dg, 0, cms, m), c)[0]  # both partners are corrupt and know the masks
    return (bare(z, "m'", 8) - bare(r.sent("answer"), "m", 7) - p.st["s"]) % PR == 0


def marked_resume(n):
    """A run with a long shift waits at step 5 until its partner is marked, and is then resumed."""
    n.resume = True
    r = opened(n, upload=shift(), project=short_z)
    r.p[0].put(marks=frozenset({4}))
    lie({0: true_digits(n, 0)})(r, r.log["early"])
    q = Logged(n, 0)
    return q.resume(r.p[0].num, r.req[0]) is not None and q.multiply(hand={j: r.log["early"][j][0] for j in BAD}) is not None


def dead_tries(n):
    """Copies from before step 6 are called on each guess after the run has moved on."""
    r = Log_(n, LONE, until="early", upload=spoil(0, TOP[0]))
    q, out = clone(r.p[0]), r.log["early"]
    r.p[0].take("multiply", dict(hand={}))
    return any(clone(q).multiply(hand={4: guess(r, out, 0, TOP[0], g), 5: out[5][0]}) is not None for g in range(2**B))


def both(r):
    """Do the product shares of parties 0 and 1 together fit the true phases, and no decoy?"""
    if r.sent("multiply", 0) is None or r.sent("multiply", 1) is None:
        return False

    def fits(ph):
        a, ct, pf = r.p[0].a, r.p[0].sum, 0
        A = (ct - sum(ph.values())) % Q
        for i in (0, 1):
            p, (al, ka) = r.p[i], known(r.net, i)
            pf = pf + p.lam * (al * (times(A, A) - 2 * times(ct, A)) + ds(a, ct, ka)) - times(ph[i], ph[i]) + times(ct, ct) * (i == 0) + p.zs(NS, Q, "product", p.dg, over=[4])
        off = [(P * (int(m) * Q - (int(x) * pow(P, -1, Q) % Q << BT))) % (Q << BT) / (Q << BT) for m, x in zip(r.sent("multiply", 0) + r.sent("multiply", 1), pf % Q)]
        return max(min(x, 1 - x) for x in off) < 0.1
    ph = {i: p.ph for i, p in r.p.items()}
    return fits(ph) and not fits(ph | {1: ph[1] + P * L * O(r.net.rng.integers(1, 4, NS))})


def nonce_shown(a, b, y): return b is not None and (b - a) * pow(2, -1, PR) % PR == y  # scores on the challenges 3 and 5 under one share
def last(got): return got[-1] if got else None


def guess_score(r, q):
    """Copies of q take Prove, one guess of the own score each. The guess at which a copy steps is the score."""
    return next((g for g in range(PR) if r.give(clone(q), r.request("prove", {i: dict(b=0, scores={1: g}) for i in r.S})[1])[1]), None)


def scored(n, how):
    """Party 1 is copied after Reveal and scores on a second challenge. Two scores give its nonce."""
    r = ready(Seal_, n, PAIR)
    r.block(until="reveal")
    p, ms = r.p[1], lambda c: {i: dict(b=0, c=c) for i in r.S}
    q, y = clone(p), p.nonce_
    if how == "filler":
        w = clone(p)
        w.retire(b=0)
        r.side(w, "score", ms(5))
    if how == "good":  # party 0 gets this request too. It is copied only if the premise is dropped
        r.give(r.p[0] if uses(n, "a good signer") else clone(r.p[0]), r.request("score", ms(5))[0])
    b = r.side(q, "score", ms(5))[0]
    try:
        a = r.all("score", lambda i: dict(b=0, c=3))[1]
    except StopIteration:
        return False
    return nonce_shown(a, last(b), y)


def guessed(n):
    """A round holds Score on a second challenge and Prove, which tests the own score. Whether a copy steps tells a guess of the shut score."""
    r = ready(Seal_, n, PAIR)
    r.block(until="reveal")
    p = r.p[1]
    ask = lambda g: r.request("several", {i: dict(calls=[("score", dict(b=0, c=5)), ("prove", dict(b=0, scores={1: g}))]) for i in r.S})[1]
    g = next((g for g in range(PR) if r.give(clone(p), ask(g))[1]), None)
    y = p.nonce_
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, g, y)


def shut_score(n):
    """A copy of party 1 scores on a second challenge at a node that never completes. Its copies then take Prove in the next round."""
    r = ready(Seal_, n, PAIR)
    r.block(until="reveal")
    q, y, keep = clone(r.p[1]), r.p[1].nonce_, (r.r, r.tau, r.K)
    tau = r.give(q, r.request("score", {i: dict(b=0, c=5) for i in r.S})[1])[0]
    r.r, r.tau, r.K = r.r + 1, tau, {1: FIXED}
    g = guess_score(r, q)
    r.r, r.tau, r.K = keep
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, g, y)


def second_request(n):
    """A copy of party 1 scores on a second challenge. Its copies then take Prove as a second request for this round, on the true sum of gates of the complete parent."""
    r = ready(Seal_, n, PAIR)
    r.block(until="reveal")
    q, y = clone(r.p[1]), r.p[1].nonce_
    r.give(q, r.request("score", {i: dict(b=0, c=5) for i in r.S})[1])
    g = guess_score(r, q)
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, g, y)


def other_pool(n, p):
    """A pool of p with the two cheaters, on the string that p holds. After it the last sid of p is another one."""
    ps, n.ps = n.ps, [Core(n, i, True) if i in BAD else p for i in range(N)]
    Seal_(n, [p.i, 4, 5], until="upload", strings={p.i: p.u, 4: b"four", 5: b"five"})
    n.ps = ps


def drawn_again(n):
    """The bytes of party 1 repeat. A copy of it scores on a second challenge, draws its string again, joins another pool and replays the session to the same sid. Its copies then take Prove above a complete node."""
    for _ in range(8):
        parties(n, Sealed)
        n.supply, kept = lambda: n.rng.bytes(32), []
        strings = {0: n.ps[0].draw(), 4: n.rng.bytes(32)}
        n.supply = lambda: FIXED
        r = Seal_(n, PAIR, strings=strings | {1: n.ps[1].draw()}, **{"try " + x: lambda r, ms: kept.append((r.tau, r.last[1])) for x in SESSION})
        if r.ok:
            break
    top = r.r, r.tau, r.K
    r.block(until="reveal")
    q, y, keep = clone(r.p[1]), r.p[1].nonce_, (r.r, r.tau, r.K)
    r.give(q, r.request("score", {i: dict(b=0, c=5) for i in r.S})[1])
    q.draw()
    other_pool(n, q)
    for r.tau, req in kept:
        r.give(q, req)
    r.r, r.tau, r.K = top
    g = guess_score(r, q)
    r.r, r.tau, r.K = keep
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, g, y)


def replayed(n):
    """Party 0 draws one string and is never copied. After Score it joins another pool, gets all requests again, from the first one to Reveal, and then a second challenge. Its gates open the score of a copy of party 1."""
    for _ in range(8):
        parties(n, Sealed)
        kept = []
        r = Seal_(n, PAIR, **{"try " + x: lambda r, ms: kept.append((r.tau, r.last[0])) for x in ["start"] + STEPS})
        if r.ok:
            break
    r.block(until="reveal")
    q, y, keep, past = clone(r.p[1]), r.p[1].nonce_, (r.r, r.tau, r.K), list(kept)
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    other_pool(n, r.p[0])
    for r.tau, req in past:
        r.give(r.p[0], req)
    r.r, r.tau, r.K = keep
    ms = {i: dict(b=0, c=5) for i in r.S}
    r.give(r.p[0], r.request("score", ms)[0])
    b = r.side(q, "score", ms)[0]
    return nonce_shown(a, last(b), y)


def two_nodes(n):
    """Party 0 steps at two nodes of one round, on two blocks, each time beside another copy of party 1. The copy that missed Score is then asked on a second challenge."""
    r = ready(Seal_, n, PAIR)
    r.block(until="reveal")
    q, y, keep = clone(r.p[1]), r.p[1].nonce_, (r.r, r.tau, r.K)
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    (r.r, r.tau, r.K), r.p[1] = keep, q
    try:
        r.all("commit_", lambda i: dict(b=1))
        r.all("score", lambda i: dict(b=0, c=5), "score")
    except StopIteration:
        b = r.sent("score", 1)
    return nonce_shown(a, b, y)


def behind(n):
    """A copy of party 1 refuses Reveal on m, since its caller says no. Above this node, which the others complete, it is asked for Reveal on m' and then for a second score."""
    r = ready(Seal_, n, PAIR)
    r.block(until="commit_")
    q, y, cms = clone(r.p[1]), r.p[1].nonce_, r.log["commit_"]
    q.approved = {"m'"}
    r.hook["try reveal"] = lambda r, ms: r.give(q, r.last[1])
    r.all("reveal", lambda i: dict(b=0, cms=cms, m="m"))
    keep = r.r, r.tau, r.K
    tau = r.give(q, r.request("reveal", {i: dict(b=0, cms=cms, m="m'") for i in r.S})[1])[0]
    r.r, r.tau, r.K = r.r + 1, tau, {1: FIXED}
    b = r.side(q, "score", {i: dict(b=0, c=5) for i in r.S})[0]
    r.r, r.tau, r.K = keep
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, last(b), y)


def checked(n):
    r = ready(Seal_, n, PAIR)
    q = clone(r.p[1])
    b = r.side(q, "check", {i: dict(group=0, claims=claims(r)[:1]) for i in r.S})[0]
    r.check(0, claims(r))
    return bool(b) and covers(r.sent("check", 1), b[-1], r.p[1], q)


def same_node(n, at):
    """A copy of party 1 takes the same request as its original."""
    keep = {}
    hook = {"try " + at: lambda r, ms: (keep.update(q=clone(r.p[1])), r.give(keep["q"], r.last[1]))}
    r = Seal_(n, PAIR, until=at, **hook) if at == "upload" else ready(Seal_, n, PAIR, **hook)
    at == "upload" or r.block(until=at)
    got = r.open(1, r.tau)[0]
    return len(got) == 2 and (masks(got[1], got[0], r.p[1], keep["q"]) if at == "upload" else row_shown(*got, r.p[1]))


def two_builds(n):
    """Two processes of party 1 on two builds draw a string from equal bytes and take the same requests."""
    n.supply = lambda: FIXED
    parties(n, Sealed)
    q = Sealed(n, 1, build=2)
    n.ps[0].draw(), n.ps[1].draw(), q.draw()
    hook = lambda r, ms: r.give(q, r.last[1])
    r = Seal_(n, PAIR, until="upload", strings={0: n.ps[0].u, 1: n.ps[1].u, 4: b"x"}, **{"try start": hook, "try upload": hook})
    got = r.open(1, r.tau)[0]
    return len(got) == 2 and masks(got[1], got[0], r.p[1], q)


def part_late(n, root):
    """Party 0 is good, and its digits are known. Party 1 keeps its marks and is copied. A copy takes differences that are fitted to the toss, under the first root or under a new one."""
    keep = {}

    def tried(r, ms): keep.update(q=clone(r.p[1]), req=r.last[1])

    def after(r, out):
        if out[0] and out[1]:
            p, req = r.p[4], keep["req"]
            y = p.y
            part = dict(hand=req["part"]["hand"] | {4: refit(p, 1, gmat(toss(p.sid, 0, {j: x[0] for j, x in out.items()})), y)})
            p.y = y
            path = req["path"] | {1: H("part", part)}
            if r.give(keep["q"], dict(req, part=part, **(dict(path=path, root=H("root", path)) if root else {})))[1]:
                r.p[1] = keep["q"]
    return both(Seal_(n, PAIR, until="multiply", upload=shift(), toss1=after, project=short_z, early=lie({0: true_digits(n, 0)}), **{"try toss1": tried}))


def tries(n, h, restore=lambda p: None):
    """Digits of h toward party 4, read by calls on copies above a complete node."""
    cols = {}
    for c in TOP:
        r = Seal_(n, PAIR, until="early", upload=spoil(h, c))
        out = r.log.get("early")
        if not out or out[h] is None:
            return {}
        for g in range(2**B):
            ms = {i: dict(hand={j: guess(r, out, h, c, g) if (i, j) == (h, 4) else out[j][i] for j in r.S if j != i}) for i in r.S}
            ok = r.side(clone(r.p[h]), "multiply", ms)[1]
            ok or restore(r.p[h])
            if ok:
                cols[c] = g
                break
    return cols


def end(n, cols): return both(Seal_(n, PAIR, until="multiply", upload=shift(), project=short_z, early=lie(cols)))
def unmarked_tries(n): return end(n, {0: true_digits(n, 0), 1: tries(n, 1)})


def unwritten(n):
    """One guess in a session. The other honest party steps at the node of step 6. The party under test gets its next request while its calls at this node are open, so before its write of marks."""
    cols = {0: {}, 1: {}}
    for h, c in [(h, c) for h in (1, 0) for c in TOP]:
        for g in range(2**B):
            parties(n, Sealed)
            r = Seal_(n, PAIR, until="early", upload=spoil(h, c))
            e = r.log["early"]
            qs = r.request("multiply", {i: dict(hand={j: guess(r, e, h, c, g) if (i, j) == (h, 4) else e[j][i] for j in PAIR if j != i}) for i in PAIR})
            tau, ok = r.give(r.p[1 - h], qs[1 - h])
            r.p[h].begin(**qs[h])
            r.r, r.tau, r.K = r.r + 1, tau, r.sums(tau) if ok else {}  # the gates for h come from the party that stepped and from party 4
            if r.give(r.p[h], r.request("program1", {i: dict(squares=[1, 1], hidden={}) for i in PAIR})[h])[1]:
                cols[h][c] = g
                break
    parties(n, Sealed)
    return end(n, cols)


def note_kept(n, replay=False):
    """After each failure the caller of party 1 drops its store, and a copy from inside the last step of the set-up sets the name again. With replay a copy from before the first write goes first."""
    parties(n, Sealed)
    q = Sealed(n, 1)
    q.drop()
    early = clone(q)
    q.setup(b"first node")
    late = clone(q)
    q.stand(q.st["name"])
    return end(n, {0: true_digits(n, 0), 1: tries(n, 1, lambda p: (p.drop(), replay and clone(early).setup(b"first node"), clone(late).stand(q.st["name"])))})


def sealed_ahead(n, how):
    """Four sessions are opened up to step 5. side: copies of party 1 test all guesses and then write, and one that passed writes last. drop: its caller drops after each failure."""
    def up(**hook):
        parties(n, Sealed)
        return Seal_(n, PAIR, until="early", **hook)
    runs, held, last, cols, jobs = {c: up(upload=spoil(1, c)) for c in TOP}, up(), up(upload=shift(), project=short_z), {}, []
    ask = lambda r, x=None: r.request("multiply", {i: dict(hand={j: x if x and (i, j) == (1, 4) else r.log["early"][j][i] for j in PAIR if j != i}) for i in PAIR})[1]
    for c, g, r in [(c, g, r) for c, r in runs.items() for g in range(2**B)] + [(None, 0, held)]:
        jobs.append((c, g, r, clone(r.p[1]), ask(r, c and guess(r, r.log["early"], 1, c, g))))
        how == "side" and jobs[-1][3].begin(**jobs[-1][4])
    for c, g, r, p, q in jobs:
        if c not in cols and r.give(p, q, how == "side")[1]:
            cols[c] = g
        elif how == "drop":
            p.drop()
    lie({0: true_digits(n, 0), 1: cols})(last, last.log["early"])
    try:
        last.all("multiply", lambda i: dict(hand={j: last.log["early"][j][i] for j in PAIR if j != i}))
    except StopIteration:
        return False
    return both(last)


def unsound(n):
    """Party 1 loses each mark. Party 0 is never copied, and it loses its marks only if the premise is dropped."""
    cols = {1: tries(n, 1, lambda p: p.put(marks=frozenset()))}
    if end(n, cols):
        return True
    n.after = lambda p: uses(n, "a sound signer") or p.put(marks=frozenset())
    n.after(n.ps[0])
    return end(n, cols | {0: read_digits(n, Seal_, PAIR) or {}})


def few_verify(n):
    """One row on leaves stands for a proof on samples, with no session around it. The prover commits to the row toward its verifiers and opens another value. Four sign, T = 3, and the digits of party 0 are known."""
    S, st = [0, 1, 4, 5], n.world[0]
    after = lambda j: [S[(S.index(j) + k) % 4] for k in range(1, 4 if uses(n, "all verify") else T)]
    row, claim, ok = O([1, 2, 3, 4]), O([1, 2, 3, 5]), True
    for h in after(4):
        if h not in BAD:
            (u, tag), (seeds, dig, _) = leaves(st[4]["p"][h][0], 1, "proof", h), st[h]["v"][4]
            uh, th = leaves(seeds, 1, "proof", h)
            key, held = (dig * (uh[0] + ENC.dot(row) - u[0]) - th[0]) % Q, dig if h == 0 else 0 * dig
            ok &= H((tag[0] + held * ENC.dot(claim - row)) % Q) == H((dig * ENC.dot(claim) - key) % Q)
    return ok


def piece_early(n, e):
    """A copy of party 1 is asked for its piece of a toss on another view, before party 0 gets its request."""
    name, got = ("toss1", "toss2")[e], {}

    def to(r, i, m):
        if i == 0:
            ms = {j: dict(m, **(dict(hand={k: r.log["upload"][k]["hand"][j] for k in r.S if k != j}, ct=m["ct"] + 1) if e == 0 else dict(z=m["z"] + 1))) for j in r.S}
            got.update({j: x[-1][0] for j in (1,) for x in [r.side(clone(r.p[j]), name, ms)[0]] if x})
            got.setdefault(0, b"unknown")
            if e == 0 and 1 in got:
                G = gmat(toss(r.p[4].sid, 0, got | {4: r.p[4].rnd[0]}))
                y = r.p[4].y
                r.new = {h: refit(r.p[4], h, G, y) for h in (0, 1)}
            r.w = moved(r, got) if e == 1 and 1 in got else 0
        return dict(z=m["z"] + r.w) if e else dict(m, hand=m["hand"] | ({4: r.new[i]} if i != 4 and hasattr(r, "new") else {}))
    return both(Seal_(n, PAIR, until="multiply", upload=shift(), **({"project": short_z} if e else {}), **{"to " + name: to}))


def sum_side(n):
    for _ in range(8):
        r = Seal_(n, PAIR, until="program1")
        if r.sent("program1") is not None and r.sent("program1", 1) is not None:
            q, t = clone(r.p[1]), sum(r.log["program1"].values()) % P
            b = r.side(q, "program2", {i: dict(t=(t + 1) % P) for i in r.S})[0]
            return bool(b) and mask_shown(r.all("program2", lambda i: dict(t=t))[1], b[-1], r.p[1], q, [4])


def branch(n, known=(4,)):
    """A copy of party 1 goes down a branch of its own from Reveal to Answer, where copies guess its score. known names the parties whose masks toward party 1 the adversary holds."""
    r = ready(Seal_, n, PAIR)
    r.block(until="commit_")
    q, keep, got, cms = clone(r.p[1]), (r.r, r.tau, r.K), None, r.log["commit_"]
    for name in ("reveal", "score", "prove", "answer"):
        m = dict(reveal=lambda: dict(cms=cms, m="m'"), score=lambda: dict(c=5), prove=lambda: dict(scores={1: guess_score(r, q)}), answer=dict)[name]() | dict(b=0)
        tau, ok = r.give(q, r.request(name, {i: m for i in r.S})[1])
        got, (r.r, r.tau, r.K) = r.open(1, tau)[0], (r.r + 1, tau, {1: FIXED})
    r.r, r.tau, r.K = keep
    r.all("reveal", lambda i: dict(b=0, cms=cms, m="m"))
    o = r.all("score", lambda i: dict(b=0, c=3))
    r.all("prove", lambda i: dict(b=0, scores=o))
    a = r.all("answer", lambda i: dict(b=0))[1]
    bare = lambda z, m, c: z - q.zs(1, PR, "mask", H("content", r.p[4].dg, 0, cms, m), c, over=known)[0]
    return bool(got) and (bare(got[-1], "m'", 5) - bare(a, "m", 3)) * pow(2, -1, PR) % PR == q.st["s"]


def foreign_string(n):
    """The place of party 0 holds the string of a process that is never copied. The pool runs on another process of party 0, and this one is copied after Reveal, as party 1 is."""
    for _ in range(8):
        parties(n, Sealed)
        strings = {0: Sealed(n, 0).draw(), 1: n.ps[1].draw(), 4: n.rng.bytes(32)}
        n.ps[0].draw()
        r = Seal_(n, PAIR, strings=strings)
        if r.ok:
            break
    else:
        return False
    r.block(until="reveal")
    ms = lambda c: {i: dict(b=0, c=c) for i in r.S}
    q, y = clone(r.p[1]), r.p[1].nonce_
    r.give(clone(r.p[0]), r.request("score", ms(5))[0])
    b = r.side(q, "score", ms(5))[0]
    a = r.all("score", lambda i: dict(b=0, c=3))[1]
    return nonce_shown(a, last(b), y)


def honest(kind, S, form="late"):
    def play(n):
        n.resume = kind is Log_
        r = ready(kind, n, S, form=form)
        if form == "main":
            return r.true()
        if kind is Log_:  # a copy inside a step sends the same bytes, and a new process goes on after a crash
            p, m = r.p[0], dict(group=0, claims=claims(r))
            p.take("check", m)
            q = clone(p)
            p.compute(), q.compute()
            same = H(p.write()) == H(q.write())
            r.p[0] = Logged(n, 0)
            same &= r.p[0].resume(p.num, r.req[0] + [("check", m)]) is not None and p.commit_(b=9) is not None and r.p[0].commit_(b=8) is None
            r = ready(kind, n, S)
        else:
            r.hook = {"try " + x: lambda r, ms: r.give(clone(r.p[S[1]]), r.last[S[1]]) for x in STEPS}
            same = True
        ok = r.true() and r.check(0, claims(r)) and r.block() and r.check(1, claims(r)[:1]) and r.block(1, 11)
        return ok and same and all(len(set(x)) == 1 for x in n.sealed.values()) and not any(g.d["marks"] for g in n.logs)
    return play


def crash_midway(n):
    n.resume = True
    for _ in range(8):
        def to(r, i, m):
            if i == 0:
                q = Logged(n, 0)
                q.resume(r.p[0].num, r.req[0][:-1])
                r.p[0] = q
            return m
        parties(n, Logged)
        r = Log_(n, PAIR, **{"to multiply": to, "to program2": to})
        if r.ok:
            return r.true() and r.check(0, claims(r)) and r.block()


def other(r, name, m, g):
    """Another request for the same step."""
    m = dict(m)
    if name == "upload": m["nonces"] = m["nonces"] | {4: g.bytes(32)}
    if name == "toss1": m["ct"] = m["ct"] + 1
    if name == "toss2": m["z"] = m["z"] + 1
    if name in ("program2", "toss3"): m["t"] = (m["t"] + 1) % P
    if name == "check": m["claims"] = m["claims"][:1]
    if name == "reveal": m["m"] = "m'"
    if name == "score": m["c"] = m["c"] + 1 + int(g.integers(99))
    if name == "prove": m["scores"] = m["scores"] | {4: int(g.integers(PR))}
    return m


def schedule(kind, seed, drop):
    """Copies from before and inside steps get the true request or another one, now or later, and some are halted. It counts steps at which two different replies show."""
    n, g, shown, stock = World(seed, drop), np.random.default_rng(seed), {}, []
    who = 0 if kind is Log_ else 1
    note = lambda name, m, x, p: x is None or shown.setdefault((p.v, name, m.get("b"), m.get("group")), set()).add(H(x))

    def logged(name):
        def to(r, i, m):
            if i == 0 and name != "start":
                stock.append((clone(r.p[0]), name, m))
                for _ in range(g.integers(3)):
                    p, x, y = stock[-1] if g.random() < 0.04 or len(stock) == 1 and name != "upload" else stock[g.integers(max(len(stock) - 1, 1))]
                    if (x, p.num) != (name, r.p[0].num) or g.random() < 0.2:
                        p, y = clone(p), other(r, x, y, g) if g.random() < 0.7 else y
                        note(x, y, p.call(x, y), p)
                while mid and g.random() < 0.5:
                    q = mid.pop(g.integers(len(mid)))
                    x, y = q.job
                    q.compute()
                    note(x, y, q.write(), q)
            return m
        return to
    mid = []
    n.inside = lambda p: g.random() < 0.3 and mid.append(clone(p))

    def sealed(name):
        def tried(r, ms):
            stock.append((clone(r.p[1]), name, ms, (r.r, r.tau, r.K)))
            for _ in range(g.integers(3)):
                p, x, y, at = stock[-1 if g.random() < 0.5 else g.integers(len(stock))]
                now, (r.r, r.tau, r.K), seed_ = (r.r, r.tau, r.K), at, g.integers(2**32)
                y = {i: other(r, x, m, np.random.default_rng(seed_)) for i, m in y.items()} if g.random() < 0.7 else y
                tau, ok = r.give(clone(p), r.request(x, y)[1])
                ok and late.append((r, x, y[1], tau, p))
                r.r, r.tau, r.K = now
        return tried
    late, names, ends = [], ["start"] + STEPS, 0
    hooks = {"to " + x: logged(x) for x in names} if kind is Log_ else {"try " + x: sealed(x) for x in names}
    hooks |= {x: lambda r, out, x=x: note(x, r.req[who][-1][1], out.get(who), r.p[who]) for x in names}
    for _ in range(2):
        r = kind(n, LONE if kind is Log_ else PAIR, **hooks)
        ends += bool(r.ok and r.check(0, claims(r)) and r.block())
    for r, x, m, tau, p in late:
        for y in r.open(1, tau)[0]:
            note(x, m, y, p)
    return sum(len(x) > 1 for x in shown.values()), ends


TABLE = [
    ("count in v, count in the chain, count of the core", "logged: equal bytes at five starts give the engine key", [again]),
    ("root key, own key in the hedge", "logged: known bytes give the noise", [lambda n: no_key(n, Log_)]),
    ("coins from the chain", "logged: a copy inside Prove opens the row at a second place", [lambda n: inside(n, "prove")]),
    ("take", "logged: differences that follow toss 1 pass a long shift", [rows_late]),
    ("take", "logged: a second sum z after toss 2 passes a long shift", [z_late]),
    ("take", "logged: two lists of squares show the share of a source", [squares_twice]),
    ("take", "logged: two sums of one opening show the share of a mask", [sums_twice]),
    ("take", "logged: two calls of Check on one group show a sum on shares", [check_twice]),
    ("take", "logged: two answers on one nonce give the share of the signing key", [answer_twice]),
    ("version", "logged: guesses side by side and a stale list of marks give digits and the phase", [lambda n: ahead(n, "side")]),
    ("name read, entry in the write of marks", "logged: drops between test and write give digits, and the dropped store file then gives the phase", [lambda n: ahead(n, "late")]),
    ("name read, drop closes entries", "logged: sessions that outlive drops give digits and the phase", [lambda n: ahead(n, "drop")]),
    ("name read", "logged: an old store file under an empty list gives digits and the phase", [old_store]),
    ("tag of the log", "logged: the log of another party on the host repeats a count, and two projections give the engine key", [swapped]),
    ("tag of the log", "logged: the log of a cheater, offered between test and write, takes the marks, and digits give the phase", [swapped_inside]),
    ("tests at the last write", "logged: a copy of the last write of a set-up, after each drop, brings the store back with no mark, and digits give the phase", [stand_again]),
    ("note cleared", "logged: so does this copy if the note stays", [stand_again]),
    ("one call at a time", "logged: a request between the column tests and their write shows verdicts with no mark, and digits give the phase", [second_take]),
    ("erased at a refusal", "logged: so does a request after a write that was refused on another log", [lambda n: refused_write(n, False)]),
    ("a start is a new process", "logged: so does a request after a refused start, which takes the place of the open call", [lambda n: second_take(n, True)]),
    ("a start is a new process", "logged: a refused start gives a stale copy an entry, and two answers give the share", [lambda n: answer_twice(n, True)]),
    ("words of the caller are taken", "logged: a copy answers on a retired block", [after_retire]),
    ("chain before replay", "resume: other lists of requests give further views and the engine key", [resumed]),
    ("build", "resume: another build shows a difference of masks", [lambda n: resumed(n, 2)]),
    ("marks written at resume", "resume: a crash after the take shows verdicts with no mark", [crash_then_resume]),
    ("one call at a time, each call writes at resume", "resume: so does a word of the caller between take and write", [word_between]),
    ("erased at a refusal, each call writes at resume", "resume: so does a take after a refused write", [refused_write]),
    ("no second ask, end on the caller", "resume: an approval that lapses in the replay leaves a block committed, and two answers give the share", [lambda n: unapproved(n, True), lambda n: unapproved(n, True, True)]),
    ("root key in the string, own key in the hedge", "sealed: known bytes give the noise", [lambda n: no_key(n, Seal_)]),
    ("build in the string", "sealed: two builds on one string show a difference of masks", [two_builds]),
    ("coins from the node", "sealed: two copies on one request for Prove open the row at two places", [lambda n: same_node(n, "prove")]),
    ("own string", "sealed: a pool runs under the string of a process that is never copied, and two scores give a nonce", [foreign_string]),
    ("unspent string", "sealed: the process that is never copied takes its first request again and gates a second score, and two scores give a nonce", [replayed]),
    ("root in the node", "sealed: a copy takes differences that follow the toss, under a new root, beside a good party with known digits, and a long shift shows the phases", [lambda n: part_late(n, True)]),
    ("path to the root", "sealed: the same under the first root", [lambda n: part_late(n, False)]),
    ("test of gates", "sealed: copies above a node that never completes guess a shut score, and two scores give a nonce", [shut_score]),
    ("one request for a round", "sealed: so do copies that take a second request for one round", [second_request]),
    ("a string starts a new pool, unspent string", "sealed: so do copies that draw a string again on repeated bytes and keep the blocks of the earlier run", [drawn_again]),
    ("calls end first", "sealed: a request before the write of marks shows verdicts, and the digits of both honest parties give the phases", [unwritten]),
    ("a block once in a round", "sealed: two steps of a block in one round let copies guess a shut score", [guessed]),
    ("seal at Check", "sealed: a copy on other claims shows a sum on shares", [checked]),
    ("seal at Score", "sealed: a copy on another challenge gives its nonce", [lambda n: scored(n, "")]),
    ("silence", "sealed: a filler under the same seal opens a score, and two scores give a nonce", [lambda n: scored(n, "filler")]),
    ("gate names the node", "sealed: old gates open the reply of a copy, and two scores give a nonce", [lambda n: scored(n, "")]),
    ("gate names both ends", "sealed: so does the gate that the copy sends", [lambda n: scored(n, "")]),
    ("marks at a run", "sealed: runs on copies read digits, beside a good party with known digits, and a long shift shows the phases", [unmarked_tries]),
    ("version", "sealed: runs side by side and a stale list of marks do the same", [lambda n: sealed_ahead(n, "side")]),
    ("name read", "sealed: so do sessions that outlive drops", [lambda n: sealed_ahead(n, "drop")]),
    ("note cleared", "sealed: so does a copy of the last write of a set-up, after each drop", [note_kept]),
    ("first nodes kept", "sealed: so does a replay of the set-up from its first write", [lambda n: note_kept(n, True)]),
    ("a good signer", "sealed: both honest parties are copied, and two scores give a nonce", [lambda n: scored(n, "good")]),
    ("a sound signer", "sealed: digits that lost marks give at one party pass nothing, and at both they give the phases", [unsound]),
    ("all verify", "one row: four sign, the digits of party 0 are known, and a false value passes at the T - 1 verifiers after a cheater", [few_verify]),
]
IDLE = [
    ("count in v, count in the chain", "the count in v and in the chain, beside the count of the core", [again]),
    ("count in v, count of the core", "the count in v and in the core, beside the count in the chain", [again]),
    ("count in the chain, count of the core", "the count in the chain and in the core, beside the count in v", [again]),
    ("root key, root key in the string", "the root key, beside a secret own key in the hedge", [lambda n: no_key(n, Log_), lambda n: no_key(n, Seal_)]),
    ("own key in the hedge", "the own key in the hedge, beside the root key", [lambda n: no_key(n, Log_), lambda n: no_key(n, Seal_)]),
    ("coins from the chain, coins from the node", "coins from chain or node, for a copy inside Upload, whose draws follow from the start", [lambda n: inside(n, "upload"), lambda n: same_node(n, "upload")]),
    ("key and party in the tag", "key and party in the tag of the log, beside a root key for each", [swapped, swapped_inside]),
    ("entry in the write of marks", "the entry in the write of marks, beside the name", [lambda n: ahead(n, "late")]),
    ("drop closes entries", "the close of entries at a drop, beside the name", [lambda n: ahead(n, "drop")]),
    ("take before keys", "the take before keys", [dead_tries, check_twice, second_take]),
    ("marks at resume", "the test on marks at a resume", [marked_resume]),
    ("each call writes at resume", "a write for each earlier call at a resume, beside one call at a time and the erasure", [word_between, refused_write]),
    ("approvals at resume", "the test of approvals before a replay, where no call asks again", [unapproved]),
    ("no second ask", "the rule that no call asks again, beside the end on a refusal of the caller", [lambda n: unapproved(n, True), lambda n: unapproved(n, True, True)]),
    ("end on the caller", "the end on a refusal of the caller, where no call asks again", [lambda n: unapproved(n, True)]),
    ("a string starts a new pool", "a new pool for each string, beside the test that the string is unspent", [drawn_again]),
    ("silent for good", "silence for good, beside the test of gates and the seals", [behind]),
    ("seal at toss 1", "the seal at toss 1", [lambda n: piece_early(n, 0)]),
    ("seal at toss 2", "the seal at toss 2", [lambda n: piece_early(n, 1)]),
    ("seal in the program", "the seal in the program", [sum_side]),
    ("test of gates, seal at Answer", "the seal at Answer, on a branch past a dropped test of gates, beside the masks toward the good party", [branch]),
]


def memory_and_log(n):
    r = Log_(n, LONE, until="upload")
    q, was, views = clone(r.p[0]), n.logs[0].save(), []
    for other in range(5):
        n.logs[0].restore(was)
        views.append(project(r.p | {0: clone(q)}, r.log["upload"], other))
    return engine_key(r, views)


def cold(n):
    was = n.logs[0].save()
    n.after = lambda p: n.logs[0].restore(was)
    return then_lie(n, read_digits(n))


def cold_starts(n, fixed):
    was = n.logs[0].save()
    return again(n, lambda: n.logs[0].restore(was), fixed)


def by_silence(n):
    """Party 1 gets its log back after each failure. Party 0 is good and sound, so no reply opens, and the verdicts show by silence."""
    was = n.logs[1].save()
    return tries(n, 1, lambda p: n.logs[1].restore(was)) == true_digits(n, 1)


def disk_read(n, resume):
    """The adversary reads store and log of party 0 after Commit and runs the recorded requests on a process of its own. With no resume the log lacks the bytes, and it puts in a guess."""
    n.resume = resume
    r = ready(Log_, n, LONE)
    r.block(until="commit_")
    q, c = Logged(n, 0), n.logs[0].d["count"]
    q.log = copy.deepcopy(n.logs[0])
    if not resume:
        h = q.root(c, 1, r.req[0][0][1], FIXED)[1]
        for name, msg in r.req[0][1:]:
            h = H("chain", h, name, msg)
        q.put(open={c: (len(r.req[0]), h, 1, FIXED)})
    q.resume(c, r.req[0])
    return getattr(q, "nonce_", None) == r.p[0].nonce_


def alone(n):
    """The sealed form with one honest signer, which is copied: the cheaters form all gates."""
    r = ready(Seal_, n, LONE)
    q = clone(r.p[0])
    b = r.side(q, "check", {i: dict(group=0, claims=claims(r)[:1]) for i in r.S})[0]
    r.check(0, claims(r))
    return bool(b) and covers(r.sent("check"), b[-1], r.p[0], q)


def main():
    bad = []

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text))
        bad.extend([text] * (not ok))
    controls(check, TABLE, IDLE, [honest(k, S) for k in (Log_, Seal_) for S in ([0, 1, 2], PAIR, [0, 1, 2, 5])] + [honest(Log_, PAIR, "main"), honest(Seal_, PAIR, "main"), crash_midway], World)
    for text, play, want in (("1, memory and log restored at the one honest signer give the engine key from projections on one mask", memory_and_log, True),
                             ("1, and two answers on one nonce give the share", lambda n: answer_twice(n, restore=True), True),
                             ("1, sealed: a copy of the one honest signer shows a sum on shares", alone, True),
                             ("2, a cold restore of the log after each failure gives digits and the phase", cold, True),
                             ("2, sealed: the same restores give digits by silence", by_silence, True),
                             ("3, with resume, restores of the log alone give the engine key", lambda n: resumed(n, restore=True), True),
                             ("3, with resume, a read of the disk gives the nonce of an open run", lambda n: disk_read(n, True), True),
                             ("3, with no resume the same read does not give it", lambda n: disk_read(n, False), False),
                             ("3, with no resume and repeated bytes, restores of the log give the engine key", lambda n: cold_starts(n, True), True),
                             ("3, with no resume and good bytes they do not", lambda n: cold_starts(n, False), False)):
        check("under all rules, limit " + text, bool(play(World(1))) == want)
    pair = ["one request for a round", "seal at Score"]
    check("sealed: the party that is never copied steps at two nodes of one round, and a second score shows only with both [%s] dropped" % ", ".join(pair), [bool(two_nodes(World(1, d))) for d in ([], pair[:1], pair[1:], pair)] == [False] * 3 + [True])
    for text, play, drop, last in (("the copy that refused shows its score with no test of gates and no seal", behind, ["test of gates", "seal at Score"], "silent for good"),
                                   ("the branch gives the share with no test of gates, if the masks toward the good party are handed over", lambda n: branch(n, (0, 4)), ["test of gates"], "seal at Answer")):
        check("control of an idle row: %s, once [%s] is dropped too" % (text, last), play(World(1, drop + [last])) and not play(World(1, drop)))
    for kind, name, drops in ((Log_, "logged", ("take", "coins from the chain")), (Seal_, "sealed", ("seal at Score", "coins from the node", "gate names both ends"))):
        x = [schedule(kind, s, ()) for s in range(40)]
        check("%s: 40 random schedules under all rules end %d of 80 sessions with an answer and show %d values twice" % (name, sum(y[1] for y in x), sum(y[0] for y in x)), not any(y[0] for y in x) and any(y[1] for y in x))
        for d in drops:
            x = [schedule(kind, s, (d,))[0] for s in range(12)]
            check("%s: with no %s, %d of 12 schedules show a value twice" % (name, d, sum(y > 0 for y in x)), any(x))
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
