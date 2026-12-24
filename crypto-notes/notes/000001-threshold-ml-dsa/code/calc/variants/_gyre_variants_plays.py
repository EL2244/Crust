"""Parts of gyre_variants_inputs.py: moves on keys, levels, the hand-off and reuse (Tables A to D), in the small ring."""
from _gyre_variants_lead import *

DELTA = vals(99, "delta").reshape(9, 11)
def units(r): return np.eye(r.ny, dtype=np.int64)


def from_locks(K, b, got, levels={}):
    """Holder 0 and helper 0 are corrupt. If the tags of holder 0 do not fit, its locks give equations on the key."""
    if len(got) < b.k or not all([a.shown(b"m%d" % a.name[2]) for a in got]) or not all([a.three() for a in got]):
        return False
    r, A, m, run, rows, rhs = K.r, b.req["senders"], K.mem[party(K.com, 0)], b.p[0], [], []
    held = lambda x: x if x in K.com["levels"] else min(K.com["levels"])
    Ka = [m.told["K", held(levels.get(x, b.req["level"])), x] for x in A]
    nodes, own = (1,) + slots(b.k), vec(r, pack5(run.out[0, "E"]), run.out[0, "xi"], run.out[0, "x"])
    V = [(vec(r, a.Es, a.psi, a.low) - public(r, K.t, a.c)) % Q for a in got]
    for z, a in enumerate(got):
        D = [mix([w * lag(nodes, x + 1)[n] % Q for w, x in zip(lag(at(A), -z), A)], Ka) for n in range(len(nodes))]
        rhs.append(a.seeds[0] - seed(K.holder(0).recs[K.kid], a.d[3], 0, 11) + inner(m.own["K"], V[z]) - inner(D[0], own) - sum(inner(D[y + 1], V[y]) for y in range(b.k)))
        turn = lambda k, c, S: inner(k[:r.n], r.fwd(c)[0][:, None] * S % Q)
        rows.append(np.stack([turn(m.own["K"], a.c, S) - sum(turn(D[y + 1], got[y].c, S) for y in range(b.k)) for S in (sigma(r, K.rho, u) for u in units(r))], 1))
    return K.wins(solve(np.concatenate(rows), np.concatenate(rhs)))


def levels(net, held=(2, 3), lie=None, level=2, senders=None, unlike={}, **more):
    K = Key(net, M=6, levels=held, lie=lie and (party(dict(A="N" not in more, M=6), 0), lie), **more)
    if not K.ok:
        return False
    b = Batch(K)
    return from_locks(K, b, b.hand(level=level, senders=senders, unlike={x: dict(level=v) for x, v in unlike.items()}), unlike)


def cancel(K):
    """Holder 0 shifts its point for helper 2 at one level, and the coordinator shifts the padded point of holder 3 the other way."""
    K.mem[0].told["K", 2, 2] = (K.mem[0].told["K", 2, 2] + DELTA) % Q
    for i, t in ((0, 1), (3, -1)):
        K.dealt[i][2]["K", 2] = (K.dealt[i][2]["K", 2] + t * DELTA) % Q


def honest_key(net, how):
    """The lock key of holder 2, from the points of helper 0 at two levels, and with the pads from two told points."""
    K = Key(net, M=6, levels=(2, 3))
    w = lambda x, j: (lambda v: (sum(v[:x]) % Q, v[x]))(lag(slots(x) + (4,), j + 1))
    p2, p3 = (K.mem[0].pt["K", 2, x].ravel() for x in (2, 3))
    if how == "stream":
        A, y = np.array([w(2, 0), w(3, 0)]), [p2, p3]
    else:
        (a, b), (c, d), (e, f), (g, h) = w(2, 0), w(3, 0), w(2, 4), w(3, 4)
        A, y = np.array([[a, b, 0], [c, 0, d], [e - g, f, -h]]), [p2, p3, (K.dealt[2][4]["K", 2] - K.dealt[2][4]["K", 3]).ravel()]
    first_row = solve(A.T, np.eye(len(A), dtype=np.int64)[0])
    return bool((mix(first_row, np.array(y) % Q) == K.mem[2].own["K"].ravel()).all())


def same_name(net):
    """The pads of degree h and of the level 2 at h = 2. Helpers 0 and 5 are corrupt, and holder 2 draws the points of helpers 3 and 4 from streams."""
    K = Key(net, M=8, h=2, levels=(2,), bad=(0, 5))
    def row(kind, j):
        n = max(kind, 1)
        w = lag(slots(n) + (4, 5), j + 1)
        return np.array([sum(w[:n]) % Q] + [0, 0] * (kind > 0) + w[n:] + [0, 0] * (kind == 0))
    A = np.array([row(x, j) for j in (0, 5) for x in (0, 2)] + [row(0, 1) - row(2, 1)])
    y = [K.mem[j].pt["K", 2, x].ravel() for j in (0, 5) for x in (0, 2)] + [(K.dealt[2][1]["K", 0] - K.dealt[2][1]["K", 2]).ravel() % Q]
    return bool((mix(solve(A.T, np.eye(5, dtype=np.int64)[0]), y) == K.mem[2].own["K"].ravel()).all())


def report(net):
    K = Key(net, "band")
    return K.ok and User(net, K.com | dict(row=ROWS[1])).accept(reports=[{x: K.mem[j].rec[x] for x in SHAPE} for j in (1, 2)])


def twice(net, how):
    """One group is handed off under two labels."""
    K = Key(net, N=3, T=2, bad=(0, 5))
    b = Batch(K)
    a = first(b.hand())
    if how == "restart":
        K.host[:5] = [x.restart() for x in K.host[:5]]
    return pair(K, a, first(b.hand((0, 2)), b"second"))


def streams(net, how):
    K = Key(net, bad=())
    r, got = K.r, Batch(K, 2).hand(groups=(0, 1))
    a, b = first(got[:2]), first(got[2:], b"second")
    if how == "group":
        return K.wins(r.over((a.psi - b.psi - a.mine["xi"] + b.mine["xi"]) * I8 % Q, (a.c - b.c) % Q))
    A = np.stack([8 * r.by(a.c, u) - 16 * r.by(a.c, r.times(K.rho, u))[:r.ny] for u in units(r)], 1)
    return K.wins(solve(A, a.psi - a.low[:r.ny] - a.mine["xi"] + a.mine["x"][:r.ny] - 16 * r.by(a.c, K.t)[:r.ny]))


def over_q(net):
    """The last element of E plus q, which fits 23 bits: other digits for the signers."""
    a = Batch(Key(net, "short")).hand()[0]
    return a.one() and a.two(a.E + Q * (np.arange(4) == 3)) and a.three() and a.opened() and bool((a.w1 != (-a.D - digits(a.r, a.E)) % 16).any())


def stalls(net):
    """An honest run at two slots with the fewest senders. True if no attempt signs."""
    K = Key(net, "band", M=7, bad=())
    return not any(a.sign(MSG) for a in Batch(K, 2).hand(groups=(0, 1), senders=range(5)))


def freed(a): return a.ask("close") is None and None not in a.last.values() and a.frees()
def enter(K, *donors, n=1, msg=b"second", group=0, slot=0, **more): return first(Batch(K, n, donors, **more).hand(groups=(group,)), msg, slot)


def leak(K, b, z):
    """With all slots told as void, D shows (xi - l)/8 of the kept values in slot z."""
    r = K.r
    return (solve(r.times(K.rho, units(r)).T[:r.ny], (b.told[1][z][:r.ny] * inv(16) - G2) % Q) + Y0) % Q if len(b.told) > 1 else None


def cut(K, a, U): return bool(a) and U is not None and K.wins(K.r.over(fips.centre(a.psi - 8 * U) // 8 % Q, a.c % Q))


def reuse(net, how):
    """A nonce whose psi has opened, or opens later, enters another attempt."""
    K = Key(net, "reuse", **(dict(N=3, T=2, bad=(0, 5)) if how == "restart" else {}))
    net.void = {(0, 0)} if how == "void" else ()
    b = Batch(K, 2)
    net.void, got, all_ = (), {a.name[1:]: a for a in b.hand(groups=(0, 1) if how != "listed" else (0,))}, np.ones((1, 2), np.int64)
    if how == "void":
        x = got[0, 1]
        v = {0: dict(vouch={j: K.host[0].vouch(K.rec, 0, j, x.name[0], 0, 0) for j in range(5)})}
        return x.frees((b.rid, 0, 0), vouches=v)
    a, side, other = got[0, 0], got[0, 1], got.get((1, 0))
    d = (0, 0, a.mark)
    if how in ("moves", "distinct", "new", "failed", "restart", "zero", "two", "weight", "kept", "unlike"):
        side.shown() if how in ("kept", "unlike") else freed(side)
        freed(a), freed(other)
        if how in ("zero", "two"):
            c = Batch(K, 1, [d] + [(0, 0, other.mark)] * (how == "two"))
            xi, l = (read([x.out[0, y] for x in c.p], range(5), 0) for y in ("xi", "l")) if c.ok else (0, 0)
            return c.ok and bool((xi % 8 != l).any())
        if how in ("distinct", "weight"):
            c = Batch(K, 2, [d, (1, 0, a.mark) if how == "distinct" else (1, 1, side.mark)]).hand(groups=(0, 1))
            return pair(K, first(c[:2]), first(c[2:], b"second"))
        if how == "kept":
            return pair(K, side, enter(K, d, slot=1))
        if how == "failed":
            U = leak(K, Batch(K, 1, [d], all_), 0)
            return cut(K, enter(K, d), U)
        if how == "unlike":      # helpers 3 and 4 are told of no donor
            c = Batch(K, 1, [d], all_, {3: dict(donors=[]), 4: dict(donors=[])})
            w = [[sum(lag(at(range(5)), -z)[j] * lag(slots(2), j + 1)[0] % Q * lag((1, 0, -1), j + 1)[n] for j in (0, 1, 2)) % Q for n in range(3)] for z in (0, 1)]
            own = (b.p[0].out[0, "xi"] - b.p[0].out[0, "l"]) * I8 % Q
            y = [(leak(K, c, z) - w[z][0] * own) % Q for z in (0, 1)]
            return cut(K, side, mix(solve(np.array([x[1:] for x in w]).T, np.array([0, 1])), y))
        x = enter(K, d, msg=MSG)
        if how == "restart":
            K.host[:5] = [y.restart() for y in K.host[:5]]
        return pair(K, x, enter(K, (0, 0, x.mark) if how == "new" else d))
    a.shown()
    mine = lambda req, lab: {0: dict(vouch={j: K.host[0].vouch(K.rec, 0, j, lab, 0, 0) for j in range(5)})}
    if how == "slot":
        return freed(side) and pair(K, a, enter(K, (0, 0, side.mark)))
    if how == "sent":
        freed(a)
    if how == "few":
        a.frees(vouches=mine(a.req, a.name[0]))
    if how in ("short", "repeat"):
        req = a.req | dict(S=[0] if how == "short" else [0, 0])
        a.frees(req=req, vouches=mine(req, label(K.host[0], K.rec, b.rid, req, b.shown)))
    if how in ("group", "lane", "label", "listed"):
        x = dict(group=other, lane=side).get(how) or (Batch(K).hand() if how == "label" else b.hand(groups=(1,)))[0]
        x.ask("close")
        a.frees(req=x.req, vouches=x.last, **(dict(rid=x.b.rid) if how == "label" else {}))
    return pair(K, a, enter(K, d))


def alone(net):
    """An honest entry. True if it does not run, since the process that holds the marks joins no later batch."""
    K = Key(net, "reuse", bad=())
    a = Batch(K).hand()[0]
    return freed(a) and not enter(K, (0, 0, a.mark))


def foreign(net):
    """The helpers also serve a second key, whose holders are all corrupt and know its nonces."""
    K = Key(net, "reuse", N=3, T=2, bad=(0, 5))
    Z = Key(net, "reuse", N=2, T=2, bad=(0, 5, 6), hosts=K.host[:5])
    x = Batch(Z).hand()[0]
    xi = (x.mine["xi"] + sum(Z.holder(j).att[x.name]["xi"] for j in x.S)) % Q
    a = freed(x) and enter(K, (0, 0, x.mark))
    return bool(a) and K.wins(K.r.over((a.psi - xi) * I8 % Q, a.c % Q))


def skipped(net):
    """Round 3 is asked with psi unsent. The lock of a corrupt signer shows psi, the signers close, and the nonce enters again."""
    K = Key(net, "reuse")
    a, r, mid = Batch(K).hand()[0], K.r, np.full(8, Q // 2)
    if not (a.one() and a.two() and a.three(psi=mid)):
        return False
    rec, zero = K.host[0].recs[K.kid], np.zeros
    A = np.stack([inner(rec["Kown"], vec(r, zero(4, np.int64), u, zero(16, np.int64))) for u in units(r)], 1)
    gap = solve(A, a.seeds[0] - seed(rec, a.d[4], 0, 11))
    a.psi = (mid + gap) % Q
    return freed(a) and pair(K, a, enter(K, (0, 0, a.mark)))


def half_twice(net):
    """The second half of round 2 is asked twice: on the true psi', and then on one that fails, so that the signers close."""
    K = Key(net, "reuse")
    a = Batch(K).hand()[0]
    psi = a.shown() and a.psi
    a.half(0 * a.low)
    v = {0: K.host[0].close(name=a.name), 1: a.last[1]}
    a.psi = psi
    return a.frees(vouches=v) and pair(K, a, enter(K, (0, 0, a.mark)))


def two_twice(net):
    """No corrupt party. Round 2 is asked on two values of E, and the two psi' differ by a known multiple of s2."""
    K = Key(net, "reuse", bad=())
    a, r = Batch(K).hand()[0], K.r
    if not (a.one() and a.two()):
        return False
    low, c = a.low, a.c
    return a.two(a.E ^ (np.arange(4) == 0)) and K.wins(solve(r.times(K.rho, units(r)).T, (K.t - r.over((low - a.low) * inv(16) % Q, (a.c - c) % Q)) % Q))


def early_close(net):
    """No corrupt party. Under band opening the signers close after round 1, and the nonce enters again. Where x0 = 16(Ay + v0) lies near 0, w1 and the public o of the entries fix it,
    and the mask on the band then shows one place of c s2. The ring has ten rows, so that such places come sooner."""
    net.ring = r = type(SMALL)(SMALL.n, 10, 1, SMALL.tau, SMALL.omega)
    K = Key(net, "band", M=3, k=1, bad=())
    rows, rhs, live, park = [], [], [], []
    for _ in range(1500):
        late = len(park) > r.ny or rows or any(len(x["w"]) > 2 for x in live)
        live, park = live + park * bool(late), park * (not late)
        if late and not live:
            break
        n = len(live) if late else 48
        got = Batch(K, n, [(g, 0, x["a"].mark) for g, x in enumerate(live)]).hand(groups=range(n))
        live, keep = live + [dict(w=[], o=[]) for _ in got[len(live):]], []
        for x, a in zip(live, got):
            a.one(), x.update(a=a), x["w"].append((-a.D - digits(r, a.E)) % 16), x["o"].append(offset(a.D))
            w, o = np.array(x["w"]), np.array(x["o"])
            js = np.flatnonzero((w != w[0]).any(0))
            for j in js[:late and 1]:      # w1 is -x0 if x0 + u >= o, and else -x0 - 1
                v = next(p for p in set(w[:, j]) if (p - 1) % 16 in set(w[:, j]))
                fit = [y for y in range(o[w[:, j] == v, j].max() - 15, o[w[:, j] != v, j].min()) if (y + v) % 16 == 0]
                if len(fit) == 1 and a.two() and a.three() and a.on[r.ny + j]:
                    d = int(fips.centre((a.low[j] - a.nu[a.on[:r.ny + j].sum()]) % Q)) - fit[0]      # u - 16 (c s2)_j
                    rows.append([r.by(a.c, r.times(K.rho, u))[j] for u in units(r)]), rhs.append(r.by(a.c, K.t)[j] - (d % 16 - d) // 16)
            if a.psi is None and (len(js) or len(w) < 2):
                if not freed(a):
                    return False
                (park if len(js) and not late else keep).append(x)
        if not got:
            return False
        live = keep
        for h in K.host:      # frees memory only; the play also wins if the batches of live marks stay
            h.marks, h.runs, h.att = {x["a"].mark: h.marks[x["a"].mark] for x in live + park}, {}, {}
        net.box, net.logs = {k: v for k, v in net.box.items() if k[0] == "key"}, {}
    return len(rows) >= r.ny and K.wins(solve(np.array(rows), np.array(rhs)))


def band_reuse(net):
    """Under band opening the first attempt shows psi on its band, and the signature on the same nonce shows it in full."""
    K = Key(net, "band")
    r, rows, rhs = K.r, [], []
    for _ in range(6):
        old = [a for a in Batch(K, 6).hand(groups=range(6)) if a.shown() and a.three() and a.on[:r.ny].any() and freed(a)]
        new = Batch(K, len(old), [(g, a.name[2], a.mark) for g, a in enumerate(old)]).hand(groups=range(len(old))) if old else []
        for a, x in zip(old, [x for x in new if x.name[2] == old[x.name[1]].name[2]]):
            if x.sign(b"second"):
                I = a.on[:r.ny]
                rows += list(np.stack([8 * r.by((a.c - x.c) % Q, u) for u in units(r)], 1)[I])
                rhs += list(a.psi[I] - a.nu[:I.sum()] - (x.psi - x.m)[I])
    return len(rows) >= r.ny and K.wins(solve(np.array(rows), np.array(rhs)))
