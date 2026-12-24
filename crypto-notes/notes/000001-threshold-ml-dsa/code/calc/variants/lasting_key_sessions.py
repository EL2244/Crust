"""Gyre's engine on every block, and clients (specs/group-key.md, section 4, Table H and the rows on clients in Table A).

Run:  python3 lasting_key_sessions.py   (about five minutes)

The engine is ideal: a dealing has its degree, one that f + 1 honest members took reaches each member, and the verdict of an attempt is a shared value that no cheater moves.
The log is the adversary's, but for the rows on votes, on two sessions and on a final record, the plays aimed, back, halved and shifted, and six honest runs, which take a true chain. A response on a value that is not the key shows this value.
"""
from _lasting_key_sessions import *


def good(ms): return [m for m in ms if not m.corrupt]
def bad(ms): return [m for m in ms if m.corrupt]


class Scene:
    """Listed committees with f cheaters each, at the places 2, 3, and so on or at those in cheat, final blocks, and an output from an ideal past."""

    def __init__(w, net, N, count=3, past=True, revealed=0, sizes=None, true=False, cheat=None):
        w.net, w.count, w.true = net, 0, true
        w.K = [machines(net, n, cheat or set(range(2, 2 + (n - 1) // 3)), Proc, "abcd"[i]) for i, n in enumerate(sizes or [N] * count)]
        w.all, w.blocks = [m for K in w.K for m in K], [block(None, 0)]
        for h in range(1, 5):
            w.blocks.append(block(digest(w.blocks[-1]), h))
        for m in w.all:
            m.list, m.final = [committee(K) for K in w.K], {digest(b): b for b in w.blocks}
        if past:
            s, rho = vec([net.secret(1)[0], net.stream(net.rng.bytes(32), 1)[0], 0, 0]), net.rng.bytes(32)
            net.key, w.s = s[0], s
            w.out = w.lay(s, rho, net.show(s[0] * matrix(rho) + s[1]), w.K[0], w.K[1], [w.K[1].index(m) + 1 for m in good(w.K[1])[:revealed]])
            w.cert = w.sign(w.K[0], w.out)

    def lay(w, s, rho, t, maker, holders, revealed=()):
        n, sid = w.net, w.net.rng.bytes(32)
        coef = [s] + [n.stream(n.rng.bytes(32), 4) * [1, 1, 0, 0] for _ in range(quorum(holders) - 1)]
        vals = [vec(list(value(coef, j)) + list(n.stream(n.rng.bytes(32), 1))) for j in range(1, len(holders) + 1)]
        each = [("open", v) if j in revealed else ("box", b"n", v + pad(n, m.seed, sid, j, b"n")) for j, (m, v) in enumerate(zip(holders, vals), 1)]
        return n.show(dict(sid=sid, maker=committee(maker), holders=committee(holders), rho=rho, t=t, coms=[n.com(v) for v in vals], each=each))

    def sign(w, ms, out): return [(m.vk, m.sign("output", H("output", out))) for m in ms]

    def record(w, kind, ms, out=None, new=None, K=None):
        w.count += 1
        K = K or committee(ms)
        return dict(kind=kind, number=w.count, first=0, out=out and H("output", out), new=new and committee(new), lives=tuple(next((m.life for m in ms if m.vk == vk), None) for vk in K))

    def enter(w, kind, x, **more):
        """A record enters a final block: on a false log always, and on a true chain on T votes, where the first committee votes."""
        A = w.K[0]
        ok = not w.true or faults(A) + sum(bool(m.vote(rec=x) if kind == "session" else m.vote_output(out=x, **more)) for m in good(A)) >= quorum(A)
        w.net.taken += [(kind, x)] * ok
        return ok

    def shows(w): return w.net.falls()


class Run:
    """One session as a set of processes sees it."""

    def __init__(r, w, rec, ms, out=None, cert=(), K=None, **more):
        r.w, r.rec, r.sid, r.out = w, rec, sid_of(w.net, rec), out
        r.K = K or more.get("committee") or (out["holders"] if out else committee(w.K[0]))
        r.said, r.entered = {}, w.enter("session", rec)
        got = {m: m.join(rec=rec, out=out, cert=list(cert), **more) for m in ms}
        r.ms = [m for m, x in got.items() if x]
        r.proofs, r.heads = ({place(r.K, m.vk): got[m][k] for m in r.ms if m.vk in r.K} for k in ("proof", "header"))

    def each(r, act, ms=None, **msg):
        got = {place(r.K, m.vk): getattr(m, act)(sid=r.sid, **msg) for m in ms or r.ms}
        return {j: v for j, v in got.items() if v is not None}

    def echoes(r, kind, index, body, ms=None): return [e for m in ms or r.ms if (e := m.echo(sid=r.sid, kind=kind, index=index, body=body))]
    def agree(r, kind, index, body, ms=None, more=()): return r.each("hold", ms, kind=kind, index=index, body=body, echoes=r.echoes(kind, index, body, ms) + list(more))
    def hand(r, i, header, ms=None): return [x for m in ms or r.ms if (x := m.take(sid=r.sid, dealer=i, header=header))]

    def body(r, dealers=None, failed=()):
        D = list(dealers or sorted(r.proofs))
        r.said |= {i: r.hand(i, r.heads[i]) for i in D if i in r.heads and i not in r.said}
        return dict(dealers=D, headers={i: r.heads.get(i) for i in D}, said={i: r.said.get(i, []) for i in D}, proofs=r.proofs, failed=list(failed))

    def ready(r, dealers=None, failed=(), ms=None, **more):
        """The record of dealings is held and the audit runs. It gives the findings."""
        r.agree("deal", 1, r.body(dealers, failed), ms)
        return r.each("audit", ms, points=r.each("spare", ms, points=r.each("coin", ms)), **more)

    def attempt(r, ms=None, last=4, **more):
        pts = {}
        for stage in range(last + 1):
            pts = r.each("attempt", ms, stage=stage, points=pts, **more)
            if not pts or "rejected" in [v for v in pts.values() if isinstance(v, str)]:
                return False
        return pts

    def signs(r, index=1, b=None, ms=None):
        r.agree("text", index, b or r.w.blocks[index], ms)
        return any(r.attempt(ms) for _ in range(TRIES))

    def acks(r, new, skip=(), body=None, ms=None, rec=None):
        gives = r.each("give", ms, **(dict(body=body) if body else {}))
        got = [x.acknowledge(rec=rec or r.rec, out=r.out, points={i: g[j] for i, g in gives.items()}, committee=r.K) for j, x in enumerate(new, 1) if j not in skip]
        return [a for a in got if a]

    def ends(r, acks, **more):
        """The record of acknowledgements is held, and members sign an output. It gives the output and its signatures."""
        r.agree("acks", 1, acks)
        done = r.each("finish", points=r.each("reveal", **more))
        outs = [v for j, v in done.items() if r.K[j - 1] not in r.w.net.spies]
        return outs and (outs[0]["out"], [(r.K[j - 1], v["sig"]) for j, v in done.items()])

    def key(r):
        m = next(m for m in good(r.ms) if ("deal", 1) in m.mem[r.sid]["held"])
        return m.values(m.mem[r.sid], m.mem[r.sid]["held"]["deal", 1], 0)["s"]


def absent(ms, count, start=0): return [ms.index(m) + 1 for m in good(ms)[start:start + count]]


def make(w, ms=None, watch=True, new=None, kind="make", **more):
    """The first session of key generation, or one of another kind with no output. It gives the output with no key, its signatures and the values."""
    ms = ms or w.K[0]
    new = new or ms
    for _ in range(20):      # a key that fails its test gives no output
        r = Run(w, w.record(kind, ms, new=new), ms, **more)
        r.ready()
        if not any(("deal", 1) in m.mem[r.sid]["held"] for m in good(r.ms)) or len(acks := r.acks(new, absent(new, faults(new)))) < quorum(new):
            return None
        if done := r.ends(acks):
            if watch:
                w.net.key = r.key()[0]
                w.net.watch(w.net.key)
            return done + (r.key(), r.rec)


def move(w, old, new, out, cert, skip=(), rule=None, kind="move", **more):
    w.net.target = committee(rule or new)
    r = Run(w, w.record(kind, old, out, new), old, out, cert, **more)
    r.ready()
    return r.ends(r.acks(new, skip))


def signing(w, ms, out, cert, dealers=None, failed=(), **more):
    r = Run(w, w.record("sign", ms, out, K=more.get("committee") or out["holders"]), ms, out, cert, **more)
    r.found = r.ready(dealers, failed)
    return r


def proofs(r):
    """The findings of an audit, as proofs of failure."""
    named = {vk for got in r.found.values() for vk, _ in got}
    return [(vk, r.K, r.sid, [(r.K[j - 1], sig) for j, got in r.found.items() for x, sig in got if x == vk]) for vk in sorted(named)]


def holders(w, ms, out, cert):
    """The number of honest processes that can load a share."""
    return len(good(Run(w, w.record("sign", ms, out), ms, out, cert).ms))


def honest(N, lie):
    """Key generation, two moves with f revealed shares each, a copied process, signatures and a client."""
    def run(net):
        w = Scene(net, N, past=False, true=True)
        A, B, C = w.K
        blank, cert = make(w)[:2]
        on = [w.enter("output", blank, cert=cert)]
        out, cert = move(w, A, A, blank, cert, absent(A, faults(A), 1))
        on.append(w.enter("output", out, cert=cert))
        reader = Client(net, "client")
        reader.list = A[0].list
        took = reader.take(out=out, cert=cert)
        for old, new in ((A, B), (B, C)):
            out, cert = move(w, old, new, out, cert, absent(new, faults(new)))
            on.append(w.enter("output", out, cert=cert))
        for c in bad(C):
            c.lie = lie
        twin = good(C)[0].copy()
        r = signing(w, C + [twin], out, cert)
        if lie:
            on.append("shift" in lie or all(m.mem[r.sid]["ready"] for m in r.ms)), r.signs(1)      # makers are formed among dealers that passed
            r = signing(w, good(C) + [twin], out, cert, absent(C, N), proofs(r))      # revealed shares load, beside silent cheaters
        r.each("product")
        done = [i for i in (1, 2) if r.signs(i)]
        on += [m.erase(sid=r.sid, b=w.blocks[KEEP]) for m in good(r.ms)]
        return all(on) and took and twin not in r.ms and done and reader.check(header=w.blocks[1], older=w.blocks[:1]) and not (net.bad or w.shows())
    return run


def halves(ms):
    """The cheaters with f + 1 honest processes, and the other f honest ones."""
    return bad(ms) + good(ms)[:faults(ms) + 1], good(ms)[faults(ms) + 1:]


def rival(w, ms, height=1):
    """A second block at this height, which the nodes of ms hold as final."""
    b = block(w.blocks[height]["parent"], height, record="rival")
    [m.final.update({digest(b): b}) for m in ms]
    return b


def strangers(net, N): return machines(net, N, range(1, N + 1), Proc, "z")


def joined(r, r2):
    r.ms, r.proofs, r.heads = r.ms + r2.ms, r2.proofs | r.proofs, r2.heads | r.heads
    return r


def split(net, N, how):
    """A false log shows two blocks at one height, and one nonce meets both."""
    w = Scene(net, N)
    B = w.K[1]
    (X, Y), b2 = halves(B), rival(w, B)
    x, twin = good(X)[0], good(X)[0].copy()
    more = signing(w, B, w.out, w.cert).echoes("text", 1, b2) if how == "session" else []
    rec = w.record("sign", B, w.out)
    if how == "lives":
        r = Run(w, rec, X, w.out, w.cert)
        other = Run(w, rec | dict(lives=tuple(twin.life if l == x.life else l for l in rec["lives"])), Y + [twin], w.out, w.cert)
        r.ready(), other.agree("deal", 1, r.body(), None, r.echoes("deal", 1, r.body(), bad(B)))
        side = [m for m in other.ms if m in Y] + bad(B) + [twin]
        r.each("audit", side, points=r.each("spare", side, points=r.each("coin", side)))
    else:
        r = Run(w, rec, B, w.out, w.cert)
        r.ready()
    r.agree("text", 1, w.blocks[1], X)
    pts = r.each("attempt", X, stage=0, points={})
    r.each("attempt", X, stage=1, points=pts)
    p = dict(again=x, rejoin=x, erased=x, copy=twin, lives=twin).get(how)
    if how == "erased" and not x.erase(sid=r.sid, b=w.blocks[KEEP]):      # the node of one process is ahead
        return False
    if how in ("rejoin", "erased", "copy"):
        p.join(rec=rec, out=w.out, cert=w.cert)
    more += r.echoes("text", 1, b2, [p]) if p else r.echoes("text", 1, b2, bad(B)) * (how == "repeat")
    r.agree("text", 1, b2, Y + bad(B), more)
    r.each("attempt", Y, stage=1, points=pts | r.each("attempt", Y, stage=0, points={}))
    return w.shows()


def steered(net, N, how):
    """Requests name the attempt and the message, hand over the points of another step, skip or repeat a stage on true points, or draw a rejected response."""
    w = Scene(net, N)
    B = w.K[1]
    r = signing(w, B, w.out, w.cert)
    [r.agree("text", i, w.blocks[i]) for i in (1, 2)]
    pts = r.each("attempt", stage=0, points={})
    if how == "named":
        [r.each("attempt", S, stage=1, points=pts, k=0, index=i) for S, i in zip(halves(B), (1, 2))]
    if how == "renamed":
        [r.each("attempt", S, stage=1, points=x) for S, x in zip(halves(B), (pts, r.each("coin")))]
    for _ in range(dict(named=0, renamed=0).get(how, 5)):
        if how == "skip":      # f honest members get no request for stage 1
            v = r.each("attempt", halves(B)[0], stage=1, points=pts)
            r.each("attempt", stage=3, points=r.each("attempt", stage=2, points=v))
        elif how == "repeat":      # each stage is asked again, at once and after the next one
            got = [pts]
            for stage in (1, 2, 3):
                got.append(r.each("attempt", stage=stage, points=got[-1]))
                [r.each("attempt", stage=x, points=got[x - 1]) for x in range(stage, 0, -1)]
        r = signing(w, B, w.out, w.cert)
        [r.signs(i) for i in (1, 2)] if how == "rejected" else r.agree("text", 1, w.blocks[1])
        pts = r.each("attempt", stage=0, points={})
    return bool(net.bad) or w.shows()


def unapproved(net, N, how):
    """A block that no honest node holds, a final block at another index, or a held block at a process whose node lacks it."""
    w = Scene(net, N)
    B = w.K[1]
    r, b = signing(w, B, w.out, w.cert), rival(w, halves(B)[0] if how == "own" else [])
    r.signs(1, w.blocks[3] if how == "height" else b)
    return w.shows() or how == "none" and H((w.out["rho"], w.out["t"]), message(b)) in net.signed


def planted(net, N, how):
    """A copy of an output under another matrix. Honest members sign under it."""
    w = Scene(net, N)
    (A, B, C), Z = w.K, strangers(net, N)
    false = w.out | dict(rho=b"other") | (dict(maker=committee(Z)) if how == "list" else {})
    cert = dict(none=[], hash=w.cert, repeat=w.sign(bad(A), false) * 2, lists=w.sign(bad(A) + bad(C), false), list=w.sign(Z, false)).get(how)
    if how == "result":
        r = Run(w, w.record("move", B, w.out, C), B, w.out, w.cert)
        r.ready()
        false, B = r.ends(r.acks(C))[0] | dict(rho=b"other"), C
        cert = [(r.K[j - 1], v["sig"]) for j, v in r.each("finish", points={}, other=false).items()]
    for _ in range(2):
        r = Run(w, w.record("sign", B, w.out if how == "hash" else false), B, false, cert)
        r.ready(), r.signs()
    return w.shows()


def unlike(net, N, what):
    """Two groups of members read two lists of newcomers, or two true outputs, under one name."""
    w = Scene(net, N)
    (A, B, C), f = w.K, (N - 1) // 3
    X, Y = halves(B)
    if what == "new":
        D = machines(net, N, range(N - f + 1, N + 1), Proc, "d")
        [m.list.append(committee(D)) for m in w.all]
        rec = w.record("move", B, w.out, C)
        r = joined(Run(w, rec, X, w.out, w.cert), Run(w, rec | dict(new=committee(D)), Y, w.out, w.cert))
        r.ready(sorted(place(r.K, m.vk) for m in X))
        r.ends(r.acks(C, absent(C, f)))
        return w.shows()
    (out, cert), (out2, cert2) = (move(w, B, B, w.out, w.cert, absent(B, f, i)) for i in (0, 1))
    rec = w.record("sign", B, out)
    r = joined(Run(w, rec, X, out, cert), Run(w, rec | dict(out=H("output", out2)), Y, out2, cert2))
    r.ready(sorted(place(r.K, m.vk) for m in X)), r.signs()
    return w.shows()


def summed(net, N, how):
    """Shares are summed under another listed order, among too few dealers, or with a shift, beside f revealed shares."""
    w = Scene(net, N, revealed=(N - 1) // 3)
    B = w.K[1]
    turn = B[-1:] + B[:-1]
    [m.list.append(committee(turn)) for m in w.all]
    bad(B)[0].lie = dict(shift=1) if how == "shift" else {}
    few = sorted(B.index(m) + 1 for m in bad(B) + good(B)[-1:])
    any(signing(w, B, w.out, w.cert, few if how == "few" else None, **(dict(committee=committee(turn)) if how == "order" else {})).signs() for _ in range(3))
    return w.shows()


def known(net, N, how):
    """A nonce that sums pieces of cheaters only, or pieces that an audit opened."""
    w = Scene(net, N, sizes=[4, N, 4])
    (A, B, C), Z = w.K, strangers(net, 4)
    K, h, dealers = committee(B), B[0].vk, list(range(2, quorum(B) + 2))
    say = lambda ms: [(m.vk, m.sign("finding", b"s", h)) for m in ms]
    failed = dict(none=[(h, K, b"s", [])], lists=[(h, K, b"s", say(bad(A + B)))], list=[(h, committee(Z), b"s", say(Z))], repeat=[(h, K, b"s", say(bad(B)) * 2)]).get(how, [])
    if how in ("member", "deals", "twice", "asked"):
        S = C if how == "member" else B
        out = w.lay(w.s, w.out["rho"], w.out["t"], A, C) if how == "member" else w.out
        bad(S)[0].lie = {} if how == "asked" else dict(piece=1)
        r = Run(w, w.record("sign", S, out), S, out, w.sign(A, out))
        r.found = r.ready(**(dict(party=h) if how == "asked" else {}))
        failed, bad(S)[0].lie = proofs(r) * (2 if how == "twice" else 1), {}
        [m.restart() for m in S]      # new processes hold no finding of their own
        dealers = list(range(3, quorum(B) + 3)) if how == "twice" else dealers
    for _ in range(40 if how == "spare" else 4):
        r = signing(w, B, w.out, w.cert, [2, 2] + dealers if how == "again" else dealers, failed)
        r.agree("text", 1, w.blocks[1])
        if how == "spare" and bad(B)[0].mem[r.sid]["spare"]:      # the log starts sessions until the coin names the piece of the first attempt
            continue
        if r.attempt() or not r.found:
            break
    return w.shows()


def early(net, N, what):
    """Two groups act on two records that nobody holds."""
    w = Scene(net, N)
    (A, B, C), f = w.K, (N - 1) // 3
    X, Y = halves(B)
    r = Run(w, w.record("move", B, w.out, C), B, w.out, w.cert)
    D = [r.body(sorted(B.index(m) + 1 for m in bad(B) + good(B)[i:f + 1 + i])) for i in (0, 1)]
    if what == "coin":
        [r.each("coin", S, body=b) for S, b in zip((X, Y), D)]
        return net.knows(*(Y[0].values(Y[0].mem[r.sid], b, 0)["coin"] for b in D))
    if what == "give":
        acks = r.acks(C, absent(C, f), D[0], X)
        r.each("give", Y, body=D[1])
        r.ends(acks)
    else:
        r.ready()
        acks = r.acks(C)
        [r.each("reveal", S, body=[a for a in acks if a[0] not in absent(C, f, i)]) for S, i in ((X, 0), (Y, f))]
    return w.shows()


def shown(net, N, how):
    """More than f new shares show, or their polynomial has too few uniform values."""
    w = Scene(net, N)
    (A, B, C), f = w.K, (N - 1) // 3
    if how == "pads":
        [move(w, B, B, w.out, w.cert, absent(B, f, i)) for i in (0, f)]
    elif how == "strangers":
        move(w, B, strangers(net, N), w.out, w.cert)
    else:
        r = Run(w, w.record("move", B, w.out, C), B, w.out, w.cert)
        r.ready(list(range(1, 2 * f + 2)))
        r.ends(r.acks(C, absent(C, f + (how == "few"))), **(dict(places=absent(C, N)) if how == "asked" else {}))
    return w.shows()


def unread(net, N, how):
    """An output gets its signatures, and fewer than T' honest newcomers can load a share."""
    w = Scene(net, N)
    (A, B, C), f = w.K, (N - 1) // 3
    runs = [Run(w, w.record("move", B, w.out, C), B, w.out, w.cert) for _ in range(2)]
    [r.ready() for r in runs]
    (old, acks), r, j = (r.acks(C) for r in runs), runs[1], absent(C, 1)[0]
    if how == "points":
        gives = r.each("give")
        lied = {i: g[j] + (r.K[i - 1] in net.spies) for i, g in gives.items() if r.K[i - 1] in net.spies or i == 1}
        swap = C[j - 1].acknowledge(rec=r.rec, out=w.out, points=lied, need=f + 1)
    else:
        swap = old[j - 1] if how == "session" else (j, b"", vec([0] * 5), b"")
    if how == "twice":      # a second true acknowledgement of one place
        swap = r.acks(C)[j - 1]
    done = r.ends(acks + [swap] if how in ("append", "twice") else [swap if a[0] == j and swap else a for a in acks])
    return bool(done) and holders(w, C, *done) < quorum(C)


def crossed(net, N):
    """Two listed committees load two true outputs and reshare under one name. The acknowledgements of one run are shown to the other."""
    w = Scene(net, N)
    (A, B, C), f = w.K, (N - 1) // 3
    D = machines(net, N, range(N - f + 1, N + 1), Proc, "d")
    [m.list.append(committee(D)) for m in w.all]
    for m in D:
        m.list, m.final = list(B[0].list), dict(B[0].final)
    out, cert = move(w, B, D, w.out, w.cert)
    X, Y = B[:1] + B[N - f:], D[1:f + 2]      # f + 1 honest members of each, at places that differ
    rec = w.record("move", B, w.out, C) | dict(lives=tuple(b.life if b in X else d.life if d in Y else None for b, d in zip(B, D)))
    one, two = Run(w, rec, X + bad(B), w.out, w.cert), Run(w, rec | dict(out=H("output", out)), Y + bad(D), out, cert)
    one.ready(), two.ready()
    acks, _ = one.acks(C), two.acks(C)
    done = two.ends(acks)
    return bool(done) and holders(w, C, *done) < quorum(C)


def launch(net, N, how):
    """Key generation. On a true chain two keys open. On a false log two matrices open, a key of another committee opens, a bit shows, a key that fails its test is signed, or a session signs before the matrix is fixed."""
    w = Scene(net, N, past=False, true=how not in ("bit", "other", "again", "kind", "sign", "test"))
    A, B, C = w.K
    if how == "test":
        return any(not passes(make(w, None, False)[2]) for _ in range(8))
    if how == "bit":
        r = Run(w, w.record("make", A, new=A), A)
        r.ready(list(range(2, quorum(A) + 2)))
        net.watch(r.key()[0]), r.each("give")
        return w.shows()
    if how == "other":
        made = make(w, B, False, A, committee=committee(B))
        return bool(made) and bool(move(w, A, A, *made[:2])) and net.knows(made[2][2])
    if how in ("again", "kind"):
        blank, cert = make(w)[:2]
        for i in (0, 1):
            r = Run(w, w.record("make" if how == "kind" else "move", A, blank, A), A, blank, cert)
            r.ready(), r.ends(r.acks(A, absent(A, faults(A), i)))
        return w.shows()
    if how == "sign":
        blank, cert = make(w)[:2]
        any(signing(w, A, blank, cert, rho=b"chosen").signs() for _ in range(3))
        move(w, A, A, blank, cert)
        return w.shows()
    made = [make(w, None, False) for _ in range(1 if how in ("later", "unopened") else 2)]
    if how == "cut":
        return net.knows(*(x[2][2] for x in made))
    w.enter("output", made[0][0], cert=made[0][1])
    out, cert = move(w, A, A, *made[0][:2])
    w.enter("output", out, cert=cert)
    made += [make(w, None, False) for _ in range(2 - len(made))]
    if not made[1]:
        return False
    if how != "aside":
        w.enter("output", made[1][0], cert=made[1][1], rec=made[1][3])
    move(w, A, A, *made[1][:2])
    return net.knows(*(x[2][2] for x in made))


def newest(net, N, how):
    """On a true chain a leader proposes an older output again, or bytes that nobody signed. No session on the true output enters after it."""
    w = Scene(net, N, true=True)
    A, B, C = w.K
    net.taken.append(("output", w.out))
    done = [move(w, B, B, w.out, w.cert)]
    if how == "unsigned":
        w.enter("output", done[0][0] | dict(t=done[0][0]["t"] + 1), cert=w.sign(bad(B), done[0][0]))
    w.enter("output", done[0][0], cert=done[0][1])
    if how == "older":
        done.append(move(w, B, C, *done[0]))
        [w.enter("output", out, cert=cert) for out, cert in done[::-1]]
    return not holders(w, C if how == "older" else B, *done[-1])


def back(net, N, how):
    """On a true chain a leader moves the key back to the leavers, who then stop, by a resharing or by a record of another kind that names them. Or it moves the output with no key to another listed committee."""
    w = Scene(net, N, past=how != "blank", true=True)
    A, B, C = w.K
    if how == "blank":
        blank, cert = make(w)[:2]
        w.enter("output", blank, cert=cert)
        done = move(w, A, B, blank, cert) or move(w, A, A, blank, cert)
        return w.shows() or not w.enter("output", done[0], cert=done[1])
    net.taken.append(("output", w.out))
    if done := move(w, B, A, w.out, w.cert, absent(A, faults(A)), rule=C, kind="move" if how == "leavers" else how):
        w.enter("output", done[0], cert=done[1])
    return not holders(w, B, w.out, w.cert) and not move(w, B, C, w.out, w.cert)


def mixed(net, N, how):
    """Steps of two kinds in one session. A signing session gives to newcomers that it names, and the play works if the key shows.
    Or a resharing with absent newcomers sends its product, as an honest run: each member sends its point, T' holders load the output, and the key stays hidden."""
    w = Scene(net, N)
    A, B, C = w.K
    r = Run(w, w.record("move" if how == "product" else "sign", B, w.out, C), B, w.out, w.cert)
    r.ready()
    if how == "give":
        r.each("give"), [r.signs(i) for i in (1, 2, 3)]
        return w.shows()
    sent, done = r.each("product"), r.ends(r.acks(C, absent(C, faults(C))))
    return len(sent) == N and done and holders(w, C, *done) >= quorum(C) and not w.shows()


def keyless(w, done):
    """No later session gives a key: none on the output that entered, no new key generation, and none on the result of a resharing with no output."""
    A, B, C = w.K
    blank = make(w, None, False, kind="move")
    return not any([move(w, B, A, *done), move(w, A, A, *done), move(w, B, B, *done), make(w, None, False), make(w, B, False, committee=committee(B)), blank and move(w, A, A, *blank[:2])])


def aimed(net, N, kind):
    """On a true chain a leader proposes a first session of this kind with another listed committee as newcomers. Its output enters, and no later session gives a key."""
    w = Scene(net, N, past=False, true=True)
    A, B, C = w.K
    for _ in range(20):      # a key that fails its test gives no output
        r = Run(w, w.record(kind, A, new=B), A)
        r.ready()
        if not good(r.ms):
            return False
        if done := r.ends(r.acks(B)):
            break
    return w.enter("output", done[0], cert=done[1]) and keyless(w, done)


def halved(net, N):
    """Key generation on a true chain. A second listed committee has a cheater at place 1 and an honest party at place 2. f members join under it, and cheaters ask all members for coded copies.
    Cheaters go on only with points that their view gives. Among four parties too few goods can be counted without a place, and the copies that the cheaters need do not leave."""
    w = Scene(net, N, past=False, true=True)
    A, f = w.K[0], (N - 1) // 3
    second = committee(machines(net, 2, {1}, Proc, "y") + A[2:])
    [m.list.append(second) for m in w.all]
    X, Y = halves(A)
    for _ in range(20):      # a key that fails its test gives no output
        rec = w.record("make", A, new=A)
        r = joined(Run(w, rec, X), Run(w, rec, Y, committee=second))
        D = [place(r.K, m.vk) for m in bad(A) + good(X)[1:] + Y[:1]]
        both_list = lambda a, b: A[0] not in (a, b) and A[1] not in (a, b) or (a in X) == (b in X)      # a dealer and a receiver that list each other at their places
        r.said = {i: r.hand(i, r.heads[i], [m for m in r.ms if m.corrupt or both_list(A[i - 1], m)]) for i in D}
        [m.forward(sid=r.sid, header=r.heads[i], at=at) for m in good(r.ms) for i in D for at in (1, 2)]
        if not net.knows(*[x for i in D for c in bad(A) for v in net.at(r.heads[i], place(r.K, c.vk)).values() for x in v]):
            return False
        r.ms = X
        r.ready(D)
        if done := r.ends(r.acks(A)):
            break
    net.watch(r.key()[0])
    got = w.enter("output", done[0], cert=done[1]) and move(w, A, A, *done)
    return got and w.enter("output", got[0], cert=got[1]) and w.shows()


def shifted(net, N, kind, small=False):
    """On a true chain honest newcomers are told another listed committee. It holds the members in another order, and each point comes one place higher. There f honest members stay out, and the record lists the life of each other honest member again at the next place.
    With small it holds four parties, two of them members at their own places 3 and 4. Cheaters sit at the places 2 and 7 of seven, so the line through their two points meets the line through the points of 3 and 4 at place 1, where a cheater sends this value."""
    w = Scene(net, N, past=kind == "move", true=True, cheat={2, 7} if small else None)
    A, B, C = w.K
    old, new, out, cert = (B, C, w.out, w.cert) if kind == "move" else (A, A, None, ())
    told = committee(old[1:2] + machines(net, 1, (), Proc, "y") + old[2:4] if small else old[-1:] + old[:-1])
    [m.list.append(told) for m in w.all]
    net.taken += [("output", out)] * bool(out)
    net.target = committee(new)
    away = [] if small else good(old)[2::2]
    lives = tuple(old[i - 1].life if not small and (m.corrupt or m in away) and not old[i - 1].corrupt else m.life for i, m in enumerate(old))
    for _ in range(20):      # a key that fails its test gives no output
        r = Run(w, w.record(kind, old, out, new) | dict(lives=lives), [m for m in old if m not in away], out, cert)
        r.ready()
        g = r.each("give")
        false = lambda j: {1: read({2: g[2][j], 7: g[7][j]}, 1), 3: g[3][j], 4: g[4][j]} if small else {i + 1: v[j] for i, v in g.items() if i < N}
        ask = lambda x, j: dict(out=out, points={i: v[j] for i, v in g.items()}) if x.corrupt else dict(out=out and out | dict(holders=told, coms=out["coms"][:len(told)], each=out["each"][:len(told)]), committee=told, points=false(j))
        acks = [a for j, x in enumerate(new, 1) if (a := x.acknowledge(rec=r.rec, **ask(x, j)))]
        if len(acks) < quorum(new):
            return False
        if done := r.ends(acks):
            break
    return w.enter("output", done[0], cert=done[1]) and (holders(w, C, *done) < quorum(C) if out else keyless(w, done))


def lone(net, N, well=False):
    """One honest process holds a finding that no other holds. It gives True if three later sessions stall, first on a record with this dealer and then on one without.
    With well it is an honest run: all honest members end each audit, a block is signed, and the key stays hidden."""
    w = Scene(net, N)
    B = w.K[1]
    X, G, c = halves(B)[0], good(B), bad(B)[0]
    h, c.lie = good(X)[0], dict(piece=1)
    r = Run(w, w.record("sign", X, w.out, K=committee(B)), X, w.out, w.cert)
    r.agree("deal", 1, r.body())
    pts = r.each("spare", points=r.each("coin"))
    [m.audit(sid=r.sid, points=pts if m is h else {j: v for j, v in pts.items() if not B[j - 1].corrupt}) for m in good(X)]
    c.lie, ready, signed = {}, [], False
    for _ in range(3):
        r = Run(w, w.record("sign", B, w.out), B, w.out, w.cert)
        r.ready(None, ms=G), r.ready(absent(B, N), ms=G)
        ready += [m.mem[r.sid].get("ready") for m in G]
        signed = signed or well and r.signs(1, ms=G)
    return [m for m in G if m.mem.get("found")] == [h] and (all(ready) and signed and not (net.bad or w.shows()) if well else not any(ready))


def moved(n, N, wrap=False, attempts=28):
    """A computation on forms, beside the runs. The pieces of a dealer go in order to its attempts, and one cheater fails its audit. Without "move once", x less the pieces opens at the record and again after the audit.
    Without "piece once", the count of pieces starts again at each opening, or with wrap after each round of makers."""
    f = (N - 1) // 3
    D, C, m = list(range(1, 2 * f + 2)), list(range(2, f + 2)), max(3, f + 1)
    s, x, p = n.secret(1)[0], n.stream(b"x", attempts), {i: n.stream(b"p%d" % i, 2 * attempts) for i in D}
    n.tell(*[b"p%d" % i for i in C])
    nxt = dict.fromkeys(D, 0)
    for E in [D] * (not n.on("move once")) + [[i for i in D if i != C[0]]]:
        for k in range(attempts):
            if not n.on("piece once") and k % (len(E) if wrap else attempts) == 0:
                nxt = dict.fromkeys(D, 0)
            makers = [E[(k + j) % len(E)] for j in range(m)]
            n.show(x[k] - sum(p[i][nxt[i]] for i in makers))
            nxt.update({i: nxt[i] + 1 for i in makers})
    n.show([x[k] + s * number("c", k) for k in range(attempts)])      # responses
    return n.falls()


def headers(net, N, how):
    """A cheater gives two headers to two groups, a record names a dealing that reached nobody, or a dealing reached f + 1 honest members only.
    The last is also an honest run ("well"): all honest members end the audit, a block is signed, and the key stays hidden."""
    w = Scene(net, N)
    B = w.K[1]
    r, (X, Y) = Run(w, w.record("sign", B, w.out), B, w.out, w.cert), halves(B)
    if how == "two":
        polys = net.dealt[r.heads[2]][2]
        r.hand(2, net.head(r.sid, 2, polys | dict(factor=[polys["factor"][0] + 1] + polys["factor"][1:])), Y)
        r.said[2] = r.hand(2, r.heads[2], [m for m in B if m not in Y])
        r.ready(), r.each("product")
        return w.shows()
    if how in ("some", "well"):
        r.said[2] = r.hand(2, r.heads[2], X)
        r.ready(ms=good(B))
        ready = [m.mem[r.sid].get("ready") for m in good(B)]
        return not any(ready) if how == "some" else all(ready) and r.signs(1, ms=good(B)) and not (net.bad or w.shows())
    r.said[2] = r.hand(2, r.heads[2], bad(B)) + [(m.vk, b"") for m in good(B) if how == "unsigned"]
    r.ready(), r.ready(absent(B, N))
    return not any(m.mem[r.sid].get("ready") for m in good(B))


def idle(net, N):
    """f honest shares were revealed, and the cheaters fall silent. Fewer than T holders join."""
    w = Scene(net, N)
    A, B, C = w.K
    out, cert = move(w, B, C, w.out, w.cert, absent(C, faults(C)))
    return len(Run(w, w.record("sign", good(C), out, K=committee(C)), good(C), out, cert).ms) < quorum(C)


def audited(net, N, how):
    """Pieces that failed an audit serve, or more than f audits fail among the same processes."""
    w = Scene(net, N)
    B = w.K[1]
    fails = 0
    for i in range(faults(B) + 1):
        c = bad(B)[i % faults(B)]
        c.lie = dict(piece=1)
        r = signing(w, B, w.out, w.cert, sorted([B.index(c) + 1] + absent(B, quorum(B) - (how == "again"))))
        c.lie, fails = {}, fails + any(r.found.values())
        [r.signs(k) for k in (1, 2, 3) if how == "serve"]
    return "false piece" in net.bad if how == "serve" else fails > faults(B)


def client(net, N, how):
    """A client takes a false key, or a header that no honest node holds as final. Or it takes the output with no key, and then refuses a true header."""
    w = Scene(net, N)
    (A, B, C), Z, c = w.K, strangers(net, N), Client(net, "client")
    c.list = A[0].list
    if how in ("list", "count", "repeat"):
        false = w.out | dict(rho=b"other", maker=committee(Z))
        c.take(out=false, cert=w.sign(Z if how == "list" else bad(A), false) * (2 if how == "repeat" else 1))
        return c.store.get("key", (None,))[0] == b"other"
    any(c.take(out=out, cert=cert) for out, cert in [make(w, None, False)[:2] for _ in range(how == "blank")] + [(w.out, w.cert)])      # it asks until it has taken a key
    while not signing(w, B, w.out, w.cert).signs(1):
        pass
    if how == "blank":
        return not c.check(header=w.blocks[1], older=[])
    b = rival(w, [], 0 if how == "parent" else 1)
    got = c.check(header=w.blocks[1], older=[b]) if how == "parent" else c.check(header=b, older=[], **(dict(text=message(w.blocks[1])) if how == "text" else {}))
    return digest(b) in (got or [])


def other(net, N, how):
    """Moves for which we expect nothing."""
    w = Scene(net, N, revealed=(N - 1) // 3)
    (A, B, C), Z = w.K, strangers(net, N)
    if how == "lives":
        r = Run(w, w.record("sign", halves(B)[1] + bad(B), w.out, K=committee(B)), B, w.out, w.cert)
        r.ready(), r.signs()
    elif how == "unlisted":
        [m.list.remove(committee(B)) for m in B]
        signing(w, B, w.out, w.cert).signs()
    else:
        false = w.lay(vec([0] * 4), w.out["rho"], w.out["t"], Z, Z)
        r = Run(w, w.record("move", Z, false, B), Z, false)
        r.ready()
        acks = r.acks(B)
        r.agree("acks", 1, acks)
        done = r.each("finish", points=r.each("reveal"))
        for v in list(done.values())[:1]:
            signing(w, B, v["out"], [(r.K[j - 1], x["sig"]) for j, x in done.items()]).signs()
    return w.shows()


def both(play, *a): return [lambda net, N=N: play(net, N, *a) for N in (4, 7)]
def at(N, play, *a): return [lambda net: play(net, N, *a)]


TABLE = (
    ("name new", "the name of a session hashes the newcomers: the key shows", both(unlike, "new")),
    ("name lives", "it hashes the lives: one nonce meets two messages", both(split, "lives")),
    ("output hash", "the bytes of the output give its hash: a false matrix shows the key", both(planted, "hash")),
    ("makers", "f + 1 signatures on the output: the same", both(planted, "none")),
    ("distinct", "of distinct members: the same; in echoes, findings and at a client too", both(planted, "repeat") + both(split, "repeat") + at(10, known, "repeat") + both(client, "repeat")),
    ("one output", "of the committee that it names: the same", both(planted, "lists")),
    ("maker listed", "which stands on the list: the same", both(planted, "list")),
    ("own result", "each on its own result: the same", both(planted, "result")),
    ("blank moves", "an output with no key serves a resharing only: the key shows", both(launch, "sign")),
    ("make first, newcomer first, blank first", "the first committee makes it, at members, at newcomers and at a join on it: a key of another committee opens", both(launch, "other")),
    ("make first", "the same at members alone: they join under two listed committees, and the key shows", at(7, halved)),
    ("make new", "the first committee is the newcomers in key generation: its output enters a true chain, and no later session gives a key", both(aimed, "make")),
    ("kind output, vote some", "no other kind lacks an output, at members and at voters: the same", both(aimed, "move")),
    ("newcomer first, give place", "the first committee at newcomers, and the place of the sender in the name of a given point: the same", both(shifted, "make")),
    ("newcomer first, newcomer count", "the first committee at newcomers, and one place in the record for each member: the same", at(7, shifted, "make", True)),
    ("kind newcomers, acks kind, vote kind", "signing has no newcomers, and takes no acknowledgements and no output: the key goes back to the leavers, and no session enters", both(back, "sign")),
    ("three kinds, acks kind, vote kind", "a record has one of three kinds, and only two take acknowledgements and an output: the same", both(back, "other")),
    ("kind output, vote make", "key generation has no output, and the vote against a later one: the same", both(back, "make")),
    ("two sessions", "the seed opens in the second session: two keys open on a true chain", both(launch, "cut")),
    ("vote source", "voters take an output only from the newest one, or from none: the same; an older output comes back, and no session enters", both(launch, "votes") + both(newest, "older")),
    ("vote newest", "they take a session only on the newest output: two keys open", both(launch, "aside")),
    ("join final", "a process joins on a final record: the same", both(launch, "aside")),
    ("vote signed", "they test the signatures on an output: no session enters", both(newest, "unsigned")),
    ("vote target", "they take the newcomers from the rule of the chain: the same", both(back, "leavers")),
    ("key test", "both bits of the key test are 1: a key that fails is signed", both(launch, "test")),
    ("seed alone", "the matrix is a hash of the seed alone: two resharings from one output show the key", both(launch, "again")),
    ("holders", "the committee is the holders of the output: the key shows", both(summed, "order")),
    ("new listed", "newcomers stand on the list: the key goes to strangers", both(shown, "strangers")),
    ("own life", "its own name at its place: one nonce meets two messages", both(split, "copy")),
    ("join once", "it joins once: the same", both(split, "rejoin")),
    ("mark stays", "this mark outlives the erasure of the session: the same", both(split, "erased")),
    ("first entry", "it echoes the first entry only: the same", both(split, "again")),
    ("echoes", "T echoes: the same", both(split, "none")),
    ("echo session", "an echo names its session: the same", both(split, "session")),
    ("load revealed", "a revealed share loads: fewer than T holders join", both(idle)),
    ("one header", "points under the counted header only: a product shows the key", both(headers, "two")),
    ("header counts", "T statements on this header: a stall with no name", both(headers, "none")),
    ("statements signed", "they are signed: the same", both(headers, "unsigned")),
    ("rebuilt points", "rebuilt points serve: the same", both(headers, "some")),
    ("echo reads no finding", "the validity of a record reads no finding of one process: the same", both(lone)),
    ("piece once", "a piece serves one nonce, in a computation beside the runs: the key shows", at(7, moved, True) + at(10, moved, True) + at(13, moved, True)),
    ("move once, piece once", "the move opens once, and a piece serves one nonce over two openings: the same", at(7, moved) + at(10, moved) + at(13, moved)),
    ("makers passed", "makers passed the audit: false pieces serve", both(audited, "serve")),
    ("not found", "no good for a dealer with a finding of this process: more than f audits fail", both(audited, "again")),
    ("share proof", "the proof on a dealt share: the key shows", both(summed, "shift")),
    ("dealers count", "T dealers: the same", at(7, summed, "few")),
    ("dealers once", "each dealer once: a known nonce", both(known, "again")),
    ("failure signed", "a proof of failure has f + 1 findings: the same", at(10, known, "none")),
    ("one finding", "from one committee: the same", at(10, known, "lists")),
    ("failure listed", "which stands on the list: the same", at(10, known, "list")),
    ("own finding", "each on its own decoding: the same", at(10, known, "asked")),
    ("failure member", "e counts members of the session's committee: the same", at(10, known, "member")),
    ("failure deals", "that do not deal: the same", at(10, known, "deals")),
    ("failure distinct", "each once: the same", at(13, known, "twice")),
    ("spare apart", "opened pieces never serve: the same", both(known, "spare")),
    ("yield", "m - f values for each row: the key shows", at(7, shown, "yield")),
    ("bit dealers", "masks of f + 1 dealers for a bit of the key: the bit shows", both(launch, "bit")),
    ("coin gate", "the coin opens on the held record: the log picks between two coins", both(early, "coin")),
    ("give gate", "shares leave on the held record: the key shows", both(early, "give")),
    ("open gate", "shares open on the held record: the same", both(early, "open")),
    ("acks count", "T' acknowledgements: the same", both(shown, "few")),
    ("absent only", "shares of absent places only: the same", both(shown, "asked")),
    ("pad session, pad nonce", "the pad reads session, place and nonce: the same", both(shown, "pads")),
    ("acks signed", "acknowledgements are signed: too few shares load", both(unread, "unsigned")),
    ("acks signed, acks once", "they are signed, and each place stands once: the same, by an appended entry", both(unread, "append")),
    ("ack session", "they name the session: the same", both(unread, "session")),
    ("name out", "the name of a session hashes the output: the same", both(crossed)),
    ("decode count", "a newcomer decodes from 2f + 1 points: the same", both(unread, "points")),
    ("newcomer hash, give place", "it tests the hash of the output, and the place of the sender in the name of a given point: the same", both(shifted, "move")),
    ("newcomer hash, newcomer count", "it tests this hash, and that the record has one place for each member: the same", at(7, shifted, "move", True)),
    ("final", "the own node holds the block: a block that is never final is signed", both(unapproved, "none")),
    ("own outcomes", "attempt and message follow from its own outcomes: the key shows", both(steered, "named")),
    ("step name", "a point counts under the name of its step: the same", both(steered, "renamed")),
    ("once, held challenge", "each step once and in order, on a challenge that it holds: the same", both(steered, "skip")),
    ("rejected", "nothing after a rejection: a rejected response leaves", both(steered, "rejected")),
    ("client first", "a client counts the first committee: it takes a false key", both(client, "list")),
    ("client count", "f + 1 of its members: the same", both(client, "count")),
    ("client verifies", "the stock verifier: it takes a false header", both(client, "none")),
    ("client message", "on a message that it forms: the same", both(client, "text")),
    ("client parents", "parent digests: the same", both(client, "parent")),
    ("client key", "the output holds a key: it takes no key, and refuses a true header", both(client, "blank")),
)
IDLE = (
    ("name out", "the hash of the output in the name of a session, in signing", both(unlike, "out")), ("holders listed", "holders on the list", both(other, "unlisted")), ("lives", "the count of lives", both(other, "lives")),
    ("vote make", "the vote against a later key generation alone", both(launch, "later") + both(back, "make")), ("vote opened", "the test that the chain opened the session of an output", both(launch, "unopened") + both(launch, "aside")),
    ("vote first", "the vote on the newcomers of an output with no key", both(back, "blank")), ("kind output", "the test that kind and output fit alone", both(launch, "kind") + both(aimed, "move") + both(back, "make")),
    ("share opens", "the test of a loaded share", both(unread, "points") + both(planted, "none")), ("own echo", "the own echo", both(unapproved, "own")), ("echo life", "the listed name in an echo", both(split, "copy")),
    ("acks once", "each place once in a record of acknowledgements", both(unread, "twice")),
    ("height", "the height of a message", both(unapproved, "height")), ("newcomer lists", "the lists at a newcomer", both(other, "lists")), ("newcomer hash", "the hash at a newcomer alone", both(shifted, "move") + at(7, shifted, "move", True)),
    ("newcomer first, blank first", "the first committee at newcomers and at a join, beside the test at members", both(launch, "other") + both(shifted, "make") + at(7, shifted, "make", True)),
    ("give place", "the place of the sender alone", both(shifted, "make") + both(shifted, "move")), ("newcomer count", "one place for each member at a newcomer alone", at(7, shifted, "make", True) + at(7, shifted, "move", True)),
    ("vote some", "the vote against a session with no output alone", both(aimed, "move")),
    ("kind newcomers, acks kind", "the tests on newcomers in signing and on the kind of acknowledgements, beside the vote", both(back, "sign")), ("kind newcomers, vote kind", "the first of these and the vote", both(back, "sign")),
    ("three kinds, acks kind", "the tests on three kinds and on the kind of acknowledgements, beside the vote", both(back, "other")), ("three kinds, vote kind", "the first of these and the vote", both(back, "other")),
    ("acks kind, vote kind", "both tests on the kind of acknowledgements and outputs", both(back, "sign") + both(back, "other")),
    ("kind newcomers", "the test on newcomers in signing alone", both(mixed, "give")),
    ("once", "each step once and in order alone", both(steered, "skip") + both(steered, "repeat")), ("held challenge", "the held challenge alone", both(steered, "skip") + both(steered, "repeat")),
    ("move once", "one opening of the move alone", at(7, moved) + at(10, moved) + at(13, moved)),
    ("pad session", "session and place in the pad alone", both(shown, "pads")), ("pad nonce", "the nonce in the pad alone", both(shown, "pads")),
    ("contexts", "contexts in sessions, whose strings differ in length", both(planted, "result") + both(split, "session")),
)
HONEST = [honest(N, lie) for N in (4, 7) for lie in ({}, dict(shift=1), dict(piece=1))] + [lambda net, N=N, p=p, a=a: p(net, N, a) for N in (4, 7) for p, a in ((lone, True), (headers, "well"), (mixed, "product"))]

if __name__ == "__main__":
    main([("Table H", TABLE, IDLE, HONEST)], Engine)
