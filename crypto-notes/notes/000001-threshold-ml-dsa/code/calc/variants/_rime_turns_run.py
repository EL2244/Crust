"""The network of rime_turns_toy.py: key generation and sessions as messages through a coordinator, which may lie."""
from _inputs_kit import Net
from _rime_turns import FAMILIES, turn_weights
from _rime_turns_parties import *

singles = lambda n: [(i,) for i in range(n)]
on_teams = lambda blocks, sizes: [[p for t in u for p in range(sum(sizes[:t]), sum(sizes[:t + 1]))] for u in blocks]
FOUR, FANO, PAIRS = FAMILIES["four blocks"][2], FAMILIES["Fano plane"][2], list(combinations(range(5), 2))
# name: f, N, row, bound on m, blocks, distribution
KEYS = {"five": (1, 5, "2 of 5", (7, 4), singles(5), "stock"), "four": (2, 5, "four blocks", (5, 4), FOUR, "stock"), "Fano": (2, 7, "Fano", (29, 18), FANO, "stock"),
        "teams": (1, 5, "2 of 3", (5, 4), on_teams(singles(3), [2, 2, 1]), "stock"), "25": (2, 25, "Fano gauss", (29, 18), on_teams(FANO, [3, 3, 4, 3, 4, 4, 4]), "gauss"),
        "estimates": (2, 5, "3 of 5 estimates", (19, 9), PAIRS, "estimates")}
CTX = b"c"


class World:
    """One key. lie(world, round, receiver, reply) may change a reply of key generation. twins maps a place to the place whose seed it shares, and such a party recovers at both."""

    def __init__(w, net, key, T, form="gates", schedule="flags", corrupt=(), lie=None, twins={}, members=None, runs=4, **change):
        x = dict(zip("f N row bound blocks dist".split(), KEYS[key]), **change)
        w.net, w.C, w.m, w.p = net, set(corrupt), members or [], None
        for i in range(len(w.m), x["N"]):
            w.m.append(Member(net, i, i in corrupt, w.m[twins[i]] if i in twins else None))
        w.desc = describe(form, schedule, x["dist"], x["f"], T, x["N"], x["row"], x["bound"], x["blocks"], [m.vk for m in w.m])
        w.lie = lie or (lambda w, r, i, reply: reply)
        for w.runs in range(1, runs + 1):
            if w.generate():
                w.p = [m.recover(w.data, i if twins else None) for i, m in enumerate(w.m)]
                break
        w.ok = bool(w.p) and all(w.p)
        if w.ok:
            w.g, w.d, w.acks = w.p[0].g, w.p[0].d, [m.ack(p) for m, p in zip(w.m, w.p)]
            w.desk = Desk(net, w.g)

    def generate(w):
        each = lambda r, f, **reply: [getattr(m, f)(**w.lie(w, r, i, {k: v(i) if callable(v) else v for k, v in reply.items()})) for i, m in enumerate(w.m)]
        e1 = [m.start(desc=w.desc, place=i) for i, m in enumerate(w.m)]
        if None in e1 or None in (e2 := each(1, "reply1", entries=e1)):
            return
        w.e2 = e2
        if None in (e3 := each(2, "reply2", entries=[e[0] for e in e2], sigs=[e[1] for e in e2])):
            return
        w.e3 = e3
        if None in (e4 := each(3, "reply3", entries=[e[0] for e in e3], private=lambda i: {l: e3[l][1][i] for l in range(i)})):
            return
        w.certs = each(4, "reply4", entries=e4)
        if None not in w.certs:
            w.data = dict(desc=w.desc, view=w.m[0].v, public=w.m[0].public, certs=w.certs)      # a coordinator forms view and public from the entries
            return True

    def allow(w, who, msg):
        for i in who:
            w.p[i].approved.add((w.g.gid, CTX, msg))

    def valid(w, msg, sig): return bool(sig) and stock_verify(PS, w.g.pk, CTX, msg, sig)


class Session:
    """One session. Each method sends the requests of one round. at maps a party to the process that is asked, and more adds fields to requests."""

    def __init__(x, w, S, W, K, hds=None, made=None, at={}):
        x.w, x.g, x.S, x.W, x.K, x.desk, x.p = w, w.g, S, W, K, w.desk, [at.get(i, p) for i, p in enumerate(w.p)]
        x.bound, x.rest, x.keys = w.d.form == "bound", [p for p in S if p not in W], {}
        x.hd = hds or {i: x.p[i].offer() for i in (S if x.bound else W)}
        x.hds = [x.hd[i] for i in S] if x.bound else None
        more = dict(S=S, W=W, hds=x.hds) if x.bound else {}
        x.made = made or {i: x.p[i].commit(hd=x.hd[i], salt=w.net.rng.bytes(32), K=K, **more) for i in W}
        x.ok = None not in x.made.values()
        if x.ok:
            x.cms, x.total = [x.made[i][0] for i in W], sum(x.made[i][1] for i in W) % 1024

    def name(x, msg, mu=None):
        x.msg, x.mu = msg, mu or x.g.mu(CTX, msg)
        x.ssid = x.desk.ssid(x.mu, x.S, x.W, x.cms, x.total, x.hds)

    def approve(x, who=None, **more):
        for p in x.rest if who is None else who:
            extra = dict(hd=x.hd[p], S=x.S, hds=x.hds, ssid=x.ssid) if x.bound else {}
            out = x.p[p].approve(**dict(W=x.W, ctx=CTX, msg=x.msg, **extra) | more)
            if out is not None:
                x.keys[p] = out[0] if x.bound else out

    def reveal(x, form=None, **more):
        """Sends Reveal and lifts the gates with the keys at hand. A missing key reads as zeros."""
        x.out = {i: x.p[i].reveal(**dict(hd=x.hd[i], S=x.S, W=x.W, cms=x.cms, total=x.total, ctx=CTX, msg=x.msg) | more | (dict(form=form) if form else {})) for i in set(x.W)}
        if None in x.out.values():
            return
        x.got = lambda p, i: x.keys.get(p, {}).get(i, bytes(80 if x.bound else 32))
        x.sds = []
        for i in x.W:
            sd = x.out[i][0]
            if (form or x.w.d.form) == "gates":
                sd = xor(sd, x.desk.gate(x.mu, x.ssid, i, x.S, x.W, [x.got(p, i) for p in x.rest]))
            for l in set(x.W) - {i} if x.bound else ():
                sd = xor(sd, x.out[l][1][i][32:])
            for p in x.rest if x.bound and x.desk.uses("approver gates") else ():
                sd = xor(sd, x.got(p, i)[32:])
            x.sds.append(x.p[i].mem[x.hd[i], "reveal"]["sd"] if i in x.w.C else sd)
        return True

    def tags(x, i):
        if x.bound:
            return {l: x.out[l][1][i][:32] for l in set(x.W) - {i}} | {p: x.got(p, i)[:32] for p in x.rest}
        return {p: x.got(p, i) for p in x.rest} if x.w.d.form == "tags" else {}

    def steer(x, mu=None, total=None):
        x.picks = x.g.all_picks(mu or x.mu, x.total if total is None else total, [x.g.opened(l, sd, x.K)[1] for l, sd in zip(x.W, x.sds)])
        x.lb = x.desk.lb(x.ssid, x.picks)

    def sign(x, who=None, **more):
        x.said = {i: x.p[i].sign(**dict(hd=x.hd[i], sds=x.sds, keys=x.tags(i)) | more) for i in who or set(x.W)}
        return None not in x.said.values()

    def finish(x, want=4, msg=None):
        up = tuple(j for j in range(x.K) if all(x.said[i][0][j] for i in x.W) and x.picks[j])[:want]
        z = {i: x.said[i][1] if x.w.d.schedule == "masked" else x.p[i].respond(hd=x.hd[i], want=up) if up else {} for i in x.W}
        return next((s for j in up for s in [x.desk.finish(x.picks[j], [z[i][j] for i in x.W], CTX, msg or x.msg)] if s), None)


def signs(w, S, W, msg, K=8, tries=14, want=4, approve=lambda x: x.approve(), reveal={}, sign={}, mu=None, goal=None, careful=False):
    """Sessions until one gives a signature on goal, or on msg. Gives the signature and the number of sessions, or None at a refused Commit or Reveal, at a refused Sign unless careful, or when the tries run out."""
    kept = {}
    for n in range(1, tries + 1):
        x = Session(w, S, W, K)
        if not x.ok:
            return
        x.name(msg, mu)
        if kept and not x.bound:
            x.keys = kept
        else:
            approve(x)
        kept = x.keys
        if not x.reveal(**reveal):
            return
        opened = not careful or all([w.desk.opens(i, sd, cm, K) for i, sd, cm in zip(W, x.sds, x.cms)])
        x.steer(sign.get("mu"))
        if opened and not any(x.picks):
            continue
        if not opened or not x.sign(**sign):
            if not careful:
                return
            kept = {} if w.desk.keeps("drop keys") else kept      # an honest coordinator asks the approvers again
            continue
        if sig := x.finish(want, goal):
            return sig, n


def paired(w, S, W, msg, K=8, tries=14, keys=None):
    """The schedule for two workers: W[0] is local, W[1] remote."""
    a, b = W
    for n in range(1, tries + 1):
        x = Session(w, S, W, K)
        x.name(msg)
        x.approve()
        x.got = lambda p, i: x.keys.get(p, {}).get(i, ZERO)
        m = dict(S=S, W=W, cms=x.cms, total=x.total, ctx=CTX, msg=msg)
        first = x.p[a].reveal(hd=x.hd[a], **m)
        sd = x.p[a].mem[x.hd[a], "reveal"]["sd"] if a in w.C else first[0]
        out = x.p[b].both(hd=x.hd[b], sd=sd, keys=x.tags(b), **m)
        if out is None:
            return
        x.sds = [sd, out[0][0]]
        x.steer()
        if not x.sign([a]):
            return
        x.said[b] = out[1]
        if sig := x.finish():
            return sig, n


class Late:
    """One session with late cells. b opens and a holds."""

    def __init__(x, w, S, a, b, msg, K, approve=None):
        x.w, x.g, x.desk, x.p, x.S, x.W, x.a, x.b, x.msg, x.K = w, w.g, w.desk, w.p, S, tuple(sorted((a, b))), a, b, msg, K
        x.hd, x.rest, x.mu = {i: w.p[i].offer() for i in (a, b)}, [p for p in S if p not in (a, b)], w.g.mu(CTX, msg)
        x.ds = w.p[a].commit(hd=x.hd[a], salt=ZERO, K=K, role="holder")[0]
        x.cm, x.sw, _ = w.p[b].commit(hd=x.hd[b], salt=ZERO, K=K, role="opener")
        x.keys = {p: w.p[p].approve(W=x.W, ctx=CTX, msg=msg) or {a: ZERO, b: ZERO} for p in x.rest}
        x.m = dict(S=S, W=x.W, opener=b, ctx=CTX, msg=msg)

    def open(x):
        out = x.p[x.b].late_open(hd=x.hd[x.b], ds=x.ds, **x.m)
        x.ssid = x.desk.late_ssid(x.mu, x.W, x.b, x.cm, x.sw, x.ds)
        x.sd = out and xor(out, x.desk.gate(x.mu, x.ssid, x.b, x.S, x.W, [x.keys[p][x.b] for p in x.rest]))
        x.hi = x.sd and ((x.sw - x.g.opened(x.b, x.sd, x.K)[1]) % 1024).reshape(x.K, -1)
        return x.sd

    def hold(x, **more): return x.p[x.a].late_hold(**dict(hd=x.hd[x.a], cm=x.cm, sw=x.sw, sd=x.sd, ds=x.ds, keys={p: x.keys[p][x.a] for p in x.rest}, **x.m) | more)

    def run(x, want=2):
        if not x.open() or (got := x.hold()) is None or (said := x.p[x.b].late_test(hd=x.hd[x.b], sd=x.sd, got=got, most=want)) is None:
            return False
        up = tuple(said) if x.w.d.form == "late at pass" else tuple(j for j in got if said[j])[:want]
        za = x.p[x.a].late_give(hd=x.hd[x.a], want=up)
        zb = said if x.w.d.form == "late at pass" else x.p[x.b].late_call(hd=x.hd[x.b], got={j: za[j][0] for j in up})
        if zb is None:
            return False
        return next((s for j in up for s in [x.desk.finish(x.g.pick(x.mu, (x.hi[j] + za[j][0][0]) % 1024), [za[j][1], zb[j]], CTX, x.msg)] if s), None)


def late(w, S, a, b, msg, K=6, tries=20):
    for n in range(1, tries + 1):
        if (sig := Late(w, S, a, b, msg, K).run()) is False:
            return
        if sig:
            return sig, n
