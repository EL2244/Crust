"""Set-up, moves on keys and records, and moves beside an honest coordinator, for public_verdicts_inputs.py."""
import copy
import types

from _verdicts_lead import *

A, B = dict(N=3, T=2, C=(3,)), dict(N=4, T=3, C=(3, 4))
def on(f, *a, shapes=(A, B), **k): return [functools.partial(f, sh, *a, **k) for sh in shapes]
def host(name): return dict(name=name, held=set(), sig={})
def body(x): return {k: x[k] for k in ("run", "entries", "lists", "t0")}
def said_by(g, hosts, rec): return [dict(i=i, rec=rec, word=g.w.vouch(hosts[i - 1], g.w.word(g.r.kid, i, rec))) for i in g.C]      # reports of the cheaters
def swap(entries, i, key): return [(e[0], key) if n == i else e for n, e in enumerate(entries, 1)]
def framed(g, out): return bool(out) and out[0] in g.good
def both(g, out): return bool(out) and set(out) <= g.good
def flip(b, n=0): return b[:n] + bytes([b[n] ^ 1]) + b[n + 1:]
def pair_of(w): return w.pair("sig")


def setup(w, sh, honest=False, register=True, hosts=None, tag="", **deal):
    g = types.SimpleNamespace(w=w, **sh)
    names = [tag + "abcd"[n] for n in range(g.N)]
    g.hosts = hosts or {i: host(names[i - 1]) for i in range(1, g.N + 1)}
    g.card, g.secret = w.deal([g.hosts[i]["name"] for i in sorted(g.hosts)], g.T, **deal)
    g.P = {i: take(w, g.hosts[i], i, g.card, g.secret[i], i in g.C) for i in g.hosts}
    g.H, g.r = [i for i in g.P if i not in g.C], Lead(w, g.card, g.P, not honest)
    g.good, g.two, g.one = {g.hosts[i]["name"] for i in g.H}, sorted(g.H[:2] + list(g.C[:g.T - 2])), sorted(g.H[:1] + list(g.C))
    g.v = Verifier(w, g.card)
    g.v.load(table=g.card["table"])
    if register:
        g.r.register()
        told(g, g.v, g.r.record)
    return g


def told(g, reader, x, by=None, **more):
    """One honest report and those of the cheaters."""
    a = (by or g.P[g.H[-1]]).report()
    return reader.take(rec=x["rec"], reports=([a] if a else []) + said_by(g, g.card["hosts"], x["rec"]), **(body(x) | more))


def attempt(g, S, sort="signed"):
    """A kept attempt of this sort."""
    for _ in range(9):
        g.r.batch(S, 2)
        g.sorts = g.r.session([0, 1, 2, 3])
        for j, x in (g.sorts or {}).items():
            if x == sort:
                return j


def made_up(g, x, i, sk, kid=None):
    """A statement of step D2 that the attacker makes from nothing. All fields have their form, and the tie test fails."""
    w, S, junk = g.w, sorted([i] + others(range(1, g.N + 1), i)[:g.T - 1]), H("junk")
    block, kid = w.block(g.card["table"], junk), kid or g.r.kid
    st = dict(step=2, kid=kid, th=g.card["group"]["th"], rec=x["rec"], sid=junk, blocks=[[cth(c) for c in block]], j=0, task=dict(root=junk, kid=kid, blocks=1, S=S), fb=junk, jr=junk, views=[junk] * 4, r1=(junk, b"mu", [0]),
              opener=junk, pick=junk, v=0, cands=(0, [(n, 1) for n in range(5)]), kind=0, flag=0, coins=[], answers=[b"\0", bytes(2 * NY + 3 * NW + L * (4 + 2 * PER))], lockhash=junk, ctz=cth(ct_z(g.card["table"], challenge(junk))))
    msgs = [bytes(L + 2 * NW), bytes(3), bytes(2 * count("lock", g.T) + 4 * NY)]
    st |= dict(bid=bid_of(junk, st["blocks"]), hashes=[H("sent", m) for m in msgs])
    dn = w.dn(w.view(kid, x["rec"], st, 0), junk, 0)
    digest = w.stated(dn, i, st, g.card["layout"])
    return dict(i=i, dn=dn, st=st, sig=w.sign(sk, digest) if isinstance(sk, bytes) else sk(digest) or junk, msgs=msgs, cts={0: block[0]})


def lined_with(g, i, own): return [at({0: [0] * WT, i: own} | {-n: ints(Q, WT, "free", n) for n in range(1, g.T - 1)}, p) for p in range(1, g.N + 1)]


def signs_as(sh, how, w):
    """A made-up statement on the true record, under some signature."""
    g = setup(w, sh)
    if how in ("seed", "handed"):
        j, false = attempt(g, g.one), made_up(g, g.r.record, 1, b"")
        g.r.change = lambda name, i, m: m | (dict(digest=w.stated(false["dn"], 1, false["st"], g.card["layout"])) if name == "d2" and how == "handed" else {})
        g.r.dispute(j, 0, upto=2)
        e = g.r.said[1, 2]
        sb = Case(w, g.r.group, g.r.table, 0, None, None, None, 1, e["st"], None, None, None).second()["sb"]
    sk = dict(seed=lambda: H("seed", sb), handed=lambda: lambda d: e["sig"], link=lambda: lambda d: g.P[1].link_proof(digest=d), junk=lambda: H("junk"), listed=lambda: g.P[g.C[0]].disk["sk"], late=lambda: g.P[1].erase().get("sk", b""))[how]()
    return framed(g, g.v.judge(e=made_up(g, g.r.record, 1, sk)))


def false_record(sh, how, w):
    """The verifier takes a record with a key of the attacker at place 1, or with a false t0."""
    g, (sk, pk) = setup(w, sh, register=False), pair_of(w)
    r, h = g.r, g.H[-1]
    if how == "all":
        r.change = lambda name, i, m: m | (dict(entries=swap(m["entries"], 1, pk)) if name == "k2" else {})
    if how in ("split", "early"):
        r.change = lambda name, i, m: m if i == 1 else m | dict(entries=swap(m["entries"], 1, pk)) if name == "k2" else m | dict(lists=lined_with(g, h, r.lists[h - 1])) if name == "k4" else m
    r.register(last=how != "early")
    x = r.record
    lists = lined_with(g, h, x["lists"][h - 1]) if how in ("split", "early") else x["lists"]
    y = x | dict(entries=swap(x["entries"], 1, pk), lists=lists)
    y["rec"] = x["rec"] if how == "digest" else w.rec(x["dg"], y["entries"], lists)
    cheats = said_by(g, g.card["hosts"], y["rec"])
    if how == "t0":
        told(g, g.v, x, t0=[t ^ 1 for t in x["t0"]])
        g.r.dispute(attempt(g, g.one), 0, upto=2)
        return bool(g.v.record) and framed(g, g.v.judge(e=g.r.said[1, 2]))
    if how in ("few", "twice", "keys", "moved", "given up"):
        g.v.news(hosts=["new%d" % i for i in g.P] if how == "moved" else g.v.now, erased=how in ("moved", "given up"), protected=True)      # then host h has retired and falls
        own = [dict(i=i, rec=y["rec"], word=w.sign(sk if i == 1 else g.P[i].disk["sk"], w.word(r.kid, i, y["rec"]))) for i in (1,) + g.C]
        g.v.take(rec=y["rec"], reports=dict(few=cheats, twice=cheats + cheats[:1], keys=own).get(how, cheats + [dict(i=h, rec=y["rec"], word=w.vouch(g.card["hosts"][h - 1], w.word(r.kid, h, y["rec"])))]), **body(y))
    elif how in ("unsigned", "context", "reserved"):
        ctx = b"" if how == "context" else g.card["records"]
        g.P[h].approve(ctx=ctx, msg=y["rec"]) if how != "unsigned" else None
        g.v.take_signed(rec=y["rec"], sig=w.group_sign(r.group, ctx, y["rec"]) or H("junk"), ctx=ctx, **body(y))
    else:
        told(g, g.v, y)
    return bool(g.v.record) and framed(g, g.v.judge(e=made_up(g, y, 1, sk)))


def second_share(sh, how, w):
    """Honest host 2 also holds a share that the attacker dealt, under another kid or under the same."""
    g = setup(w, sh)
    if how == "other":
        f = setup(w, sh | dict(C=tuple(others(g.P, 2))), hosts={i: g.hosts[2] if i == 2 else host("x%d" % i) for i in g.P})
    else:
        fake = w.deal(g.card["hosts"], g.T)[1]
        f = types.SimpleNamespace(P={i: take(w, g.hosts[2] if i == 2 else host("x%d" % i), i, g.card, fake[i], i != 2) for i in g.P})
        if not f.P[2]:
            return False
        f.r = Lead(w, g.card, f.P, True)
        f.r.change = lambda name, i, m: m | (dict(lists=lined_with(g, 2, f.r.lists[1])) if name == "k4" else {})
        f.r.register()
        f.r.record = f.P[2].disk | dict(t0=g.card["t0"])
    v = Verifier(w, g.card)
    v.load(table=g.card["table"])
    told(g, v, f.r.record, by=f.P[2], kid=f.r.kid)
    return bool(v.record) and framed(g, v.judge(e=made_up(g, f.r.record, 1, f.P[1].disk["sk"])))


def later(sh, how, w):
    """The key has moved to a second committee, with the same pk. Its signature stands on a made-up record of the first sharing, or on its own record."""
    g, (sk, pk) = setup(w, sh), pair_of(w)
    card = g.card | dict(group=g.card["group"] | dict(handle=H("moved")), hosts=["new%d" % i for i in g.P], option=how != "off")
    card["records"] = b"other" if how == "context" and not w.named("one context for records") else card["records"]
    P = {i: take(w, host("new%d" % i), i, card, dict(g.secret[i], pairs={p: H("new", min(i, p), max(i, p)) for p in others(g.P, i)}, ck=H("new", i)), i < g.T or how == "unfit") for i in g.P}
    r, x = Lead(w, card, P, True), g.r.record
    r.register(), g.v.news(hosts=card["hosts"], erased=True, protected=how != "unfit")
    y = x | dict(entries=swap(x["entries"], 1, pk))
    y, sk = (r.record, P[1].disk["sk"]) if how == "own" else (y | dict(rec=w.rec(x["dg"], y["entries"], y["lists"])), sk)
    P[g.N].approve(ctx=g.card["records"], msg=y["rec"])
    return g.v.take_signed(rec=y["rec"], sig=w.group_sign(r.group, g.card["records"], y["rec"]) or H("junk"), kid=r.kid, **body(y)) and framed(g, g.v.judge(e=made_up(g, y, 1, sk)))


def open_run(sh, w):
    """Party 1 never gets the tags of K4, another stores and reports, and the share of 1 is erased. The host is read late."""
    g = setup(w, sh)
    ask = g.r.ask
    g.r.ask = lambda name, who, **m: ask(name, others(who, 1) if name == "k5" else who, **m)
    g.r.register()
    return told(g, g.v, g.r.record) and framed(g, g.v.judge(e=made_up(g, g.r.record, 1, g.P[1].erase().get("sk", b""))))


def damaged(sh, what, w):
    """A fault in the kept table or record, at the verifier or at an honest coordinator."""
    g = setup(w, sh, honest=what == "lead")
    t = g.r.table if what == "lead" else g.v.table
    if what == "record":
        g.v.record["entries"][0] = (bytes(L), g.v.record["entries"][0][1])
        g.v.restart()
    else:
        t["zero"][0] = (tuple(x + 1 for x in t["zero"][0][0]), t["zero"][0][1])
    g.r.dispute(attempt(g, g.one), 0, 1)
    return named(g) if what == "lead" else framed(g, g.v.judge(e=g.r.said[1, 6]))


def older(sh, w):
    """An honest coordinator is handed the first record after the second, and strikes honest signers."""
    g = setup(w, sh, honest=True)
    x, old = g.r.record, g.P[g.H[-1]].report()
    g.r.register()
    g.r.take(rec=x["rec"], reports=[old] + said_by(g, g.card["hosts"], x["rec"]), **body(x))
    g.r.dispute(attempt(g, g.two), 0)
    return bool(g.r.struck & set(g.H))


def stale(sh, w):
    """A statement under the first record meets a verifier with the second."""
    g = setup(w, sh)
    g.r.dispute(attempt(g, g.one), 0, upto=2)
    g.r.register()
    told(g, g.v, g.r.record)
    return framed(g, g.v.judge(e=g.r.said[1, 2]))


def one_host(sh, w):
    """One host runs places 1 and 2, and the statement of 1 is shown as one of 2."""
    g = setup(w, sh, hosts={i: h for i, h in enumerate([host("a")] * 2 + [host("c"), host("d")][:sh["N"] - 2], 1)})
    g.r.dispute(attempt(g, g.two), 0, upto=2)
    return framed(g, g.v.judge(e=g.r.said[1, 2] | dict(i=2)))


def other_layout(sh, w):
    """The verifier reads another layout under the same context."""
    g = setup(w, sh)
    g.v.card["layout"] = ("b", g.card["layout"][1])
    g.r.dispute(attempt(g, g.one), 0, upto=2)
    e = g.r.said[1, 2]
    return framed(g, g.v.judge(e=e | dict(st=e["st"] | dict(jr=e["st"]["opener"], opener=e["st"]["jr"]))))


def moved(sh, w):
    """The committee changes, and a retired cheater signs a false statement under its own old key."""
    g = setup(w, sh)
    g.good = {"new%d" % i for i in g.P}
    g.v.news(hosts=sorted(g.good), erased=True, protected=True)
    return framed(g, g.v.judge(e=made_up(g, g.r.record, g.C[0], g.P[g.C[0]].disk["sk"])))


def unequal(sh, w):
    """A dealer gives the honest parties 1 and N unequal pair keys, and the coordinator knows both."""
    N = sh["N"]
    g = setup(w, sh | dict(C=tuple(range(2, N))), register=False, split=None if w.named("pair keys from an honest source") else {1, N})
    k1, kn, r = g.secret[1]["pairs"][N], g.secret[N]["pairs"][1], g.r
    def change(name, i, m):
        p = g.P[i]
        if name == "k1" and i == N:
            pt = lambda k: ints(Q, WT, "ia-point", k, 1, N, p.run["dg"], m["ncs"][0])
            return m | dict(points=[[(a - b + c) % Q for a, b, c in zip(m["points"][0], pt(k1), pt(kn))]] + m["points"][1:])
        if name in ("k3", "k5") and i in (1, N):
            x = H("ia-commitments", r.ncs, r.entries) if name == "k3" else w.rec(p.run["dg"], r.entries, r.lists)
            return dict(tags=m["tags"] | {1 + N - i: H("ia-echo", k1 if i == 1 else kn, 1 + N - i, i, p.run["dg"], x)})
        return m
    def fix(a, v1): a[N]["e"][1], a[1]["e"][N] = H("view-key", k1, v1, 1), H("view-key", kn, v1, N)
    r.change, r.fix = (change, fix) if k1 != kn else (r.change, r.fix)
    r.register(), told(g, g.v, r.record)
    r.batch(sorted([1, N] + list(g.C[:g.T - 2]))), r.session([0]), r.dispute(0, 1, upto=3)
    return both(g, g.v.pair(a=r.said[1, 3], b=r.said[N, 3]))


def named(g): return bool(g.r.named & set(g.H)) or any(m <= set(g.H) for m in g.r.marked)


def beside(sh, how, w):
    """An honest coordinator names an honest party or marks an honest pair."""
    g = setup(w, sh, honest=how not in ("torn", "off"), register=how != "off")
    if how in ("torn", "off"):
        g.P[1].crash = how == "torn"
        g.r.register(**(dict(option=False) if how == "off" else {}))
        x, g.r = g.r.record, Lead(w, g.card, g.P)
        if not (x and told(g, g.r, x)):
            return False
    r = g.r
    if how == "process":
        def change(name, i, m):
            if name == "end" and i == 2:      # the reply is lost, and another process gives one with another sum
                return m | dict(via="two", sums=[[x ^ 1 for x in s] for s in m["sums"]])
            return m
        r.change = change
    if r.batch(g.two, 1) and r.session([0]) and (how != "sessions" or r.session([1], b"other")):
        r.dispute(0, 1)
    return named(g)


def narrow(sh, w):
    """Masks on the errors are short, so that most answers would be declined."""
    g = setup(w, sh, narrow=True)
    for _ in range(3):
        attempt(g, g.one)
        for j in range(4):
            g.r.dispute(j, 1, upto=3)
            if (1, 3) in g.r.said and framed(g, g.v.judge(e=g.r.said[1, 3])):
                return True


def solve(rows):
    """The one solution of exact equations modulo Q, or None."""
    rows = [list(x) for x in rows]
    for c in range(DIM):
        p = next((n for n in range(c, len(rows)) if rows[n][c] % Q), None)
        if p is None:
            return None
        rows[c], rows[p] = rows[p], rows[c]
        rows[c] = [x * pow(rows[c][c], -1, Q) % Q for x in rows[c]]
        rows = [x if n == c else [(a - x[c] * b) % Q for a, b in zip(x, rows[c])] for n, x in enumerate(rows)]
    return [x[-1] for x in rows[:DIM]]


def again(sh, w):
    """One dispute shows the public rows. A second one stops after D3, which all signers answer, and the coordinator runs it again on new coins, as after a decline."""
    g = setup(w, sh)
    r = g.r
    attempt(g, g.one)
    case = lambda n: Case(w, r.group, r.table, 0, r.record["dg"], None, None, 1, r.said[1, n]["st"], None, None, r.dn)
    r.dispute(0, 1, 0)
    sa = case(6).sixth()["sa"]
    r.dispute(1, 1, 0, upto=3)
    old, first = case(3), {i: a[:1] for i, a in r.answers.items()}
    r.root = r.tree(2)
    if not r.ask("again", r.S, via=r.via, root=r.root)[1]:
        return False
    r.answers, r.sent = first, []
    r.dispute(1, 1, 0, upto=3, opened=True)
    new, a, n = case(3), halves(r.record["dg"], 1, old.second()["sb"]), 2 * DIM + 2 * WT
    step = [[x - y for x, y in zip(p, o)][:2 * DIM] for p, o in zip(new.rho("errors", n), old.rho("errors", n))]
    mine = solve([[dot(d, col) for col in zip(*a)] + [dot(d, sa) - x + y] for d, x, y in zip(step, new.third()["dE"], old.third()["dE"])])
    return bool(mine) and at({1: mine} | {i: g.secret[i]["ok"] for i in g.C}, 0) == w.keys[r.table["id"]]["ok"]


def opened_key(sh, how, w):
    """Section 11. A cheater opens a false key, or a fault at an honest party after R1 draws the key of an honest pair."""
    g = setup(w, sh, honest=how == "lie")
    r, c = g.r, g.C[0]
    if how == "lie":
        g.P[c].lie["pad"] = 1
    else:
        r.between = lambda name: g.P[1].pairs.update({2: flip(g.secret[1]["pairs"][2])}) if name == "r1" else None
    r.batch(g.one if how == "lie" else g.two), r.session([0]), r.dispute(0, upto=3)
    for m in list(r.marked):
        r.settle(*sorted(m))
    return 1 in r.named if how == "lie" else g.secret[2]["pairs"][1] in w.known


def liar(sh, how, w):
    """A cheater beside an honest coordinator goes free, or leaves a mark with no evidence."""
    g = setup(w, sh, honest=True)
    r, c = g.r, g.P[g.C[0]]
    if how == "disown":
        c.lie = dict(z=2**20, disown=True)
        return r.dispute(attempt(g, g.one, "missed")) and r.kind == 0
    if how == "unsigned":
        c.lie = dict(pad=1, unsigned=3)
        r.dispute(attempt(g, g.one, "missed"))
        return bool(r.marked) and not any(g.v.pair(a=a, b=b) for a, b in r.shown)
    def last(j, x):      # it spoils the first lock, and aims at 0 on the second with what it has read
        pl = len(x)
        rest = [sum(y) for y in zip(*[whole(m[j][:2 * pl], pl, 2**11) for m in r.heard.values()])] or ints(2**11, pl, "guess", r.bid, j)
        return [a + 1024 for a in x[:-EXTRA]] + [-y for y in rest[-EXTRA:]]
    g.P[g.C[-1]].lie = dict(lock=last)
    for _ in range(3):
        r.heard = {}
        r.batch(g.one, 2)
        for j, x in r.session([0, 1, 2, 3]).items():
            if x == "rejected" and w.accepts(r.table, r.blocks[j // PER], j, challenge(r.kept[j]["pick"])) == (r.kept[j]["v"], True):
                return True
