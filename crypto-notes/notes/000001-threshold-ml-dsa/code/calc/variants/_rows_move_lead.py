"""Coordinators for rows_move_toy.py. A run offers single steps, which plays call in any order. setup(), reshare(), load() and, with no change, load_padded() play the honest coordinator."""
from _rows_move_key import *


class Run:
    def __init__(r, kind, B, invite, A=None, old=(), R=None, ticket=None, say={}):
        r.net, r.S, r.A, r.B, r.found, r.late, r.tags, r.say = B.net, B.S, A, B, set(), set(), {}, say
        r.who = {i: A.p[i] for i in old} | {j + 128 * bool(A): B.p[j] for j in invite}
        r.inv = dict(id=r.net.rng.bytes(8), kind=kind, old=A and A.dsc, new=B.dsc, name=R, invite=sorted(r.who), ticket=ticket)

    def key(r, n): return r.inv["id"], n
    def each(r, f, who): return {n: f(r.who[n], r.key(n)) for n in who}

    def sift(r, got):
        """Silent places and complaints. Gives True if the round leaves no finding."""
        for n, m in got.items():
            if m is None:
                r.late.add(n)
            elif isinstance(m, tuple) and m[0] == "complaint":
                _, l, u = m
                if (n, l) not in r.tags:      # no such tag was handed to it
                    r.found.add(n)
                    continue
                label, x, t, th = r.tags[n, l]
                r.found.add(n if H(u) != r.zero[n]["out"][l][2] or t == flow(32, "tag", u, label, l, n, th, r.zero[l]["out"][n][0], x, False) else l)
        return not (r.late or r.found)

    def rest(r, got):
        """Judges complaints in a round that goes on without their senders. Gives the other messages."""
        complaints = {n: m for n, m in got.items() if isinstance(m, tuple) and "any round" not in r.net.drop}
        r.sift(complaints)
        return {n: m for n, m in got.items() if n not in complaints}

    def greet(r):
        """Rounds 0 and 1 with disputes. Gives the places that are left."""
        zero = r.rest(r.each(lambda p, k: p.zero(r.inv, k[1], r.say), r.who))
        tests = "signature tests" not in r.net.drop
        rooted = lambda n, m: m["leaves"] == {l: H(n, l, r.who[l].ek, v) for l, v in m["out"].items()} and r.net.valid(r.who[n].vk, H("root", r.inv, m["nc"], n, m["leaves"]), m["sig"])
        r.found |= {n for n, m in zero.items() if m and tests and not rooted(n, m)}
        r.zero = {n: m for n, m in zero.items() if m and n not in r.found}
        bad = r.rest(r.each(lambda p, k: p.one(k, r.zero), r.zero))
        out = {n for n in r.who if bad.get(n) is None}
        r.late |= out - r.found
        for j, said in bad.items():
            for i, sig in (said or {}).items():
                if tests and not (i in r.zero and r.net.valid(r.who[j].vk, H("dispute", r.inv, r.zero[i]["nc"], r.zero[i]["leaves"][j], j), sig)):
                    r.found.add(j)
                    continue
                m = r.who[i].coins(r.key(i), j, sig)
                ct, ss = r.net.encaps(r.who[j].ek, m) if m else (None, None)
                true = m and r.zero[i]["out"][j] == (ct, *(H(r.net.F(ss, w, r.inv, r.zero[i]["nc"], i, j, ct)) for w in ("half", "tag")))
                (r.found if m else r.late).add(j if true else i)
        return sorted(set(r.who) - r.late - r.found)

    def task(r, sets, to=None):
        task = r.tsk = dict(sets=sets, key=r.A and r.net.gen["key"], **{x: r.inv[x] for x in ("kind", "old", "new", "name")})
        r.both = H(r.inv, {l: m["nc"] for l, m in r.zero.items()})
        r.sets, r.rid = sets, H(task, r.both)
        r.th = r.rid
        return r.each(lambda p, k: p.task(k, task), to or sum(sets, ()))

    def opened(r):
        """Disclosure. Gives the run keys, or None after a finding."""
        who = sum(r.sets, ())
        r.shown = r.each(lambda p, k: p.disclose(k), who)
        if not r.sift(r.shown):
            return None
        r.found |= {n for n, d in r.shown.items() if any(H(h) != r.zero[n]["out"][l][1] for l, h in d["half"].items())}
        F, ct = r.net.F, lambda a, b: r.zero[a]["out"][b][0]
        return None if r.found else {(a, b): xor(F(h, "pair", a, b, r.rid, ct(b, a)), F(r.shown[b]["half"][a], "pair", b, a, r.rid, ct(a, b))) for a, d in r.shown.items() for b, h in d["half"].items()}


class Setup(Run):
    def send(r, who=None):
        r.parts = r.each(lambda p, k: p.send(k), who or r.sets[0])
        r.tags = {(x, g): ("part", H(b), t, r.th) for g, m in r.parts.items() if isinstance(m, dict) for x, (b, t) in m.items()}
        return r.parts

    def roots(r, who=None):
        r.entries = r.each(lambda p, k: p.roots(k, {g: m[k[1]] for g, m in r.parts.items() if k[1] in m}), who or r.sets[0])
        return r.entries

    def listed(r): return {(a, b): r.entries[a][b] for a, b in combinations(r.sets[0], 2)}

    def admit(r, j, sigs, L=None, lst=None): return r.who[j].admit(r.su, sigs, dict(r.tsk, sets=(L,) if L else r.sets), r.both, lst or r.listed())

    def replay(r, a, b):
        rk = r.opened()
        if rk is None:
            return
        L, true = r.sets[0], {}
        for j in L:
            ghost = true[j] = Place.__new__(Place)
            ghost.__dict__.update(r.who[j].__dict__, corrupt=False, runs={})
            st = ghost.runs[r.key(j)] = dict(inv=r.inv, num=j, task=r.tsk, rid=r.rid, th=r.rid, step=2, rk={l: rk[j, l] for l in L if l != j}, totag=dict.fromkeys(L), out=r.zero[j]["out"])
            ghost.shape(st)
        sent = {j: g.send(r.key(j)) for j, g in true.items()}
        r.found |= {g for g in L for x in sent[g] if sent[g][x][0] != r.parts[g][x][0]}
        if not r.found:
            g = true[a]
            g.auth = lambda *x: True
            r.found |= {j for j, l in ((a, b), (b, a)) if r.entries[j][l] != (g.runs[r.key(a)].get("entry") or g.roots(r.key(a), {i: sent[i][a] for i in L if a in sent[i]}))[b]}

    def once(r):
        L = tuple(r.greet())
        if not all(r.task((L,)).values()):
            return None
        r.before, r.late, r.found = r.late | r.found, set(), set()
        if not r.sift(r.send()):
            return None
        y = r.B.layout(r.inv["kind"], L)
        r.found |= {g for g in L for x in L if x != g and len(r.parts[g].get(x, (b"",))[0]) != 32 * len(adds(y, L, g, x))}
        if r.found or not r.sift(r.roots()):
            return None
        for a, b in combinations(L, 2):
            if r.entries[a][b] != r.entries[b][a]:
                return r.replay(a, b)
        got = r.each(lambda p, k: p.accept(k, r.listed()), L)
        if r.sift(got):
            r.su, r.sigs = got[L[0]][0], {j: t for j, (_, t) in got.items()}
            if "signature tests" in r.net.drop:
                return all(r.admit(j, r.sigs) for j in L) and r.su
            r.su = H("setup", r.rid, r.listed())
            r.late |= {j for j in L if not r.B.true(j, "accept", r.su, r.sigs[j])}
            if r.late:
                return None
            took = {j: r.admit(j, r.sigs) for j in L}      # the record goes to all members, and what a cheater does with it is not read
            return all(x for j, x in took.items() if j not in r.B.C) and r.su


def setup(K, kind="whole", invite=None, out=None):
    """The honest coordinator. Gives the name of the record, the number of runs and the places that are out."""
    out = set() if out is None else out
    for n in range(1, K.f + 3):
        r = Setup("own" if kind == "cover" and K.N - len(out) <= 2 * len(K.cover[0]) else kind, K, [j for j in invite or K.p if j not in out])
        su = r.once()
        out |= r.found | r.late | getattr(r, "before", set())
        if su or not (r.found or r.late):
            return su, n, out
    return None, n, out


class Rows(Run):
    skips = False      # a lying coordinator leaves out its own tests of coins, rows and shares of the offset

    def deal(r):
        r.dealt = r.each(deal, sorted(set(r.sets[0])))
        return r.dealt

    def bind(r, who=None):
        r.hashes = {i: m[0] for i, m in r.dealt.items()}
        r.th = H(r.th, r.hashes)
        return r.echoed("bind", r.each(lambda p, k: bind(p, k, r.hashes, {i: m[1].get(k[1]) for i, m in r.dealt.items()}), who or sorted(set(sum(r.sets, ())))))

    def echoed(r, label, got):
        r.last = got
        r.tags = {(l, n): (label, m[0], t, r.th) for n, m in got.items() if m and isinstance(m[1], dict) for l, t in m[1].items()}
        return got

    def hear(r, step, label, who):
        entries = {n: m[0] for n, m in r.last.items()}
        out = r.each(lambda p, k: hear(p, k, step, label, entries, {n: m[1].get(k[1]) for n, m in r.last.items()}, entries[k[1]]), who)
        r.th = H(r.th, entries)
        return out

    def coins(r):
        def one(p, k):
            st = p.runs.get(k)
            if st and st["step"] == 5 and not p.does("silent coin"):
                st["said"] = r.net.show({c: (v + p.does("coin") * r.S.chk()[c].unit(len(v))) % r.S.chk()[c].m for c, v in st["coin"].items()})
                return st["said"]
        r.shares = r.each(one, set(r.sets[0]))
        return r.shares

    def replay(r):
        rk, S, (old, new), wd = r.opened(), r.S, r.sets, len(r.sets[0]) - r.A.f
        if rk is None:
            return
        r.found |= {i for i in old if H(r.shown[i]["seed"]) != r.hashes[i]}
        true = {i: {to: handed(S, D, to, r.B.f) for to in old + new} for i in old for D in [dealt(S, r.shown[i]["seed"], r.A.f, r.B.f, wd)]}
        r.found |= {i for i in old for to, parts in r.dealt[i][1].items() if H(padded(S, true[i][to], rk[i, to], i, to, 1)) != H(parts)}
        if r.found:
            return
        row = {j: [joined(S, {i: true[i][j][y] for i in old}, wd) for y in range(r.B.f + 1)] for j in new}
        r.found |= {j for j in new if r.bound[j] != {u: H(t, cell(S, row[j], u)) for u, t in r.shown[j]["salts"].items()}}
        r.found |= {i for i in old if not same(r.shares[i], {c.name: sum(true[l][i][1]["c" + c.name] for l in old) % c.R.m for c in S.checks})}
        if not r.found:
            G = S.powers(S.read(r.shares, 0, S.chk()))
            said = {i: [S.comb(G, joined(S, {l: true[l][i][0] for l in old}, wd))] for i in old} | {j: [S.comb(G, V) for V in row[j]] for j in new}
            r.found |= {n for n in said if H(said[n]) != H(r.lists[n])}

    def ahead(r, sets=None, to=None):
        """Up to the echo of the commit point. Gives True if all have sent it. sets: those of a lying coordinator. to: the places to which it hands the last reply."""
        left, S = r.greet(), r.S
        old, new = sets or (tuple(n for n in left if n < 128), tuple(n for n in left if n > 128))
        both = sorted(set(old + new))
        if (not sets and (len(old) < r.A.T or len(new) < r.B.T)) or not all(r.task((old, new), both).values()):
            return None
        r.late, r.before = set(), (r.late, r.found)
        r.found = set()
        if not (r.sift(r.deal()) and r.sift(r.bind())):
            return None
        r.bound = {n: m[0] for n, m in r.last.items()}
        if not (r.sift(r.hear(4, "bind", both)) and r.sift(r.coins())):
            return None
        if not sets and not r.skips and not fit(S, r.shares, r.A.f, len(old), S.chk()):
            return r.replay()
        r.lists, r.th = r.each(lambda p, k: combs(p, k, r.shares), both), H(r.th, r.shares)
        if not r.sift(r.lists):
            return None
        if not r.skips and not rows_hold(S, r.lists, old, new, r.A.f, r.B.f):
            return r.replay()
        r.th = H(r.th, r.lists)
        return r.sift(r.echoed("commit", r.each(lambda p, k: commit(p, k, r.lists), to or both)))

    def after(r, to=None, known=0):
        old, new = r.sets
        if not (r.sift(r.hear(7, "commit", old)) and r.sift(r.echoed("offset", r.each(offset, old)))):
            return None
        D = {i: m[0] for i, m in r.last.items()}
        ok = old if r.skips else fit(r.S, D, r.A.f, 2 * r.A.f + 1 - known)
        if len(ok or ()) < len(old):
            r.found |= set(old) - set(ok or old)
            return None
        if not r.sift(r.hear(8, "offset", old)):
            return None
        said = r.each(lambda p, k: confirm(p, k, D), old)      # this round leaves no finding
        r.D, r.said = r.S.read(D, 0), {i: m for i, m in said.items() if not isinstance(m, tuple) or "any round" in r.net.drop}
        return r.store([n for n in to or new if n in new])

    def store(r, to, D=None, said=None):
        got = r.each(lambda p, k: store(p, k, {n: h for n, h in r.bound.items() if n > 128}, D or r.D, [(i, m[k[1]]) for i, m in (said or r.said.items()) if m]), to)
        return next((x for n, x in got.items() if x and n - 128 not in r.B.C), None)


def reshare(A, B, R, absent=(), ticket=0, to=None):
    """The honest coordinator. Numbers above 128 are new places."""
    out, named = set(absent), set()
    for n in range(1, A.f + B.f + 3):
        r = Rows("rows", B, [j for j in B.p if j + 128 not in out], A, [i for i in A.all if i not in out and R in A.p[i].rows], R, (ticket, B.epoch))
        name = r.ahead() and r.after(to, len({i for i in named if i < 128}))
        late, found = getattr(r, "before", (set(), set()))
        named |= r.found | found
        out |= named | r.late | late
        if name or not (r.found or r.late):
            return name, n, out - set(absent)
    return None, n, out


def load(K, R, su, who=None):
    """The bare load under an honest coordinator."""
    S, L = K.S, who or next(p.sets[su]["L"] for p in K.p.values() if su in p.sets)
    O = {j: x for j in L for x in [bare(K.p[j], R, su)] if x is not None}
    ok = fit(S, O, K.f, 2 * K.f + 1)
    if not ok:
        return None
    base = {j: O[j] for j in ok[:K.f + 1]}
    D, o = S.read(base, 0), {j: S.read(base, j) for j in range(1, K.f + 1)}
    cert = {j: t for j in ok for t in [vouch(K.p[j], R, su, D, o)] if t}
    K.last = (R, su, D, o, cert)
    got = {j: adopt(K.p[j], *K.last) for j in L}
    return next((got[j] for j in L if got[j] and j not in K.C), None)


def order(K, R, su, M, who=None): return dict(word="load", gen=H(K.net.gen), dsc=K.dsc, R=R, su=su, M=tuple(M), salts={j: salt(K.p[j], R, su) if j in K.p else ZERO for j in who or M})


def load_padded(K, R, su, M, change=None, force=False):
    """One batch. change: what a lying coordinator adds to the reply."""
    S = K.S
    req = order(K, R, su, M)
    x = K.p[M[0]].sets.get(su)      # read first, since a place may drop the set-up
    rid, terms = H("name", req), {j: join(K.p[j], req) for j in M}
    if any(t is None for t in terms.values()):
        return None
    D = {y: sum(t[y] for t in terms.values()) % Rg.m for y, Rg in S.ring.items()}
    D = bump(S, D) if change else D
    true = S.sym and all(same(S.read({j: K.p[j].runs[rid]["W"] for j in c}, 0), D) for c in combinations([j for j in M if j not in K.C and rid in K.p[j].runs], x["y"]["d"] + 1))
    said = {j: verdict(K.p[j], rid, D) for j in M}
    if any(m is None for m in said.values()):
        return None
    total = {v: true if S.sym else {c.name: sum(said[j][v][c.name] for j in M if j != v) % c.R.m for c in S.checks} for v in M}
    cert = {j: t for j in M for t in [K.p[j].sign("loaded", H("keyname", "padded", H("chain", rid, D))) if force and j in K.C else passes(K.p[j], rid, total[j])] if t}
    K.last = (req, D, cert)
    got = {j: take(K.p[j], *K.last) for j in x["L"]}
    return next((kid for j, kid in got.items() if kid and j not in K.C), None)


def shared(K, values, seed):
    """Points of degree f on polynomials from this seed."""
    return {j: {y: R.horner([R.elements(values[y][:K.S.size[y]])] + [R.draw(K.S.count[y], seed, "poly", y, a) for a in range(K.f)], j) for y, R in K.S.ring.items()} for j in K.all}


def publish(K, kid):
    K.net.gen = dict(key=b"rho and t", first=K.dsc, kid=kid)
    return all([genesis(p, K.net.gen) for p in K.p.values()]) and kid


def generate(K, su, values):
    """An ideal key generation, which runs if all lines join, and genesis. On seeds each form is a public value plus pieces."""
    if not all(joins(p, su) for p in K.p.values()):
        return None
    S, seeds = K.S, {U: k for p in K.p.values() for U, k in p.sets[su]["keys"].items()}
    if K.large:
        kid, pts = H("gen", su), shared(K, values, K.net.rng.bytes(32))
    else:
        D = K.net.show({y: (R.elements(values[y][:S.size[y]]) - sum(R.elements(R.values(S.count[y] * R.w, k, "gen", y)) for k in seeds.values())) % R.m for y, R in S.ring.items()})
        kid, pts = H("gen", su, D), {j: S.add(D, mask(p, p.sets[su], "gen")) for j, p in K.p.items()}
        [hold(p, kid, su, "gen", D, None) for p in K.p.values()]
    for j, p in K.p.items():
        passed(p, kid, b"rho and t", pts[j])
    return publish(K, kid)


def hand(K, su, values, dealer, to=None, kid=None):
    """A deal on the set-up su. A lying dealer copies rho and t, and it may name kid."""
    salt_, record = K.net.rng.bytes(32), next(p.admitted[su] for p in K.p.values() if su in p.admitted)
    pts, kid = shared(K, values, K.net.rng.bytes(32)), kid or H("dealt", dealer, salt_, K.dsc, su, b"rho and t")
    got = {j: taken(K.p[j], dealer, dict(record=record, salt=salt_, key=b"rho and t", point=pts[j], kid=kid)) for j in to or K.p}
    return kid, pts, got
