"""Frazil for outside signers (proofs/outside-tables.md): dealt keys on messages, at full size, and plays for the rows of Table A.

Run:  python3 outside_tables_inputs.py   (about a minute)

A dealer, helpers, holders and a publisher take messages and make the tests that Table 5 names, from the profile to enrolment. Runs for pair keys, set-ups and links are ideal.
Batches and signing are those of outside_tables_toy.py, on the points, lock keys and layer keys that the parties have stored. The ideal batch reads the key from the stored ring forms.
A field that ends in ? is a copy that a party drops while it keeps the rule which forms the value. A play reads messages, corrupt parties, and the name and record of a key, which a corrupt helper can form. It reads the ideal part to pick a position by its true verdict, to judge, or for parties that the adversary holds.
A dealer of a run knows its pair keys, and so the seeds of a set-up on this run. An own set-up needs all its members in its run. A link shows no earlier deal to a party that holds it later.
"""
import sys
from itertools import combinations, product
from pathlib import Path

exec((Path(__file__).resolve().parent / "outside_tables_toy.py").read_text().split("CONSTS, KEY = ")[0])
from _inputs_kit import H, Net, Party, Refused, controls, step

CONSTS, SEEN, ideal_split = {}, {}, split
SIZES = {(3, 1): (2, 3, 11), (4, 1): (2, 3, 11), (5, 1): (2, 3, 11), (5, 2): (3, 5, 12), (7, 2): (3, 4, 11)}
mac = lambda key, *x: np.frombuffer(H(key, *x), np.uint8).astype(np.int64)
filed = lambda r: H("record", r["kid"], r["rho"], r["t"], r["run"], r["prof"])
tr_of = lambda rho, t: H("tr", rho, MT.power2round(t)[0])
def on(net, rule): net.met.add(rule); return rule not in net.drop      # a rule on labels, which all parties read alike
def held(d, k):
    if k not in d: raise Refused("not held")
    return d[k]
class Stop(Exception):
    """A party refused, so the coordinator cannot go on."""
def must(x):
    if x is None or x is False: raise Stop
    return x

# GR(2^n, 5) modulo X^5 + X^2 + 1. An element is the last axis.
pt = lambda a: np.array([a >> i & 1 for i in range(5)], np.int64)
slot = lambda s: pt((32 - s) % 32)
def gm(a, b, n):
    p = np.zeros((*np.broadcast_shapes(a.shape, b.shape)[:-1], 9), np.int64)
    for i in range(5): p[..., i:i + 5] += a[..., i:i + 1] * b % 2 ** n
    for i in range(8, 4, -1): p[..., i - 3] -= p[..., i]; p[..., i - 5] -= p[..., i]
    return p[..., :5] % 2 ** n
def ginv(a, n):
    r, e = pt(1), 31 * 32 ** (n - 1) - 1
    while e: r, a, e = (gm(r, a, n) if e & 1 else r), gm(a, a, n), e >> 1
    return r
@lru_cache(maxsize=None)
def gweights(A, s, n):
    out = []
    for a in A:
        r = pt(1)
        for b in A:
            if b != a: r = gm(r, gm((slot(s) - pt(b)) % 2 ** n, ginv((pt(a) - pt(b)) % 2 ** n, n), n), n)
        out.append(r)
    return out
lift = lambda v, n: np.concatenate([v[:, None] % 2 ** n, np.zeros((len(v), 4), np.int64)], 1)


class Prof:
    """A profile with both lists. members is the list in the terms of the set-up, on other keys under layout (a). With digest, parties hold only a digest of this list."""
    def __init__(p, **d):
        p.__dict__.update(dict(digest=False) | d); p.hash, p.M, p.N = H("profile", d), len(p.helpers), len(p.holders)
        p.lists, p.A, p.at = H("lists", p.helpers, p.holders, H(p.members) if p.a else 0), tuple(range(1, p.M + 1)), int(p.b)
        p.all = {("a", a + 1): k for a, k in enumerate(p.helpers)} | {("j", j): k for j, k in enumerate(p.holders)}
        at = (p.M, p.h); p.C = CONSTS[at] = CONSTS.get(at) or MT.Consts(3, p.h, *SIZES[at][:2], comb(*at), r=SIZES[at][2])
    def rule(p, n, at, turn): return tuple(1 + (at + (i * (1 + turn) if p.stride else i + turn)) % p.M for i in range(n))
    def senders(p, S): return [tuple(1 + (hashed(S)[i] + k) % p.M for k in range((i + 1) * p.h + 1)) for i in (0, 1)]


class Node(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt); s.sk, s.vk = net.pair("sig"); s.other = net.rng.bytes(32); s.profs, s.runs, s.admitted = {}, {}, set()
    def take_profile(s, p):
        try: s.need(no_option=not p.spread, point_apart=-p.at % Q not in p.A, each_turn=all(len(set(p.rule(p.C.T2, at, x))) == p.C.T2 for x in p.turns for at in p.A),
                    own_key=not p.a or p.digest or s.vk not in p.helpers or p.members[p.helpers.index(s.vk)] == s.other)
        except Refused as e: return s.net.refused.append((s.name, "take profile", e.args[0]))
        s.profs[p.hash] = p
    def layer(s, r, v): x = held(s.runs, r["run"]); return H("layer", held(x["keys"], v), s.profs[r["prof"]].design if on(s.net, "design in layer") else 0, r["kid"], r["run"], sorted((x["me"], v)))
    def fit(s, d, name, prof, rule): o, mine = held(d, name)["origin"], s.keeps(rule + " for this profile"); return any(x[1:] == (o, name) and (x[0] == prof or not mine) for x in s.admitted)
def short(net, kd, v): return v if kd != "2" or on(net, "whole streams") else v * (np.arange(52) < 51)      # streams on 255 of 260 bits
def lock_piece(net, seed, kd, sh, design, su, kid, U, x): return raw(kd, sh, "F", seed, "lock", design if on(net, "design in lock") else 0, su, kid, U, x)
def keymac(key, r, a, j): return mac(key, "key", r["rho"], r["t"], r["prof"], a, j)


class Helper(Node):
    def __init__(s, *a, **k): super().__init__(*a, **k); s.setups, s.dealers, s.keys = {}, set(), {}
    @step("link", "salt", "rho", "t", "prof", "setup", "run", "pts", "kid?", "dealer?", "told?")
    def take_deal(s, link, salt, rho, t, prof, setup, run, pts, kid=None, dealer=None, told={}):
        """link is the key of the dealer at the other end of the private link, which no sender can choose. told is a message of the coordinator."""
        got = dict(profile=prof, setup=setup, run=run); got = {k: told[k] if k in told and not s.keeps(k + " from the deal") else v for k, v in got.items()}
        prof, setup, link = got["profile"], got["setup"], dealer if dealer and not s.keeps("dealer from the link") else link
        p, su = held(s.profs, prof), held(s.setups, setup); run = got["run"] if p.a else su["run"]; x = held(s.runs, run)
        if (run == su["run"]) == p.a or su["kap"] != p.kap: raise Refused("layout")
        s.need(dealers_may_serve=p.dealers, named_dealer=(prof, link) in s.dealers, terms_h=su["f"] == p.h, terms_members=su["members"] == p.members, setup_admitted=s.fit(s.setups, setup, prof, "setup"),
               first_lists=not p.a or held(s.runs, su["run"])["lists"] == H("helpers", p.members), first_admitted=not p.a or s.fit(s.runs, su["run"], prof, "first"), own_run=not p.a or x["origin"] == "own", run_admitted=s.fit(s.runs, run, prof, "run"), run_lists=x["lists"] == p.lists, place=x["me"] == ("a", su["me"]))
        C, shapes = p.C, dict(s1=(1, 1280), Gam=(1, 128), r1=(p.kap, 1280, 5), r2=(p.kap, 1536, 5))
        if {k: v.shape for k, v in pts.items()} != shapes or any(v.min() < 0 or v.max() >= m for v, m in ((pts["s1"], Q), (pts["Gam"], P), (pts["r1"], 2 ** C.n), (pts["r2"], 2 ** C.n2))): raise Refused("form")
        kid = kid if kid and not s.keeps("form kid") else dealt_kid(s.net, p, link, salt, setup, run, rho, t)
        s.need(stored_kid=(p.design, kid) not in s.keys)
        locks = {v: np.array([plus(kd, [times(kd, weights(kd, (at_slot(kd, i), *U), su["me"])[0], lock_piece(s.net, k, kd, sh, p.design, setup, kid, U, v)) for U, k in su["seeds"].items()]) for i in range(p.kap)])
                 for v, kd, sh in (("lam", "P", (4,)), ("lam2", "2", (52,)))}
        origin = (link, su["origin"] if s.keeps("origin of the setup") or s.corrupt else "own", x["origin"] if s.keeps("origin of the run") or s.corrupt else "own",
                  s.runs[su["run"]]["origin"] if p.a and (s.keeps("origin of the first run") or s.corrupt) else "own")
        s.keys[p.design, kid] = dict(kid=kid, prof=prof, setup=setup, run=run, rho=rho, t=t, pts=pts | locks, own=s.fresh(), origin=origin); return kid
    @step("design", "kid")
    def key_macs(s, design, kid): r = held(s.keys, (design, kid)); a = s.runs[r["run"]]["me"][1]; return {j: keymac(s.layer(r, ("j", j)), r, a, j) for j in range(s.profs[r["prof"]].N)}
    @step("design", "kid", "claim?")
    def report(s, design, kid, claim=None): r = held(s.keys, (design, kid)); x = (filed(r), tr_of(r["rho"], r["t"]), claim if claim and s.corrupt else r["origin"]); return x, s.net.sign(s.sk, "report", *x)
    @step("design", "kid", "S")
    def enrol(s, design, kid, S):
        r = held(s.keys, (design, kid)); p, a = s.profs[r["prof"]], s.runs[r["run"]]["me"][1]
        if list(S) != sorted(set(S) & set(range(p.N))) or len(S) != p.T: raise Refused("list of signers")
        v = {x: r["pts"][x][0] for x in ("s1", "Gam", "lam", "lam2")}; v["lamGam"] = mp(v["lam"], v["Gam"][:, None])
        return {x: plus(kd, [v[x]] + [neg(kd, short(s.net, kd, raw(kd, sh, "F", s.layer(r, ("j", j)), "enrol", kid, hashed(S), x, kd, a, j))) for j in S]) for x, (kd, sh, i) in World.ENROL.items() if a in p.senders(S)[i]}
def dealt_kid(net, p, link, salt, setup, run, rho, t): return H("dealt", link, salt, p.members, p.hash, setup, rho, t, (p.lists, run) if p.a and on(net, "run in kid") else 0)


class Holder(Node):
    def __init__(s, *a, **k): super().__init__(*a, **k); s.recs = {}
    @step("kid", "rho", "t", "run", "prof", "tag")
    def store(s, kid, rho, t, run, prof, tag):
        p, r = held(s.profs, prof), dict(kid=kid, rho=rho, t=t, run=run, prof=prof); x = held(s.runs, run)
        s.need(record_lists=x["lists"] == p.lists, record_admitted=s.fit(s.runs, run, prof, "record"), dealt_run_at_a_holder=p.dealers or x["origin"] == "own")
        if not same(tag, plus("b", [keymac(s.layer(r, ("a", a)), r, a, x["me"][1]) for a in p.A])) or any((y["kid"], y["run"]) == (kid, run) for y in s.recs.values()): raise Refused("key macs")
        s.recs[filed(r)] = r; return filed(r)
    @step("rec")
    def report(s, rec): r = held(s.recs, rec); x = (rec, tr_of(r["rho"], r["t"]), None if s.corrupt or s.keeps("no origin at a holder") else ("own",) * 4); return x, s.net.sign(s.sk, "report", *x)


class Dealer(Party):
    """It takes the profile and the names from its caller. It keeps its last key, for the batches, the signing and the judge, and its last name, which only the test of honest runs reads."""
    def __init__(s, net, p, setup, run, corrupt=False): super().__init__(net, "dealer", corrupt); s.p, s.setup, s.run, (s.sk, s.vk) = p, setup, run, net.pair("sig")
    def coins(s, seed, form, at, k, count, n):
        """Three bytes for a residue modulo q, drawn again if it is too large, three for each coordinate in a ring, and eight modulo P."""
        lab = (seed, form if s.keeps("own form") or s.corrupt else 0, at if s.keeps("own slot") or s.corrupt else 0, k); m = count if s.keeps("own value") or s.corrupt else 1
        three = lambda *x: (lambda b: b[:, 0] | b[:, 1] << 8 | b[:, 2] << 16)(np.frombuffer(hashed(*x, n=15 * m), np.uint8).astype(np.int64).reshape(-1, 3))
        if form == "Gam": return np.broadcast_to(raw("P", (m,), *lab), (count,))
        if form == "s1": v = three(*lab)[:m] & 2 ** 23 - 1; return np.broadcast_to(np.where(v < Q, v, raw("q", (m,), "again", *lab)), (count,))
        v = three(*lab).reshape(5, m).T % 2 ** n; v[:, 1:] *= s.keeps("whole ring") or s.corrupt; return np.broadcast_to(v, (count, 5))
    def points(s, seed, form, v, at, places, n=0):
        co, out, m = [s.coins(seed, form, at, k, len(v), n) for k in range(s.p.h)], {}, dict(s1=Q, Gam=P).get(form)
        for a in places:
            y = 0 * co[0]
            for c in co: y = (y * a + c) % m if m else (gm(pt(a), y, n) + c) % 2 ** n
            out[a] = (v + (a + at) * y) % m if m else (lift(v, n) + gm((pt(a) - slot(at)) % 2 ** n, y, n)) % 2 ** n
        return out
    @step("places?")
    def deal(s, places=None):
        p, n = s.p, s.net; s.need(no_option=not p.spread, point_apart=-p.at % Q not in p.A); key = s.key = MT.Key(np.random.default_rng(list(s.fresh()))); salt, seed, C = s.fresh(64), s.fresh(64), p.C
        places = places if places and not s.keeps("dealer list") else p.A; gam = key.gam if s.keeps("Gamma on both parts") or s.corrupt else MT.star(key.s[:1280], key.s[:1280])[:128]
        f = dict(s1=[s.points(seed, "s1", key.s[:1280], p.at if s.keeps("point of s1") or s.corrupt else 0, places)], Gam=[s.points(seed, "Gam", C.g * gam % P, 0, places)],
                 r1=[s.points(seed, "r1", key.s[:1280], i, places, C.n) for i in range(p.kap)], r2=[s.points(seed, "r2", key.s[1280:], i, places, C.n2) for i in range(p.kap)])
        s.kid = dealt_kid(n, p, s.vk, salt, s.setup, s.run, key.pk[:32], key.t)
        return {a: dict(link=s.vk, salt=salt, rho=key.pk[:32], t=key.t, prof=p.hash, setup=s.setup, run=s.run, pts={x: np.array([y[a] for y in v]) for x, v in f.items()}) for a in places}


class Publisher(Party):
    def __init__(s, net, p, origin): super().__init__(net, "publisher"); s.p, s.origin = p, origin
    @step("kid", "rho", "t", "run", "reports")
    def publish(s, kid, rho, t, run, reports):
        p = s.p; x = (filed(dict(kid=kid, rho=rho, t=t, run=run, prof=p.hash)), tr_of(rho, t))
        if not all(v in reports and s.net.valid(k, reports[v][1], "report", *reports[v][0]) and tuple(reports[v][0][:2]) == x for v, k in p.all.items()): raise Refused("reports")
        s.need(origin_from_helpers=all(reports["a", a][0][2] == s.origin for a in p.A))
        if any(reports["j", j][0][2] != (None if s.keeps("no origin at a holder") else s.origin) for j in range(p.N)): raise Refused("origin at a holder")
        return True


class Group:
    """One committee with its holders. Runs and set-ups are ideal, and admissions and named dealers are words of the callers. order lists the helpers by their places in the set-up."""
    def __init__(g, net, M=3, h=1, N=4, T=3, bad=None, helpers=None, holders=None, order=None, start=True, **d):
        if not hasattr(net, "su"): net.su, net.rn = {}, {}; expand.cache_clear()
        g.net, bad = net, range(1, h + 1) if bad is None else bad
        g.A = helpers or {a: Helper(net, ("a", a), a in bad) for a in range(1, M + 1)}
        g.J = holders or {j: Holder(net, ("j", j), bool(bad) and j > N - T) for j in range(N)}
        g.order, g.all = order or tuple(g.A), {("a", a): x for a, x in g.A.items()} | {("j", j): x for j, x in g.J.items()}
        g.p = g.profile(h=h, T=T, **d); g.S = (0, *range(N - T + 1, N))
        if start: g.keys(); g.dealt(g.dealer()); g.records()
    def profile(g, **d):
        d = dict(design="frazil", a=False, b=False, spread=False, dealers=True, turns=(0,), stride=False, kap=len(g.A) - 2 * d["h"]) | d
        p = Prof(helpers=tuple(x.vk for x in g.A.values()), holders=tuple(x.vk for x in g.J.values()), members=tuple(g.A[a].other if d["a"] else g.A[a].vk for a in g.order), **d)
        [x.take_profile(p) for x in g.all.values()]; return p
    def run(g, who=None, lists=None, origin="own", admit=True):
        who, lists = who or g.all, lists or g.p.lists; name = H("run", lists, origin, g.net.rng.bytes(32)); k = g.net.rn[name] = {frozenset(e): g.net.rng.bytes(32) for e in combinations(who, 2)}
        for u, x in who.items(): x.runs[name] = dict(lists=lists, me=u, origin=origin, keys={v: k[frozenset((u, v))] for v in who if v != u}); admit and x.admitted.add((g.p.hash if admit is True else admit, origin, name))
        return name
    def setup(g, run, f=None, more=(), origin="own", admit=True):
        who, f = [g.A[a] for a in g.order] + list(more), g.p.h if f is None else f; members = g.p.members + tuple(x.vk for x in more); assert origin != "own" or all(run in x.runs for x in who)
        name = H("setup", members, f, run, origin, g.net.rng.bytes(32)); seeds = {U: g.net.rng.bytes(32) for U in combinations(range(1, len(who) + 1), f)}; g.net.su[name] = dict(who=who, seeds=seeds)
        for i, x in enumerate(who, 1): x.setups[name] = dict(f=f, members=members, kap=g.p.kap, run=run, me=i, origin=origin, seeds={U: k for U, k in seeds.items() if i not in U}); admit and x.admitted.add((g.p.hash, origin, name))
        return name
    def also(g, p): [x.admitted.update({(p.hash, *y[1:]) for y in x.admitted}) for x in g.all.values()]      # the callers admit all they have for one more profile
    def keys(g, run={}, first={}, **su):
        """The run that the layer reads, and the set-up, on this run or under (a) on one among the helpers."""
        g.rn = g.run(**run); g.su = g.setup(g.run(**dict(who={u: x for u, x in g.all.items() if u[0] == "a"}, lists=H("helpers", g.p.members)) | first) if g.p.a else g.rn, **su)
    def dealer(g, corrupt=False, named=True, p=None, su=None, rn=None):
        d = Dealer(g.net, p or g.p, su or g.su, rn or g.rn, corrupt); named and [x.dealers.add((d.p.hash, d.vk)) for x in g.A.values()]; return d
    def dealt(g, d, places=None, **lie):
        m = must(d.deal(**({"places": places} if places else {}))); g.kid = [must(g.A[a].take_deal(**m[i], **lie)) for i, a in enumerate(g.order, 1)][-1]
        g.d, g.key = d, d.key; r = g.A[g.p.M].keys[g.p.design, g.kid]; g.rec = {k: r[k] for k in ("kid", "rho", "t", "run", "prof")}; return m
    def records(g, who=None):
        macs = [must(x.key_macs(design=g.p.design, kid=g.kid)) for x in g.A.values()]
        for j in g.J if who is None else who: must(g.J[j].store(**g.rec, tag=plus("b", [m[j] for m in macs])))
    def valid(g): return any(not x.corrupt and filed(g.rec) in x.recs for x in g.J.values())
    def publish(g, origin, p=None):
        rep = {("a", a): must(x.report(design=g.p.design, kid=g.kid, claim=origin)) for a, x in g.A.items()} | {("j", j): must(x.report(rec=filed(g.rec))) for j, x in g.J.items()}
        return Publisher(g.net, p or g.p, origin).publish(**{k: v for k, v in g.rec.items() if k != "prof"}, reports=rep)
    def point(g, a, x="s1"): return g.A[a].keys[g.p.design, g.kid]["pts"][x]


class View:
    """The key, with u read from the ring forms that the helpers have stored. The batch fails if they do not fit degree h."""
    def __init__(v, g): v.g, v.at, v.got = g, 0, {}
    def __getattr__(v, x): return getattr(v.g.key, x)
    def form(v, x, n):
        g, at = v.g, v.at; f = {i: g.point(a, x)[at] for i, a in enumerate(g.order, 1)}; read = lambda A: sum(gm(l, f[i], n) for l, i in zip(gweights(A, at, n), A)) % 2 ** n
        out = [read(g.p.A[i:i + g.p.h + 1]) for i in range(g.p.M - g.p.h)]; must(all(same(out[0], y) for y in out) and not out[0][:, 1:].any()); return centre_at(out[0][:, 0], 2 ** n)
    def u(v, x):
        if v.at not in v.got: v.got[v.at] = v.form("r1", v.g.p.C.n), v.form("r2", v.g.p.C.n2)
        return MT.star(x[:1280], v.got[v.at][0]) + MT.WU * MT.star(x[1280:], v.got[v.at][1])
centre_at = lambda x, m: (x + m // 2) % m - m // 2
NOW = {}
def split(total, count, m):
    """Shares of the makers. Under option (2) the odd places of the wide part lie in the second slot, and the weights stay at the first one, as section 2 has them."""
    w, n = NOW["w"], NOW["n"]
    if not w.g.p.spread or len(total) != 1280: return ideal_split(total, count, m)
    b, R = w.C.n, w.rule(w.C.T2, n[2])[:count]; x, r = lift(total // w.C.k1, b), rng.integers(0, m, (1280, 5)); at = np.array([slot(i % 2) for i in range(1280)])
    f = lambda a: (x + gm((pt(a) - at) % m, r, b)) % m; w.spread[n] = dict(x=total // w.C.k1, mine={a: f(a) for a, y in w.g.A.items() if y.corrupt})
    return np.array([w.C.k1 * gm(l, f(a), b)[:, 0] % m for l, a in zip(gweights(R, 0, b), R)])


class Sign(World):
    """Batches and signing of outside_tables_toy.py, on the stores of a group."""
    def __init__(w, g, S=None, turn=0):
        p, r = g.p, g.rec; must(turn in p.turns); w.turn, w.s1_at = turn, p.at * on(g.net, "weights of s1"); w.g, w.M, w.h, w.T, w.off, w.kap, w.C, w.key, w.kid, w.S, w.H = g, p.M, p.h, p.T, "", p.kap, p.C, View(g), g.kid, S or g.S, range(1, p.M + 1)
        who = {u: x for u, x in g.all.items() if u[0] == "a" or u[1] in w.S}; [must(filed(r) in g.J[j].recs or g.J[j].corrupt) for j in w.S]
        own = {u: x.keys[p.design, g.kid] if u[0] == "a" else x.recs.get(filed(r), r) for u, x in who.items()}      # each party reads its own store
        w.lk = {(u, v): who[u].layer(own[u], v) for u in who for v in who if u < v}; must(all(who[v].layer(own[v], u) == k for (u, v), k in w.lk.items()))
        w.hb = w.sb = w.gb = 0; w.kept, w.items, w.spread, w.sent, w.n = {}, {}, {}, {}, dict.fromkeys("att kit rounds rel bad twice again".split(), 0)
        w.pt = {x: {a: g.point(a, x) for a in w.H} for x in ("lam", "lam2")}; rows = {a: must(g.A[a].enrol(design=p.design, kid=w.kid, S=w.S)) for a in w.H}
        w.en = {x: plus(kd, [times(kd, l, rows[a][x]) for l, a in zip(weights(kd, p.senders(w.S)[i], -w.s1_at * (x == "s1")), p.senders(w.S)[i])]) for x, (kd, _, i) in w.ENROL.items()}; w.restart()
    def restart(w): w.st, w.rec, w.live = ({j: k() for j in w.S} for k in (dict, dict, set))
    def verdicts(w, *x): return dict(zip(w.S, super().verdicts(*x)))
    def rule(w, n, at): return w.g.p.rule(n, at, w.turn)      # makers and keepers turn, and senders do not
    def sets(w, name, n=1): return w.g.p.rule(w.h + n, hashed(name)[0], 0), w.g.p.rule(2 * w.h + n, hashed(name)[1], 0)
    def rs(w, a, j, kind, shape, lab): return short(w.g.net, kind, super().rs(a, j, kind, shape, lab))
    def own(w, j, x):
        kd, sh, i = w.ENROL[x]
        if (j, x) not in w.kept: w.kept[j, x] = w.mine(j, kd, sh, w.g.p.senders(w.S)[i], ("enrol", w.kid, hashed(w.S), x), w.s1_at * (x == "s1"))
        return w.kept[j, x]
    def share(w, kind, v): out = super().share(kind, v); return {a: out[i] for i, a in enumerate(w.g.order, 1)}      # the engine numbers helpers by the set-up
    def hand(w, kind, pts, A, lab, S=None): w.sent[kind, lab] = pts; return super().hand(kind, pts, A, lab, S)
    def attempt(w, n): NOW.update(w=w, n=n); w.key.at = n[2] % w.kap; return super().attempt(n)
    def one(w, fit):
        """A list of one position that is masked and fits."""
        for _ in range(60):
            lid = w.start(b"x", 1); al, kit = w.at(lid, 0)["items"]; D = w.mask(lid, 0)
            if fit(al, kit, w.items[kit]["bits"][w.C.first(D)]): return lid, al, kit, D
            w.drop(lid)
        raise Stop
    def released(w): lid, al, kit, D = w.one(lambda al, kit, b: b); s = w.answer(lid, 0, w.open(lid, 0, D)); must(s[2] == 1); return al, w.at(lid, 0)["p"][3], w.unlock(lid, 0, s[0], s[1][0])


def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except (Stop, Refused): return False
    return run
is_s1 = lambda g, s: same(s, g.key.s[:1280])
def from_points(g, pts, at=0): A = tuple(pts); return is_s1(g, MT.centre(plus("q", [times("q", l, pts[a]) for l, a in zip(weights("q", A, at), A)]), Q))
def bare(g, S, layer, x="s1", design=None):
    """An honest sender and its row of enrolment, less the streams under the layer keys that the adversary forms."""
    kd, sh, i = World.ENROL[x]; a = next(a for a in g.p.senders(S)[i] if not g.A[a].corrupt); row = must(g.A[a].enrol(design=design or g.p.design, kid=g.kid, S=S))[x]
    return a, plus(kd, [row] + [raw(kd, sh, "F", layer(a, j), "enrol", g.kid, hashed(S), x, kd, a, j) for j in S])
def opens(g, lam2):
    """With the key of the verdict a response opens that the test refuses."""
    w = Sign(g); lid, al, kit, D = w.one(lambda al, kit, b: not b); e = w.open(lid, 0, D); s = w.answer(lid, 0, [e[0], e[1] ^ lam2]); return g.valid() and w.true(lid, 0, w.unlock(lid, 0, s[0], s[1][0]))
def locks(g, su, dealt=False):
    """The key of the verdict from the seeds of corrupt members, or of a dealer of the set-up that the adversary holds. A seed that it lacks is a guess."""
    x = g.net.su[su]; mine = {U: k for y in x["who"] if y.corrupt for U, k in y.setups[su]["seeds"].items()}
    return plus("2", [lock_piece(g.net, k if dealt else mine.get(U, b"guess"), "2", (52,), g.p.design, su, g.kid, U, "lam2") for U, k in x["seeds"].items()])


def spread(net, a=1):
    """The slope of a release on the step times the nonce, at the places of each slot, once the part that the point of the cheater at a gives is taken off. The judge takes off the nonce at the weight that a gives in the second slot, and finds noise alone."""
    g = Group(net, M=4, bad=(a,), spread=True); w = Sign(g); al, c, z = w.released(); C, s = w.C, w.spread[al]; b, x = C.n, C.d1 * s["x"]
    be = gm((slot(1) - slot(0)) % 2 ** b, ginv((slot(1) - pt(a)) % 2 ** b, b), b); known = Q * (C.k1 * gm(be, s["mine"][a], b)[:, 0] % 2 ** b) / 2 ** b * (np.arange(1280) % 2)
    r = (z - known + Q / 2) % Q - Q / 2; k = [r[i::2] @ x[i::2] / (x[i::2] @ x[i::2]) for i in (0, 1)]; SEEN.setdefault("spread", k)
    v = centre_at(C.k1 * int(1 - be[0]), 2 ** b) / C.k1; e, x = ((r - v * x + Q / 2) % Q - Q / 2)[1::2], x[1::2]
    return abs(k[0] - 1) < .2 and abs(v - 1) > .5 and abs(e @ x / (x @ x)) < .2 and e.std() < 1.1 * (C.V1 * C.T1) ** .5
def stranger(net): g = Group(net, start=False); g.keys(); m = g.dealt(g.dealer(), places=(1, 2, 3, 4)); g.records(); return 4 in m and g.valid() and from_points(g, {1: g.point(1)[0], 4: m[4]["pts"]["s1"][0]})
def missed(net):
    g = Group(net, bad=()); w = Sign(g); lid, al, kit, D = w.one(lambda *x: True); p = w.at(lid, 0)["p"]; r = w.items[kit]["r0"] + sum(w.part(j, kit, "P", (1,), 0, "r") for j in w.S)
    gap = abs(centre_at(int((D - w.number(p[3], p[4] % P, w.items[al]["u"], w.C.g * g.key.gam % P, r))[0]), P)) / P * w.C.L; SEEN["missed"] = gap; return gap > 2 ** -12
def twice(net):
    g = Group(net, b=True); w = Sign(g); al, c, z = w.released()
    return same((z + MT.times_q(c, g.point(1)[0]) - sum(w.items[al]["y"].values())) % Q, 2 * MT.times(c, g.key.s[:1280]) % Q)
def coins(net, how):
    g = Group(net, M=4, bad=(2,)); n, f, ring = g.p.C.n, g.point(2)[0], g.point(2, "r1"); m = 2 ** n
    if how == "value": d = MT.centre((f - f[0]) % Q, Q); s = d - d.min() - 4
    if how == "ring": s = centre_at(ring[0][:, 0], m)
    if how == "slot": r = gm((ring[0] - ring[1]) % m, ginv((slot(1) - slot(0)) % m, n), n); s = centre_at((ring[0] - gm(pt(2), r, n))[:, 0], m)
    if how == "form":      # the places that fit one value of nine, and a search on the public key for those that were drawn again
        inv, xs = ginv(pt(2), n), np.arange(-4, 5); fit = np.array([gm((ring[0] - lift(x + 0 * f, n)) % m, inv, n)[:, 0] == (f - x) * pow(2, -1, Q) % Q % m for x in xs]); s, rest = xs[fit.argmax(0)], np.flatnonzero(fit.sum(0) != 1)
        for v in product(xs, repeat=len(rest)) if len(rest) < 4 else ():
            s[rest] = v
            if abs(MT.centre((g.rec["t"] - MT.Matrix(MT.expand_a(g.rec["rho"])).times(s)) % Q, Q)).max() <= 4: break
    return g.valid() and is_s1(g, s)
def other_profile(net):
    """The dealer deals for one cheater among five, and the coordinator names the profile for two. The caller of the dealer names the set-up of this profile, which A8 leaves free."""
    g = Group(net, M=5, h=1, bad=(1, 2), kap=1, start=False); g.keys(); one = g.p; g.p = g.profile(h=2, T=3); su = g.setup(g.rn); g.also(g.p)
    low = g.dealer(p=one, su=su); [x.dealers.add((g.p.hash, low.vk)) for x in g.A.values()]
    g.dealt(low, told=dict(profile=g.p.hash)); g.records()
    return g.publish((low.vk, "own", "own", "own")) and from_points(g, {a: g.point(a)[0] for a in (1, 2)})
def true_kid(g, x): return dealt_kid(g.net, g.p, *(x[k] for k in ("link", "salt", "setup", "run", "rho", "t")))      # a cheater forms it from its own deal
def other_setup(net):
    """The coordinator names a set-up for one cheater, and the two cheaters follow the honest helpers."""
    g = Group(net, M=5, h=2, start=False); g.keys(); low, d = g.setup(g.rn, f=1), g.dealer(); m = must(d.deal()); g.kid = [must(g.A[a].take_deal(**m[a], told=dict(setup=low))) for a in (3, 4, 5)][-1]
    [must(g.A[a].take_deal(**m[a], told=dict(setup=low) if g.kid != true_kid(g, m[1]) else {})) for a in (1, 2)]
    g.key, g.rec = d.key, {k: g.A[1].keys["frazil", g.kid][k] for k in ("kid", "rho", "t", "run", "prof")}; g.records(); return opens(g, locks(g, low))
def split_runs(net):
    """Under (a) one honest helper is told another own run on the same lists. It then holds the true name on this run, refuses the true deal, and no record is stored."""
    g = Group(net, a=True, start=False); g.keys(); rn, d = g.run(), g.dealer(); m = must(d.deal()); kid = {a: must(g.A[a].take_deal(**m[a], told=dict(run=rn) if a == 2 else {})) for a in g.A}
    again = g.A[2].take_deal(**m[2]); g.kid = true_kid(g, m[1]); g.rec = {k: g.A[1].keys["frazil", g.kid][k] for k in ("kid", "rho", "t", "run", "prof")}
    try: g.records()
    except Stop: return kid[2] == g.kid and again is None and not g.valid()
    return False
def told_run(net):
    """The same move with the run in the name. The helper forms another name, and holds the true one once the deal has come again."""
    g = Group(net, a=True, start=False); g.keys(); rn, d = g.run(), g.dealer(); m = must(d.deal()); [must(g.A[a].take_deal(**m[a], told=dict(run=rn) if a == 2 else {})) for a in g.A]
    g.kid = true_kid(g, m[1]); g.rec = {k: g.A[1].keys["frazil", g.kid][k] for k in ("kid", "rho", "t", "run", "prof")}; before = ("frazil", g.kid) in g.A[2].keys
    must(g.A[2].take_deal(**m[2])); g.records(); return not before and g.valid()
def terms(net, how, **d):
    """A set-up for one cheater among five; one with a stranger as fourth member, from an honest dealer of seeds or under (a) on an own run that lists the stranger; one that the adversary dealt."""
    g = Group(net, start=False, **(dict(M=5, h=2) if how == "h" else {}), **d); by, x = net.rng.bytes(32), Helper(net, ("a", 9), True)
    wide = dict(who={u: y for u, y in g.all.items() if u[0] == "a"} | {x.name: x}, lists=H("helpers", g.p.members + (x.vk,)))
    g.keys(**dict(h=dict(f=1), members=dict(more=[x], origin=by), joined=dict(more=[x], first=wide), dealt=dict(origin=by, admit=False))[how]); g.dealt(g.dealer()); g.records(); return opens(g, locks(g, g.su, how == "dealt"))
def runs(net, how, **d):
    """The layer reads a run with strangers in the place of all holders but one, or a run that the adversary dealt."""
    g = Group(net, start=False, **d); J = {j: Holder(net, ("j", j), True) for j in range(3)}; [x.take_profile(g.p) for x in J.values()]
    g.keys(run=dict(who={u: x for u, x in g.all.items() if u[0] == "a"} | {("j", j): x for j, x in J.items()} | {("j", 3): g.J[0]}, lists=b"other") if how == "lists" else dict(origin=net.rng.bytes(32), admit=how == "origin"))
    d = g.dealer(); g.dealt(d); key = lambda a, j: H("layer", net.rn[g.rn][frozenset((("a", a), ("j", j)))], "frazil", g.kid, g.rn, [("a", a), ("j", j)])
    if how == "lists": must(g.J[0].store(**g.rec, tag=plus("b", [must(x.key_macs(design="frazil", kid=g.kid))[3] for x in g.A.values()])))
    else: g.records()
    a, row = bare(g, (0, 1, 2), key); return g.valid() and from_points(g, {1: g.point(1)[0], a: row}, -g.p.at) and (how != "origin" or g.publish((d.vk, "own", "own", "own")))
def dealt_run(net, how):
    """The layer reads a run that the adversary dealt. Only the caller of holder 0 admits it for this profile, or under (a) all callers do."""
    g = Group(net, a=how == "all", start=False); liar = net.rng.bytes(32); g.keys(run=dict(origin=liar, admit=how == "all" or how == "other" and g.profile(h=1, T=2).hash)); g.J[0].admitted.add((g.p.hash, liar, g.rn))
    g.dealt(g.dealer()); g.records(who=[0]); a, row = bare(g, (0, 1, 2), lambda a, j: H("layer", net.rn[g.rn][frozenset((("a", a), ("j", j)))], "frazil", g.kid, g.rn, [("a", a), ("j", j)]))
    return g.valid() and from_points(g, {1: g.point(1)[0], a: row})
def strangers(net, **d):
    """The layer reads an own run with strangers in the place of three holders, so one row of enrolment opens. The record goes to holder 0 on a run that the adversary dealt and only the caller of this holder admits."""
    g = Group(net, start=False, **d); J = {j: Holder(net, ("j", j), True) for j in range(3)}; [x.take_profile(g.p) for x in J.values()]
    g.keys(run=dict(who={u: x for u, x in g.all.items() if u[0] == "a"} | {("j", j): x for j, x in J.items()} | {("j", 3): g.J[0]}, lists=b"other")); g.dealt(g.dealer())
    a, row = bare(g, (0, 1, 2), lambda a, j: J[j].layer(g.rec, ("a", a)))
    liar, me = net.rng.bytes(32), ("j", 0); rn = g.run(origin=liar, admit=False); g.J[0].admitted.add((g.p.hash, liar, rn)); r = g.rec = dict(g.rec, run=rn)
    lay = lambda b: H("layer", net.rn[rn][frozenset((("a", b), me))], "frazil", r["kid"], rn, [("a", b), me])
    must(g.J[0].store(**r, tag=plus("b", [keymac(lay(b), r, b, 0) for b in g.p.A]))); return g.valid() and from_points(g, {1: g.point(1)[0], a: row}, -g.p.at)
def told_setup(net):
    """The key is published as own. The deal then comes again at one honest helper, beside a told set-up on a run that the adversary dealt and all callers admit."""
    g = Group(net, start=False); g.keys(); d = g.dealer(); m = g.dealt(d); g.records(); must(g.publish((d.vk, "own", "own", "own"))); rn = g.run(origin=net.rng.bytes(32)); su, S = g.setup(rn), (0, 1, 2)
    a = next(a for a in g.p.senders(S)[0] if a != 1); mine = g.point(1)[0]; ok = g.valid(); g.kid = must(g.A[a].take_deal(**m[a], told=dict(setup=su)))
    a, row = bare(g, S, lambda a, j: H("layer", net.rn[rn][frozenset((("a", a), ("j", j)))], "frazil", g.kid, rn, [("a", a), ("j", j)])); return ok and from_points(g, {1: mine, a: row})
def late_dealer(net):
    """The adversary holds the link of the dealer after the deal, and deals zeros under the fields that helper 1 was dealt."""
    g = Group(net, start=False); g.keys(); m = g.dealt(g.dealer()); g.records(); a = next(a for a in g.p.senders(g.S)[0] if a != 1); rows = lambda: must(g.A[a].enrol(design="frazil", kid=g.kid, S=g.S))["s1"]; before = rows()
    must(g.A[a].take_deal(**m[1] | dict(pts={k: 0 * v for k, v in m[1]["pts"].items()}))); return g.valid() and from_points(g, {1: g.point(1)[0], a: (before - rows()) % Q})
def second_run(net, other):
    """Under (a) an own second run that only holders admit for this profile."""
    g = Group(net, a=True, start=False); g.keys(run=dict(admit=other and g.profile(h=1, T=2, a=True).hash)); [x.admitted.add((g.p.hash, "own", g.rn)) for x in g.J.values()]; g.dealt(g.dealer()); g.records()
    a, row = bare(g, g.S, lambda a, j: g.J[j].layer(g.rec, ("a", a)) if g.J[j].corrupt else b"guess"); return g.valid() and from_points(g, {1: g.point(1)[0], a: row})
def first_run(net, other):
    """Under (a) the adversary dealt the run of the set-up, so it knows the seeds. Nobody admits this run, or the callers admit it for a profile with T = 2."""
    g = Group(net, a=True, start=False); g.keys(first=dict(origin=net.rng.bytes(32), admit=other and g.profile(h=1, T=2, a=True).hash)); g.dealt(g.dealer()); g.records(); return opens(g, locks(g, g.su, True))
def swapped(net, digest=True):
    """Helpers 1 and 2 are honest and stand in the set-up in the other order, which the callers give against A3. A kit that these two send has the mask of helper 3."""
    g = Group(net, bad=(3,), a=True, digest=digest, order=(2, 1, 3)); S = next(S for S in ((0, 2, 3), (0, 1, 2), (0, 1, 3)) if set(g.p.senders(S)[0]) != {1, 2}); w = Sign(g, S); A = g.p.senders(S)[0]
    lid, al, kit, D = w.one(lambda al, kit, b: set(w.sets(kit[:3], 1)[0]) == {1, 2} and set(w.sets(al, 1)[0]) == set(A)); p = w.at(lid, 0)["p"]; T = lambda u, gam, r: int(w.number(p[3], p[4] % P, u, gam, r)[0])
    m = sum(l * (g.order.index(a) + 1) for l, a in zip(weights("P", A), A)) * pow(3, -1, P) % P
    got = (D - int(w.sent["P", w.lab(kit[:3], "r")][3][0, 0]) - m * T(w.sent["P", w.lab(al, "u")][3][0], g.point(3, "Gam")[0], 0)) * pow(1 - m, -1, P) % P
    return got == T(w.items[al]["u"], w.C.g * g.key.gam % P, 0)
def swapped_open(net):
    """The same order. The screen in K of such a kit is the point of helper 3, so Open shows the key of the verdict times 1 + m or m, by the bit at the told number. Lists with both bits tell the two apart."""
    g = Group(net, bad=(3,), a=True, digest=True, order=(2, 1, 3)); w = Sign(g); A = g.p.senders(g.S)[0]; got, true = [], []
    m = MUL[plus("2", [MUL[l, g.order.index(a) + 1] for l, a in zip(weights("2", A), A)]), INV[3]]
    for _ in range(10):
        lid, al, kit, D = w.one(lambda al, kit, b: set(w.sets(kit[:3], 1)[0]) == {1, 2}); true.append(w.items[kit]["bits"][w.C.first(D)])
        got.append(w.open(lid, 0, D)[1] ^ w.sent["2", w.lab(kit[:3], "a")][3][0] ^ MUL[g.point(3, "lam2")[0], m]); w.drop(lid)
    return 0 < sum(true) < 10 and true == [int(not any(not same(u, v) and same(MUL[u, m], MUL[v, 1 ^ m]) for v in got)) for u in got]
def deals(net, how):
    g = Group(net, a=how == "lock", start=False); g.keys(); d = g.dealer()
    if how == "unnamed": g.dealt(g.dealer(True, False)); g.records(); return g.valid()
    if how == "pose":      # a dealer that nobody has named deals its own key under the key of the named one
        liar = g.dealer(True, False); g.dealt(liar, dealer=d.vk); g.records(); return g.valid() and same(g.rec["t"], liar.key.t) and g.publish((d.vk, "own", "own", "own"))
    if how in ("first", "claim"):
        liar = g.dealer(True, how == "first"); m, lie = d.deal(), liar.deal()
        must(g.A[2].take_deal(**(lie[2] | dict(kid=true_kid(g, m[1])) if how == "first" else m[1] | dict(link=liar.vk, dealer=d.vk, pts=lie[2]["pts"])))); return g.A[2].take_deal(**m[2]) is None
    g.dealt(d); g.records(); a = next(a for a in g.p.senders(g.S)[0] if a != 1); rows = lambda design: must(g.A[a].enrol(design=design, kid=g.kid, S=g.S))["s1"]; before = rows("frazil")
    if how == "lock":      # a key of another design on the same set-up, for holders of the adversary
        B = Group(net, helpers=g.A, holders={j: Holder(net, ("j", j), True) for j in range(4)}, design="serac", a=True, start=False); B.rn, B.su = B.run(), g.su; B.also(B.p); B.dealt(B.dealer(True), kid=g.kid); must(B.kid == g.kid)
        A = B.p.senders(B.S)[0]; got = {x: must(B.A[x].enrol(design="serac", kid=B.kid, S=B.S))["lam2"] ^ plus("2", [raw("2", (52,), "F", B.J[j].layer(B.rec, ("a", x)), "enrol", B.kid, hashed(B.S), "lam2", "2", x, j) for j in B.S]) for x in A}
        return opens(g, plus("2", [times("2", l, got[x]) for l, x in zip(weights("2", A), A)]))
    p = g.p if how == "again" else g.profile(h=1, T=3, design="serac"); g.also(p); lie = g.dealer(True, p=p).deal(); must(g.A[a].take_deal(**lie[a], kid=g.kid))
    return from_points(g, {1: g.point(1)[0], a: (before - rows(p.design) + lie[a]["pts"]["s1"][0]) % Q})
def forged(net, how, **d):
    """The adversary knows the pair keys of a run toward holder 0, and sends the MACs of all helpers on a key of its own."""
    g = Group(net, start=False, **d); key, me = MT.Key(np.random.default_rng(list(net.rng.bytes(32)))), ("j", 0)
    if how == "lists": rn = g.run(who={("a", a): Helper(net, ("a", a), True) for a in g.A} | {("j", j): x for j, x in g.J.items()}, lists=b"other")
    else: rn = g.run(origin=net.rng.bytes(32), admit=how == "none" or how == "profile" and g.profile(h=1, T=2, **d).hash)
    if how == "one": g.J[0].admitted.add((g.p.hash, g.J[0].runs[rn]["origin"], rn))
    r = g.rec = dict(kid=net.rng.bytes(32), rho=key.pk[:32], t=key.t, run=rn, prof=g.p.hash); lay = lambda a: H("layer", net.rn[rn][frozenset((("a", a), me))], "frazil", r["kid"], rn, [("a", a), me])
    must(g.J[0].store(**r, tag=plus("b", [keymac(lay(a), r, a, 0) for a in g.p.A]))); return g.valid()
def turned(net):
    """The rule steps by one more than the turn. At turn 2 among three all makers of some attempts are the cheater, who knows noise and tokens."""
    g = Group(net, stride=True, turns=(0, 2)); w = Sign(g, turn=2); lid, al, kit, D = w.one(lambda al, kit, b: set(w.keepers(al)) == {1}); w.answer(lid, 0, w.open(lid, 0, D)); A = w.items[al]
    return is_s1(g, over(w.respond(lid, 0) + A["y0"] + 2 * w.V(al, 1, *A["tk"][1][:2]) - 2 * A["y"][1], w.at(lid, 0)["p"][3]))
def halved(net):
    """The key lies at -1 and is weighed at 0, so twice a release is 2 y + c s1 beside the point of the cheater."""
    g = Group(net, b=True); w = Sign(g); al, c, z = w.released(); v, x = MT.centre((2 * z - MT.times_q(c, g.point(1)[0])) % Q, Q) % 2, c % 2
    for _ in range(8): v, x = MT.times(x, v) % 2, MT.times(x, x) % 2      # times c^255, the inverse of c modulo 2
    return same(v, g.key.s[:1280] % 2)
def no_dealers(net): g = Group(net, dealers=False, start=False); g.keys(); g.dealt(g.dealer(True)); g.records(); return g.valid()
def at_helper(net): g = Group(net, b=-1); return g.valid() and is_s1(g, MT.centre(g.point(1)[0], Q))
def cross_setup(net):
    """The helpers also serve a second design, on a set-up from a dealer that their callers trust with that key alone. Its run is an own one, admitted for both profiles."""
    g = Group(net, a=True, start=False); B = Group(net, helpers=g.A, holders={j: Holder(net, ("j", j), True) for j in range(4)}, design="serac", a=True, start=False)
    B.keys(origin=net.rng.bytes(32)); B.dealt(B.dealer(True)); g.rn, g.su = g.run(), B.su; [x.admitted.add((g.p.hash, "own", x.setups[g.su]["run"])) for x in g.A.values()]
    g.dealt(g.dealer()); g.records(); return opens(g, locks(g, g.su, True))
def cross_run(net):
    """A dealt run on both lists that the callers have admitted for a profile with T = 2."""
    g = Group(net, start=False); g.keys(run=dict(origin=net.rng.bytes(32), admit=g.profile(h=1, T=2).hash)); g.dealt(g.dealer()); g.records()
    a, row = bare(g, (0, 1, 2), lambda a, j: H("layer", net.rn[g.rn][frozenset((("a", a), ("j", j)))], "frazil", g.kid, g.rn, [("a", a), ("j", j)])); return g.valid() and from_points(g, {1: g.point(1)[0], a: row})
def bits(net):
    """The last five bits of the rows show those of the key of the verdict times each bit. They are zero for one key in 32."""
    g = Group(net, bad=()); w = Sign(g); w.sign(b"x", 2); kits = [x for n, x in w.items.items() if n[1] == "kit"]
    return all(same(x["lb0"][:, -1] != 0, np.array(x["bits"]) == 1) for x in kits)
def published(net, how):
    """In the stall nobody is corrupt. Holders name an origin, the publisher tests it, and a holder knows no dealer."""
    g = Group(net, a=how == "first", bad=() if how == "stall" else None, start=False); g.keys(**{"setup": dict(origin=net.rng.bytes(32)), "first": dict(first=dict(origin=net.rng.bytes(32)))}.get(how, {})); d = g.dealer(how == "key"); g.dealt(d); g.records()
    if how == "stall": return g.publish((d.vk, "own", "own", "own")) is None
    return g.publish(("own", "own", "own", "own") if how == "key" else (d.vk, "own", "own", "own")) and (how == "key" or opens(g, locks(g, g.su, True)))


TABLE = (
    ("no option", "A1, option (2): the nonce drops out of a release at the places of the second slot", [play(spread)]),
    ("no option", "A1, the same beside a cheater at 2, 3 or 4: the nonce enters with another weight than 1", [play(spread, 2), play(spread, 3), play(spread, 4)]),
    ("each turn", "A2, makers at each turn: the key, from one response", [play(turned)]),
    ("weights of s1", "A4, the weights for s1: s1 modulo 2 from one release", [play(halved)]),
    ("point apart", "A4, the point of s1 at a helper: the key", [play(at_helper)]),
    ("dealer list", "A7, links: the key", [play(stranger)]),
    ("named dealer", "A7, a named dealer: a key of the adversary is valid", [play(deals, "unnamed")]),
    ("Gamma on both parts", "A9, Gamma on s1 alone: the number at Mask misses the log-ratio", [play(missed)]),
    ("point of s1", "A10, the point of s1: a release holds c s1 twice", [play(twice)]),
    ("own value", "A11, coefficients for each value: the key", [play(coins, "value")]),
    ("own form", "A11, for each form: the key", [play(coins, "form")]),
    ("own slot", "A11, for each slot: the key", [play(coins, "slot")]),
    ("whole ring", "A11, in the ring of the points: the key", [play(coins, "ring")]),
    ("profile from the deal", "A12, the profile, where the dealer names the set-up of the other: a key is published that two cheaters hold", [play(other_profile)]),
    ("setup from the deal", "A12, the set-up, where the deal comes again beside one on a dealt run: published, and the key", [play(told_setup)]),
    ("setup from the deal, terms h", "A12 with A13, the set-up and its h: a refused response opens", [play(other_setup)]),
    ("run from the deal, run in kid", "A12 with A16, under (a) the second run from the deal and in the name: a helper is shut out of the true key", [play(split_runs)]),
    ("run from the deal", "A12, under (a) the second run from the deal alone: a helper holds the true key only once the deal comes again", [play(told_run)]),
    ("dealers may serve", "A12, a profile that admits dealers: a key of the adversary is valid under a profile with none", [play(no_dealers)]),
    ("dealt run at a holder", "A18, the same for a dealt run", [play(forged, "none", dealers=False)]),
    ("terms h", "A13, h: a refused response opens", [play(terms, "h")]),
    ("terms members", "A13, all helpers, on a set-up from an honest dealer: a refused response opens", [play(terms, "members"), play(terms, "members", a=True)]),
    ("terms members, first lists", "A13, under (a) all helpers with the list of the first run, on an own set-up: the same", [play(terms, "joined", a=True)]),
    ("setup admitted", "A13, an admitted set-up: a refused response opens", [play(terms, "dealt"), play(terms, "dealt", a=True)]),
    ("setup for this profile", "A13, admitted for this profile: a refused response opens", [play(cross_setup)]),
    ("first admitted", "A13, under (a) an admitted run of the set-up: a refused response opens", [play(first_run, False)]),
    ("first for this profile", "A13, the same, admitted for this profile: a refused response opens", [play(first_run, True)]),
    ("run admitted", "A13, an admitted run at a helper, where one honest holder admits it: the key", [play(dealt_run, "none")]),
    ("run for this profile", "A13, the same, admitted for this profile: the key", [play(dealt_run, "other")]),
    ("run lists", "A13 and A14, the lists of the run at a helper, where one honest holder admits a dealt run: the key", [play(strangers), play(strangers, a=True, b=True)]),
    ("run for this profile, record for this profile", "A13 and A18, a run admitted for this profile, at helper and holder: the key", [play(cross_run)]),
    ("run lists, record lists", "A13, A14 and A18, the lists of the run, at helper and holder: the key", [play(runs, "lists"), play(runs, "lists", a=True, b=True)]),
    ("run admitted, record admitted", "A13, an admitted run, at helper and holder: the key", [play(runs, "dealt")]),
    ("own run, run admitted, record admitted", "A14, an own run that is admitted, at helper and holder: the key", [play(runs, "dealt", a=True)]),
    ("own run", "A14, an own run, where all callers admit a dealt one: the key", [play(dealt_run, "all")]),
    ("record lists", "A18, the lists of the run: a key of the adversary is valid", [play(forged, "lists"), play(forged, "lists", a=True)]),
    ("record admitted", "A18, an admitted run: the same", [play(forged, "admit"), play(forged, "admit", a=True)]),
    ("record for this profile", "A18, admitted for this profile: the same", [play(forged, "profile"), play(forged, "profile", a=True)]),
    ("place", "A14, the place, on a digest of the list of the set-up: Mask shows T(c)", [play(swapped)]),
    ("place", "A14, the same: Open shows the verdict bit at the told number", [play(swapped_open)]),
    ("place, own key", "A14 with A3, the place and the own key in the list of the set-up: Mask shows T(c)", [play(swapped, False)]),
    ("form kid", "A16, a formed name: a helper is shut out of the true key", [play(deals, "first")]),
    ("dealer from the link", "A16, the key of the dealer from the link: the same", [play(deals, "claim")]),
    ("dealer from the link", "A16, the same rule: a key of the adversary is valid, and is published as that of the named dealer", [play(deals, "pose")]),
    ("stored kid", "A16, a stored name, where the adversary holds the link of the dealer after the deal: the key", [play(late_dealer)]),
    ("form kid, stored kid", "A16, a formed and a stored name: the key", [play(deals, "again")]),
    ("form kid, design in layer", "A16, with the design in the layer key: the key", [play(deals, "layer")]),
    ("form kid, design in lock", "A16, with the design in the label of lock keys: a refused response opens", [play(deals, "lock")]),
    ("origin from helpers", "A19, origins in the reports of helpers: a key of the adversary is published as generated", [play(published, "key")]),
    ("origin of the setup", "A19, the origin of the set-up: published, and a refused response opens", [play(published, "setup")]),
    ("origin of the run", "A19, the origin of the run: published, and the key", [play(runs, "origin")]),
    ("origin of the first run", "A19, under (a) the origin of the run of the set-up: published, and a refused response opens", [play(published, "first")]),
    ("no origin at a holder", "A19, a holder names none: a true key is never published", [play(published, "stall")]),
    ("whole streams", "A20, whole streams: the coordinator reads all verdict bits", [play(bits)]))
IDLE = (
    ("run from the deal", "the run from the deal alone, to shut a helper out", [play(split_runs)]), ("run in kid", "the run in the name alone", [play(split_runs)]),
    ("run admitted", "under (a) admission of the second run at a helper alone", [play(second_run, False)]), ("run for this profile", "the profile of this admission alone", [play(second_run, True)]),
    ("design in layer", "the design in the layer key alone", [play(deals, "layer")]), ("design in lock", "the design in the lock label alone", [play(deals, "lock")]),
    ("terms members", "under (a) all helpers alone, on an own set-up", [play(terms, "joined", a=True)]), ("first lists", "the list of the first run alone", [play(terms, "joined", a=True)]),
    ("place", "the place alone, where helpers hold the list of the set-up", [play(swapped, False)]), ("own key", "the own key in this list alone", [play(swapped, False)]))


def signs(count, dealt=False, turn=0, **par):
    def run(net):
        g = Group(net, start=False, **par); by = net.rng.bytes(32) if dealt else "own"; g.keys(run=dict(origin=by if not g.p.a else "own"), first=dict(origin=by), origin=by); d = g.dealer(); g.dealt(d); g.records()
        ok, bad, rel = g.publish((d.vk, by, "own", by) if g.p.a else (d.vk, by, by, "own")), 0, 0
        for S in [S for S in combinations(range(g.p.N), g.p.T) if S[0] == 0][:2]:
            w = Sign(g, S, turn)
            for i in range(count // 2): w.sign(b"m%d" % i, 2); i == 1 and w.restart()
            bad, rel = bad + w.n["bad"] + w.n["twice"], rel + w.n["rel"]
        print("%d helpers, h = %d, %d of %d sign, two lists, a restart%s%s%s%s: %d verify, after %d releases, %d values off the simulator's; refusals: %s"
              % (g.p.M, g.p.h, g.p.T, g.p.N, ", layout (a)" * g.p.a, ", layout (b)" * g.p.b, ", a turn" * bool(turn), ", dealt set-up" * dealt, count, rel, bad, net.refused or "none"), flush=True)
        return ok and not bad and not net.refused and g.d.kid == g.kid
    return run


good = []
def check(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
only = sys.argv[1:]; some = lambda rows: [r for r in rows if not only or r[0] in only]
controls(check, some(TABLE), some(IDLE), [] if only else [signs(10, bad=()), signs(10, dealt=True), signs(8, M=4, a=True, b=True), signs(8, M=5, h=2, a=True, dealt=True, turns=(0, 1, 2, 3, 4), turn=3), signs(6, M=7, h=2, N=6, T=5, b=True)])
check("under all rules a key of the adversary is valid at a holder whose caller admits the run of a cheating dealer", play(forged, "one")(Net()))
print("option (2): slopes %.2f and %.2f in the two slots; Gamma on s1 alone: off by 2^%.1f nats" % (*SEEN.get("spread", (0, 0)), np.log2(SEEN.get("missed") or 1)))
C = MT.Consts(3, 1, 2, 3, 4, r=11); left = lambda a: centre_at(C.k1 * int(1 - gm((slot(1) - slot(0)) % 2 ** C.n, ginv((slot(1) - pt(a)) % 2 ** C.n, C.n), C.n)[0]), 2 ** C.n) / C.k1
print("option (2): the weight of the nonce in the second slot, once the point of a cheater at 1, 2, 3 or 4 is taken off: %.2f, %.2f, %.2f, %.2f" % tuple(map(left, (1, 2, 3, 4))))
print("%d plays in %d rows that work, on %d rules, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len({x for r in TABLE + IDLE for x in r[0].split(", ")}), len(IDLE)))
sys.exit(0 if all(good) else 1)
