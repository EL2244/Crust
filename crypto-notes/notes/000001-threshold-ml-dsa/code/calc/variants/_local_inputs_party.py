"""A holder of local_cores_inputs.py up to the verdict of a batch. The names of the tests stand in its table."""
from itertools import combinations

from _local_inputs import *


def ranges(b, dealers): return [-(-(dealers * 2 ** 23 - Q) // 2 ** x) for x in b], dealers + 16      # Lemma 3 on cores, for a line of ones


def profile(z, N=5, f=2, T=None, **more):
    T, b = T or N, more.pop("b", [18] * 3 if z.full else [8, 8])
    P = dict(N=N, f=f, T=T, M=N, r=11 if z.full else 8, r2=9 if z.full else 7, b=b, cover=z.places, dealers=f + 1, run=T // 2 + 1, held=f + 1, dither="seeds", check="points", parts=False,
             margin=z.margin, sets=list(combinations(range(1, N + 1), T)), **z.row)
    P["lo"], P["up"] = ranges(b, f + 1)
    P["share"], P["groups"] = 1, list(range(P["r2"] - 4))
    return P | more


def blocks(P, S, run=None, turn=0):
    """Stage, places and openers of each block. The rule of the profile has no turn."""
    cut = lambda x, k: np.array_split(x, k)
    return [(s, x, tuple(sorted(S[(t + turn + i) % len(S)] for i in range(run or P["run"])))) for s, part in enumerate(cut(np.arange(P["cover"]), len(P["b"]))) for t, x in enumerate(cut(part, len(S)))]


def dealers(P, prep): return prep[P.get("again", 0) - P["dealers"]:] + prep[-1:] * P.get("again", 0)      # a false rule names the last one again
def cap(z, P): return 73000 * 25 / P["T"] if z.full else 56      # the bound on a shift, under gamma B^2 V_1 at full size
def fits(z, P, x): return z.tau * z.auto(x)[0] + 2 * (z.row["filter"] * z.energy(x)) ** .5 <= cap(z, P)


class Holder(Party):
    def __init__(s, net, j, C):
        super().__init__(net, j, j in C)
        s.j, s.C, s.z, (s.dk, s.ek) = j, C, net.size, net.pair("kem")
        s.profiles, s.runs, s.setups, s.keys, s.admitted, s.origins, s.piece = {}, {}, {}, {}, set(), {}, None      # the store
        s.restart()
        if s.corrupt:
            net.tell(s.dk)

    def restart(s): s.newest, s.run, s.batches, s.items, s.atts, s.approved = None, None, {}, {}, {}, {}

    def forms(s, rule):
        """Rules on how a value is formed. Corrupt parties follow suit."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def own(s, rule, mine, copy): return mine if s.forms(rule) or copy is None else copy

    def out(s, v):
        if v.f is not None and not s.corrupt:
            s.net.show(v.f)
        return v.n

    @step("P")
    def take(s, P):
        s.need(sizes=P["T"] > 2 * P["f"] and all(len(set(S)) == P["T"] for S in P["sets"]), cover=P["cover"] == s.z.places, code=P["dealers"] > P["f"], lines=P["share"] == 1, groups=P["groups"] == list(range(P["r2"] - 4)),
               ranges=(P["lo"], P["up"]) == ranges(P["b"], P["dealers"]), margin=P["margin"] == s.z.margin, row=all(P[k] == v for k, v in s.z.row.items()))
        s.profiles[H(P)] = P
        return True

    def hello(s, record):
        """The caller names the holders and their keys."""
        s.run = dict(record=dict(record), salt=s.fresh(64))
        return s.run["salt"]

    @step("salts", "keys?")
    def encaps(s, salts, keys=None):
        R = s.run
        s.need(run_salt=salts.get(s.j) == R.pop("salt"))
        R["name"], R["sent"] = H("run", R["record"], salts), {l: s.net.encaps(ek, s.fresh()) for l, ek in s.own("peer keys", R["record"], keys).items() if l != s.j}
        return {l: ct for l, (ct, _) in R["sent"].items()}

    @step("cts")
    def confirm(s, cts):
        R = s.run
        if s.keeps("run once") and "keys" in R:
            s.run = None
            raise Refused("run once")
        R["keys"] = {}
        for l, (_, mine) in R["sent"].items():
            both = (mine, s.net.decaps(s.dk, cts[l]))[::1 if s.j < l else -1]
            R["keys"][l] = H("pair", R["name"], min(s.j, l), max(s.j, l), both)
            s.net.rule(both, R["keys"][l])
        return {l: s.net.F(k, "confirm", R["name"], s.j, l) for l, k in R["keys"].items()}

    @step("macs")
    def keep(s, macs):
        R, s.run = s.run, None
        s.need(run_macs=all(macs.get(l) == s.net.F(k, "confirm", R["name"], l, s.j) for l, k in R["keys"].items()))
        s.runs[R["name"]] = R | dict(origin="own")
        return R["name"]

    def take_run(s, link, record, keys, name=None):
        """Pair keys on the link of a dealer, once for a name."""
        name = s.own("form run name", H("dealt run", link, record), name)
        s.runs.setdefault(name, dict(record=record, keys=keys, origin=link))
        return name

    def setup(s, record, run, nonce, origin="own"):
        """An ideal set-up on the holders and the origin of a run that the caller names. The numbers of the holders are tested on each run, and their keys on own runs only (C6)."""
        R = s.runs[run]
        if s.keeps("run origin") and R["origin"] != origin:
            return s.net.refused.append((s.j, "setup", "run origin"))
        if s.keeps("run holders") and any(l not in R["record"] or R["origin"] == "own" and R["record"][l] != ek for l, ek in record.items()):
            return s.net.refused.append((s.j, "setup", "run holders"))
        su = H("setup", run, record, nonce)
        s.setups[su] = dict(holders=tuple(record), record=dict(record), keys=R["keys"], run=run)
        s.net.setup(su, s.j, R["keys"], s.C)
        return su

    def admit(s, kid, su, record, origin="own"):
        """The caller names a set-up for a key, with the origin of its run and its record of the holders. The rule on later set-ups reads the stored origin, as (S1) words it."""
        if su not in s.setups:
            return s.net.refused.append((s.j, "admit", "not held"))
        U = s.setups[su]
        R = s.runs[U["run"]]
        try:
            s.need(admit_origin=R["origin"] == origin, later_origin=kid not in s.origins or R["origin"] in s.origins[kid] + ("own", s.keys.get(kid, {}).get("origin")),
                   setup_list=all(record.get(l) == ek for l, ek in U["record"].items()), run_list=all(R["record"].get(l) == record.get(l) for l in U["holders"]))
        except Refused as e:
            return s.net.refused.append((s.j, "admit", e.args[0]))
        s.origins.setdefault(kid, (R["origin"],))
        s.admitted.add((kid, su))

    @step("kid", "su")
    def salt(s, kid, su):
        s.need(admitted=(kid, su) in s.admitted)
        s.newest = (kid, su, s.fresh(64))
        return s.newest[2]

    def naming(s, req):
        kid, su, salt = s.newest or (None, None, None)
        s.need(salt_names=(req["kid"], req["su"]) == (kid, su), own_salt=salt is not None and req["salts"].get(s.j) == salt)

    def named(s, req, held=()):
        if s.keeps("forget salt"):
            s.newest = None
        return H("name", req, held)

    def draw_piece(s, P, target):
        while True:
            b = s.fresh(48)
            r = rng_of(b)
            x = (r.integers(0, 128, s.z.n * s.z.l) < P["dense"]) * r.choice([-1, 1], s.z.n * s.z.l)
            if not s.forms("piece test") or fits(s.z, P, x):
                return V(x, (s.net.secret(len(x)) if target and not s.corrupt else np.array([Lin()] * len(x), object)) if s.net.sym else None, Q)

    @step("req", "target")
    def generate(s, req, target):
        """Key generation. The hash of the profile stands for kid."""
        s.naming(req)
        P = s.profiles[req["kid"]]
        s.need(all_holders=req["prep"] == tuple(range(1, P["N"] + 1)))
        rid = s.named(req)
        s.piece = s.draw_piece(P, target) if s.forms("fresh piece") or s.piece is None else s.piece
        s.batches[rid] = dict(req=req, P=P, x=s.piece)
        s.net.enter(req["su"], rid, s.j, dict(atts=[]))
        s.net.batches[req["su"], rid]["views"][s.j] = 0
        s.net.batches[req["su"], rid].setdefault("pieces", {})[s.j] = s.piece
        return rid

    def store(s, kid, P, K, x, odd):
        pk = ml.pk_encode(K["rho"], ml.power2round(K["t"])[0])
        s.keys[kid] = dict(P=P, rho=K["rho"], t=K["t"], A=s.z.matrix(K["rho"]), pk=pk, tr=hashlib.shake_256(pk).digest(64), x=x, odd=odd, g=RINGS[3 if P["N"] < 8 else 5])

    @step("rid", "word", "target")
    def generated(s, rid, word, target):
        B = s.batches.pop(rid)
        su, E = B["req"]["su"], s.net.batches[B["req"]["su"], rid]
        s.need(store_at_pass=word == "pass" and s.net.passes(su, rid, B["req"]["prep"]))
        K = s.net.make_key(su, rid, {j: ml.centred(x.n) for j, x in E["pieces"].items()}, B["P"]["f"], RINGS[3], target)
        s.store(H("keyname", rid), B["P"], K, B["x"], K["point"](s.j))
        s.admitted.add((H("keyname", rid), su))
        s.origins[H("keyname", rid)] = (s.runs[s.setups[su]["run"]]["origin"],)
        return H("keyname", rid)

    def deal(s, link, msg):
        """A string on the link of a dealer, whose key the caller takes from the link."""
        kid = s.own("form kid", H("dealt", link, msg["salt"], msg["P"], msg["rho"], msg["t"]), msg.get("kid"))
        if kid in s.keys and s.keeps("once a kid") or H(msg["P"]) not in s.profiles:
            return s.net.refused.append((s.j, "deal", "once a kid"))
        s.store(kid, msg["P"], msg, msg["x"], msg["odd"])
        s.keys[kid]["origin"] = link
        return kid

    def report(s, kid): return kid in s.keys and dict(kid=kid, tr=s.keys[kid]["tr"], P=H(s.keys[kid]["P"]))

    @step("req", "run?", "turn?")
    def join(s, req, run=None, turn=None):
        s.naming(req)
        kid, su, S, prep = req["kid"], req["su"], req["S"], req["prep"]
        K, U = s.keys[kid], s.setups[su]
        P = K["P"]
        bl, holders = blocks(P, S, s.own("roles", P["run"], run), s.own("roles", 0, req.get("turn", turn))), S[len(S) - P["held"]:] if P["dither"] == "held" else (0,) if P["dither"] == "seeds" else ()
        named = [x for at in req["atts"] for x in at if x]
        if len(prep) != P["M"] or not set(prep) <= set(U["holders"]):
            raise Refused("fields")
        s.need(preparers=len(set(prep)) == len(prep), dealers=len(set(dealers(P, prep))) == P["dealers"], signers=S in P["sets"] and set(S) <= set(prep),
               signers_once=len(set(S)) == len(S), openers=all(len(set(O)) == P["T"] // 2 + 1 == len(O) for _, _, O in bl), dither_holders=P["dither"] != "held" or len(holders) > P["f"], named_once=len(set(named)) == len(named))
        if any(len(at) != len(bl) for at in req["atts"]):
            raise Refused("fields")
        for at in req["atts"]:
            for x, (_, places, O) in zip(at, bl):
                if x and x not in s.items and not s.keeps("memory"):      # it rebuilds the block from seeds
                    s.items[x] = dict(state="free", kid=kid, su=su, places=tuple(places), S=S, signer=True, xi=s.net.core(su, x)["point"](s.j))
                if x:
                    s.need(memory=x in s.items)
                    it = s.items[x]
                    s.need(item_kid=(it["kid"], it["su"]) == (kid, su), places=it["places"] == tuple(places), same_S=it["S"] == S, helper=it["signer"] or s.j not in S,
                           state=s.j not in S or it["state"] not in ("spent", "dropped"), locked=it["state"][0] != "locked")
        rid = s.named(req)      # a copy of the roles beside the request is not hashed
        for x in named if s.j in S else ():
            if s.items[x]["state"][0] == "bound" and s.keeps("close at join"):
                s.close(s.items[x]["state"][1])
            s.items[x]["state"] = ("locked", rid)
        atts = [[x or (rid, a, i) for i, x in enumerate(at)] for a, at in enumerate(req["atts"])]
        new = {x: dict(state="new", kid=kid, su=su, places=tuple(places), S=S, signer=s.j in S, xi=s.net.core(su, x, np.full(len(places), P["b"][t]), dealers(P, prep), P["f"], K["g"], P["share"])["point"](s.j))
               for at in atts for x, (t, places, _) in zip(at, bl) if x[0] == rid}
        s.batches[rid] = dict(req=req, K=K, U=U, bl=bl, holders=holders, atts=atts, new=new, step=0)
        s.net.enter(su, rid, s.j, dict(atts=atts, S=S))
        return rid

    def pad(s, keys, O, count, m, *label):
        out = V(np.zeros(count, np.int64), np.array([Lin()] * count, object) if s.net.sym else None, m)
        for l in O:
            out = out if l == s.j else out + s.net.draw(s.net.F(keys[l], *label, m, min(s.j, l), max(s.j, l)), count, m, "pad") * (1 if s.j < l else -1)
        return out

    def held(s, rid):
        if rid not in s.batches:
            raise Refused("closed")
        return s.batches[rid]

    def within(s, rid, **tests):
        """Tests in a batch. Any refusal fails it."""
        try:
            s.need(**tests)
        except Refused:
            s.fail(rid)
            raise

    def fail(s, rid):
        s.batches.pop(rid, None)
        [it.update(state="dropped" if s.keeps("drop at fail") else "free") for it in s.items.values() if it["state"] == ("locked", rid)]

    def drop(s, x):
        if x in s.items:
            state, s.items[x]["state"] = s.items[x]["state"], "dropped"
            state[0] == "bound" and s.close(state[1])

    @step("rid")
    def terms(s, rid):
        B = s.held(rid)
        K, S, z, su = B["K"], B["req"]["S"], s.z, B["req"]["su"]
        P, out = K["P"], dict(cells=[], void=[], note=[])
        s.within(rid, enter_once=B["step"] == 0)
        B["step"], B["drawn"] = 1, []
        for a, at in enumerate(B["atts"] if s.j in S else ()):
            b = s.fresh(48)
            r, n1 = rng_of(b, rid, a, s.j), z.n * z.l
            y = V(np.rint(r.normal(0, P["sigma"] / P["T"] ** .5, n1)).astype(np.int64), s.net.draw(b, n1, Q, "nonce", val=True).f, Q)
            d = z.mv(K["A"], y.n) + np.rint(r.normal(0, 1183 / (P["T"] - P["f"]) ** .5, z.places)).astype(np.int64)
            xi, seed, u = np.concatenate([(B["new"].get(x) or s.items[x])["xi"].n for x in at]), None, None
            d[:len(xi)] -= weight(s.j, S) * xi % Q * I16
            if P["dither"] == "own":
                seed = s.fresh(48)
                s.net.pre[H("note", rid, a, s.j, seed)] = seed
                u = expand(s.net, seed, rid, a, s.j, B["bl"])
            d += I16 * (u.n if u else sum(s.net.dither(su, rid, a, h).n for h in B["holders"] if s.j == (h or S[0])))      # the first signer stands for the points of a dither from seeds
            d = (d + s.pad(B["U"]["keys"], S, z.places, Q, "terms", rid, a).n) % Q
            d[0] = Q - 1 if ("void", s.j) in s.net.lie else d[0]      # a play may fix this chance event
            B["drawn"].append(dict(y=y, pad=r.normal(), coin=r.random(), seed=seed, u=u, void=bool((d == Q - 1).any())))
            out["cells"].append(d // (Q - 1 >> P["r"]) * (d < Q - 1)), out["void"].append(B["drawn"][-1]["void"]), out["note"].append(seed and H("note", rid, a, s.j, seed))
        B["sent"] = out
        return out

    @step("rid", "J", "void", "note", "low?")
    def rounded(s, rid, J, void, note, low=None):
        B = s.held(rid)
        P, me = B["K"]["P"], s.j in B["req"]["S"]
        s.within(rid, reply_once=B["step"] == 1, width=all(((x >= 0) & (x < 2 ** P["r2"])).all() for x in J),
                 own_void=not me or void[s.j] == B["sent"]["void"], own_note=not me or note[s.j] == B["sent"]["note"])
        B["J"], B["void"], B["note"], B["step"] = J, void, note, 2
        B["fine"] = [(x << P["r"] - P["r2"]) + s.own("grid", 0, low) for x in J]
        s.net.batches[B["req"]["su"], rid]["views"][s.j] = (J, void, note, s.own("grid", 0, low))
        return True

    @step("rid", "word")
    def verdict(s, rid, word):
        B = s.held(rid)
        req, K = B["req"], B["K"]
        s.within(rid, own_pass=word == "pass" and s.net.passes(req["su"], rid, req["prep"]))
        locked = [x for at in s.batches.pop(rid)["atts"] for x in at if x in s.items and s.items[x]["state"] == ("locked", rid)]
        s.items.update(B["new"])
        g = H("last", rid, B["J"], B["void"], B["note"])
        for a, at in enumerate(B["atts"]):
            top = s.net.top(req["su"], rid, a, at, B["J"][a], K["P"], B["holders"], K["g"])
            void, mine = any(v[a] for v in B["void"].values()), [x for x in at if x in B["new"] or x in locked]
            for x in mine:
                s.items[x]["state"] = "free" if s.j not in req["S"] else "dropped" if void and s.keeps("void drops") else ("bound", (rid, a))
            if s.j in req["S"] and not void and len(mine) == len(at):
                s.atts[rid, a] = dict(B["drawn"][a], kid=req["kid"], su=req["su"], S=req["S"], K=K, U=B["U"], bl=B["bl"], names=at, g=g, J=B["fine"][a], J0=B["fine"][a], holders=B["holders"], W=top["point"](s.j), step="ready",
                                      notes={l: v[a] for l, v in B["note"].items()})
        return True

    def close(s, att):
        s.atts.pop(att, None)
        [it.update(state="free") for it in s.items.values() if it["state"] == ("bound", att)]


def expand(net, seed, rid, a, j, bl):
    """The dither of an opener on its blocks."""
    u, on = net.draw(seed, net.size.places, 16, "expand", rid, a, j, val=True), np.zeros(net.size.places, np.int64)
    for _, places, O in bl:
        on[places] = j in O
    return V(u.n * on, None if u.f is None else np.array([x * int(t) for x, t in zip(u.f, on)], object), 16)
