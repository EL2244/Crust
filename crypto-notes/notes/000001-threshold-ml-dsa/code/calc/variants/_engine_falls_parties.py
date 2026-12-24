"""Holders for engine_falls_inputs.py: Tables A and B of proofs/seed-engine-adaptive.md, on the holders of _exact_seeds_party.py.

New are the round of approval for a free O, the senders of the profile, fresh runs on an ideal KEM, chains of keys, and real pads on each place of a run and on rho, t and Verdict of key generation.
The engine stays ideal. It splits the value of a place into terms, and a message is the term under the pads that its sender hands in. A place opens if the messages add up.
A fall shows store and memory. Each derived key is noted with its parents, so the view holds all keys that follow from a leak. Labels hold public values only.
Join compares the names that honest parties form, a check takes one round, and the sum that a party keeps for its own test of Verdict is not read.
"""
import _inputs_kit as kit
from _exact_seeds_plays import *

MORE = dict(form="3", approval=True, top="all", rest="all", keys="all", step=8, bits=16)
KEPT = ("two sets meet", "test of the sum", "own test")      # tests of the base that rows A3, A9 and A10 keep by name
RING = dict(top=16, mark=2, rho=2, low=Q, band=Q, release=Q, t=Q, check=Q, fetch=p, shift=p)
def add(kind, a, b, sign=1): return a ^ b if kind in ("top", "mark", "rho") else (a + sign * b) % RING[kind]
def expand(seed, kind, shape): return flow(seed).integers(0, RING[kind], shape)
def size(P, kind, x, t): J = P["parts"].get(x, {}).get("J"); return dict(top=(1536,), low=(1536,), t=(1536,), rho=(256,), release=(1280,), check=(8,), band=(len(t.get("D", ())),), shift=(J,), mark=(J,)).get(kind) or (J, t["rows"])
def turn(O, kind, n): order = sorted(O); return tuple(order[(len(kind) + d) % len(order)] for d in range(n))      # one panel for the whole place
def labels(P, t):
    """The labels of a place: piece, target in Verdict, senders (with the target) and positions."""
    kind, _, x, more, (how, who, *n) = t; shape, order = size(P, kind, x, more), sorted(who); at = np.arange(shape[0]) * len(order) // max(shape[0], 1)
    if kind == "check": return [(0, v, order, at >= 0) for v in order]
    return [(i, None, sorted(order[(i + d) % len(order)] for d in range(n[0])), at == i) for i in range(len(order)) if (at == i).any()] if how == "panels" else [(0, None, order, at >= 0)]


class Met(set):
    def add(s, rule):
        if rule in KEPT: super().add(rule)
    def mine(s, rule): super().add(rule)


class View(Net):
    """The view is closed under derivation at each moment."""
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop); n.met, n.wait, n.pad, n.steps, n.mac = Met(), {}, {}, 0, 256      # mac: the bits of a MAC in a fresh run
    def tell(n, *keys):
        todo = list(keys)
        while todo:
            k = todo.pop()
            if k not in n.known: n.known.add(k); todo += [c for ps, c in n.wait.pop(k, ()) if all(x in n.known for x in ps)]
    def rule(n, parents, child):
        miss = [x for x in parents if x not in n.known]
        for x in miss: n.wait.setdefault(x, []).append((tuple(parents), child))
        if not miss: n.tell(child)
    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        if ek in n.sks: n.rule((n.sks[ek], ct), coins)      # as in ML-KEM, the holder of the key reads the coins
        return ct, ss


def strings(x, seen):
    if isinstance(x, bytes): yield x
    elif id(x) not in seen and isinstance(x, (dict, list, tuple, set, Box)):
        seen.add(id(x))
        for y in ([*vars(x).values()] if isinstance(x, Box) else [*x.keys(), *x.values()] if isinstance(x, dict) else x): yield from strings(y, seen)
def frames(g):
    while g is not None and g.gi_frame: yield dict(g.gi_frame.f_locals); g = g.gi_yieldfrom


class Signer(Holder):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j); s.corrupt = corrupt; s.lasting, s.disk = s.fresh(64), {}
        s.fsalt, s.new, s.chains, s.akeys, s.jobs, s.runs, s.old, s.late, s.sums, s.now, s.wide = None, {}, {}, {}, {}, {}, [], [], {}, None, False
    def own(s, rule): s.net.met.mine(rule); return not s.corrupt and rule not in s.net.drop
    def forms(s, rule): return s.own(rule) or s.corrupt and rule not in s.net.drop      # cheaters form values as honest parties do
    def want(s, **tests):
        for rule, t in tests.items():
            if s.own(rule.replace("_", " ")) and not t: raise Refused(rule.replace("_", " "))
    def keeps(s, rule):
        if rule == "approval on a fixed O" and s.wide: return False
        if rule == "test of the sum" and s.name not in s.runs[s.now].top and not s.own("pass before the reply"): return False
        return super().keeps(rule)

    # ---- Table A
    @step("profile")
    def take_profile(s, profile):
        P = profile; y1, fixed = P["form"] != "2", P["flag"] or P["T"] == P["M"]
        must(P["form"] in "234" and P["N"] <= 31 and P["kappa"] == 1 and not P["packed"] and 1 <= P["step"] < 2**P["bits"] and P["top"] in ("all", "S", "panels", "turns") and {P["rest"], P["keys"]} <= {"all", "panels", "turns"}, "forms")
        if y1:
            s.want(takes_Y1=P["approval"], all_send_Top_if_O_is_free=P["top"] == "all" or fixed, all_send_Top_under_Y3=P["top"] == "all" or P["form"] == "3")
            if not s.own("all may send") and "all" in (P["rest"], P["keys"]): raise Refused("panels of the base")
        s.wide = y1 and s.own("approval for a free O")
        return Holder.take_profile.__wrapped__(s, P)
    @step("kid", "O", "S", "attempts", "gates", "kept", "message?", "mu?", "digest?", "panel?")
    def start(s, **req):
        must(req["kid"] in s.keys, "key"); P = s.profiles[s.keys[req["kid"]]["pf"]]
        if s.own("senders formed"): req.pop("panel", None)
        gen = s.run(req); g0 = next(gen); must(g0 not in s.work, "open"); O, n = req["O"], P["f"] + 1
        top = ("all", req["panel"]) if "panel" in req else dict(all=("all", O), S=("all", req["S"]), panels=("panels", O, n), turns=("all", turn(O, "top", n)))[P["top"]]
        s.work[g0], s.runs[g0] = gen, Box(P=P, O=O, atts=req["attempts"], setup=s.items[req["attempts"][0]]["setup"], how=top, top=top[1])
        return s.go(g0, None)
    def senders(s, R, t):
        P, kind, n = R.P, t[0], R.P["f"] + 1
        if P["form"] == "2" or kind not in ("top", "low", "band", "release", "rho", "t"): return t
        return *t[:4], R.how if kind == "top" else dict(all=("all", R.O), panels=("panels", R.O, n), turns=("all", turn(R.O, kind, n)))[P["keys" if kind in ("rho", "t") else "rest"]]
    @step()
    def restart(s):
        Holder.restart.__wrapped__(s, {}, {})
        s.fsalt, s.new, s.akeys, s.jobs, s.runs, s.old, s.late, s.sums, s.chains = None, {}, {}, {}, {}, [], [], {}, {k: Box(**v) for k, v in copy(s.disk).items()}

    # ---- Table B: fresh runs
    @step("setup")
    def fresh1(s, setup): must(setup in s.setups, "stored"); s.fsalt = setup, s.fresh(64); return s.fsalt[1]
    @step("parties", "salts")
    def fresh2(s, parties, salts):
        must(s.fsalt, "salt"); (setup, salt), me = s.fsalt, s.name
        if s.own("the salt is forgotten"): s.fsalt = None      # also at a refusal
        must(me in parties and len(set(parties)) > 2 * s.setups[setup]["f"] and set(parties) <= set(s.setups[setup]["holders"]) and len(salts) == len(parties) and all(len(x) == 64 for x in salts), "list")
        s.want(parties_once=kit.rising(parties), own_salt=salts[parties.index(me)] == salt)
        name = H("fresh name", setup, parties, salts); seed = s.fresh(64) if s.own("fresh bytes") else s.net.F(s.lasting, "bytes", name, size=64)
        dk = s.net.F(seed, "fresh seed", name, me); ek = kit.flow(32, "kem", dk); s.net.sks[ek] = dk
        s.new[name] = Box(setup=setup, parties=parties, seed=seed, dk=dk, ek=ek, eks=None)
        return name, ek
    def seal(s, name, a, b, x, ct):
        keys = (x.ek, x.eks[b]) if a == s.name else (x.eks[a], x.ek)
        return seal(s.setups[x.setup]["pairs"][b if a == s.name else a], s.net.mac, name if s.forms("name in a fresh MAC") else 0, (a, b) if s.forms("ends in a fresh MAC") else 0, keys if s.forms("keys in a fresh MAC") else 0, ct)
    def fresh_run(s, name, again=False):
        must(name in s.new, "held"); x = s.new[name]
        if not again: del s.new[name]      # it comes back only if the step ends well
        return x
    @step("name", "eks")
    def fresh3(s, name, eks):
        x, me = s.fresh_run(name), s.name; must(x.eks is None and set(eks) == set(x.parties) - {me} and all(len(k) == 32 for k in eks.values()), "order")
        coins = lambda l, ek: s.net.F(x.seed, "fresh coins", name, me, l if s.own("receiver in the coins") else 0, ek if s.own("key in the coins") else 0)
        x.eks, x.out = eks, {l: s.net.encaps(ek, coins(l, ek)) for l, ek in eks.items()}; s.new[name] = x
        return {l: (ct, s.seal(name, me, l, x, ct)) for l, (ct, _) in x.out.items()}
    @step("name", "got")
    def fresh4(s, name, got):
        x, me = s.fresh_run(name, not s.own("a refusal ends the run")), s.name; must(x.eks is not None and set(got) == set(x.eks) and all(len(ct) == len(mac) == 32 for ct, mac in got.values()), "order")
        s.want(MACs_of_a_fresh_run=all([hmac.compare_digest(mac, s.seal(name, l, me, x, ct)) for l, (ct, mac) in got.items()])); keys = {}; s.new.pop(name, None)
        for l, (ct, _) in got.items():
            parts = (x.out[l][1], s.net.decaps(x.dk, ct))[::1 if me < l else -1] + (s.setups[x.setup]["pairs"][l],) * s.forms("pair key in the first key")
            keys[l] = H("fresh key", name, sorted((me, l)), parts); s.net.rule(parts, keys[l])
        s.chains[name] = Box(setup=x.setup, parties=x.parties, at=0, taken=0, keys=keys)
        if not s.own("fresh bytes go"): s.old.append(x)
        if not s.own("memory only"): s.disk[name] = copy(vars(s.chains[name]))      # written once, and no later erasure reaches it
        return True
    @step("run")
    def drop_run(s, run): must(run in s.chains, "held"); del s.chains[run]; return True

    # ---- batches and key generation
    def picked(s, req, P, prep):
        if P["form"] != "4": must("run" not in req and "index" not in req, "fields"); return None
        s.want(a_request_names_a_run="run" in req and "index" in req)
        if "run" not in req: return None
        must(req["run"] in s.chains and isinstance(req["index"], int) and 0 <= req["index"] < 2**P["bits"], "held"); ch, i = s.chains[req["run"]], req["index"]
        s.want(set_up_of_the_run=ch.setup == req["setup"], all_preparers_in_the_run=set(prep) <= set(ch.parties), index_above=i > ch.taken, step_of_the_index=i <= ch.taken + P["step"])
        pick = req["run"], i; [req.pop(x) for x in ("run", "index") if not s.own("rid reads the " + x)]
        return pick
    def under(s, use, run, keys, *place): return {l: s.net.F(k, use, run, sorted((s.name, l)), *place) for l, k in keys.items()}
    def join(s, pick, prep, atts):
        """The act of Join. atts lists the attempts, and None stands for key generation."""
        if not pick: return {}
        run, i = pick; ch = s.chains[run]; keys = ch.keys
        for at in range(ch.at, i): keys = s.under("next", run, keys, (at, None, None)); s.net.steps += 1
        use, few = "first" if s.own("own use for first keys") else "next", {l: k for l, k in keys.items() if l in prep}
        out = {a: Box(run=run, index=i, a=a, r=1, keys=s.under(use, run, few, (i, None, None), *[a] * (a is not None and s.own("attempt in the label")))) for a in atts}
        if not s.own("old chain keys go"): s.old.append(keys)
        ch.keys, ch.at, ch.taken = s.under("next", run, keys, (i, None, None)), max(ch.at, i) + 1, max(ch.taken, i)
        return out
    @step("kid", "setup", "salts", "prep", "outs", "O", "new", "attempts", "gates", "dealers", "run?", "index?")
    def request(s, **req): return s.begin(s.batch(req))
    def batch(s, req):
        must(req["kid"] in s.keys, "key"); pick = s.picked(req, s.profiles[s.keys[req["kid"]]["pf"]], req["prep"]); gen = super().batch(req); rid = next(gen)
        yield rid
        s.jobs[rid], end = s.join(pick, req["prep"], range(len(req["attempts"]))), None
        try: end = yield from gen
        finally:
            keys = s.jobs.pop(rid); s.akeys.update({a: keys[a[2]] for a in end["attempts"] if keys} if end else {})
        return end
    @step("pf", "setup", "salts", "dealers", "run?", "index?")
    def keygen(s, **req): return s.begin(s.key_batch(req))
    def key_batch(s, req):
        """The circuits are ideal. rho, t and Verdict travel under pads."""
        must(req["pf"] in s.profiles, "profile"); P = s.profiles[req["pf"]]; everyone = tuple(range(1, P["N"] + 1)); pick = s.picked(req, P, everyone); gen = super().key_batch(req); rid = view = next(gen)
        yield rid
        s.akeys.update({rid: k for k in s.join(pick, everyone, [None]).values()}); s.runs[rid] = Box(P=P, O=everyone, atts=[rid], setup=req["setup"])
        try:
            wires = yield next(gen)
            for kind in ("rho", "t", "check"):
                e = yield dict(name=rid, view=view, places=[(kind, rid, "w", dict(wires=wires), ("panels", everyone, P["f"] + 1) if kind != "check" else ("all", everyone))], last=False)
                must(len(e) == 1 and (e[0] is True if kind == "check" else shaped(e[0], size(P, kind, "w", {}), RING[kind])), "reply"); view = H("chain", view, e)
            try: gen.send((yield dict(name=rid)))
            except StopIteration as end: return end.value
        finally:
            k = s.akeys.pop(rid, None); s.runs.pop(rid)
            if not s.own("the key of key generation goes"): s.old.append(k)
    def shut(s, a):
        super().shut(a)
        if a in s.akeys and a not in s.items and s.own("keys go at a close"): del s.akeys[a]

    # ---- rounds
    def go(s, name, value):
        s.now, s.late = name, []; s.sums.pop(name, None)
        try: out = s.work[name].send(value)
        except StopIteration as end: s.work.pop(name, None); return dict(end=end.value)
        except Refused: s.work.pop(name, None); raise
        if "places" in out: s.dress(s.runs[name], out)
        if out.get("last"): s.end(name)
        return out
    def dress(s, R, out):
        """One round: pads, next keys, erasure. The field pads goes to the ideal engine, which adds the terms."""
        out["places"], out["pads"], me, busy, made = [s.senders(R, t) for t in out["places"]], {}, s.name, set(), []
        for t in out["places"]:
            kind, a = t[:2]; rule = "pads of key generation from the chain" if a == out["name"] else "pads of Verdict from the chain" if kind == "check" else "pads from the chain"
            k = s.akeys.get(a) if R.P["form"] == "4" and s.own(rule) else None      # with no key of a chain, pads come from pair keys
            for g, v, who, on in labels(R.P, t):
                if me not in who: continue
                shape = (int(on.sum()), *size(R.P, kind, t[2], t[3])[1:]); pad = np.zeros(shape, np.int64); busy.add(a)
                for l in set(who) - {me}:
                    must(not k or l in k.keys, "a key that it holds"); tag = (out["view"], t[:3], g, v)
                    seed = s.net.F(k.keys[l], "pad", k.run, sorted((me, l)), (k.index, k.a, k.r), tag) if k else s.net.F(s.setups[R.setup]["pairs"][l], "pad", tag)
                    s.net.pad[tag, me, l] = seed; made.append(seed); pad = add(kind, pad, expand(seed, kind, shape), 1 if me < l else -1)
                out["pads"][t[:3], g, v] = pad
                if v == me: s.sums[out["name"]] = pad
        for a in R.atts:
            k = s.akeys.get(a)
            if k and a == out["name"] and not s.own("key generation steps its key"): k.r += 1
            elif k and (a in busy or s.own("next key with no place")):
                if not s.own("keys of a round go"): s.old.append(k.keys)
                if not s.own("erase before the send"): s.late.append(k.keys)      # a fall between the send and the erasure shows them
                k.keys, k.r = s.under("next", k.run, k.keys, (k.index, k.a, k.r)), k.r + 1
        if R.P["form"] == "4" and not s.own("pads go"): s.old.append(made)


def seal(pair, bits, *fields): return (int.from_bytes(H(pair, "fresh MAC", *fields), "little") % 2**bits).to_bytes(32, "little")


class Group(World):
    """Honest holders in h, cheaters and fallen holders in c."""
    def __init__(w, net, bad=None, **more):
        net.group, w.net, w.P = w, net, profile(**{**MORE, **more}); w.N, w.f = w.P["N"], w.P["f"]; w.all = tuple(range(1, w.N + 1)); w.bad = set(range(1, w.f + 1) if bad is None else bad)
        w.h, w.c = ({j: Signer(net, j, x) for j in w.all if (j in w.bad) == x} for x in (False, True)); w.vault, w.true, w.setups, w.board, w.keys, w.turn, w.lead = {}, {}, {}, {}, {}, 0, Party(net, 0)
        w.raw, w.vals, w.terms, w.asks, w.index, w.run, w.stop = {}, {}, net.rng.bytes(32), {}, {}, None, None
        w.taken = all([x.take_profile(profile=w.P) for x in w.h.values()]); w.pf = H(w.P); w.setup("main", w.all); w.kid = None
        if w.taken and (w.P["form"] != "4" or w.fresh()): w.kid = w.keygen()
    def setup(w, name, holders, **more):
        super().setup(name, holders, **more); su = w.setups[name]
        for j in set(holders) & set(w.c): w.c[j].store_setup(name=name, origin="own", holders=holders, f=w.f, anchors=(), pairs={l: su.pair(j, l) for l in holders if l != j})
        w.net.tell(*[su.pair(j, l) for j in holders for l in holders if j != l and (j in w.bad or su.dealt)])
        return name
    def fresh(w, parties=None, setup="main", salts=None, keys=None, sealed=None, tries=1):
        """A fresh run. keys(l, j, ek) and sealed(l, j, pair, try) may change what goes from l to j."""
        who, parties = {**w.h, **w.c}, parties or w.all; drawn = {j: who[j].fresh1(setup=setup) for j in sorted(set(parties))}; w.salts = salts or [drawn[j] for j in parties]
        got = {j: who[j].fresh2(parties=parties, salts=w.salts) for j in drawn}
        if None in got.values(): return None
        name = w.named = got[parties[0]][0]; w.eks = {j: x[1] for j, x in got.items()}
        w.sealed = {j: who[j].fresh3(name=name, eks={l: keys(l, j, w.eks[l]) if keys else w.eks[l] for l in drawn if l != j}) for j in drawn}; w.net.tell(*[ct for x in w.sealed.values() for ct, _ in x.values()])
        done = [any(who[j].fresh4(name=name, got={l: sealed(l, j, w.sealed[l][j], i) if sealed else w.sealed[l][j] for l in drawn if l != j}) for i in range(tries)) for j in drawn]
        w.run, w.index[name] = name, w.index.get(name, 0)
        return all(done) and name
    def chain(w, index=None):
        if w.P["form"] != "4": return {}
        w.index[w.run] = index or w.index[w.run] + 1; return dict(run=w.run, index=w.index[w.run])
    def order(w, *a, index=None, bare=False, **more): return super().order(*a, **{**({} if bare else w.chain(index)), **more})
    def keygen(w, stop=None):
        hs, rng = list(w.h.values()), w.net.rng; w.admit("main", w.pf); salts = [w.h[j].new_salt(key=w.pf, setup="main") if j in w.h else b"" for j in w.all]; on = w.chain()
        try: pr = w.same([h.keygen(pf=w.pf, setup="main", salts=salts, dealers=w.dealers(w.all, 1), **on) for h in hs])
        except Refused: return None
        s1, s2, rho = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256)), rng.bytes(32); A = expand_a(rho); K = Box(s1=s1, s2=s2, p1=s1 % p, p2=s2 % p, A=A, mv=lambda v: intt(mat(A, ntt(v))))
        t = (K.mv(s1) + s2) % Q; K.t1, K.t0 = power2round(t); K.pk = pk_encode(rho, K.t1); K.share = w.put(**vars(K))
        r = Making(w, pr["rid"], w.put(rho=np.unpackbits(np.frombuffer(rho, np.uint8)).astype(np.int64), t=t.ravel()))
        if stop: return r.go(stop - 1)
        good = all(x and "places" not in x for x in r.go().sent.values()) and (r.told["rho", r.g0, "w"] == w.vault[r.wires].rho).all() and (r.told["t", r.g0, "w"] == t.ravel()).all()
        ends = [h.reply(name=r.g0, values=dict(pk=K.pk, t0=K.t0, share=K.share)) if good else h.close(name=r.g0) for h in hs]
        if good: w.keys[ends[0]["end"]] = K; return ends[0]["end"]
    def fall(w, j, *runs):
        h = w.c[j] = w.h.pop(j); w.bad.add(j); h.corrupt = True; w.net.tell(*strings([{k: v for k, v in vars(h).items() if k != "net"}, *[x for g in h.work.values() for x in frames(g)]], set()))
        for r in runs: r.sent.pop(j, None)
    def signed(w, kid, fields): return any(k[:2] == (kid, fields) and set(k[2]) <= w.bad | started for k, started in w.asks.items())


class Talk(Run):
    """The coordinator of a run on real messages."""
    def __init__(r, w, atts, gates, *a, **more):
        super().__init__(w, atts, gates, *a, **more); r.ask = r.kid, H(r.fields); w.asks.setdefault((*r.ask, r.S, r.g0), set()).update(j for j, x in r.sent.items() if x)
    def true(r, view, t):
        w, me = r.w, (view, H(t))
        if me not in w.vals: w.vals[me] = r.value(*t[:4])
        return w.vals[me]
    def term(r, view, t, g, v, who, on, j):
        kind = t[0]; x = r.true(view, t); x = x[on] if kind != "check" else np.zeros(8, np.int64) if x else flow(r.w.terms, view, t, v).integers(1, Q, 8)
        part = lambda l: flow(r.w.terms, view, H(t), g, v, l).integers(0, RING[kind], x.shape)
        if j != who[-1]: return part(j)
        for l in who[:-1]: x = add(kind, x, part(l), -1)
        return x
    def post(r, j, x):
        super().post(j, x)
        for t in (x or {}).get("places", ()):
            for g, v, who, on in labels(r.w.P, t):
                if j in who: term = r.term(x["view"], t, g, v, who, on, j); r.w.raw[(x["view"], t[:3], g, v), j] = Box(term=term, sent=add(t[0], term, x["pads"][t[:3], g, v]), who=who)
    def strip(r, tag, j):
        """The message of j less its pads toward all other parties of its label, or None if the view lacks one of them."""
        n, m = r.w.net, r.w.raw[tag, j]; out = m.sent
        for l in set(m.who) - {j}:
            if n.pad[tag, j, l] not in n.known: return None
            out = add(tag[1][0], out, expand(n.pad[tag, j, l], tag[1][0], out.shape), -1 if j < l else 1)
        return out
    def total(r, view, t, g, v, who, on):
        w, kind, tag = r.w, t[0], (view, t[:3], g, v); out, left = 0, [j for j in who if (tag, j) not in w.raw]
        if not set(left) <= w.bad: return None
        for j in who:
            out = add(kind, out, r.term(view, t, g, v, who, on, j) if j in left else w.raw[tag, j].sent)
            for l in left if j not in left else ():
                seed = w.net.pad.get((tag, j, l))
                if seed not in w.net.known: return None
                out = add(kind, out, expand(seed, kind, w.raw[tag, j].sent.shape), -1 if j < l else 1)
        return out
    def look(r, x):
        told = {}
        for t in x["places"]:
            k, got = t[:3], [(v, on, r.total(x["view"], t, g, v, who, on)) for g, v, who, on in labels(r.w.P, t)]
            if k[0] == "check": told[k] = r.log[k] = all(y is not None and not y.any() for v, _, y in got if v in r.w.h); continue
            true = r.true(x["view"], t); out = np.full(true.shape, -1, np.int64)
            for _, on, y in got:
                if y is not None: out[on] = y
            if (out >= 0).any(): r.log[k] = out
            if (out != true).any(): r.false.add(k)
            told[k] = np.maximum(out, 0)
        return told
    def sent_by(r, j, kind): return [tag for tag, l in r.w.raw if l == j and tag[1][:2] == (kind, r.atts[0]) and tag[3] != j]
    def shows(r, j, kind="top"):
        """The view gives all pads of a message that j has sent, and so its term."""
        return any(x is not None and (x == r.w.raw[tag, j].term).all() for tag in r.sent_by(j, kind) for x in [r.strip(tag, j)])
    def asked(r, kind="top"): return any(r.sent_by(j, kind) for j in r.sent) and not r.w.signed(*r.ask)


class Making(Talk):
    """The coordinator of the rounds of key generation that open rho and t."""
    def __init__(r, w, rid, wires):
        r.w, r.g0, r.atts, r.wires, r.lie, r.log, r.told, r.err, r.false, r.rounds, r.checks, r.sent = w, rid, [rid], wires, None, {}, {}, {}, set(), 0, {}, {}
        for j, h in w.h.items(): r.post(j, h.reply(name=rid, values=wires))
    def value(r, kind, a, x, t): return not r.false if kind == "check" else getattr(r.w.vault[t["wires"]], kind)
