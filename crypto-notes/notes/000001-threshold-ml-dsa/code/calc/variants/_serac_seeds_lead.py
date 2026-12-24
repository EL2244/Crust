"""The coordinator for serac_variants_inputs.py. It passes messages and adds them, and plays call its steps with lies."""
from _serac_seeds_sign import *


class Stop(Exception):
    """A party refused, so the coordinator cannot go on."""
def must(x):
    if x is None or isinstance(x, (bool, np.bool_)) and not x: raise Stop
    return x
FIRST = dict(f=1, M=3, T=2, kind=1, V="12345", m0=3, sets=((1, 2, 3), (1, 2, 4)))
SECOND = dict(FIRST, T=3, kind=2, V="1245")


class World:
    """One list of N holders, of which those in bad are corrupt. It starts with a run, a first set-up, a generated key and, under (V1), one set-up for batches."""
    def __init__(w, net, N=4, bad=(2,), parties=None, start=True, S=None, **d):
        w.net, d = net, FIRST | d
        if not hasattr(net, "eng"): net.eng, net.bad, net.quiet, net.bend = Engine(net), set(bad), False, 0; expand.cache_clear()
        w.J = parties or {j: Holder(net, j, j in bad) for j in range(1, N + 1)}; w.d = d; w.p = w.profile(); w.S = S or tuple(range(1, d["T"] + 1))
        w.att, w.dep, w.info, w.stock, w.count, w.honest = {}, {}, {}, {}, dict(att=0, rel=0, asked=0, ok=0), [j for j, x in w.J.items() if not x.corrupt]
        if start:
            w.run = w.pairs(); w.su = w.setup(w.p.A); w.keygen()
            if "1" in w.p.V: w.su = w.setup(w.p.sets[0], use=w.kid)
    def profile(w, **more):
        p = Prof(holders=tuple(x.key for x in w.J.values()), **(w.d | more)); [x.take_profile(p) for x in w.J.values()]; return p
    def pairs(w, p=None, **lie):
        p = p or w.p; salts = {v: must(x.run_salt(prof=p.hash)) for v, x in w.J.items()}; cts = {v: must(x.run_name(salts=salts, **lie)) for v, x in w.J.items()}
        macs = {v: must(x.run_keys(cts={u: c[v] for u, c in cts.items() if u != v})) for v, x in w.J.items()}
        return [must(x.run_store(macs={u: m[v] for u, m in macs.items() if u != v})) for v, x in w.J.items()][0]
    def setup(w, hs, use=None, p=None, run=None, J=None, bend=None, word=None, old=None, **lie):
        p, J = p or w.p, J or w.J; salts = w.salts = {j: must(J[j].su_salt(prof=p.hash, holders=hs, run=run or w.run, **lie)) for j in hs} | (old or {}); sent = {k: v for j in hs for k, v in must(J[j].su_send(salts=salts)).items()}
        if bend: sent = {k: xor(v, bytes([1]) * 32) if k[0] == bend else v for k, v in sent.items()}
        macs = {j: must(J[j].su_echo(sent={U: v for (to, U), v in sent.items() if to == j})) for j in hs}
        name = [must(J[j].su_store(macs={v: macs[v][j] for v in hs if v != j})) for j in hs][0]; use is False or w.admit(name, "own", use or p.hash, hs, word); return name
    def admit(w, name, origin, use, hs=None, run=None): [w.J[j].admit(name, origin, use, run) for j in hs or w.J]
    def name(w, d): [x.named.add((w.p.hash, d.vk)) for x in w.J.values()]      # the profile names this dealer of set-ups
    def dealt_setup(w, d, hs, use=None, who=None, prof=None, **lie):
        if not d.corrupt: w.name(d)
        m = must(d.deal_setup(holders=hs, **{k: lie.pop(k) for k in ("more",) if k in lie})); name = [must(w.J[j].take_setup(**(m[j] | dict(prof=(prof or w.p).hash) | lie))) for j in who or hs][0]
        if use: w.admit(name, lie.get("dealer", d.vk), use, hs)
        return name
    def keygen(w, su=None, profs={}, fail=False):
        su = su or w.su; salts = {j: must(x.key_salt(prof=profs.get(j, w.p).hash, setup=su)) for j, x in w.J.items()}; names = [must(x.key_join(salts=salts)) for x in w.J.values()]
        pub = must(w.net.eng.run(names[0], fail)); w.kid = [must(x.key_end(name=n)) for n, x in zip(names, w.J.values())][0]; w.key = w.net.eng.keys[w.kid][0]; return pub
    def dealt(w, d, setup=None, named=True, ask={}, who=None, **lie):
        if named: [x.dealers.add((w.p.hash, d.vk)) for x in w.J.values()]
        m = must(d.deal(setup=setup, **ask)); w.kid = [must(w.J[j].take_deal(**(m[j] | dict(prof=w.p.hash) | lie))) for j in who or w.J][0]; w.key = d.key; w.net.eng.keys.setdefault(w.kid, w.net.eng.keys[d.kid]); return m
    def publish(w, origin, who=None, p=None, **lie): return Publisher(w.net, p or w.p, origin).publish(**(dict(rho=w.key.rho, t=w.key.t, reports={j: must(w.J[j].report(kid=w.kid)) for j in who or w.J}) | lie))
    def approve(w, msg, S=None, ctx=b"", kid=None): [w.J[j].approve(kid or w.kid, S or w.S, ctx, msg) for j in S or w.S]
    def preparers(w, su=None): hs = next(x.setups[su or w.su]["hs"] for x in w.J.values() if (su or w.su) in x.setups); return hs if "1" in w.p.V else hs[:w.p.M]
    def ask(w, kind, count=1, S=None, su=None, prep=None, salt_su=None, **more):
        prep = prep or w.preparers(su); salts = {j: must(w.J[j].salt(kid=w.kid, setup=salt_su or su or w.su)) for j in prep}
        return dict(kid=w.kid, setup=su or w.su, prep=prep, S=S or w.S, kind=kind, count=count, salts=salts) | more
    def joined(w, req, told={}): return [must(w.J[j].join(req=req | told.get(j, {}))) for j in req["prep"]][0]
    def finish(w, req, rid, who=None, **end):
        pub = w.pub = must(w.net.eng.run(rid, **end)); g = pub["g"]; got = {j: w.J[j].verdict(rid=rid) for j in who or req["prep"]}; [must(x) for x in got.values()]; w.info[g] = req
        w.raw = {j: x for j, x in got.items() if x is not True}; w.add(req.get("pool", g), g if req["kind"] == "non" else None, w.raw)
        for t, x in enumerate(req.get("plan", ())):
            if t + 1 not in pub["voids"]: w.att[g, "att", t + 1] = dict(nonce=x[0], S=req["S"], J=pub["J"][t], kid=w.kid, p=w.p, key=w.key, blocks=next(w.J[j].att[g, "att", t + 1]["blocks"] for j in req["S"] if (g, "att", t + 1) in w.J[j].att))
        return [al for al in w.att if al[0] == g] if req["kind"] == "att" else [(g, i) for i in req.get("index", range(1, req["count"] + 1))]
    def batch(w, kind, count=1, end={}, told={}, **more):
        if kind == "non" and w.p.kind == 1 and "3" not in w.p.V and "pool" not in more: more["pool"] = w.get("kit", peek=True, **{k: v for k, v in more.items() if k in ("S", "su", "prep")})[0]
        req = w.ask(kind, count, **more); return w.finish(req, w.joined(req, told), **end)
    def add(w, pool, batch, raw_):
        for rows in raw_.values():
            for k, i, v in rows:
                at = w.dep.setdefault((pool, batch, k, i), {}); [at.update({x: plus(X, [at[x], v[x]]) if x in at else v[x]}) for x, X in PLACES[k]]
    def helpers(w, g): r = w.info[g]; return [h for h in w.p.panel(r["S"], r["prep"]) if h not in r["S"]]
    def sums(w, pool, batch, kind, index):
        if (pool, batch, kind, index) not in w.dep and "3" in w.p.V: w.add(pool, batch, {h: must(w.J[h].deposit(pool=pool, batch=batch)) for h in w.helpers(pool)})
        return w.dep.get((pool, batch, kind, index)) or {x: 0 * v for x, v in w.J[w.info[pool]["S"][0]].products(w.J[w.info[pool]["S"][0]].old[pool, "pool"], kind, w.J[w.info[pool]["S"][0]].old.get((batch or pool, index))).items()}
    def get(w, kind, peek=False, fit=lambda n: True, **more):
        """An unused nonce or kit of the coordinator's stock."""
        pool = w.stock.setdefault((w.kid, kind, repr(more), w.su), [])
        for _ in range(12):
            for n in pool:
                if fit(n): peek or pool.remove(n); return n
            pool += w.batch(kind, 3 if kind == "non" else 16, **more)
        raise Stop
    def attempts(w, nonces, blocks=None, **more): return w.batch("att", plan=[[n, *(blocks[t] if blocks else [None] * len(w.p.blocks))] for t, n in enumerate(nonces)], **more)
    def top(w, al, msg, ctx=b"", who=None, **ask):
        B = w.att[al]; got = [must(w.J[j].top(al=al, ctx=ctx, msg=msg, **ask)) for j in who or B["S"]]
        return np.concatenate([xsum(np.array([np.zeros(B["p"].at(*b).stop - B["p"].at(*b).start, np.int64)] + [m[b] for m in got if b in m])) for b in B["p"].blocks])
    def begin(w, al, msg, ctx=b"", who=None, M=None, ask={}, tell={}, W=None):
        B = w.att[al]; got = w.top(al, msg, ctx, who, **ask); B["W"] = got if W is None else W; w.count["att"] += 1; [must(x) for x in [w.J[j].top_reply(al=al, W=B["W"], **tell) for j in who or B["S"]]]
        B["w1"] = (B["W"] + (B["J"] >> (B["p"].r - 4))) % 16; B["ct"] = challenge(tell.get("mu") or mu_of(B["key"].rho, B["key"].t, M or ask.get("M") or formatted(ctx, msg)), B["w1"].reshape(6, 256))
        B["c"] = tell.get("c", sample_in_ball(B["ct"])); B["sums"] = np.zeros(1536, np.int64); return B["c"]
    def stage(w, al, st, kit=None, who=None):
        B = w.att[al]; got = B["got"] = {j: must(w.J[j].stage(al=al, **({"kit": kit} if kit else {}))) for j in who or B["S"]}
        B["sums"][768 * st:768 * st + 768] = np.concatenate([sum(m[b] for m in got.values() if b in m) % Q for b in B["p"].blocks if b[0] == st])
        if kit: B.update(kit=kit, D=int(sum(m["D"] for m in got.values())[0] % P))
        return B["sums"][768 * st:768 * st + 768]
    def psi(w, al): B = w.att[al]; return (B["sums"] + 16 * B["p"].om * B["J"]) % Q
    def reply(w, al, st, sums=None, D=None, who=None):
        B = w.att[al]; at = slice(768 * st, 768 * st + 768); out = []
        for j in who or B["S"]:
            more = dict(D=B["D"] if D is None else D) if st else {}
            if st and B["p"].kind == 1: more["tags"] = [plus(X, [m["tags"][j][i] for l, m in B["got"].items() if l != j]) for i, X in enumerate("q2")]
            out.append(w.J[j].stage_reply(al=al, sums=B["sums"][at] if sums is None else sums, **more))
        [must(x) for x in out]; B["told"] = B.get("D") if D is None else D
    def low(w, al, kit=None, move=None, shift=0):
        """Both stages and Mask. move gives the sums that are told, and D is told with a shift."""
        for st in (0, 1):
            got = w.stage(al, st, kit=(kit(al) if callable(kit) else kit or w.kit_for(al)) if st else None); w.reply(al, st, move and move(al, st, got), (w.att[al]["D"] + shift) % P if st else None)
    def kit_for(w, al, fit=lambda n: True):
        B = w.att[al]; r = w.info[B["nonce"][0]]; pool = r.get("pool"); must(w.serves(B["nonce"], fit))
        return w.get("kit", fit=lambda n: fit(n) and pool in (None, n[0]), **({} if r["S"] == w.S else {"S": r["S"]}))
    def serves(w, n, fit=lambda k: True): pool = w.info[n[0]].get("pool"); return pool is None or any(k[0] == pool and fit(k) for at, x in w.stock.items() if at[1] == "kit" for k in x)      # its pool has a kit left
    def opened(w, al, batch=None, **ask):
        B = w.att[al]; got = [must(w.J[j].release(al=al, **ask, **({"batch": batch} if batch else {}))) for j in B["S"]]; g, i = B["kit"]; b, n = B["nonce"]
        f = forms(B["p"], B["c"], B["told"], w.sums(g, None, "pool", None), w.sums(g, None, "kit", i), w.sums(w.info[b].get("pool", g), batch or b, "non", n))
        return [plus(X, [f[t]] + [m[t] for m in got]) for t, X in enumerate("P2")]
    def answered(w, al, e, keys=None, less=0):
        """e is one pair, or a pair for each signer. less is a part of the sums in P that the adversary knows."""
        B = w.att[al]; S = B["S"]; got = [must(w.J[j].answer(al=al, e=e[j] if isinstance(e, dict) else e)) for j in S]; fa = w.sums(B["kit"][0], None, "kit", B["kit"][1]); vw = got[0]["vw"]
        kP = (plus("P", [fa["fa"]] + [m["P"] for m in got]) - less) % P; own = lambda t, j, i, v: w.J[j].kept["keys"][i] if w.J[j].corrupt else keys(j, vw)[i] if keys else v[t]; B["kP"] = kP
        k2 = B["k2"] = plus("2", [fa["fa2"]] + [m["K"] ^ wrap("answer wrap", vw, j, len(S), own(t, j, 0, kP)) * on(w.net, "wrap of Answer") for t, (j, m) in enumerate(zip(S, got))])
        return (sum(m["z"] for m in got) - sum(lock("answer lock", vw, j, own(t, j, 0, kP), own(t, j, 1, k2)) for t, j in enumerate(S))) % Q
    def second(w, al, keys=None, **ask):
        """Release in the second kind. keys holds keys of honest keepers that the adversary has from elsewhere."""
        B = w.att[al]; S = B["S"]; vw = next(w.J[j].att[al]["d"] for j in S if al in w.J[j].att); got = {j: must(w.J[j].release(al=al, **ask)) for j in S}
        K = ask["keepers"] if "keepers" in ask and "form keepers" in w.net.drop else S[:B["p"].f + 1]; B["first"] = {(i, t): plus(X, [m["first"][i, t] for m in got.values()]) for i in K for t, X in enumerate(WIRES[:3])}
        ks = {i: list(w.J[i].kept["keys"]) if w.J[i].corrupt else list((keys or {}).get(i, [B["first"][i, t] for t in range(3)])) for i in K}
        last = B["last"] = xsum(np.array([m["last"] for m in got.values()] + [wrap("wrap", vw, i, len(K), *ks[i][:3]) * on(w.net, "wrap of Release") for i in K]))
        B["keys"] = {i: (ks[i] + [last[t]])[:4] for t, i in enumerate(K)}
        return (sum(m["z"] for m in got.values()) - sum(lock("lock", vw, i, *B["keys"][i]) for i in K)) % Q
    def release(w, al, **ask): return w.response(al, w.answered(al, w.opened(al, **ask)) if w.att[al]["p"].kind == 1 else w.second(al, **ask))
    def response(w, al, z):
        """z, or None if it is no response of this attempt. Only this test reads the ideal part."""
        B = w.att[al]; z = centre(z); low = centre((w.net.eng.items[al[0], al[1:]]["Wsum"].reshape(6, 256) - B["key"].mul(z.reshape(5, 256) - mul(B["c"], B["key"].s1))) % Q)
        return z if np.abs(low.ravel()[1:]).max() < 20000 else None
    def signature(w, al, z):
        B = w.att[al]; z = z.reshape(5, 256); hint = high_bits((B["key"].mul(z) - mul(B["c"], B["key"].t1 << D_)) % Q) != B["w1"].reshape(6, 256)
        return sig_encode(B["ct"], z, hint) if np.abs(z).max() < G1 - BETA and hint.sum() <= OMEGA else None
    def verifies(w, sig, msg, ctx=b""):
        try: MLDSA65PublicKey.from_public_bytes(w.key.pk).verify(sig, msg, ctx or None); return True
        except InvalidSignature: return False
    def end(w, *names): [x.end(names=list(names)) for x in w.J.values()]
    def sign(w, msg, alone=False, tries=60, **ask):
        """An honest coordinator: three attempts on a nonce under (V5), blocks from a batch of their own if alone is set, and the reuse of nonces and blocks."""
        free = w.stock.setdefault(("free", w.kid, w.su, w.S), dict(non=[], blk={b: [] for b in w.p.blocks}, att=[])); first = w.J[w.S[0]]
        for _ in range(tries):
            if not free["att"]:
                ns = [n for n in free["non"] if first.mem.get(n, {}).get("st") == ("free",) and w.serves(n)]; ns += [w.get("non", fit=w.serves) for _ in range((1 if w.p.m0 == 3 else 3) - len(ns))]; free["non"] = ns
                if alone and not any(free["blk"].values()): [free["blk"][b].append(n) for b, n in zip(w.p.blocks * 2, w.batch("blk", 2 * len(w.p.blocks), places=w.p.blocks * 2))]
                free["att"] = w.attempts(ns * w.p.m0, [[free["blk"][b].pop() if free["blk"][b] else None for b in w.p.blocks] for _ in range(3)]); continue
            al = free["att"].pop()
            try:
                if al not in first.att: raise Stop
                w.begin(al, msg, **ask); w.low(al); z = w.release(al)
            except Stop: z = None
            w.end(al); [free["blk"][b].append(n) for b, n in zip(w.p.blocks, w.att[al]["blocks"]) if first.mem[n]["st"] == ("free",)]
            sig = z is not None and w.signature(al, z); w.count["rel"] += z is not None
            if sig: ok = w.verifies(sig, msg); w.count["asked"] += 1; w.count["ok"] += ok
            if sig and (ok or not on(w.net, "Verify")): return sig
