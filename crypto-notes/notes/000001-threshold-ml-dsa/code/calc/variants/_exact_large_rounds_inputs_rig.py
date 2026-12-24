"""The ideal key generation and batches, and the coordinator, for exact_large_rounds_inputs.py."""
from _exact_large_rounds_inputs import *


@lru_cache(256)
def undo(m): m = np.frombuffer(m, np.int64); return inverse(B, (GAM[:len(m)] * m[:, None, None]).sum(0))


KER = np.nonzero(~OUT.any(0))[0].astype(np.uint8)      # the bytes that out sends to zero
SPAN = dict(low=(197, G - 197 + TOP, G2), band=(0, TOP, 0))      # the range of a reply, and a value in it


class Over(Exception):
    """The play cannot go on."""


class Rig(kit.Net):
    """Five holders with one corrupt, on two slots. want says how the standard's pass on a new nonce is to end, so that plays reach their cases."""
    plant = False

    def group(n, C=(1,), keys=1, **c):
        n.M, n.f, n.C, n.true, n.c = 5, 1, set(C), {}, BASE | c
        pairs = {(j, l): n.rng.bytes(32) for j in range(1, 6) for l in range(j + 1, 6)}
        n.h = {j: Holder(n, j, n.M, n.f, pairs, j in n.C) for j in range(1, 6)}
        if not all([h.profile(c=n.c) for h in n.h.values()]): raise Over
        n.kids = [H("kid", i, sorted(n.c.items(), key=str)) for i in range(keys)]; n.kid = n.kids[0]
        for i, kid in enumerate(n.kids):
            k = signing(i); d = dict(q1=n.res(Qq, k.s1[None]), q2=n.res(Qq, k.s2[None]), p1=n.res(Pp, [k.s1] * 2), p2=n.res(Pp, [k.s2] * 2))
            for j, h in n.h.items(): h.store(kid=kid, c=n.c, key=i, share={a: v[j - 1] for a, v in d.items()})
        return n

    def key(n, kid=None): return signing(n.kids.index(kid or n.kid))
    def res(n, R, v): return res(n.rng, R, v, n.f, n.M)

    def enter(n, how, r, to=None, each={}):
        """All holders join. The batch goes on only if all have joined one name."""
        r = dict(kid=n.kid, su=b"set-up") | r
        if "salts" not in r: r["salts"] = {j: h.salt(kid=r["kid"]) for j, h in n.h.items()}
        got = {j: getattr(n.h[j], how)(**r | each.get(j, {})) for j in to or n.h}
        job = Box(r=r, rid=next((x["rid"] for x in got.values() if x), None), wires=None, items={j: {} for j in n.h}, dg=b"", by=None)
        if len(got) == n.M and all(got.values()) and len({x["rid"] for x in got.values()}) == 1: job.by, job.got, job.dg = got[n.M], got, H("last", job.rid)
        return job

    def ends(n, job, ok=True, to=None):
        ok = ok and job.wires is not None
        for j in to or n.h: n.h[j].verdict(rid=job.rid, ok=ok, dg=job.dg, wires={k: v[j - 1] for k, v in job.wires.items()} if ok else {}, items=job.items[j] if ok else {}); n.h[j].save()
        return job

    def deal(n, job, vals):
        """vals: for each item its position and values. Items at one position of a layer share wires, and free positions hold zeros."""
        addr = {name: {} for name in vals}
        for name, (s, b, l, v) in vals.items():
            for k, x in v.items():
                w = (job.dg, name[1], *k, None if k[0] in BITS else b, l); addr[name][k] = (w, s, b)
                if w in job.wires: continue
                at = {(o[0], o[1]): o[3][k] for other, o in vals.items() if other[1] == name[1] and o[2] == l and k in o[3]}
                if k[0] in BITS: job.wires[w] = raw(n.rng, lanes([[at.get((s_, b_), 0 * x) for b_ in range(4)] for s_ in range(2)]) ^ (n.rng.choice(KER, (2,) + x.shape) if k[0] == "lam" and not job.by["plan"]["domains of tested wires"] else np.uint8(0)), n.f, n.M)
                else: job.wires[w] = n.res(Qq if k[0] in ("y", "m") else Pp, [at.get((s_, b), 0 * x) for s_ in range(2)])
        return addr

    def source(n, job, w, make):
        if w not in job.wires: job.wires[w], job.vals[w] = make()
        return w

    def first(n, new=(), atts=(), gates=(), keep=(), planted={}, off=None, r=None, to=None, each={}, **more):
        job = n.enter("join", r or dict(new=tuple(new), atts=tuple(atts), gates=tuple(gates), keep=tuple(keep)) | more, to, each)
        if job.by is None: return job
        r, c, plan, anew, rng, dg, vals, extra = job.r, job.by["c"], job.by["plan"], job.by["anew"], n.rng, job.dg, {}, {}
        job.val = {k: value("pay" if v[0].dtype == np.uint8 else "y" if k[1] == "y" else "S", {j: job.got[j]["reads"][k][0] for j in n.h}, *v[1:]) for k, v in job.by["reads"].items()}
        if off and plan["rows of domains"] or any(v.shape[1:] != (11,) for k, v in job.val.items() if k[1] == "pay"): return job      # the check refuses
        job.wires, job.vals, fetch = {}, {}, lambda x: {("fetch", x): rng.integers(0, p, (J[x], 24))} if x not in c["turn"] else {}
        for i, (x, s, b, l) in enumerate(r["new"]):
            y, at, line = planted.get(i, rng.integers(-G1 + 1, G1 + 1, SIZE[x])), np.sort(rng.choice(RAW[x], SIZE[x], replace=False)), rng.integers(0, Q, RAW[x])
            line[at] = y % Q; v = {("y", x): line} | slots(x, y, x in c["turn"], at) | (fetch(x) if x == "F" or not plan["masks of Fetch"] else {})
            if x not in anew: v |= mask(rng, x, v["pay", x], x in c["hot"])
            vals[dg, x, i] = (s, b, l, v); extra[dg, x, i] = dict(K=None, F=None, map=at); n.true[dg, x, i] = dict(v, y=y, s=s, b=b, l=l, map=at)
        for i, (s, b, l, K, F) in enumerate(r["atts"]):
            y = centre(np.r_[job.val[i, "y", "K"][job.by["maps"][i, "K"]], job.val[i, "y", "F"][job.by["maps"][i, "F"]]]).reshape(5, 256); w = ((Q - 1) // 2 - 16 * n.key(r["kid"]).mv(y)).ravel() % Q
            v = {("w1", "w"): bits(w % 16, 4).ravel()} | slots("w", w, True, None) | fetch("w") | (fetch("K") if plan["masks of Fetch"] else {}); v |= mask(rng, "w", v.pop(("pay", "w")), "w" in c["hot"])
            for x in anew: v |= mask(rng, x, job.val[i, "pay", x], x in c["hot"]) | {("lam", x): job.val[i, "lam", x]}
            vals[dg, "A", i] = (s, b, l, v); extra[dg, "A", i] = dict(K=K, F=F, map=None); n.true[dg, "A", i] = dict(v, y=y, K=K, F=F, s=s, b=b, l=l, keep=r["keep"])
        for i, s in enumerate(r["gates"]):
            vals[dg, "G", i] = (s, 0, r["gates"][:i].count(s), {("m", "G"): rng.integers(0, TOP + 1, 1536)}); extra[dg, "G", i] = dict(K=None, F=None, map=None); n.true[dg, "G", i] = vals[dg, "G", i][3]
        addr, own = n.deal(job, vals), {name: {j: {} for j in n.h} for name in vals}
        for name, (s, b, l, _) in vals.items():
            one = lambda R, kind: lambda: tuple(x[:, 0] if kind != "lane" or x.ndim == 5 and x.shape[1] == 1 else x[:, :, 0] for x in wide(rng, R, 1, kind, n.f, n.M))
            for rank in range(n.f + 1):
                rk, set_ = rank if plan["a blind for each keeper"] else 0, l if plan["a set for each attempt"] else 0
                for use in ("lock 1 K", "wrap", "lock 1 P", "refused", "chain") if name[1] == "A" else ():
                    key, R = use in ("refused", "chain"), Pp if use == "lock 1 P" else B; lane = c["lanes"] and R is B
                    same = use if R is Pp or plan["a key for each use" if key else "a blind for each use"] else key
                    w = n.source(job, (dg, same, rank if key else rk, None if lane else b if key or plan["a blind for each attempt"] else 0, set_), one(R, "lane" if lane else "slot")); addr[name][use, rank] = (w, s, b)
                    val = n.true[name][use, rank] = job.vals[w][s][b] if lane else job.vals[w][s]
                    if key and rank < len(r["keep"]): own[name][r["keep"][rank]][use] = val
                if name[1] == "G":
                    addr[name]["lock 2", rank] = (n.source(job, (dg, "two", rk, name[2] if plan["a blind for each gate"] else 0), one(Qq, "equal" if plan["equal slots"] else "slot")), s, 0)
                    addr[name]["lock 3", rank] = (n.source(job, (dg, "three", rk, l), one(Qq, "slot")), s, 0)
            for R, k in ((B, 90), (Pp, 110)) if name[1] == "A" and not c["full"] else ():
                addr[name]["x0", R.name] = (n.source(job, (dg, "x0", R.name, b if plan["x0 for each attempt"] else 0, l), lambda: wide(rng, R, k, "whole", n.f, n.M)), s, b)
                addr[name]["level", R.name] = (n.source(job, (dg, "level", R.name, b, l), lambda: (level(rng, R, 52, n.f, n.M), None)), s, b)
        for name in vals if not plan["a mask for each part"] else ():
            if ("fetch", "w") in addr[name]: addr[name]["fetch", "K"] = addr[name]["fetch", "w"]
        if off: w = addr[dg, "A", off[0]][off[1]][0]; job.wires[w] = (job.wires[w] + off[2]) % 2
        for name, (s, b, l, _) in vals.items():
            lend = {k: addr[name].pop(k) for k in [("N", "K")] if name[1] == "A" and k in addr[name] and not plan["N with attempt"]}
            for j in n.h: job.items[j][name] = dict(extra[name], s=s, b=b, l=l, addr=addr[name], own=own[name][j], lend=lend)
        job.made = {x: [name for name in vals if name[1] == x] for x in ("K", "F", "A", "G")}
        return job

    def second(n, names, to=None, **more):
        job = n.enter("turn", dict(names=tuple(names)) | more, to)
        if job.by is None: return job
        get, job.wires = lambda k, s: value("S", {j: job.got[j]["reads"][k] for j in n.h}, s, 0), {}
        for k in [k[:4] for k in job.by["reads"] if k[-1] == "a"]:
            out = [turned(k[1], get(k + ("a",), s), get(k + ("b",), s), get("p1", s), get("p2", s), job.by["c"]["full"]) for s in range(2)]
            job.wires[(job.dg,) + k + (out[0][0],)] = n.res(Pp, [x[1] for x in out])
        return job

    def made(n, job, turn=True, **more):
        """A batch to its pass, with its turn."""
        if n.ends(job).wires is None: raise Over
        if turn and any(job.made["A" if x == "w" else x] for x in n.c["turn"]) and n.ends(n.second([job.dg], kid=job.r["kid"], **more)).wires is None: raise Over
        return job

    def draw(n, want, K=None, edge=False, kid=None):
        for _ in range(4000):
            y = n.rng.integers(-G1 + 1, G1 + 1, (5, 256))
            if edge: y[0, 5] = G1 - 196
            if K: y[:3] = n.true[K]["y"].reshape(3, 256)
            if not want[1]: return y
            st = stock(n.key(kid), y, want[0], n.c["omega"])
            if want[1](st) if callable(want[1]) else st.why == want[1]: return y
        raise Over

    def parts(n, want, carry={}, at=None, edge=False, kid=None, turn=True):
        """Parts for attempts at these positions, each in the slot of its attempt and in another lane. Gives the fields of the attempts."""
        used, at, new, planted = set(), dict(enumerate(at or ())), [], {}
        for i, w in enumerate(want):
            s = n.true[carry[i]]["s"] if i in carry else i % 2
            at.setdefault(i, next((s, b, l) for l in range(9) for b in range(4) if (s, b, l) not in used | set(at.values()))); used.add(at[i]); y = n.draw(w, carry.get(i), edge, kid)
            for x, v, d in (("K", y[:3], 1), ("F", y[3:], 2))[i in carry:]: planted[len(new)] = v.ravel(); new.append((x, at[i][0], (at[i][1] + d) % 4, at[i][2]))
        job = n.made(n.first(new, planted=planted, kid=kid or n.kid), turn); Ks, Fs = iter(job.made["K"]), iter(job.made["F"])
        return [(*at[i], carry[i] if i in carry else next(Ks), next(Fs)) for i in range(len(want))]

    def pool(n, msg, *want, gates=2, keep=(1, 2), carry={}, at=None, edge=False, kid=None, turn=True, **more):
        atts = n.parts([w if isinstance(w, tuple) else (msg, w) for w in want], carry, at, edge, kid) if want else ()
        n.job = n.made(n.first((), atts, [i % 2 for i in range(gates)], keep if want else (), kid=kid or n.kid, **more), turn)
        return (*n.job.made["A"], *n.job.made["G"])

    def serves(n, a):
        """Whether a batch that carries the K of this attempt goes on."""
        return n.first((), n.parts([(b"", None)], {0: n.true[a]["K"]}), (), n.c["rot"][0]).wires is not None

    def stock(n, a, msg, kid=None): return stock(n.key(kid), n.true[a]["y"], msg, n.c["omega"])

    def low(n, a, gate, c, w1, kid=None):
        key = n.key(kid)
        return ((((Q - 1) // 2 - 16 * key.mv(n.true[a]["y"])).ravel() - w1) * pow(16, -1, Q) + times(c, key.s2, Q).ravel() + n.true[gate]["m", "G"]) % Q


class Talk(kit.Party):
    """The coordinator of one run. It adds messages, and takes off the streams of the keys that it holds. It plays the cheater on its own view."""

    def __init__(t, n, blocks, gate, msg, S=(1, 2, 3), to=None, kid=None, approve=True, each=None, lies=True, **more):
        super().__init__(n, "coordinator")
        t.n, t.kid, t.blocks, t.msg, t.log, t.held, t.b, t.at, t.rounds, t.lies, t.noise, t.fix, t.all, t.told = n, kid or n.kid, blocks, msg, {}, {}, 0, None, 0, lies, None, {}, {}, {}
        for j in S if approve else (): n.h[j].approve(kid=t.kid, msg=msg)
        t.mu, t.keep = more.pop("mu", message_rep(n.key(t.kid).pk, msg)), n.true[blocks[0][0]]["keep"]
        r = dict(kid=t.kid, mu=t.mu, hM=H("message", msg), O=tuple(n.h), S=S, gate=gate, blocks=blocks) | more
        t.hear({j: n.h[j].start(**r | (each or {}).get(j, {})) for j in to or n.h})

    def hear(t, sent, again=False):
        t.sent = {j: m for j, m in sent.items() if m}
        if not t.sent: t.stage = None; return
        lead = t.sent[max(t.sent)]; t.stage, t.runs, t.now = lead["stage"], {j: m["run"] for j, m in t.sent.items()}, {}
        t.rounds += not again; t.all = t.runs | t.all; before = {k: v.tobytes() for k, v in t.held.items()}
        for x in lead["places"]:
            name, total, whole = x["name"], None, True
            for j, m in t.sent.items():
                y = next((y for y in m["places"] if y["name"] == name and y["val"] is not None), None)
                if y is None: continue
                v, keys = y["val"] if j != t.noise or name[0] != "z" else y["val"] * 0, [t.knows(j, m["run"], k) for k in y["used"]]
                if any(k is None for k in keys): whole = False
                elif keys: v = v - stream(x["mod"], v.shape, m["g"], y["shut"], j, keys)
                total = v % x["mod"] if total is None else (total + v) % x["mod"]
            t.log["sum", name] = (total, lead["g"])
            if total is None or not whole:
                t.log.pop(name, None); t.fix.pop((("chain", name[1]), name[-1], "link"), None) if x["kind"] == "link" else t.held.pop(name, None) if name + ("link",) not in t.fix else None
                continue
            t.log[name] = t.now[name] = total
            if x["kind"] == "lock": t.held[name] = total
            if x["kind"] == "link": t.held[("chain", name[1]), name[2]] = t.fix[("chain", name[1]), name[2], "link"] = total
            if x["kind"] == "back":      # a reverse lock shows its key beside marks that have shown
                m = t.log.get(("mark", name[0][1], "w" if name[0][0] == "refused" else "y"))
                if name + ("link",) in t.fix: continue
                if m is not None and m.any(): t.held[name] = B.lm(total, undo(m.tobytes()))
                else: t.held.pop(name, None)
        if before != {k: v.tobytes() for k, v in t.held.items()}: t.hear(t.sent, True)      # more places open

    def knows(t, j, run, k): return t.n.h[j].runs[run].own.get(k) if j in t.n.C and t.lies else (t.held | t.fix).get((k, j))
    def clear(t, a, x): return ("mark", a, x) in t.log and not t.log["mark", a, x].any()
    def passes(t, a): return t.clear(a, "y") and (t.n.c["form"] == "bare" or t.clear(a, "w"))
    def me(t, j=1): return t.n.h[j].runs[t.all[j]]
    def mine(t, a, j=1): return next(x for x in t.me(j).gen.gi_frame.f_locals["at"] if x.a == a)

    def step(t, change=None, to=None):
        """One reply. change may alter values and the word that goes with them. If the sum at Low or Band lies out of range, as when it stays shut, a lying coordinator replies with values in range, so that the run goes on."""
        block, then = t.blocks[t.b], None
        if t.stage == "marks w": on = tuple(i for i, a in enumerate(block) if t.clear(a, "w")); then = ("on", on) if on else ("next",)
        if t.stage == "three": then = next((("pick", (t.b, i)) for i, a in enumerate(block) if t.passes(a)), ("next",))
        box = Box(then=then, now=t.now, stage=t.stage, vals={})
        if change: change(box)
        if box.then == ("next",) and t.b + 1 == len(t.blocks): return t.close()
        lead = t.sent[max(t.sent)]; want = lead["want"] | lead["more"].get(box.then and box.then[-1], {})
        vals = {k: box.vals.get(k, box.now.get(k, t.log.get(k, np.zeros(shape, np.int64)))) for k, (mod, shape) in want.items()}
        for k, (lo, hi, fill) in ((k, SPAN[k[0]]) for k in vals if t.lies and k[0] in SPAN and k not in box.vals):
            if ((vals[k] < lo) | (vals[k] > hi)).any(): vals[k] = np.full(vals[k].shape, fill)
        if box.then and box.then[0] == "next": t.b += 1
        if box.then and box.then[0] == "pick": t.at = t.blocks[box.then[1][0]][box.then[1][1]]
        t.told |= vals
        t.hear({j: t.n.h[j].reply(run=t.runs[j], vals=vals, then=box.then) for j in t.sent if j in (to or t.sent)})

    def until(t, stage="end", change=None, to=None):
        while t.stage not in (stage, "end", None): t.step(change, to)
        return t

    def close(t):
        for j, run in t.all.items(): t.n.h[j].close(run=run)
        t.stage = None
        return t

    def prove(t, item, lock, to=None, key=None, run=None):
        return [t.n.h[g].prove(run=run or t.all[g], item=item, lock=lock, key=key or t.held.get((lock, g), np.zeros((9, 8), np.int64)).tobytes()) for g in to or set(t.keep) & set(t.all) - t.n.C]

    def z(t, a=None): return centre(t.log["z", a or t.at].reshape(5, 256)) if ("z", a or t.at) in t.log else None

    def signature(t):
        z, key = t.z(), t.n.key(t.kid)
        if z is None: return None
        w1 = word(t.told["top", t.at]).reshape(6, 256); ct = challenge(t.mu, w1); h = high_bits(key.mv(z) - times(sample_in_ball(ct), key.t1 << 13, Q)) != w1
        sig = sig_encode(ct, np.clip(z, -G1 + 1, G1), h) if h.sum() <= 55 else bytes(3309)
        return sig if not t.keeps("Verify") or verify(key, sig, t.msg) else None
