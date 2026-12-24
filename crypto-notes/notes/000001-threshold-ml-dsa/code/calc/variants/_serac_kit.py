"""Parties for serac_kit_inputs.py (Table D of proofs/frazil.md): Serac on a kit with no adder, and in blocks.

They are the parties of _serac_seeds_*.py with the steps that Table D adds. Pieces of a mask and their coins come from the seeds, and each party forms its point of the mask.
The gates and the check of a pool are ideal. Only the rules in OURS count as met.
"""
from fractions import Fraction
from math import log

from _serac_seeds_moves import *

OURS = {"room", "range of n", "form of a pool", "form at Mask", "margin", "coin for L", "coin lengths", "coin masses", "clearing", "own bits", "upsilon", "row for the reply", "reply in the mask", "own view",
        "in order", "keeps its message", "view in Release", "kit free", "count of attempts", "count of releases", "each call counts", "share of the count"}
MORE_FIT, mpf = dict(form="none", n=22, coin_k=None, less=0, flat=False, clears=True, circuit="own", caps=(10 ** 9, 10 ** 9)), SC["mpf"]
circle = lambda k: mpf(2 ** 17) / (9 * mpf(k) * Q / 2 ** 17)
back = lambda e, n: (2 * P * e + 2 ** n) // 2 ** (n + 1)
piece = lambda k, rid, i, what: int(F(k, "P", (1,), "src", rid, i, what)[0])


class Only(set):
    def add(s, x):
        if x in OURS: super().add(x)


class KitNet(Net):
    def __init__(n, *a): super().__init__(*a); n.met = Only()


class Coin:
    """E on n bits: a top bit that clears the next eleven, five digits of four bits, and fair bits below. Masses are integers."""
    @lru_cache(None)
    def __new__(cls, k, n, less, clears, flat=False):
        s, u, near_ = super().__new__(cls), circle(k) / 2 ** n, lambda x: int(x + mpf(1) / 2)
        s.n, s.fair, s.clears, s.parts, s.t = n, n - 21, clears, [], 46 - less
        for i, t in enumerate((30, 34, 38, 42, 46)):
            w = [SC["mexp"](-u * j * 2 ** ((n - 41 if flat else s.fair) + 4 * i)) for j in range(16)]; m = [near_(x / sum(w) * 2 ** (t - less + 4)) for x in w]; m[0] += 2 ** (t - less + 4) - sum(m); s.parts.append(m)
        s.top = near_(SC["mexp"](-u * 2 ** (n - 1)) * 2 ** s.t); return s
    def draw(s, g):
        E = int(g.integers(2 ** s.fair))
        for i, m in enumerate(s.parts): E += int(np.searchsorted(np.cumsum(m), g.integers(sum(m)), "right")) << s.fair + 4 * i
        return E if g.integers(2 ** s.t) >= s.top else 2 ** (s.n - 1) + (E % 2 ** (s.n - 12) if s.clears else E)
    def low(s, y, parts):
        """The chance that the fair bits and these digits reach y."""
        if y <= 0 or y >= 2 ** s.fair * int(np.prod([len(m) for m in parts])): return Fraction(y <= 0)
        t, y = Fraction(2 ** s.fair - y % 2 ** s.fair, 2 ** s.fair), y >> s.fair
        for m in parts: j, y = y % len(m), y // len(m); t = (sum(m[j + 1:]) + m[j] * t) / sum(m)
        return t
    def tail(s, y):
        a, cut = Fraction(s.top, 2 ** s.t), s.parts[:2] + [[sum(s.parts[2][0::2]), sum(s.parts[2][1::2])]]
        return (1 - a) * s.low(y, s.parts) + a * s.low(y - 2 ** (s.n - 1), cut if s.clears else s.parts)


class KitProf(Prof):
    def __init__(p, net, **d):
        super().__init__(**(MORE_FIT | d)); p.n0 = comb(p.M if "1" in p.V else p.N, p.f); p.E = lambda n: Coin(p.coin_k or p.k, n, p.less, p.clears, p.flat)
        base, eta = p.lev, p.n0 << 41 - p.n if p.form == "none" and on(net, "margin") else 0
        p.lev, p.Lam = (lambda x: base(x) + eta), 9.05 * 843 / (3 * p.step)


class KitEngine(Engine):
    def run(e, name, fail=False, lie=None, void=(), off=0):
        e.name = name; pub = super().run(name, fail, lie, void, off)
        if pub and lie and lie != "cells" and not on(e.net, "row for the reply"): e.runs[name]["ok"] = True
        return pub
    def non(e, g, p, r, job, out, lie, void):
        own = SC["draw"]
        if p.circuit != "own": SC["draw"] = lambda g, n: abs(own(g, 1)) * (1 - 2 * g.integers(0, 2, n))      # one magnitude for all places, and signs apart
        try: return super().non(g, p, r, job, out, lie, void)
        finally: SC["draw"] = own
    def kit(e, g, p, r, job, out, lie, void):
        """lie is a shift of each reply, in steps of the circle."""
        form, n = job["form"]
        if form == "adder": return super().kit(g, p, r, job, out, lie, void)
        seeds = {U: k for x in r["who"].values() for U, k in x["seeds"].items()}; val, S, m = [], job["S"], p.N + 1; sh = lambda X, *s: share(g, X, draw(g, X, s + SHAPE[X]), p.f, m)
        lam = draw(g, "P", (4,)); pool = dict(lam=share(g, "P", lam, p.f, m), lam2=sh("2")) if p.kind == 1 else {}
        for i in job["new"]:
            pcs = [(piece(k, e.name, i, "r"), piece(k, e.name, i, "upsilon") * on(e.net, "upsilon")) for k in seeds.values()]; o, E = int(g.integers(2 ** n)), p.E(n).draw(g)
            eo = (o - E - sum((2 ** n * x + y) // P for x, y in pcs)) % 2 ** n; pts = dict(cell=share(g, "2", (np.arange(64) == o >> n - 6).astype(np.int64), p.f, m))
            if p.kind == 1: pts |= dict(aP=sh("P"), a2=sh("2"), fP=sh("P", len(S)), f2=sh("2", len(S)))
            val.append(dict(r=(sum(x for x, _ in pcs) + back(eo, n)) % P, cell=o >> n - 6, E=E, n=n, eo=eo, pts=pts))
            for a in out: out[a].setdefault("items", []).append({x: v[a] for x, v in pts.items()} | dict(eo=(eo + (lie or 0)) % 2 ** n, n=n))
        for a in out: out[a]["pool"] = {x: v[a] for x, v in pool.items()}
        return dict(made=list(zip(job["new"], val)) + [("pool", dict(lam=lam, pts=pool))], eo=[x["eo"] for x in val]), val


class Kept(Holder):
    """A holder. Its caller keeps two counts for each key over all restarts."""
    def __init__(s, *a): s.counts, s.kepts, s.counted = {}, {}, False; super().__init__(*a)
    def take_profile(s, p):
        new = p.form == "none"
        try: s.need(range_of_n=not new or 22 <= p.n <= 41, room=not new or 48 * p.n0 <= 100 * 2 ** (p.n - 10), coin_for_L=p.coin_k in (None, p.k), coin_lengths=p.less == 0, coin_masses=not p.flat, clearing=p.clears, own_bits=p.circuit == "own")
        except Refused as e: return s.net.refused.append((s.j, "take profile", e.args[0]))
        return super().take_profile(p)
    def cap(s, p, i): return p.caps[i] // (p.N if s.keeps("share of the count") else 1)
    @step("prof", "form?")
    def kit_form(s, prof, form=None): p = held(s.profs, prof); own = (p.form, p.n); s.need(form_of_a_pool=form in (None, own)); return form or own
    @step("req")
    def join(s, req):
        r = held(s.keys, req.get("kid")); p, more = s.profs[r["prof"]], len(req.get("plan", ())) * (s.j in req.get("S", ())); c = s.counts.setdefault(r["kid"], [0, 0])
        form = s.kit_form(prof=p.hash, form=req.pop("form", None))
        if not form: return None
        s.need(count_of_attempts=c[0] + more <= s.cap(p, 0)); rid = super().join(req=req)
        if rid: c[0] += more; s.net.eng.runs[rid]["who"][s.j]["form"] = form
        return rid
    def mask(s, y, eo): y["r"] = (y["r0"] + back(eo, y["n"]) * on(s.net, "reply in the mask")) % P
    @step("rid")
    def verdict(s, rid):
        b = held(s.pending, rid); su = s.setups[b["setup"]]
        for i, y in zip(b["new"], s.net.eng.end(s.j, rid)[1].get("items", ())):
            if "eo" in y: y["r0"] = sum(mp(weights("P", (0, *U), s.j)[0], piece(k, rid, i, "r")) for U, k in su["seeds"].items()) % P; s.mask(y, y["eo"])
        return super().verdict(rid=rid)
    @step("pool", "batch", "eo?")
    def deposit(s, pool, batch, eo=None):
        for y in held(s.mem, (pool, "pool"))["items"] if eo is not None and not on(s.net, "own view") else (): s.mask(y, eo)
        return super().deposit(pool=pool, batch=batch)
    @step("al", "ctx", "msg")
    def top(s, al, ctx, msg):
        x = held(s.att, al); s.closing(al, keeps_its_message=x["step"] == "ready")
        if x["step"] == 0: x["step"] = "ready"
        return super().top(al=al, ctx=ctx, msg=msg)
    @step("al", "kit?", "eo?", "form?")
    def stage(s, al, kit=None, eo=None, form=None):
        y = s.mem.get(kit, {})
        if "eo" in y and eo is not None and not on(s.net, "own view"): s.mask(y, eo)      # a cheater takes a copy only where the honest parties do
        if "eo" in y and form == "adder" and not on(s.net, "form at Mask"): y["r"] = y["r0"]
        return super().stage(al=al, **({"kit": kit} if kit else {}))
    @step("al")
    def release(s, al):
        x = held(s.att, al); p, c = s.profs[s.keys[x["kid"]]["prof"]], s.counts[x["kid"]]; new = s.keeps("each call counts") or not s.counted
        s.closing(al, count_of_releases=c[1] + new <= s.cap(p, 1)); out = super().release(al=al)
        if out is not None: c[1] += new; s.counted = s.inside
        return out
    inside = False
    @step("entries")
    def message(s, entries):
        """Each entry is a step with its fields. With the rule dropped, each entry is tested on the states at the start of the message."""
        att, st, out = dict(s.att), {n: (y["st"], set(y.get("set", ()))) for n, y in s.mem.items()}, []; s.inside, s.counted = True, False
        for name, m in entries:
            if name not in ("top", "top_reply", "stage", "stage_reply", "release", "answer", "end"): raise Refused("fields")
            al = m.get("al")
            if al in att and not s.keeps("in order"):
                s.att[al] = att[al]
                for n in {m.get("kit"), att[al]["nonce"]} & st.keys(): s.mem[n]["st"] = st[n][0]; s.mem[n].get("set", set()).update(st[n][1])
            d = s.att.get(al, {}).get("d"); out.append(getattr(s, name)(**m)); s.kepts[name, al] = dict(kept=getattr(s, "kept", None), d=d)
        s.inside = s.counted = False
        return out


class Boxed:
    """The answers of a holder to one message, for the sums of the coordinator. The digest of a view is public."""
    def __init__(b, x, name, al, got): b.x, b.name, b.got, b.kept, b.att = x, name, got, x.kepts[name, al]["kept"], {al: x.kepts[name, al]}
    def __getattr__(b, k): return (lambda **m: b.got) if k == b.name else (lambda **m: True) if k == "top_reply" else getattr(b.x, k)


class Lead(World):
    def __init__(w, net, N=4, bad=(2,), **d):
        if not hasattr(net, "eng"): net.eng, net.bad, net.quiet, net.bend = KitEngine(net), set(bad), False, 0; expand.cache_clear()
        w.shut = []; super().__init__(net, N, bad, parties={j: Kept(net, j, j in bad) for j in range(1, N + 1)}, **d); w.count |= dict(pairs=0, calls=0, below=0, again=0)
    def profile(w, **more): p = KitProf(w.net, holders=tuple(x.key for x in w.J.values()), **(w.d | more)); [x.take_profile(p) for x in w.J.values()]; return p
    def told(w, al, st, j):
        B = w.att[al]; m = dict(al=al, sums=B["sums"][768 * st:768 * st + 768])
        if st: m["D"] = B["told"] = B["D"]
        if st and B["p"].kind == 1: m["tags"] = [plus(X, [x["tags"][j][i] for l, x in B["got"].items() if l != j]) for i, X in enumerate("q2")]
        return m
    def round(w, todo, S=None):
        """One message to each signer. todo lists a step, an attempt, the fields and what the coordinator does with the answers. Gives its results."""
        S, real, out = S or w.S, w.J, []
        got = {j: must(real[j].message(entries=[(name, f(j) if callable(f) else f) for name, _, f, _ in todo])) for j in S}
        for t, (name, al, _, then) in enumerate(todo):
            w.J = real | {j: Boxed(real[j], name, al, got[j][t]) for j in S} if then else real
            try: out.append(then() if then else must(all(got[j][t] for j in S)))
            except Stop: out.append(None)
            finally: w.J = real
        return out
    def tops(w, als, msg): return [("top", al, dict(al=al, ctx=b"", msg=msg), lambda al=al: w.begin(al, msg)) for al in als]
    def stages(w, als, st, kits={}, **more):
        reply = lambda al: ("stage_reply", al, lambda j: w.told(al, 0, j), None) if st else ("top_reply", al, dict(al=al, W=w.att[al]["W"]), None)
        return [x for al in als for x in (reply(al), ("stage", al, dict(al=al, **({"kit": kits[al]} | more if st else {})), lambda al=al: w.stage(al, st, kits.get(al))))]
    def calls(w, als):
        """Release on these attempts, side by side. Gives the sums as they come."""
        one = w.p.kind == 1; got = w.round([x for al in als for x in (("stage_reply", al, lambda j, al=al: w.told(al, 1, j), None), ("release", al, dict(al=al), lambda al=al: w.opened(al) if one else w.second(al)))])[1::2]
        if one: got = w.round([("answer", al, dict(al=al, e=e), lambda al=al, e=e: w.answered(al, e)) for al, e in zip(als, got) if e is not None]) + [None] * sum(e is None for e in got)
        return got
    def fits(w, al, st): B = w.att[al]; return (star(B["c"], B["c"])[1:128] ** 2).sum() <= SC["GMAX"] if st < 0 else B["p"].inside(w.psi(al)[768 * st:768 * st + 768])
    def fresh(w, count):
        """Attempts on nonces and blocks that closed attempts have left, and else on new ones. It reads the states of items at one signer."""
        got, mem = [], w.J[w.S[0]].mem; free = lambda n: mem.get(n, {}).get("st") == ("free",)
        while len(got) < count:
            old = [w.att[al] for al in w.shut]; ns = [n for n in dict.fromkeys(B["nonce"] for B in old) if free(n) and w.serves(n)][:count - len(got)]; bl = [[n for n in dict.fromkeys(x) if free(n)] for x in zip(*(B["blocks"] for B in old))]
            w.count["again"] += len(ns); ns += [w.get("non", fit=w.serves) for _ in range(count - len(got) - len(ns))]; got += w.attempts(ns, [[x.pop() if x else None for x in bl or [[]] * len(w.p.blocks)] for _ in ns])
        return got
    def in_blocks(w, msg, K, A, C):
        """An honest coordinator. A block has K attempts, the tops of A more ride on its first stage, and it calls Release on C at a time. Gives the signatures."""
        now, ahead, sigs, shut = [], [], [], lambda als: (w.shut.extend(als), [("end", None, dict(names=als), None)] * bool(als))[1]
        while not sigs:
            if not ahead: ahead = w.fresh(K); w.round(w.tops(ahead, msg))
            now, out, ahead = [al for al in ahead if w.fits(al, -1)], [al for al in ahead if not w.fits(al, -1)], w.fresh(A)
            w.round(shut(out) + w.stages(now, 0) + w.tops(ahead, msg)); now, out = [al for al in now if w.fits(al, 0)], [al for al in now if not w.fits(al, 0)]
            kits = {al: w.kit_for(al) for al in now if w.serves(w.att[al]["nonce"])}; now, out = list(kits), out + [al for al in now if al not in kits]      # a pool may run out of kits
            w.round(shut(out) + w.stages(now, 1, kits)); now, out = [al for al in now if w.fits(al, 1)], [al for al in now if not w.fits(al, 1)]
            while now and not sigs:
                als, now = now[:C], now[C:]; w.count["pairs"] += len(als) > 1; w.count["calls"] += len(als)
                for al, z in zip(als, w.calls(als)):
                    z = w.response(al, z); w.count["rel"] += z is not None; w.count["below"] += z is not None and below(w, al, w.att[al]["kit"])
                    sigs += [x for x in [z is not None and w.signature(al, z)] if x]
            w.end(*out, *now); shut(out + now)
        w.end(*ahead); shut(ahead); w.count["asked"] += len(sigs); w.count["ok"] += sum(w.verifies(x, msg) for x in sigs); return sigs


def below(w, al, kit):
    """Whether the coin of this kit lies under the level for this attempt, so that the test refuses. Only judges and waits read it."""
    B, k = w.att[al], item(w, kit); p, nu = B["p"], centre(cmul(B["c"], B["key"].s1) % Q).astype(float)
    theta = -(2 * p.step * (item(w, B["nonce"])["x"] @ nu) + nu @ nu) / (18 * p.step ** 2)
    return k["E"] * p.L / 2 ** k.get("n", 41) < p.Lam - theta - 2.0 ** -16
