"""Parties that take messages, for exact_large_inputs.py: the tests of Tables A to C of proofs/exact-on-large.md.

All steps after the message run at the sizes of ML-DSA-65 on real points of packed wires, pads, levels, blinds, lists and MACs, with check rings of degree three and one weight for each row of checks 2 and 3. Key generation and batches are ideal:
a trusted party reads the points that each holder hands in at Join, runs the program on values with the choices of the coordinator, and deals the wires.
need() makes a test, which a cheater skips. forms() marks a rule on how a value is formed, which all parties drop together.
"""
import copy

import _inputs_kit as kit
from _exact_large_fields import *
from _inputs_kit import Refused, step

BASE = dict(M=5, f=1, T=3, weight=49, panel=3, cap=16, long=16, depth=4, carry=True, omega=55)
OF = dict(y=F, m=F, pa=P, pb=P, zeta=P, mask=P, lam=B, A=B, B=B, w1=B)
PROGRAM = ("chosen", "row of the root", "row of the inverse", "own mask", "own x0", "own y0", "own level", "own beta", "own blind", "own mu")
once = lambda xs: len(set(xs)) == len(xs)


def layout(dg, kind, i, fl):
    """Slot, lane and wires of item i. A flag that is off lets items share a value."""
    slot, lane, st = i % KAPPA, i // KAPPA % LANES, i // (KAPPA * LANES); own = lambda use, x: x if fl["own " + use] else 0
    if kind == "G": return slot, 0, {"m": (dg, "G", "m", i // KAPPA)} | {(u, k): (dg, "G", u, k, own(f, i)) for u, f in (("beta", "blind"), ("mu", "mu")) for k in (0, 1)}
    w = {r: (dg, kind, r, st, None if OF[r] is B else own("mask", lane) if r == "mask" else lane) for r in ("pa", "pb", "zeta", "mask", "lam", "A", "B", "w1" if kind == "A" else "y")}
    for R in "BP" if kind == "A" else "": w |= {(u, R): (dg, "A", u + R, st, own(u, lane)) for u in ("x0", "y0", "beta", "level")} | {("mu", R): (dg, "A", "mu" + R, own("mu", i))}
    return slot, lane, w


@lru_cache(64)
def weights(name, n, g, tag): return RING[name].prf((n, 3), "weights", g, tag)
@lru_cache(16)
def pairs(g, tag):
    w, i = weights("B", 160, g, tag), np.arange(6144 + 58)
    return B.lm(w[i // 80], w[80 + i % 80])


class Holder(kit.Party):
    def __init__(s, net, j, M, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.disk = j, Box(pairs={l: H("pair", min(j, l), max(j, l)) for l in range(1, M + 1) if l != j}, keys={}, saved=({}, {}))
        s.items, s.wires, s.runs, s.jobs, s.approved, s.salt_ = {}, {}, {}, {}, {}, None

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def held(s, box, name):
        if name not in box: raise Refused("not held")
        return box[name]

    @step("c")
    def profile(s, c):
        d = c["f"] + KAPPA - 1
        s.need(M_over_2f=c["M"] > 2 * d, T_over_f=c["T"] > d, T_within_M=c["T"] <= c["M"], weight=c["weight"] <= 49, panel_size=c["panel"] == d + 1, blocks=8**c["depth"] >= 1224)
        return True

    @step("kid", "c", "key", "share")
    def store(s, kid, c, key, share): s.disk.keys[kid] = Box(c=c, pub=signing(key), **share)      # from the ideal key generation

    @step("kid", "msg")
    def approve(s, kid, msg): s.approved[kid, H("message", msg)] = message_rep(s.held(s.disk.keys, kid).pub.pk, msg)

    @step()
    def restart(s):
        s.items, s.wires = ({}, {}) if s.forms("restart") else copy.deepcopy(s.disk.saved)
        s.runs, s.jobs, s.approved, s.salt_ = {}, {}, {}, None

    @step("kid")
    def salt(s, kid):
        s.salt_ = (kid, s.fresh(64))
        return s.salt_[1]

    def erase(s, name):
        if s.corrupt or name not in s.items: return
        gone = set(s.items.pop(name).w.values()) - {w for x in s.items.values() for w in x.w.values()}
        for w in gone: s.wires.pop(w, None)

    def end(s, a, alone=False):
        """Closes an attempt and, unless the replies drop it out, the run that has taken it."""
        A = s.items.get(a)
        if A is None: return
        if A.state == "running" and not alone and not s.runs[A.run].closed: return s.shut(s.runs[A.run])
        Kp = s.items.get(A.K); s.erase(a)
        if s.keeps("a close erases F"): s.erase(A.F)
        if Kp and Kp.state == "bound" and (Kp.att == a or not s.keeps("own K")): Kp.state = "free"
        if Kp and (Kp.state == "spent" and s.keeps("a spent K goes") or Kp.state == "free" and not s.disk.keys[A.kid].c["carry"] and s.keeps("K goes")): s.erase(A.K)

    @step("item")
    def drop(s, item):
        x = s.held(s.items, item)
        if x.kind == "G" and x.run in s.runs and s.keeps("a drop closes"): s.shut(s.runs[x.run])
        s.end(item if x.kind == "A" else x.att); s.erase(item)

    def view(s, where, name, given):
        """The record of an item. With a rule dropped the request may give position, map or opened values."""
        it, new = s.held(s.items, name), (given or {}).get(name, {}); out = Box(**vars(it)); out.pub = dict(it.pub)
        if "at" in new and not s.forms(where + " place"):
            out.slot, out.lane = new["at"]; out.w = {r: w[:4] + (out.lane,) if len(w) == 5 and w[4] is not None and it.kind != "G" else w for r, w in it.w.items()}
        for role, rule in (("map", "map"), ("h", "h")) + (("ta", "theta"), ("tb", "theta")) * (where == "run"):
            if not s.forms(where + " " + rule) and role in new: out.pub[role] = new[role]
        if "map" in it.pub: s.need(address=np.isin(out.pub["map"], it.pub["map"]).all())
        return out

    @step("kid", "prep", "O", "salts", "K", "F", "gates", "atts", "wires?")
    def join(s, **r):
        key = s.held(s.disk.keys, r["kid"]); c = key.c; named = [x for a in r["atts"] for x in a if x]; its = [s.held(s.items, x) for x in named]
        s.need(salt=s.salt_ == (r["kid"], r["salts"].get(s.j)), all_prepare=r["prep"] == tuple(range(1, c["M"] + 1)), no_O=not r["O"], batch_cap=max(r["K"], r["F"], r["gates"], len(r["atts"])) <= c["cap"],
               both_parts=all(len(a) == 2 and (a[0] is None) == (a[1] is None) for a in r["atts"]), kinds=all(s.items[x].kind == k for a in r["atts"] for x, k in zip(a, "KF") if x),
               part_once=once(named), K_unspent_at_Join=all(x.state != "spent" for x in its if x.kind == "K"),
               K_free_or_bound=all(x.state == "free" or c["carry"] and x.state in ("bound", "spent") and x.att in s.items for x in its if x.kind == "K"), F_free=all(x.state == "free" for x in its if x.kind == "F"),
               part_kid=all(x.kid == r["kid"] for x in its), slot=all(s.items[x].slot == i % KAPPA for i, a in enumerate(r["atts"]) for x in a if x))
        s.forms("batch place"); rid, reads, where = H("name", sorted(r.items(), key=str)), {}, []
        for i, a in enumerate(r["atts"]):
            for x, k in zip(a, "KF"):
                if x: v = s.view("batch", x, r.get("wires")); reads[i, k] = (s.held(s.wires, v.w["y"])[v.pub["map"]], v.pub["h"][v.pub["map"]], v.slot if s.forms("slot of the part") else i % KAPPA); where += [(v.w["y"], v.slot, line) for line in v.pub["map"].tolist()]
        s.need(address_once=once(where))
        for x in its:
            if x.kind == "K" and x.state in ("bound", "spent") and s.keeps("join closes"): s.end(x.att)
        for x in named: s.held(s.items, x)      # a close erases a spent K
        for x in its: x.state, x.run = "locked", rid
        s.jobs[rid], s.salt_ = Box(r=r, locked=named, fl={k: s.forms(k) for k in PROGRAM}), None
        return dict(rid=rid, c=c, fl=s.jobs[rid].fl, reads=reads)

    @step("rid", "ok", "dg", "wires", "pub", "named")
    def verdict(s, rid, ok, dg, wires, pub, named):      # from the ideal engine
        job = s.held(s.jobs, rid); del s.jobs[rid]; r = job.r
        mine = lambda x: x in s.items and ((s.items[x].state, s.items[x].run) == ("locked", rid) or not s.keeps("still locked"))
        if not ok:
            for x in filter(mine, job.locked):
                if s.keeps("fail drops"): s.erase(x)
                else: s.items[x].state = "free"
            return False
        s.wires |= wires; good = set(filter(mine, job.locked))
        for kind, n in (("K", r["K"]), ("F", r["F"]), ("G", r["gates"]), ("A", len(r["atts"]))):
            for i in range(n):
                name, (slot, lane, w), (Kn, Fn) = (dg, kind, i), layout(dg, kind, i, job.fl), r["atts"][i] if kind == "A" else (None, None)
                got = pub.get(name)
                if got is None or kind == "G" and i in named and s.forms("named gates"): continue
                if "h" in got: got["map"] = chosen(kind, got["h"])
                if "h" in got and len(got["map"]) < SHAPE[kind][0]: continue
                s.items[name] = A = Box(kind=kind, state="ready" if kind == "A" else "free", run=None, att=None, kid=r["kid"], slot=slot, lane=lane, w=w, pub=got, K=Kn, F=Fn, i=i)
                for x in {Kn, Fn} & good: s.items[x].state, s.items[x].att = "bound", name
                if kind == "A" and not {Kn, Fn} <= good: s.end(name)
        keep = {w for x in s.items.values() for w in x.w.values()}; s.wires = {k: v for k, v in s.wires.items() if k in keep or s.corrupt}
        if "restart" in s.net.drop: s.disk.saved = copy.deepcopy((s.items, s.wires))
        return True

    @step("kid", "mu", "hM", "O", "S", "atts", "gates", "wires?", "panel?", "senders?")
    def start(s, kid, mu, hM, O, S, atts, gates, wires=None, panel=None, senders=None):
        key = s.held(s.disk.keys, kid); c = key.c; its, gts = [s.held(s.items, x) for x in atts], [s.held(s.items, x) for x in gates]
        if any(x.kind != "A" for x in its) or any(x.kind != "G" for x in gts) or not atts or s.j not in O: raise Refused("not held")
        every = tuple(range(1, c["M"] + 1))
        s.need(O_all=O == every, S_size=len(S) == c["T"], S_once=once(S), S_inside=set(S) <= set(every), approved=s.j not in S or (kid, hM) in s.approved,
               mu=s.j not in S or s.approved.get((kid, hM), mu) == mu, run_cap=len(atts) <= c["long"], attempt_once=once(atts), ready=all(x.state == "ready" for x in its),
               gate_count=1 <= len(gates) <= len(atts), gate_once=once(gates), gate_free=all(x.state == "free" for x in gts), run_kid=all(x.kid == kid for x in its + gts),
               size_of_a_picked_panel=not panel or s.forms("panels") or len(set(panel)) == c["panel"])
        if s.j in S and (kid, hM) in s.approved and s.keeps("mu from the approval"): mu = s.approved[kid, hM]
        part = lambda rule, x: x if s.forms("name reads " + rule) else 0
        g0 = H("run", kid, O, part("S", S), part("mu", (mu, hM)), part("items", (atts, [(x.K, x.F) for x in its])), part("gates", gates), repr(wires), panel, senders)
        for x in its if s.forms("start takes") else (): x.state, x.run = "running", g0
        for x in gts if s.forms("start locks") else (): x.state, x.run = "locked", g0
        name = (g0, len(s.runs)); R = s.runs[name] = s.runs[g0] = Box(name=name, g0=g0, g=g0, old=g0, r=0, key=key, c=c, O=every if s.forms("senders are all M") else O, S=S, mu=mu, atts=atts, gates=gates, wires=wires, panel=panel, senders=senders, out=[], closed=False, log={})
        R.gen = s.go(R)
        return s.push(R, None)

    def push(s, R, msg):
        try: return R.gen.send(msg)
        except StopIteration as end:
            s.shut(R)
            return end.value
        except (Refused, KeyError, IndexError, ValueError) as e:      # a cheater, or a party with a rule dropped, may reach for a value that it lacks
            s.shut(R)
            raise Refused("not held") if not isinstance(e, Refused) and (s.corrupt or s.net.drop) else e

    @step("run", "vals")
    def reply(s, run, vals):
        R = s.held(s.runs, run)
        if R.closed: raise Refused("not held")
        if R.stage != "list":
            try:
                if R.want.keys() != vals.keys() or any(getattr(vals[k], "shape", 0) != shape for k, (_, shape, _) in R.want.items()): raise Refused("length")
                s.need(form_of_values=all(vals[k].min(initial=0) >= 0 and vals[k].max(initial=0) < top for k, (_, _, top) in R.want.items()))
            except Refused:
                s.shut(R)
                raise
        R.old, R.g = R.g, H("chain", R.r, R.g, *[vals[k] for k in R.want if s.forms("chain reads replies")])
        return s.push(R, vals)

    @step("run")
    def close(s, run): s.shut(s.held(s.runs, run))

    def shut(s, R):
        if R.closed and s.keeps("close once"): return
        R.closed = True
        for a in R.atts:
            if a in s.items and (s.items[a].state, s.items[a].run) == ("running", R.g0): s.end(a, True)
        for x in R.gates:
            gt = s.items.get(x)
            if gt and gt.state == "locked" and (gt.run == R.g0 or not s.keeps("own gate")): gt.state = "free"
            if gt and gt.state == "spent" and gt.run == R.g0: s.erase(x)

    def place(s, R, ring, name, term, senders, shape, top=None):
        """term gives the weighted term of this party. Pads read round, digest and place."""
        val, top = None, top or ring.top
        if s.j in senders:
            val = R.log["term", name] = term()
            for l in set(senders) - {s.j} if s.forms("pads") else ():
                pad = ring.prf(shape, s.held(s.disk.pairs, l), "pad", R.r + 1, R.g if s.forms("pads read the digest") else R.g0, name if s.forms("pads name the place") else 0, top=top)
                val = ring.add(val, pad) if s.j < l else ring.sub(val, pad)
        R.out.append(dict(name=name, ring=ring.name, val=val, shape=shape, top=top))

    def values(s, R, ring, name, terms, senders, shape):
        """terms: (points, slot, lane), each read at its own slot and lane."""
        term = lambda: ring.sum(np.stack([ring.out(ring.sc(ring.weight(senders, slot, s.j), x), lane) for x, slot, lane in terms()]))
        s.place(R, ring, name, term, senders, shape, 2 if ring is B else None)

    def send(s, R, stage, **more):
        R.r, R.stage, out, R.out = R.r + 1, stage, R.out, []
        R.want = {x["name"]: (x["ring"], x["shape"], x["top"]) for x in out}
        return dict(run=R.name, g=R.g, stage=stage, places=out, **more)

    def position(s, R, i, a, told):
        key, A = R.key, s.view("run", a, R.wires)
        w1 = (told.reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0); ct = challenge(R.mu, w1); c = sample_in_ball(ct)
        e1, e2 = times(c, key.p1, p).ravel(), times(c, key.p2, p).ravel()
        t = Box(i=i, a=a, A=A, told=told, top=w1, ct=ct, c=c, part={}, rows={}, K=A.K)
        for x, it, e in (("w", A, e2), ("K", s.view("run", A.K, R.wires), e1[:768]), ("F", s.view("run", A.F, R.wires), e1[768:])):
            wire = lambda r: s.held(s.wires, it.w[r]); rows = -(-SHAPE[x][1] // 64); E = np.zeros(rows * 64, np.int64); E[it.pub.get("map", np.arange(1536))] = e
            hot = lambda pw, th, b: np.take_along_axis(pw @ HOT[b] % p, np.arange(2**b) ^ th[:, None], 1)
            lane = it.lane if s.forms("own lane") else A.lane
            t.part[x] = Box(slot=it.slot, lane=lane, e=E.reshape(rows, 64), a=hot(wire("pa"), it.pub["ta"], SHAPE[x][3])[:, :rows], b=hot(wire("pb"), it.pub["tb"], 6), **{r: wire(r) for r in ("zeta", "mask", "lam", "A", "B")})
            if x != "w": t.part[x].y = nonce(wire("y")[it.pub["map"]], it.pub["h"][it.pub["map"]])
        return t

    def mark(s, S):
        T = (np.arange(37 * 32).reshape(1, 37, 32) + S.v[:, None, None] + 196) % p < 393; full, some = T.all(2), T.any(2) & ~T.all(2)
        r = np.arange(len(T)); i = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, i, 1).astype(np.uint8)
        return [(S.A[r, i[:, u]] * use[:, u], B.sum(S.B * T[r, i[:, u]].astype(np.uint8), 1)) for u in range(3)], S.lam ^ B.sum(S.A * full.astype(np.uint8), 1)

    def entries(s, R, W, t):
        """The claim of check 1 in one ring: entries X and Y over the wide ring, and Z."""
        g, has, X, Y, at = R.g if s.forms("weights after the rows") else R.shifted, lambda r: s.forms("row of " + r), [], [], 0
        if W is B:
            om = R.log["weights", "B"] = pairs(g, t.a); lin, Z = np.zeros((8, 3), np.uint8), np.zeros(3, np.uint8)
            if has("Top"): lin, Z = B.sum(B.left(om[:6144], t.A.lane, s.wires[t.A.w["w1"]])), B.sum(om[:6144] * t.told[:, None])
            for x, S in t.part.items() if has("Mark") else ():
                o = om[6144 + at:][:len(S.v)]; at += len(S.v); prods, l = s.mark(S)
                X += [B.left(o, S.lane, u) for u, _ in prods]; Y += [B.right(v) for _, v in prods]; lin = lin ^ B.sum(B.left(o, S.lane, l)); Z = Z ^ B.sum(o * S.m[:, None])
        else:
            al, be = R.log["weights", "P"] = weights("P", 58, g, (t.a, 0)), weights("P", 25, g, (t.a, 1)); lin, Z = np.zeros(3, np.int64), np.zeros(3, np.int64)
            for x, S in t.part.items():
                a = al[at:at + len(S.v)]; at += len(S.v) * s.forms("rows through all parts"); a0, b = P.lm(a, be[0]), be[1:len(S.e) + 1]
                if has("Fetch"): X.append((S.b.T @ a % p)[:, None]); Y.append((S.e.T @ b % p)[:, None]); lin = lin - P.lm(a, S.Y @ b % p).sum(0)
                if has("Shift"):
                    X.append((S.a[..., None] * a0[:, None] % p).reshape(-1, 1, 3)); Y.append(P.right(S.Y.ravel())); lin = lin + S.zeta @ a0; Z = (Z + S.v @ a0) % p
            lin = (lin % p)[None]
        kit_ = {u: s.held(s.wires, t.A.w[u, W.name]) for u in ("x0", "y0", "beta", "level", "mu")}; zero, one = 0 * lin[None], W.right(W.dtype(1))[None]
        R.log["rows", W.name], R.log["coins", W.name] = (np.concatenate(X + [lin[None]]), np.concatenate(Y + [one])), []      # for the judge of a play: the entries without x0 and y0
        return Box(W=W, t=t, X=np.concatenate(X + [lin[None], kit_["x0"][None] * s.forms("x0"), zero]).astype(W.dtype), Y=np.concatenate(Y + [one, zero, kit_["y0"][None] * s.forms("y0")]).astype(W.dtype), Z=Z, used=0, kit=kit_, scale=W.up(1), last=sum(map(len, X)) + 2, at=W.up(1), left=R.c["depth"])

    def level(s, R, L):
        W, n = L.W, min(8, len(L.X)); fill = np.zeros((-len(L.X) % n,) + L.X.shape[1:], W.dtype)
        L.X, L.Y = (np.concatenate([v, fill]).reshape((n, -1) + fill.shape[1:]) for v in (L.X, L.Y))
        ext = np.array([W.lag(tuple(range(n)), u) for u in range(1, 2 * n - 1)], W.dtype)[..., None, None, None]; at = lambda v: W.sum(W.mul(ext, v[None]), 1)
        who = R.O if s.forms("all send levels") or not R.senders else s.half(R); L.left -= 1
        L.n, L.mask, w = n, L.kit["level"][L.used:L.used + 2 * n - 2], W.weight(who, L.t.A.slot, s.j); L.used += 2 * n - 2; L.name = ("level", L.t.i, W.name, L.used)
        s.place(R, W, L.name, lambda: W.sub(W.T(W.sw(W.dtype(w), W.sum(W.lm(at(L.X), at(L.Y)), 1))), W.sc(w, L.mask)), who, L.mask.shape)

    def fold(s, R, L, e):
        W, n = L.W, L.n; z = W.up(9) if s.net.plant else W.prf((3,), "coin", R.g if s.forms("coin after the reply") else R.old, L.name[1:])
        s.need(coin=z[1:].any() or z[0] > 14)
        a, c = W.basis(n, z.tobytes()), W.basis(2 * n - 1, z.tobytes()); Gp = W.add(L.mask, e); Gp = np.concatenate([W.sub(L.Z, W.sum(Gp[:n - 1]))[None], Gp])
        L.X, L.Y = (W.sum(W.lm(a[:, None, None], v)) for v in (L.X, L.Y)); L.Z, L.scale = W.sum(W.lm(c, Gp)), W.lm(L.scale, c[0]); R.log["coins", W.name].append(a)
        L.at, L.last = W.lm(L.at, a[L.last // len(L.X)]), L.last % len(L.X); R.log["scale", W.name], R.log["y0", W.name] = L.scale, L.at * (L.last == len(L.X) - 1)      # public factors of an error and of y0

    def mac(s, a, v, n, g, pts): return np.frombuffer(H(s.disk.pairs[a if v == s.j else v], "list", n, g, *((a, v) if s.forms("order of the ends") else sorted((a, v))), *pts), np.uint8)

    def finish(s, R, t, n, ends, then, gate=None):
        """Blind and the last list. ends: ring, blind, weighted point of the tested value, point of the last mask. then: the panel of the next place."""
        for W, beta, d, mu in ends:
            if not s.forms("blind"): beta = W.right(W.dtype(1))
            s.place(R, W, ("blind", t.i, n, W.name), lambda: W.sub(W.T(W.lm(beta, d)), W.sc(W.weight(R.O, 0, s.j), mu)), R.O, (3,))
        vals = yield s.send(R, "blind %d" % n); g, mine = R.g if s.forms("e in the MACs") else R.old, [x[3] for x in ends]; R.old_ = g
        if gate:
            s.need(gate_locked=(s.held(s.items, gate).state, s.items[gate].run) == ("locked", R.g0))
            if s.keeps("gate spent"): s.items[gate].state, s.items[gate].run = "spent", R.g0
        got = yield s.send(R, "list", n=n, points=mine, macs={v: s.mac(s.j, v, n, g, mine) for v in R.O if v != s.j})
        named = R.O[:R.c["f"] + 1]
        if got.keys() != {"points", "sum"} or tuple(got["points"]) != named: raise Refused("length")
        at = lambda x: [W.sum(np.stack([W.sc(w, got["points"][l][k]) for l, w in zip(named, W.lag(tuple(W.at(l) for l in named), x(W)))])) for k, (W, *_) in enumerate(ends)]
        pts, value = {l: at(lambda W: W.at(l)) for l in R.O}, at(lambda W: W.slot(0)); zero = [not W.add(u, vals["blind", t.i, n, W.name]).any() for u, (W, *_) in zip(value, ends)]
        try: s.need(own_point=all((u == v).all() for u, v in zip(pts[s.j], mine)), MACs=lambda: (got["sum"] == B.sum(np.stack([s.mac(l, s.j, n, g, pts[l]) for l in R.O if l != s.j]))).all(),
                    **{"zero_in_" + W.name: x for x, (W, *_) in zip(zero, ends)})
        except Refused:
            if s.forms("own pass %d" % n) and (s.j in s.panel(R, t, then) or s.forms("pass outside the panel")): raise

    def panel(s, R, t, n): return R.panel if R.panel and not s.forms("panels") else tuple(R.O[(t.A.i + 2 * n + k) % len(R.O)] for k in range(R.c["panel"]))

    def linear(s, R, t, n, gate, terms, told, then):
        om = R.log["weights", "F"] = weights("F", len(told), R.g if s.forms("weights under Blind") else R.old, n); k = (n - 2) * s.forms("second pair")
        d = (sum(F.weight(R.O, slot, s.j) * x % Q for x, slot, _ in terms) - F.weight(R.O, 0, s.j) * told) % Q
        yield from s.finish(R, t, n, [(F, s.held(s.wires, gate.w["beta", k]), F.sum(om * d[:, None] % Q)[None], s.wires[gate.w["mu", k]])], then)

    def half(s, R): return R.side if s.corrupt else next(x for x in R.senders if s.j in x)

    def go(s, R):
        R.side = R.senders and R.senders[s.net.side]
        c, key = R.c, R.key; every = R.O if s.forms("all send") or not R.senders else s.half(R)
        for i, a in enumerate(R.atts):
            A = s.view("run", a, R.wires); who = R.S if s.forms("Top from S") or not R.panel else R.panel
            s.values(R, B, ("top", i), lambda: [(s.held(s.wires, A.w["w1"]), A.slot, A.lane)], who, (6144,))
        vals = yield s.send(R, "top"); on = [s.position(R, i, a, vals["top", i]) for i, a in enumerate(R.atts)]; levels = None
        for parts in ("w", "KF"):
            each = [(t, x, t.part[x]) for t in on for x in parts]
            for t in on if parts == "KF" else ():
                Kp = s.held(s.items, t.K); s.need(K_unspent_at_Fetch=Kp.state != "spent", K_bound=Kp.att == t.a and Kp.state in ("bound", "spent"))
                if s.keeps("K spent"): Kp.state = "spent"
            for t, x, S in each: s.values(R, P, ("fetch", t.i, x), lambda: [((S.b @ S.e.T - S.mask) % p, S.slot, 0)], every, S.mask.shape)
            R.shifted = R.g; vals = yield s.send(R, "fetch " + parts)
            for t, x, S in each:
                S.Y = (S.mask + vals["fetch", t.i, x]) % p; s.values(R, P, ("shift", t.i, x), lambda: [(((S.a * S.Y).sum(1) + S.zeta) % p, S.slot, 0)], every, S.zeta.shape)
            vals = yield s.send(R, "shift " + parts)
            for t, x, S in each:
                S.v = vals["shift", t.i, x]; prods, lin = s.mark(S)
                s.values(R, B, ("mark", t.i, x), lambda: [(lin ^ B.sum(np.stack([B.mul(u, v) for u, v in prods])), S.slot, S.lane)], every, S.v.shape)
            if parts == "KF" and len(R.atts) == 1: levels = s.entries(R, P, on[0]); s.level(R, levels)
            vals = yield s.send(R, "mark " + parts)
            for t, x, S in each: S.m = vals["mark", t.i, x]
            for t in list(on):
                if any(t.part[x].m.any() for x in parts) and s.forms("marks"): on.remove(t); s.end(t.a, True)
            if not on: return None
            if levels: s.fold(R, levels, vals[levels.name])
        for n, t in enumerate(on):
            if n >= len(R.gates): return None
            gn = R.gates[n]; gate = s.view("run", gn, R.wires); Ls = [levels or s.entries(R, P, t), s.entries(R, B, t)]
            while now := [L for L in Ls if len(L.X) > 1 and L.left]:
                for L in now: s.level(R, L)
                vals = yield s.send(R, "level")
                for L in now: s.fold(R, L, vals[L.name])
            w = {L.W: L.W.dtype(L.W.weight(R.O, t.A.slot, s.j)) for L in Ls}
            for L in Ls: s.place(R, L.W, ("open", t.i, L.W.name), lambda: L.W.sw(w[L.W], L.Y), R.O, L.Y.shape)      # all entries that are left, so one
            vals = yield s.send(R, "open")
            yield from s.finish(R, t, 1, [(L.W, L.kit["beta"], L.W.sw(w[L.W], L.W.sub(L.W.sum(L.W.lm(vals["open", t.i, L.W.name], L.X)), L.W.eps(L.Z))), L.kit["mu"]) for L in Ls], 1, gn)
            parts = lambda: (s.held(s.items, t.K), s.held(s.items, t.A.F), s.held(s.items, gn))      # a party reads no value of a K or an F that it has dropped
            parts(); Kp, Fp, m, e0 = t.part["K"], t.part["F"], s.held(s.wires, gate.w["m"]), centre(times(t.c, key.pub.t0, Q).ravel())
            ys = [(np.r_[Kp.y, Fp.y], Kp.slot, 0)] if Kp.slot == Fp.slot else [(np.r_[Kp.y, 0 * Fp.y], Kp.slot, 0), (np.r_[0 * Kp.y, Fp.y], Fp.slot, 0)]
            low = [(-key.pub.mv(y.reshape(5, 256)).ravel() % Q, at, 0) for y, at, _ in ys] + [(((Q - 1) // 2 - t.top) * pow(16, -1, Q) % Q, t.A.slot, 0), (times(t.c, key.q2, Q).ravel(), 0, 0), (m, gate.slot, 0)]
            s.values(R, F, ("low", t.i), lambda: low, s.panel(R, t, 1), (1536,))
            V = (yield s.send(R, "low"))["low", t.i]; sure, doubt = count(V, e0, t.top)
            if s.forms("range of Low") and (V.min() < 197 or V.max() > G - 197 + 1023) or s.forms("count") and sure.sum() > c["omega"]:
                s.end(t.a, True); continue
            more = (sure | doubt).sum() > c["omega"]; parts(); yield from s.linear(R, t, 2, gate, low, V, 2 if more else 3)
            if more:
                parts(); D = np.nonzero(doubt)[0]; band = [(m[D], gate.slot, 0)]; s.values(R, F, ("band", t.i), lambda: band, s.panel(R, t, 2), D.shape)
                got = (yield s.send(R, "band"))["band", t.i]
                if s.forms("range of Band") and (got.min() < 0 or got.max() > 1023) or s.forms("count after Band") and sure.sum() + hints(V[D] - got, e0[D], t.top[D]).sum() > c["omega"]:
                    s.end(t.a, True); continue
                yield from s.linear(R, t, 3, gate, band, got, 3)
            parts(); s.values(R, F, ("z", t.i), lambda: ys + [(times(t.c, key.q1, Q).ravel(), 0, 0)], s.panel(R, t, 3), (1280,))
            return s.send(R, "end")


class Over(Exception):
    """The play cannot go on."""


CACHE = {}      # what the ideal engine gave on a name, since many plays start alike


class Rig(kit.Net):
    """A group, with ideal key generation and batches."""
    plant, side = False, 0

    def group(n, C=(1,), keys=1, **c):
        n.c, n.C, n.true = BASE | c, set(C), {}; M = n.c["M"]
        n.h = {j: Holder(n, j, M, j in n.C) for j in range(1, M + 1)}
        if not all([h.profile(c=n.c) for h in n.h.values()]): raise Over
        n.kids = [H("kid", i, sorted(n.c.items())) for i in range(keys)]; n.kid = n.kids[0]
        for i, kid in enumerate(n.kids):
            k = signing(i); d = {a: W.deal(n.rng, [v % W.mod] * slots_, M, n.c["f"]) for a, W, v, slots_ in (("q1", F, k.s1, 1), ("q2", F, k.s2, 1), ("p1", P, k.s1, KAPPA), ("p2", P, k.s2, KAPPA))}
            for j, h in n.h.items(): h.store(kid=kid, c=n.c, key=i, share={a: v[j] for a, v in d.items()})
        return n

    def key(n, kid=None): return signing(n.kids.index(kid or n.kid))

    def batch(n, K=0, F_=0, gates=0, atts=(), kid=None, prep=None, r=None, edge=(), late=False, far=False, lie=None, end=True, **more):
        """edge plants a value near the bound at these lines of each new K, late takes its mask to the highest name, and far keeps all other lines of K and F off the bound."""
        kid, prep = kid or n.kid, prep or tuple(n.h)
        r = r or dict(kid=kid, prep=prep, O=(), salts={j: n.h[j].salt(kid=kid) for j in prep}, K=K, F=F_, gates=gates, atts=tuple(atts)) | more
        got = {j: n.h[j].join(**r) for j in r["prep"]}
        job = Box(r=r, rid=next((x["rid"] for x in got.values() if x), None), js=[j for j in got if got[j]], ok=False, dg=b"", wires={}, pub={}, named=(), shown={})
        if any(x is None for x in got.values()): return n.ends(job, False)
        by, key, lie, val = got[max(got)], n.key(r["kid"]), lie or {}, {}
        memo = (job.rid, repr((by["fl"], edge, late, far, lie)), H(*[x for v in by["reads"].values() for x in v]))
        if memo in CACHE: vars(job).update(CACHE[memo][0]); n.true |= CACHE[memo][1]; return n.ends(job) if end else job
        c, fl, rng = by["c"], by["fl"], np.random.default_rng(int.from_bytes(job.rid[:8], "little")); job.dg, job.ok, job.named = H("last", job.rid), True, tuple(lie.get("named", ()))
        def put(name, v):
            slot, lane, w = layout(job.dg, name[1], name[2], fl)
            for role, wire in w.items(): v[role] = val.setdefault(wire, (role, {}))[1].setdefault((slot, lane if role in OF and OF[role] is B else 0) if role[0] != "mu" and (role[0] != "beta" or name[1] == "A") else (0, 0), v[role])
            n.true[name] = Box(**{k: x for k, x in v.items() if isinstance(k, str)}, kit={k: x for k, x in v.items() if not isinstance(k, str)})
        for x, many in (("K", r["K"]), ("F", r["F"])):
            for i in range(many):
                xi = rng.integers(0, Q, SHAPE[x][1]); low = lambda: (xi + 8191) % 2**20
                if far: xi = np.where((low() < 512) | (low() >= 2**20 - 512), (xi + 2**19) % Q, xi)
                for line, off in edge if x == "K" else (): xi[line] = 4 * 2**20 - 8192 - off      # y = gamma_1 - off
                h, U = (xi + 8191) >> 20, low(); at = chosen(x, h); near = ((U < 512) | (U >= 2**20 - 512)) & (np.isin(np.arange(len(xi)), at) | (not fl["chosen"]))
                v = slots(rng, x, near, U % 512 + 512 * (1 - (U >> 19)), near & False, c["weight"], [line for line, _ in edge] if late else ())
                job.pub[job.dg, x, i] = dict(h=h, ta=v["ta"], tb=v["tb"]); put((job.dg, x, i), v | dict(y=xi, h=h, map=at, nonce=centre(nonce(xi, h))))
        for i, a in enumerate(r["atts"]):
            if not any(a): continue
            part = lambda k: nonce(F.read({j: got[j]["reads"][i, k][0] for j in job.js[:c["f"] + KAPPA]}, by["reads"][i, k][2]), by["reads"][i, k][1]) if (i, k) in by["reads"] else np.zeros(1, np.int64)
            y = centre(np.r_[np.resize(part("K"), 768), np.resize(part("F"), 512)].reshape(5, 256)); job.shown[i] = y
            w = key.mv(y); x = ((Q - 1) // 2 - 16 * w.ravel()) % Q; lone = x == Q - 1; k = np.where(lone, -1, x // 16); d = np.where(k < G // 2, k, k - G)
            v = slots(rng, "w", (d >= -512) & (d <= 511), d + 512, lone, c["weight"], ())
            for W in (B, P): v |= {("x0", W.name): W.rnd(rng, (W.c, 3)), ("y0", W.name): W.rnd(rng, (W.c, 3)), ("level", W.name): W.rnd(rng, (48, 3)), ("mu", W.name): W.rnd(rng, 3), ("beta", W.name): np.tile(W.rnd(rng, 3), (W.c, 1))}
            job.pub[job.dg, "A", i] = dict(ta=v["ta"], tb=v["tb"]); put((job.dg, "A", i), v | dict(w1=(np.where(lone, 15, x % 16) >> np.arange(4)[:, None] & 1).ravel(), nonce=y, w=w, K=a[0], F=a[1]))
        for i in range(r["gates"]):      # the coordinator returns u times the root, and t times its inverse
            u, t = lie.get(i, (np.ones(10, np.int64),) * 2); sign = rng.integers(0, 2, (1536, 10)) * 2 - 1
            job.ok &= bool(i in job.named or ((u * u % Q == 1).all() or not fl["row of the root"]) and ((u * t % Q == 1).all() or not fl["row of the inverse"]))
            job.pub[job.dg, "G", i] = {}; put((job.dg, "G", i), {"m": ((sign * t + 1) % Q * pow(2, -1, Q) % Q * 2**np.arange(10) % Q).sum(1) % Q} | {(u_, k): F.rnd(rng, (1, 3) if u_ == "beta" else 3) for u_ in ("beta", "mu") for k in (0, 1)})
        for wire, (role, at) in val.items():
            W, one = OF[role] if role in OF else RING[role[1]] if wire[1] == "A" else F, next(iter(at.values()))
            if role in OF and W is B: v = [B.sum(np.stack([IN[b] * at.get((s, b), rng.integers(0, 2, one.shape)).astype(np.uint8) for b in range(LANES)])) for s in range(KAPPA)]
            elif role[0] == "mu": v = [one]
            elif role[0] == "beta": v = [at.get((s, 0), one if wire[1] == "G" else np.tile(W.rnd(rng, 3), (W.c, 1))) for s in range(KAPPA)]
            else: v = [at.get((s, 0), W.rnd(rng, one.shape)) for s in range(KAPPA)]
            job.wires[wire] = W.deal(rng, v, c["M"], c["f"], role[0] in ("x0", "y0", "beta"))
        job.K, job.F, job.atts, job.gates = ([x for x in job.pub if x[1] == k and len(getattr(n.true[x], "map", range(999))) >= SHAPE.get(k, (0,))[0]] for k in ("K", "F", "A", "G"))
        if len(CACHE) < 40: CACHE[memo] = (dict(vars(job)), {x: n.true[x] for x in job.pub})
        return n.ends(job) if end else job

    def ends(n, job, ok=True, to=None):
        ok = ok and job.ok
        for j in to or job.js: n.h[j].verdict(rid=job.rid, ok=ok, dg=job.dg, wires={k: v[j] for k, v in job.wires.items()} if ok else {}, pub=job.pub if ok else {}, named=job.named)
        if not job.ok: raise Over
        return job

    def pairs(n, msg, want, kid=None, have=(), **more):
        """Parts for attempts on which the standard's pass ends as wanted. Attempt i lies in slot i mod 2. have names parts that are given."""
        out, free = [], {"K": [], "F": []}
        for i, good in enumerate(want):
            for _ in range(12):
                fit = lambda k: [x for x in free[k] if x[2] % KAPPA == i % KAPPA] if i >= len(have) or not have[i]["KF".index(k)] else [have[i]["KF".index(k)]]
                y = lambda a, b: np.r_[n.true[a].nonce[n.true[a].map], n.true[b].nonce[n.true[b].map]].reshape(5, 256)
                hit = next(((a, b) for a in fit("K") for b in fit("F") if not good or (lambda s: good(s) if callable(good) else s.why == good)(stock(n.key(kid), y(a, b), msg, n.c["omega"]))), None)
                if hit: break
                one = n.batch(8, 8, kid=kid, **more); free = {"K": free["K"] + one.K, "F": free["F"] + one.F}
            else: raise Over
            out.append(hit); free = {k: [x for x in v if x not in hit] for k, v in free.items()}
        n.spare = free
        return out

    def pool(n, msg, *want, gates=2, kid=None, lie=None, wires=None, **more):
        job = n.batch(gates=gates, atts=n.pairs(msg, want, kid, **more), kid=kid, lie=lie, **({"wires": wires} if wires else {}))
        return (*job.atts, *job.gates)

    def stock(n, a, msg, kid=None): return stock(n.key(kid), n.true[a].nonce, msg, n.c["omega"])
    def other(n, a, why="sign"): return next(x for x in (b"n%d" % i for i in range(999)) if (why(n.stock(a, x)) if callable(why) else n.stock(a, x).why == why))


class Talk(kit.Party):
    """The coordinator of one run. It adds messages, and it plays the cheaters on its own view."""

    def __init__(t, n, atts, gates, msg, S=None, to=None, kid=None, approve=True, each=None, **more):
        super().__init__(n, "coordinator")
        t.n, t.kid, t.atts, t.msg, t.log, t.raw, t.told, t.rounds, t.all, t.at = n, kid or n.kid, tuple(atts), msg, {}, {}, {}, 0, {}, 0
        S = S or tuple(range(1, n.c["T"] + 1))
        for j in set(S) & set(n.h) if approve else (): n.h[j].approve(kid=t.kid, msg=msg)
        r = dict(kid=t.kid, mu=message_rep(n.key(t.kid).pk, msg), hM=H("message", msg), O=tuple(n.h), S=S, atts=t.atts, gates=tuple(gates)) | more; t.mu, t.O = r["mu"], r["O"]
        t.hear({j: n.h[j].start(**r | (each or {}).get(j, {})) for j in sorted(to or set(r["O"]) & set(n.h))})

    def hear(t, sent):
        t.sent = {j: m for j, m in sent.items() if m}; honest = [j for j in t.sent if j not in t.n.C]
        if not honest: t.stage = None; return
        lead = t.lead = t.sent[max(honest)]; t.stage, t.now = lead["stage"], {}; t.rounds += 1; t.all |= {j: m["run"] for j, m in t.sent.items()}
        for x in lead["places"]:
            got = {j: y["val"] for j, m in t.sent.items() for y in m["places"] if y["name"] == x["name"] and y["val"] is not None}
            t.raw |= {(x["name"], j): v for j, v in got.items()}
            t.now[x["name"]] = t.log[x["name"]] = RING[x["ring"]].sum(np.stack(list(got.values()))) if got else np.zeros(x["shape"], RING[x["ring"]].dtype)
            t.at = x["name"][1] if x["name"][0] == "z" else t.at

    def run(t, j): return t.n.h[j].runs[t.all[j]]

    def step(t, change=None, to=None):
        if t.stage is None: return t
        b = Box(stage=t.stage, now=t.now, vals=dict(t.now), each={}, t=t)
        if t.stage == "list":
            blank = [0 * x for x in t.lead["points"]]
            b.points = {l: t.sent[l]["points"] if l in t.sent else blank for l in t.O[:t.n.c["f"] + 1]}; t.log["list", t.lead["n"]] = {j: m["points"] for j, m in t.sent.items()}
            b.each = {v: dict(points=b.points, sum=B.sum(np.stack([m["macs"][v] for j, m in t.sent.items() if j != v] + [np.zeros(32, np.uint8)]))) for v in t.sent}
        if change: change(b)
        t.told |= b.vals
        t.hear({j: t.n.h[j].reply(run=t.all[j], vals=b.each.get(j, b.vals)) for j in t.sent if j in (to or t.sent)})
        return t

    def until(t, stage="end", change=None, to=None):
        while t.stage not in (stage, "end", None): t.step(change, to)
        return t

    def close(t):
        for j, run in t.all.items(): t.n.h[j].close(run=run)
        t.stage = None
        return t

    def top(t, i=0): return (t.told["top", i].reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0)
    def chal(t, i=0): return sample_in_ball(challenge(t.mu, t.top(i)))
    def z(t): return centre(t.log["z", t.at].reshape(5, 256)) if t.stage == "end" else None

    def signature(t):
        z, key = t.z(), t.n.key(t.kid)
        if z is None: return None
        w1 = t.top(t.at).reshape(6, 256); h = high_bits(key.mv(z) - times(t.chal(t.at), key.t1 << 13, Q)) != w1
        sig = sig_encode(challenge(t.mu, w1), np.clip(z, -G1 + 1, G1), h) if h.sum() <= 55 else bytes(3309)
        return sig if not t.keeps("Verify") or verify(key, sig, t.msg) else None
