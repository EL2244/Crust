"""Holders that take messages, for exact_large_rounds_inputs.py: the tests of Tables A to C of proofs/exact-large-rounds.md.

All steps after the message run on real points, pads, keys, blinds and locks, at full size, on wires that items share. Key generation and batches are
ideal: a trusted party reads the points that each holder hands in at Join, runs the program on values and deals the outputs. need() makes a test, which
a cheater skips. forms() marks a rule on how a value is formed, which all parties drop together. must() is a test of the base files that no play drops.
"""
import copy
import hmac

import _inputs_kit as kit
from _exact_large_rounds_inputs_parts import *
from _inputs_kit import Refused, step

BASE = dict(T=3, form="whole", E=0, chain=False, ride=False, turn="", full=False, hot="", level="pick", early=False, carry=None, cap=5, lanes=False, joint=False, omega=55, cut=CUT,
            rot=((1, 2), (1, 3), (2, 3)), pan=((1, 2, 5), (1, 3, 5), (2, 3, 5)))
ENGINE = ("new mask", "F anew", "N with attempt", "masks of Fetch", "a blind for each keeper", "a blind for each attempt", "a set for each attempt", "a blind for each use", "a key for each use",
          "a blind for each gate", "equal slots", "rows of domains", "x0 for each attempt", "a mask for each part", "domains of tested wires")
RING = {"K": B, "P": Pp, "F": Qq}
carried = lambda c: c["form"] in ("whole", "staged") if c["carry"] is None else c["carry"]
stream = lambda mod, shape, g, name, j, keys: rnd(mod, shape, "shut", g, name, j, *[k.tobytes() for k in keys])
weights = lambda R, shape, g, *tag: rnd(R.mod, shape + (R.e, R.w), "weights", g, *tag)


def must(x):
    if not x: raise Refused("base")


class Holder(kit.Party):
    def __init__(s, net, j, M, f, pairs, corrupt):
        super().__init__(net, j, corrupt)
        s.j, s.M, s.f, s.all, s.su = j, M, f, tuple(range(1, M + 1)), b"set-up"
        s.disk = Box(pairs={x: k for x, k in pairs.items() if j in x}, keys={}, saved=({}, {}))
        s.items, s.wires, s.batches, s.runs, s.jobs, s.approved, s.salt_, s.gone = {}, {}, {}, {}, {}, {}, None, set()

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def held(s, box, name):
        if name not in box: raise Refused("not held")
        return box[name]

    @step("c")
    def profile(s, c):
        staged, full, f = c["form"] == "staged", c["full"], s.f
        must(f + 1 < c["T"] <= s.M and s.M > 2 * f + 2 and len(c["rot"]) == len(c["pan"]))
        s.need(ride_chain=c["chain"] or not c["ride"], carried=carried(c) == (c["form"] in ("whole", "staged")), staged_lazy=not staged or not c["E"], staged_chain=not staged or not c["chain"],
               staged_level=not staged or c["level"] != "ride", eager=full or not c["E"], tables=set("wKF" if full or c["chain"] else "w" if c["form"] == "whole" else "") <= set(c["hot"]),
               Fetch_first=not c["early"], caps=c["cap"] <= 64 and (1 if c["level"] == "pick" else c["cap"]) * 2 * max(c["cut"].values()) <= 128,
               one_turn=c["turn"] in ("", "wKF") or staged and c["turn"] == "w" and not full,
               size_of_a_set=all(len(x) == f + 1 for x in c["rot"]), distinct_keepers=all(once(x) and set(x) <= set(s.all) for x in c["rot"]),
               size_of_a_panel=all(len(x) == f + 2 for x in c["pan"]), distinct_panel=all(once(x) and set(x) <= set(s.all) for x in c["pan"]),
               panel_holds_keepers=all(set(x) <= set(y) for x, y in zip(c["rot"], c["pan"])),
               lanes_full=full or not c["lanes"], lanes_anew=not (staged and c["lanes"]), joint_full=full or not c["joint"], joint_staged=not (staged and c["joint"]))
        return True

    @step("kid", "c", "key", "share")
    def store(s, kid, c, key, share):      # from the ideal key generation
        s.disk.keys[kid] = Box(c=c, pub=signing(key), lock=s.fresh() if s.forms("lock key") else bytes(32), **share)

    @step("kid", "msg")
    def approve(s, kid, msg): s.approved[kid, H("message", msg)] = message_rep(s.held(s.disk.keys, kid).pub.pk, msg)

    @step()
    def restart(s):
        s.items, s.wires = ({}, {}) if s.forms("restart") else copy.deepcopy(s.disk.saved)
        s.batches, s.runs, s.jobs, s.approved, s.salt_ = {}, {}, {}, {}, None

    @step("kid")
    def salt(s, kid):
        s.salt_ = (kid, s.fresh(64))
        return s.salt_[1]

    def erase(s, name):
        """Drops an item with its addresses. A wire goes with its last item."""
        if not s.corrupt and s.items.pop(name, None): s.sweep()

    def sweep(s):
        live = {a[0] for x in s.items.values() for a in x.addr.values()} | {w for x in s.batches.values() for pair in x.lanes.values() for w in pair if s.forms("wires stay")}
        s.wires = {w: v for w, v in s.wires.items() if w in live}

    def end(s, a):
        """Closes an attempt, and the run that has taken it."""
        A = s.items.get(a)
        if A is None or A.kind != "A": return
        if A.state == "running" and not s.runs[A.run].closed: return s.shut(s.runs[A.run])
        if A.state == "waits" and not s.runs[A.run].closed: s.shut(s.runs[A.run])
        Kp, Fp = s.items.get(A.K), s.items.get(A.F); s.erase(a)
        if Fp and s.keeps("F goes"): s.erase(A.F)
        if Kp and (Kp.state, Kp.att) == ("bound", a):
            Kp.state = "free"
            if not carried(s.disk.keys[A.kid].c) and s.keeps("K goes"): s.erase(A.K)

    @step("item")
    def drop(s, item):
        if item in s.batches: return s.over([item], False, None, {})
        x = s.held(s.items, item)
        s.end(item if x.kind == "A" else x.att)
        if x.kind == "G" and x.run in s.runs: s.shut(s.runs[x.run])
        s.erase(item)

    def wire(s, rule, name, role, x, given=None):
        """The wire, slot and lane that the record binds to this item, role and part. With the rule dropped the request may name another, or another order."""
        name, role, x, order = (given or {}).get((name, role, x), (name, role, x, None)) if not s.forms(rule) else (name, role, x, None)
        it = s.held(s.items, name)
        w, slot, lane = s.held(it.addr if (role, x) in it.addr or it.kind != "A" or x not in ("K", "F") else s.held(s.items, it.K if x == "K" else it.F).addr, (role, x))
        v = s.held(s.wires, w)
        return Box(v=v if order is None else v[order], s=slot, b=lane)

    def common(s, r):
        key = s.held(s.disk.keys, r["kid"]); must(r["su"] == s.su and s.salt_ == (r["kid"], r["salts"].get(s.j)))
        return key, key.c | (r.get("form") or {} if not s.forms("form") else {}), H("name", sorted(((k, v) for k, v in r.items() if k != "keep" or s.forms("name reads keepers")), key=str))

    @step("kid", "su", "salts", "new", "atts", "gates", "keep", "form?", "wires?")
    def join(s, **r):
        key, c, rid = s.common(r)
        must(once([x[:4] for x in r["new"]]) and once([x[:3] for x in r["atts"]]) and bool(r["atts"]) == bool(r["keep"]))
        Ks, Fs = [s.held(s.items, a[3]) for a in r["atts"]], [s.held(s.items, a[4]) for a in r["atts"]]
        must(all(x.kind == "K" for x in Ks) and all(x.kind == "F" for x in Fs) and all(k.s == f.s == a[0] for k, f, a in zip(Ks, Fs, r["atts"])))
        old = [x for a in r["atts"] for x in a[3:]]
        s.need(rotation=not r["atts"] or r["keep"] in c["rot"], part_once=once(old), not_passed=all(x.state != "passed" for x in Ks + Fs), F_free=all(x.state in ("free", "passed") for x in Fs),
               K_state=all(x.state in ("free", "bound", "passed") for x in Ks), carries=carried(c) or all(x.state != "bound" for x in Ks), part_kid=all(x.kid == r["kid"] for x in Ks + Fs))
        plan = {k: s.forms(k) for k in ENGINE}
        anew = ("K" if c["form"] != "staged" and plan["new mask"] else "") + ("F" if c["lanes"] and c["form"] != "staged" and plan["F anew"] else "")
        get = lambda name, role, x: tuple(vars(s.wire("values of a part", name, role, x, r.get("wires"))).values())
        reads = {(i, role, x): get(a[3 + (x == "F")], role, x) for i, a in enumerate(r["atts"]) for x in "KF" for role in ["y"] + ["pay", "lam"] * (x in anew)}
        maps = {(i, x): s.items[a[3 + (x == "F")]].map for i, a in enumerate(r["atts"]) for x in "KF"}
        for name, x in zip(old, [x for pair in zip(Ks, Fs) for x in pair]):
            if x.state == "bound" and x.kind == "K" and s.keeps("join closes"): s.end(x.att)
            s.held(s.items, name); x.state, x.run = "locked", rid
        s.jobs[rid], s.salt_ = Box(r=r, c=c, locked=old, turn=False), None
        return dict(rid=rid, c=c, plan=plan, anew=anew, reads=reads, maps=maps)

    @step("kid", "su", "salts", "names", "form?", "wires?")
    def turn(s, **r):
        key, c, rid = s.common(r)
        bs = [s.held(s.batches, x) for x in r["names"]]; must(bs)
        s.need(batch_once=once(r["names"]), not_turned=not any(x.turned for x in bs), turn_kid=all(x.kid == r["kid"] for x in bs),
               second_output=not any(k[0] in ("R", "S") for x in s.items.values() if x.dg in r["names"] for k in x.addr))
        reads, given = {"p1": key.p1, "p2": key.p2}, r.get("wires") or {} if not s.forms("turn wires") else {}
        for dg, x in zip(r["names"], bs):
            for (part, b, l), pair in x.lanes.items():
                for role in "ab":
                    (dg2, at), order = given.get((dg, part, b, l, role), ((dg, (part, b, l * s.forms("layer of a turn"))), None))
                    v = s.held(s.wires, s.held(s.batches, dg2).lanes[at]["ab".index(role)]); reads[dg, part, b, l, role] = v if order is None else v[order]
        for x in bs: x.turned = s.forms("turn marks")
        s.jobs[rid], s.salt_ = Box(r=r, c=c, locked=[], turn=True), None
        return dict(rid=rid, c=c, reads=reads)

    def over(s, names, ok, dg, wires):
        """Pass or fail of a turn on these batches."""
        for name, x in list(s.items.items()):
            if not ((x.dg in names or not s.forms("named batches") and x.state == "passed") and (x.state == "passed" or not s.forms("still passed") and x.kind != "G")): continue
            if ok:
                part = "w" if x.kind == "A" else x.kind; new = {k: v for k, v in wires.items() if k[1:5] == (x.dg, part, x.b, x.l)}
                s.wires |= new; x.addr |= {(k[5], part): (k, x.s, x.b) for k in new}; x.state, x.dgs = "ready" if x.kind == "A" else "free", x.dgs + (dg,)
            elif s.forms("turn fail"): s.end(name); s.erase(name)
        for x in names if s.forms("record goes") and (ok or s.forms("turn fail")) else (): s.batches.pop(x, None)
        for x in names if not ok and not s.forms("turn fail") else (): s.batches[x].turned = False
        s.sweep()
        return ok

    @step("rid", "ok", "dg", "wires", "items")
    def verdict(s, rid, ok, dg, wires, items):      # from the ideal engine
        job = s.held(s.jobs, rid); del s.jobs[rid]; c = job.c
        if job.turn: return s.over(job.r["names"], ok, dg, wires)
        mine = lambda x: x in s.items and (s.items[x].state, s.items[x].run) == ("locked", rid)
        for x in job.locked if not ok else ():
            if mine(x) and s.keeps("fail drops"): s.erase(x)
            elif mine(x): s.items[x].state = "free"
        good, lanes_ = {x for x in job.locked if mine(x)}, {}
        for name, o in items.items() if ok else ():
            part = "w" if name[1] == "A" else name[1]
            if part in c["turn"]: lanes_[part, o["b"], o["l"]] = pair = (o["addr"]["a", part][0], o["addr"]["b", part][0]); s.wires |= {w: wires[w] for w in pair}
            if name[1] == "A" and not {o["K"], o["F"]} <= good: continue
            x = s.items[name] = Box(kind=name[1], state="passed" if part in c["turn"] else "ready" if part == "w" else "free", run=None, att=None, kid=job.r["kid"], dg=dg, dgs=(dg,), keep=job.r["keep"], **o)
            s.wires |= {a[0]: wires[a[0]] for a in x.addr.values()}
            for y in (o["K"], o["F"]) if part == "w" else (): s.items[y].state, s.items[y].att = "bound", name
            for k, a in o["lend"].items(): s.items[o["K"]].addr.setdefault(k, a); s.wires[a[0]] = wires[a[0]]
        if lanes_: s.batches[dg] = Box(kid=job.r["kid"], turned=False, lanes=lanes_)
        for x in good if ok else ():
            if mine(x): s.items[x].state = "free"; s.erase(x) if s.items[x].kind == "F" else None
        return ok

    def save(s): s.disk.saved = copy.deepcopy((s.items, s.wires)) if "restart" in s.net.drop else ({}, {})

    @step("kid", "mu", "hM", "O", "S", "gate", "blocks", "form?", "wires?", "keep?", "panel?", "top?")
    def start(s, kid, mu, hM, O, S, gate, blocks, form=None, wires=None, keep=None, panel=None, top=None):
        key = s.held(s.disk.keys, kid); c = key.c | (form or {} if not s.forms("form") else {})
        named = [a for b in blocks for a in b]; gt, its = s.held(s.items, gate), [s.held(s.items, x) for x in named]
        must(O == s.all and len(S) == c["T"] and once(S) and set(S) <= set(O) and blocks and all(blocks) and gt.kind == "G" and all(x.kind == "A" for x in its) and max(map(len, blocks)) <= c["cap"])
        s.need(approved=s.j not in S or (kid, hM) in s.approved, mu=s.j not in S or s.approved.get((kid, hM), mu) == mu, named_once=once(named),
               past_the_turn=all(x.state != "passed" for x in its), run_kid=all(x.kid == kid for x in its + [gt]), gate_free=gt.state == "free", same_keepers=len({x.keep for x in its}) == 1)
        dgs = [x.dgs + s.held(s.items, x.K).dgs + s.held(s.items, x.F).dgs for x in its] + [gt.dgs]
        g0 = H("run", kid, s.su, O, S, mu, hM, gate, blocks, dgs if s.forms("last digests") else [d[0] for d in dgs], form, wires, keep, panel, top); must(g0 not in s.runs or s.runs[g0].closed)
        if s.forms("gate locks"): gt.state, gt.run = "locked", g0
        R = s.runs[g0] = Box(g0=g0, g=g0, old=g0, r=0, kid=kid, key=key, c=c, S=tuple(S), mu=mu, gate=gate, blocks=blocks, wires=wires, panel=panel, top=top, out=[], own={}, sent=set(), parts={}, rides={}, order=named,
                             keep={a: x.keep if s.forms("keepers from the record") or not keep else keep for a, x in zip(named, its)}, fresh=s.fresh() if s.forms("fresh bytes") else b"", linked=set(), closed=False, log={})
        R.gen = s.go(R)
        return s.push(R, None)

    def push(s, R, msg):
        try: return R.gen.send(msg)
        except StopIteration as end:
            s.shut(R)
            return end.value
        except (Refused, KeyError) as e:      # a cheater, or a party with a rule dropped, may reach for a value that it lacks
            s.shut(R)
            raise Refused("not held") if isinstance(e, KeyError) and (s.corrupt or s.net.drop) else e

    @step("run", "vals", "then")
    def reply(s, run, vals, then):
        R = s.held(s.runs, run)
        if R.closed: raise Refused("not held")
        try:
            want = R.ask(then)
            must(want.keys() == vals.keys() and all(getattr(vals[k], "shape", 0) == shape for k, (mod, shape) in want.items()))
            under = lambda bits: all(((vals[k] >= 0) & (vals[k] < mod)).all() for k, (mod, shape) in want.items() if (mod == 2) == bits)
            must(under(True)); s.need(form_of_values=under(False))
        except Refused:
            s.shut(R)
            raise
        R.old, R.g = R.g, H("chain", R.r, R.g, then, *[vals[k] for k in want])
        return s.push(R, (vals, then))

    @step("run")
    def close(s, run): s.shut(s.held(s.runs, run))

    def shut(s, R):
        if R.closed and s.keeps("close once"): return
        R.closed, R.fresh, gt = True, b"", s.items.get(R.gate); s.gone.add(R.g0)
        if gt and gt.state == "locked" and (gt.run == R.g0 or not s.keeps("own gate")): gt.state = "free"
        if gt and gt.state == "spent": s.erase(R.gate)
        here = lambda x: x.state == "waits" and (x.run == R.g0 or not s.keeps("own run"))
        for a in R.order:
            A, Kp, keeper = s.items.get(a), s.items.get(R.parts.get(a)), s.j in R.keep[a]
            if A and (A.state, A.run) == ("running", R.g0): A.state = "closed"; s.end(a)
            if A and here(A) and not (keeper and s.keeps("attempt waits")): A.state = "ready"
            if Kp and here(Kp) and not (keeper and s.keeps("K waits")): Kp.state = "free"
            if Kp and Kp.state == "spent": s.erase(R.parts[a])
        s.forget(R)

    def forget(s, R):
        if R.closed and not any(y.state == "waits" and y.run == R.g0 for y in s.items.values()) and s.keeps("keys go"): R.own, R.sent = {}, set()

    @step("run", "item", "lock", "key")
    def prove(s, run, item, lock, key):
        """Gives what the time of the comparison shows: nothing, or the number of equal bytes if it stops early. A key holds one bit in each eight bytes."""
        R, x = s.held(s.runs, run), s.held(s.items, item)
        s.need(after_the_close=R.closed, waits_for_this_run=x.state == "waits" and x.run == run)
        if x.state != "waits": raise Refused("not held")
        use, at, pos, keep = lock[0], lock[1], next((a for a, k in R.parts.items() if k == item), None), s.keeps
        one = lock[2:] == ("K",) and use == "lock 1" or not keep("lock 1 in K")
        if x.kind == "A": fits = use in ("lock 1", "joint") and one and (at in R.rides.get(item, ()) or use == "joint" or not keep("block of the ride")) or use not in ("lock 1", "joint") and not keep("kind of lock")
        elif use == "refused": fits = at == pos or not keep("own refusal")
        elif use in ("lock 1", "joint"): fits = one and (use == "joint" or (at in R.linked or not keep("a linked position")) and (pos and at in R.order[:R.order.index(pos)] or not keep("an earlier position")))
        else: fits = not keep("kind of lock")
        mine = R.own[lock].tobytes() if lock in R.sent and lock in R.own else None if keep("a lock that it sent") else bytes(len(key))
        true = fits and mine is not None and (hmac.compare_digest(mine, key) or not keep("key"))
        if true: x.state = "ready" if x.kind == "A" else "free"
        elif keep("a false proof drops"): s.drop(item=item)
        s.forget(R)
        return true if keep("constant time") or true or mine is None else next(i for i in range(len(mine) + 1) if mine[i:i + 1] != key[i:i + 1] or i == len(mine))

    def place(s, R, kind, mod, shape, name, term, senders, needs, keep, pad=True, as_=None):
        """keep: the keepers that shut this place under their keys of its list."""
        val, as_, used = None, as_ or name, [k for k in needs if s.forms("same keepers") or k in R.own]
        if s.j in senders:
            val = term() % mod
            for l in dict.fromkeys(senders) if pad else ():
                if l != s.j: val = (val + (1 if s.j < l else -1) * rnd(mod, shape, s.held(s.disk.pairs, (min(l, s.j), max(l, s.j))), "pad", R.r + 1, R.g, name)) % mod
            if s.j in keep and used: val = (val + stream(mod, shape, R.g, as_, s.j, [s.held(R.own, k) for k in used])) % mod
        R.out.append(dict(kind=kind, mod=mod, name=name, val=val, used=used if s.j in keep else [], shut=as_))

    def send(s, R, stage, want, test=None, more={}):
        """test reads the word of a reply. The message lists the sizes of the replies, which are public."""
        def ask(then):
            if not test and then: raise Refused("not held")
            return want | (more.get(test(then) if test else None) or {})
        R.r, R.ask, out, R.out = R.r + 1, ask, R.out, []
        return dict(run=R.g0, g=R.g, stage=stage, places=out, want=want, more=more)

    def L(s, ring, slot, panel=None): w = wt(ring, panel or s.all, slot)[s.j]; return int(byte(w)) if ring is B else int(w[0])
    def bit(s, parts, prods=(), panel=None): return sum(OUT[w.b][MUL[s.L(B, w.s, panel), w.v]].astype(np.int64) for w in list(parts) + [Box(v=MUL[x.v, y.v], s=x.s, b=x.b) for x, y in prods])
    def sum(s, ring, parts, panel=None): return sum(v * s.L(ring, slot, panel) % ring.mod for v, slot in parts)

    def lock(s, R, W, name, terms, needs, keep, back=False):
        """A lock or a reverse lock toward each keeper. terms: this party's weighted point of a tested value, with the item and use of its blind or key."""
        if s.j in keep and not back:
            R.own[name] = rnd(W.mod, (W.e, W.w), R.key.lock, "lockkey", R.kid, R.g if s.forms("digest of a key") else 0, name if s.forms("place of a key") else 0, W.name, s.j, R.fresh)
        R.sent.add(name)
        for rank, g in enumerate(keep):
            term = lambda: sum(W.txy(s.wire("run wires", item, use, rank, R.wires).v, d) for d, item, use in terms) + (R.own[name] if s.j == g and not back else 0)
            s.place(R, "back" if back else "lock", W.mod, (W.e, W.w), (name, g), term, s.all, needs, keep, as_=(name, g if s.forms("place names keeper") else 0))

    def take(s, block, R, state):
        its = [s.held(s.items, a) for a in block]
        s.need(ready=all(A.state == "ready" for A in its))
        for A in its: A.state, A.run = state, R.g0

    def rows(s, R, W, t, g):
        """Entries, the linear entry and the constant, as a function, of the rows of one position in one ring. All lie in the slot of the attempt."""
        skip, X, Y = lambda r: not s.forms("row of " + r), [], []
        if W is B:
            top, inside = weights(B, (6144,), g, t.a, "top"), s.forms("constant in its lane")
            lin = np.zeros((8, 9, 8), np.int64) if skip("Top") else over([(t.w1.v ^ INN[t.w1.b] * t.told.astype(np.uint8) * inside, THETA[t.w1.b])], top)
            for x in "" if skip("Mark") else t.parts:
                parts, prods = t.mark(x); om = weights(B, (J[x],), g, t.a, x); lin = lin + over([(w.v, THETA[w.b]) for w in parts], om)
                for u, v in prods: X.append(BIT[MUL[THETA[u.b], u.v]][:, :, None, None] * om[:, None]); Y.append(B.right(BIT[v.v]))
            return X, Y, lin % 2, lambda: (top * t.told[:, None, None]).sum(0) % 2 * (not inside)
        lin, const = np.zeros((1, 3, 1), np.int64), []
        for x in t.parts:
            S, om = t.S[x], weights(Pp, (J[x],), g, t.a, x); R.log["weights", t.a, x] = om
            if x in t.Y and not skip("Fetch"):
                al, be = weights(Pp, (J[x],), g, t.a, x, 0), weights(Pp, (len(t.e[x]),), g, t.a, x, 1)
                X.append(np.einsum("jk,jtw->ktw", S.b.v, al)[:, None] % p); Y.append(np.einsum("hk,htw->ktw", t.e[x], be)[:, None] % p)
                lin = lin - Pp.lm(al, np.einsum("jh,htw->jtw", t.Y[x], be) % p).sum(0)[None]
            if not skip("Shift"):
                for u, v in zip(*t.pair(x)): X.append((om * u[:, None, None] % p)[:, None]); Y.append(Pp.right(v[:, None]))
                lin = lin + (om * t.lin[x][:, None, None] % p).sum(0)[None]; const.append(lambda x=x, om=om: (om * t.v[x][:, None, None] % p).sum(0) if x in t.v else 0)
        return X, Y, lin % p, lambda: (sum(z() for z in const) + np.zeros((3, 1), np.int64)) % p

    def level(s, R, W, t, needs, flat=False):
        """Forms the rows of a lock. If they have products, it sends the level of a short check."""
        X, Y, lin, Z = s.rows(R, W, t, R.g if s.forms("newest digest") else R.old)
        V = t.level[W] = Box(X=X, Y=Y, lin=lin, Z=Z, G=None)
        if not X or flat: return {}
        b, L = R.c["cut"][W.name], wt(W, s.all, t.s)[s.j]
        X, Y = np.concatenate(X + [lin[None]]), np.concatenate(Y + [W.right(W.one)[None]]); m = -(-len(X) // b)
        fill, x0 = np.zeros((b * m - len(X),) + X.shape[1:], np.int64), s.wire("run wires", t.a, "x0", W.name, R.wires).v[:m] * s.forms("block x0")
        V.X, V.Y = (np.concatenate([v, fill, e]).reshape((b + 1, m) + X.shape[1:]) for v, e in ((X, x0), (Y, 0 * x0)))
        ext, use = nodes(W, b)[1], [u for u in range(1, 2 * b + 1) if u != b]
        at = lambda v, u: v[u] if u <= b else W.sl(ext[u - b - 1][:, None, None], v).sum(0) % W.mod
        V.G, V.b, V.m, name = s.wire("run wires", t.a, "level", W.name, R.wires).v[:2 * b - 1], b, m, ("level", t.a, W.name)
        s.place(R, "open", W.mod, V.G.shape, name, lambda: np.array([W.txy(W.sw(L, at(V.X, u)), at(V.Y, u)).sum(0) for u in use]) - W.sl(L, V.G), s.all, needs, t.keep)
        return {name: (W.mod, V.G.shape)}

    def opens(s, R, W, t, needs):
        V = t.level[W]
        if V.G is None: return {}
        z = W.up(W.at(3)) if s.net.plant else weights(W, (), R.g if s.forms("coin after the reply") else R.old, "coin", t.a)
        s.need(coin=all(((z - W.up(u)) % W.mod).any() for u in nodes(W, V.b)[0]))
        Gk, zero = (V.G + t.got["level", t.a, W.name]) % W.mod, np.zeros((1, W.e, W.w), np.int64); V.wide, V.ell = basis(W, 2 * V.b + 1, z.tobytes()), basis(W, V.b + 1, z.tobytes())
        V.Gz = W.lm(V.wide, np.r_[(V.Z() - Gk[:V.b - 1].sum(0))[None] % W.mod, Gk[:V.b - 1], zero, Gk[V.b - 1:]]).sum(0) % W.mod
        V.X, V.Y = (W.lm(V.ell[:, None, None], v).sum(0) % W.mod for v in (V.X, V.Y))
        who = s.all if s.forms("all open") or not R.panel else R.panel
        s.place(R, "open", W.mod, V.X.shape, ("open", t.a, W.name), lambda: W.sw(wt(W, who, t.s)[s.j], V.X), who, needs, t.keep)
        return {("open", t.a, W.name): (W.mod, V.X.shape)}

    def tested(s, R, W, t):
        V = t.level[W]
        if V.G is None: d = V.lin - left(W, V.Z()) + sum(W.wm(x, y).sum(0) for x, y in zip(V.X, V.Y))
        else:
            x, g = t.got["open", t.a, W.name], R.g if s.forms("chi after the reply") else R.old; gap = (V.X - x) % W.mod
            one = W.wm(weights(W, (V.m, W.w), g, "chi", t.a), gap) if s.forms("wide weights") else W.lm(weights(W, (V.m, 1), g, "chi", t.a), gap)
            d = one.sum(0) + W.lm(weights(W, (), g, "last", t.a), (W.wm(x, V.Y).sum(0) - left(W, V.Gz)) % W.mod)
        return W.sw(wt(W, s.all, t.s)[s.j], d % W.mod)

    def position(s, R, a, told):
        c, key, A = R.c, R.key, s.held(s.items, a)
        w1 = word(told); ct = challenge(R.mu, w1); ch = sample_in_ball(ct); e1, e2 = times(ch, key.p1, p).ravel(), times(ch, key.p2, p).ravel()
        get = lambda role, x: s.wire("run wires", a, role, x, R.wires)
        roles = lambda x: ["zeta", "lam"] + (["N"] if x in c["hot"] else ["A", "B"]) + (["a", "b", "fetch"] if x not in c["turn"] else ["S"] if c["full"] else ["b", "R"])
        t = Box(a=a, K=A.K, F=A.F, s=A.s, keep=R.keep[a], w1=get("w1", "w"), told=told, top=w1, ct=ct, c=ch, e={}, Y={}, v={}, psi={}, got={}, level={}, eager=False, S={x: Box(**{r: get(r, x) for r in roles(x)}) for x in "wKF"})
        maps = {"w": np.arange(1536), "K": s.held(s.items, A.K).map, "F": s.held(s.items, A.F).map}
        t.y = np.r_[get("y", "K").v[maps["K"]], get("y", "F").v[maps["F"]]].reshape(5, 256)
        for x, e in (("w", e2), ("K", e1[:768]), ("F", e1[768:])):
            if x not in c["turn"]: t.e[x] = np.zeros(grid(x, False), np.int64); t.e[x].flat[maps[x]] = e
        t.lin = {x: (S.zeta.v + (S.S.v @ ch if hasattr(S, "S") else 0)) % p for x, S in t.S.items()}
        cR = {x: times(ch, S.R.v, p)[:, :S.b.v.shape[1]] for x, S in t.S.items() if hasattr(S, "R")}
        t.pair = lambda x, early=False: (t.S[x].b.v.T, cR[x].T) if x in cR else (t.S[x].a.v.T, (t.psi if early else t.Y)[x].T) if x in t.e else ((), ())
        def mark(x):
            S = t.S[x]; T = ((np.arange(37 * 32).reshape(1, 37, 32) + t.v[x][:, None, None] + 196) % p < 393).astype(np.uint8)
            if hasattr(S, "N"): return [S.lam, Box(v=xor((S.N.v * T).reshape(len(T), -1), 1), s=S.N.s, b=S.N.b)], []
            full, some = T.all(2), T.any(2) & ~T.all(2); r = np.arange(len(T)); i = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, i, 1); box = lambda v: Box(v=v, s=S.A.s, b=S.A.b)
            return [S.lam, box(xor(S.A.v * full, 1))], [(box(S.A.v[r, i[:, u]] * use[:, u]), box(xor(S.B.v * T[r, i[:, u]], 1))) for u in range(3)]
        def packed(xs):      # m, with the weight of each term
            out, i = 0, 0
            for x in xs:
                parts, prods = mark(x); ws = parts + [Box(v=MUL[u.v, v.v], s=u.s, b=u.b) for u, v in prods]
                out, i = out + over([(w.v, MUL[s.L(B, w.s), THETA[w.b]]) for w in ws], GAM[i:i + J[x]]), i + J[x]
            return out % 2
        t.mark, t.packed, t.point = mark, packed, lambda xs: np.concatenate([s.bit(*mark(x)) for x in xs])
        for use in ("refused", "chain"):
            if use in A.own: R.own[use, a] = A.own[use]
        return t

    def go(s, R):
        c, key, every = R.c, R.key, s.all
        form, listed = c["form"], lambda rule, x: x if s.forms(rule) else []
        panel = lambda keep: R.panel if R.panel and not s.forms("panel from the profile") else s.held(dict(zip(c["rot"], c["pan"])), keep)
        links, told, seen, b = [], None, {}, 0
        def state(at, rides=None):
            mine = lambda x: all(t.a in s.items and (s.items[t.a].state, s.items[t.a].run) == (x, R.g0) for t in at)
            s.need(**{"still_taken": mine("running")} if rides is None else {"first_message": mine("waits" if rides else "running")}, K_bound=all((s.held(s.items, t.K).state, s.items[t.K].att) == ("bound", t.a) for t in at))
        def holds(at, *more): [s.held(s.items, x) for t in at for x in (t.a, t.K, t.F, *more)]      # no step reads an item that the party has erased
        def fetch(at, xs):
            ask = {}
            for t, x in ((t, x) for t in at for x in xs if x in t.e):
                S = t.S[x]; t.Y[x] = mu = S.fetch.v[:J[x], :len(t.e[x])]; t.psi[x] = psi = S.b.v @ t.e[x].T % p
                s.place(R, "open", p, mu.shape, ("fetch", t.a, x), lambda: s.sum(Pp, [(psi, S.b.s), (-mu, S.fetch.s)]), every, [], t.keep); ask["fetch", t.a, x] = (p, mu.shape)
            return ask
        def shift(at, xs):
            holds(at)
            for t, x in ((t, x) for t in at for x in xs):
                s.place(R, "open", p, (J[x],), ("shift", t.a, x), lambda: s.sum(Pp, [((t.lin[x] + sum(u * v for u, v in zip(*t.pair(x, c["early"])))) % p, t.s)]), every, [], t.keep)
            if s.keeps("gate spent"): s.held(s.items, R.gate).state = "spent"
            return {("shift", t.a, x): (p, (J[x],)) for t in at for x in xs}
        def store(at, vals):
            for t in at:
                t.got |= {k: v for k, v in vals.items() if k[1] == t.a}
                for x in "wKF":
                    if ("fetch", t.a, x) in vals: t.Y[x] = (t.Y[x] + vals["fetch", t.a, x]) % p
                    if ("shift", t.a, x) in vals: t.v[x] = vals["shift", t.a, x]
        def joint(at):
            for t in at: t.parts = "".join(t.v)[:None if s.forms("joint on all parts") else 1]; s.level(R, Pp, t, [], True); t.joint = ("joint", b, "P")      # staged, only w has a reply here
            s.lock(R, Pp, ("joint", b, "P"), [(s.tested(R, Pp, t), t.a, "lock 1 P") for t in at[:None if s.forms("joint on all positions") else 1]], [], at[0].keep)
        def hidden(t, name, parts, n):
            who = panel(t.keep); s.place(R, "hidden", Q, (n,), (name, t.a), lambda: s.sum(Qq, parts, who), who, t.keys, t.keep)
        def covers(t): t.parts = "wKF" if s.forms("lock 1 on all parts") else "".join(t.v)      # else the parts that have a reply to Shift
        def first(t, needs):      # lock 1, and Low under it
            covers(t)
            for W in (B,) if c["joint"] else (Pp, B):
                if W not in t.level: s.level(R, W, t, needs, True)
                s.lock(R, W, ("lock 1", t.a, W.name), [(s.tested(R, W, t), t.a, "lock 1 " + W.name)], needs, t.keep)
            t.keys = needs + listed("lock 1 over Low", [("lock 1", t.a, "K")] + (listed("joint in the lists", [t.joint]) if c["joint"] else [("lock 1", t.a, "P")]))
            t.m = s.wire("run wires", R.gate, "m", "G", R.wires); x = ((Q - 1) // 2 - 16 * key.pub.mv(t.y)).ravel() % Q
            t.V = [((x - t.top) * pow(16, -1, Q) % Q, t.s), (times(t.c, key.q2, Q).ravel(), 0), (t.m.v, t.m.s)]; hidden(t, "low", t.V, 1536)
        def under(t, n, parts, got):      # a lock in F on an opened vector, each term at its own slot
            name, om = ("lock " + n, t.a), weights(Qq, (len(got),), R.g, n); d = s.sum(Qq, parts + [(-got, t.m.s)]) % Q
            s.lock(R, Qq, name, [(((om * d[:, None, None] % Q).sum(0) % Q)[None], R.gate, name[0])], listed("list of lock " + n, t.keys), t.keep); t.keys = t.keys + listed(name[0], [name])
        def release(t): hidden(t, "z", [(t.y.ravel(), t.s), (times(t.c, key.q1, Q).ravel(), 0)], 1280)
        heads = lambda block: [("top", a) + (i,) * (a in block[:i]) for i, a in enumerate(block)]      # one place and one reply for each position
        def tops(block, needs, rides):
            for a, name in zip(block, heads(block)):
                if rides: who = every if s.forms("all send a ride") else tuple(sorted({*R.S, *listed("keepers send", R.keep[a])}))
                else: who = R.S if s.forms("Top from S") or not R.top else R.top
                s.place(R, "open", 2, (6144,), name, lambda: s.bit([s.wire("run wires", a, "w1", "w", R.wires)], (), who), who, needs, R.keep[a])
            return dict.fromkeys(heads(block), (2, (6144,)))
        while True:
            block, after, rides = R.blocks[b], R.blocks[b + 1] if b + 1 < len(R.blocks) else None, told is not None
            if not rides:
                s.take(block, R, "running"); told, _ = yield s.send(R, "top", tops(block, [], False))
            at = [s.position(R, a, told[name]) for a, name in zip(block, heads(block))]; told = None; state(at, rides)
            for t in at:
                R.parts[t.a] = t.K
                if (s.items[t.a].state, s.items[t.a].run) == ("waits", R.g0): s.items[t.a].state = "running"
            ask = fetch(at, "wKF")
            if ask and not c["early"] and not (form == "staged" and c["turn"] == "w"):
                vals, _ = yield s.send(R, "fetch", ask); store(at, vals); ask = {}
            state(at); ask |= shift(at, "w" if form == "staged" else "wKF")
            for t in at if form == "whole" else (): s.items[t.K].state, s.items[t.K].run = "waits", R.g0
            vals, _ = yield s.send(R, "shift", ask); store(at, vals); holds(at); ask, more = {}, {}
            if c["joint"]: joint(at)
            if form == "staged":
                for t in at:
                    s.place(R, "mark", 2, (26,), ("mark", t.a, "w"), lambda: t.point("w"), every, [], t.keep); t.parts = "wKF"
                    if c["level"] == "ride": ask |= s.level(R, Pp, t, [])
                def words(then): must(then and (after if then[0] == "next" else then[0] == "on" and then[1] and once(then[1]) and set(then[1]) <= set(range(len(at)))))
                vals, then = yield s.send(R, "marks w", ask, words); store(at, vals); ask = {}
                if then[0] == "next": b += 1; continue
                on = [at[i] for i in then[1]]; state(on); ask = shift(on, "KF")
                for t in on:
                    if s.keeps("staged K spent"): s.items[t.K].state = "spent"
                vals, _ = yield s.send(R, "shift", ask); store(at, vals); holds(on); ask = {}
            for i, t in enumerate(at):
                a, t.eager = t.a, i < c["E"]; t.needs = needs = list(links); seen[b, i] = t
                if form == "whole":
                    mw, ys, wrap = t.packed("w"), "KF", needs + listed("wrap over marks", [("wrap", a)])
                    s.lock(R, B, ("refused", a), [(mw, a, "refused")], needs, t.keep, True); s.lock(R, B, ("wrap", a), [(mw, a, "wrap")], needs, t.keep)
                    s.place(R, "mark", 2, (26,), ("mark", a, "w"), lambda: t.point("w"), every, needs, t.keep)
                    for x, v in (("y", "KF"),) if s.forms("one place") else (("K", "K"), ("F", "F")): s.place(R, "mark", 2, (sum(J[u] for u in v),), ("mark", a, x), lambda: t.point(v), every, wrap, t.keep, as_=("mark", a, "y"))
                elif "K" in t.v:
                    ys, wrap = "KF" if form == "staged" else "wKF", needs; s.place(R, "mark", 2, (sum(J[u] for u in ys),), ("mark", a, "y"), lambda: t.point(ys), every, needs, t.keep)
                if form != "staged" and (c["chain"] or t.eager):
                    s.lock(R, B, ("chain", a), [(t.packed(ys), a, "chain")], wrap, t.keep, True); R.linked.add(a); links = links + listed("links", [("chain", a)])
                    for g in dict.fromkeys(t.keep) if form == "whole" else ():
                        s.place(R, "link", 2, (9, 8), ("link", a, g), lambda: R.own["chain", a], (g,), needs + listed("refused over the link", [("refused", a)]), t.keep, pad=False)
                if t.eager and "K" in t.v: first(t, needs); more[b, i] = {("low", a): (Q, (1536,))}
                if c["level"] == "ride" and form != "staged":
                    t.parts = "wKF"
                    for W in (B, Pp): ask |= s.level(R, W, t, needs)
            if c["ride"] and after:
                s.take(after, R, "waits"); R.rides |= dict.fromkeys(after, block); more["next"] = tops(after, listed("links of a ride", links), True)
            def choice(then):
                if then == ("next",) and after: return "next"
                must(then and then[0] == "pick"); t = s.held(seen, then[1]); s.need(current_block=then[1][0] == b, Shift_on_all_parts=len(t.v) == 3)
                return then[1]
            vals, then = yield s.send(R, "three", ask, choice, more); store(at, vals)
            if then[0] == "next":
                b, told = b + 1, vals if c["ride"] else None
                continue
            while True:
                t = seen[then[1]]; holds([t])
                if s.keeps("a pick spends K"): s.items[t.K].state = "spent"
                if not t.eager:
                    covers(t); rings = (B,) if c["joint"] else (B, Pp)
                    for do in (lambda W: s.level(R, W, t, t.needs) if W not in t.level else {}, lambda W: s.opens(R, W, t, t.needs)):
                        ask = {k: v for W in rings for k, v in do(W).items()}
                        if ask: vals, _ = yield s.send(R, "check", ask); store([t], vals); holds([t])
                    first(t, t.needs)
                    vals, then = yield s.send(R, "low", {("low", t.a): (Q, (1536,))}, lambda then: s.need(one_pick=then is None))
                    if then: continue
                break
            holds([t], R.gate); V, e0 = vals["low", t.a], centre(times(t.c, key.pub.t0, Q).ravel())
            s.need(range_of_Low=V.min() >= 197 and V.max() <= G - 197 + TOP); sure, doubt = count(V, e0, t.top); s.need(count=sure.sum() <= c["omega"])
            under(t, "2", t.V, V)
            if (sure | doubt).sum() > c["omega"]:
                D = np.nonzero(doubt)[0]; hidden(t, "band", [(t.m.v[D], t.m.s)], len(D))
                vals, _ = yield s.send(R, "band", {("band", t.a): (Q, (len(D),))}); holds([t], R.gate); m = vals["band", t.a]
                s.need(range_of_Band=((m >= 0) & (m <= TOP)).all(), count_after_Band=sure.sum() + hints(V[D] - m, e0[D], t.top[D]).sum() <= c["omega"])
                under(t, "3", [(t.m.v[D], t.m.s)], m)
            release(t)
            return s.send(R, "end", {})
