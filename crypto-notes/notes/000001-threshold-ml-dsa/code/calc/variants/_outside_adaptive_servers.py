"""Servers for outside_adaptive_inputs.py: the tests of Table B of proofs/outside-adaptive.md, on the parties of exact_outside_toy.py.

New are the rule for senders, the opening of t, and fresh runs with chains of keys for pads, on an ideal KEM. A fall shows the store and the memory of a server.
Each derived key is noted with its parents, so the net finds all keys that follow from a leak.
"""
import sys
from collections import Counter

import _exact_outside_parties as base
import _inputs_kit as kit
from _exact_outside_keys import scene
from _exact_outside_world import *
from _seed_engine import plus, values, weight

KEPT = ("mu from the ledger", "the ask is in a ledger")      # two tests of the base that row B6 keeps by name
PLACES = ("top", "low", "band", "z")


class Met(set):
    """The rules that the code of this file tests. Those of the base have their rows there."""

    def add(s, rule):
        at = sys._getframe(1)
        while at.f_code.co_name in ("keeps", "need", "forms", "<lambda>", "<genexpr>"): at = at.f_back
        if at.f_code.co_filename == __file__ or rule in KEPT: super().add(rule)


class Rig(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.pad, n.term, n.steps = Met(), {}, {}, Counter()


def senders(p, O, name, ak=None):
    """The rule of the profile. name is a place with the number of its piece."""
    kind, i, O = p["t" if name[0] == "t" else "top" if name[0] == "top" else "rest"], name[1] if len(name) > 1 else 0, tuple(O)
    turn, half = lambda k: tuple(sorted(O[(i + x) % len(O)] for x in range(k))), (O[:len(O) // 2], O[len(O) // 2:])
    return dict(all=O, turn=turn(p["f"] + 1), first=O[:p["f"] + 1], short=turn(p["f"]), repeat=turn(p["f"]) + turn(1), halves=half[i % 2], ask=half[ak[0] % 2 if ak else 0])[kind]


def strings(x, seen):
    if isinstance(x, bytes): yield x
    elif id(x) not in seen and isinstance(x, (dict, list, tuple, set, Box, Run)):
        seen.add(id(x))
        for y in ([*x.keys(), *x.values()] if isinstance(x, dict) else x if isinstance(x, (list, tuple, set)) else [v for k, v in vars(x).items() if k not in ("me", "gen")]): yield from strings(y, seen)


class Erasing(Server):
    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.salt_, s.new, s.chains, s.akeys, s.waiting, s.old, s.stored, s.told = None, {}, {}, {}, {}, [], {}, {}

    def held(s, d, k):
        if k not in d: raise Refused("not held")
        return d[k]

    @step("profile")
    def profile(s, profile):
        p = profile; N = tuple(range(1, len(p["servers"]) + 1)); fixed = p["named"] or p["T"] == p["M"]
        panels = [senders(p, N, ("t", i)) for i in N] + [senders(p, O, (x, i), bytes([b])) for O in combinations(N, p["T"]) for x in PLACES for i in range(p["T"]) for b in (0, 1)]
        if not fixed and p["top"] != "all": raise Refused("a free O sends Top whole")
        if not forms(s.net, "wider panels") and any(len(senders(p, N[:p["T"]], ("low", i))) != p["f"] + 1 for i in N): raise Refused("panels of the base")
        s.need(size_of_panels=all(len(x) > p["f"] for x in panels), distinct_servers=all(map(distinct, panels)), Top_from_all=p["top"] == "all" or not p["erased"])
        return Server.profile.__wrapped__(s, p)

    @step()
    def restart(s):
        for r in list(s.runs.values()): r.gen.close()
        Server.restart.__wrapped__(s)
        s.salt_, s.new, s.akeys, s.waiting, s.old, s.chains = None, {}, {}, {}, [], copy.deepcopy(s.stored)

    # ---- fresh runs
    @step("setup")
    def fresh1(s, setup):
        s.held(s.setups, setup); s.salt_ = setup, s.fresh(64)
        return s.salt_[1]

    @step("setup", "parties", "salts")
    def fresh2(s, setup, parties, salts):
        if s.j not in parties or len(salts) != len(parties) or not set(parties) <= set(range(1, s.held(s.setups, setup).N + 1)): raise Refused("parties")
        s.need(parties_once=kit.rising(parties), size_of_a_fresh_run=len(parties) > 2 * s.setups[setup].f, own_salt_of_a_fresh_run=(setup, salts[parties.index(s.j)]) == s.salt_)
        s.salt_ = None; name, seed = kit.H("fresh", setup, parties, salts), s.fresh(64); dk = s.net.F(seed, "kem seed", name, s.j); ek = kit.flow(32, "kem", dk)
        s.net.sks[ek], s.new[name] = dk, Box(setup=setup, parties=parties, seed=seed, dk=dk, ek=ek, eks=None)
        return name, ek

    def pair(s, setup, l): return s.setups[setup].pairs[min(s.j, l), max(s.j, l)]
    def seal(s, name, a, b, x, ct): return kit.H(s.pair(x.setup, a + b - s.j), "fresh", name, a, b, (x.ek, x.eks[b]) if a == s.j else (x.eks[a], x.ek), ct)

    @step("name", "eks")
    def fresh3(s, name, eks):
        x = s.held(s.new, name)
        if x.eks is not None or set(eks) != set(x.parties) - {s.j}: del s.new[name]; raise Refused("order")
        x.eks, x.out = eks, {l: s.net.encaps(ek, s.net.F(x.seed, "coins", name, s.j, l, ek)) for l, ek in eks.items()}
        return {l: (ct, s.seal(name, s.j, l, x, ct)) for l, (ct, _) in x.out.items()}

    @step("name", "got")
    def fresh4(s, name, got):
        x = s.held(s.new, name); del s.new[name]
        if x.eks is None or set(got) != set(x.eks): raise Refused("order")
        s.need(MACs_of_a_fresh_run=all(mac == s.seal(name, l, s.j, x, ct) for l, (ct, mac) in got.items()))
        keys = {}
        for l, (ct, _) in got.items():
            parts = (x.out[l][1], s.net.decaps(x.dk, ct))[::1 if s.j < l else -1] + (s.pair(x.setup, l),) * forms(s.net, "the pair key in the first key")
            keys[l] = kit.H("first", name, sorted((s.j, l)), parts); s.net.rule(parts, keys[l])
        s.chains[name] = Box(setup=x.setup, parties=x.parties, at=0, pos=0, keys=keys)      # the last index taken, and the index of the keys
        if not s.keeps("fresh bytes go"): s.old.append(x)
        if not s.keeps("chains in memory only"): s.stored[name] = copy.deepcopy(s.chains[name])      # a copy that no erasure reaches
        return True

    def test(s, p, setup, parties, run, index):
        """Row B5 of the frame."""
        if p["erased"] != (run is not None and index is not None): raise Refused("fields")
        if run is None: return
        ch = s.held(s.chains, run)
        s.need(the_set_up_of_the_run=ch.setup == setup, all_preparers_in_the_run=set(parties) <= set(ch.parties), index_above=index > ch.at, step_of_the_index=index <= ch.at + p["step"])

    def salted(s, salts, run, index): return salts if run is None or not forms(s.net, "the name reads run and index") else H(salts, run, index)
    def on(s, use, keys, run, *place): return {l: s.net.F(k, use, run, sorted((s.j, l)), *place) for l, k in keys.items()}

    def move(s, run, index, count=None):
        """Row B6 of the frame. Gives the first keys. Calls for first keys and for keys of the chain have one layout. Its field for the attempt is empty in the latter and in key generation, which has no count."""
        ch = s.chains[run]; keys = ch.keys
        for at in range(ch.pos, index): keys = s.on("step", keys, run, at, None); s.net.steps[s.j] += 1
        first = lambda a: s.on("first" if forms(s.net, "a use for first keys") else "step", keys, run, index, a if forms(s.net, "the attempt in the label") else None)
        out = [Box(run=run, place=(index, a), r=0, keys=first(a)) for a in ([None] if count is None else range(count))]
        if not s.keeps("old keys of a chain go"): s.old.append(keys)
        ch.keys, ch.at, ch.pos = s.on("step", keys, run, index, None), max(ch.at, index), max(ch.pos, index) + 1
        if not s.keeps("no chain in a store that erases"): s.stored[run] = copy.deepcopy(ch)      # a copy that takes the place of the last one
        return out

    def turn_keys(s, k, sent=True):
        """Row B9 of the frame, before a message leaves."""
        if k is None or not (sent or forms(s.net, "a next key with no place")): return
        if not s.keeps("keys of a round go"): s.old.append(k.keys)
        k.keys, k.r = s.on("next", k.keys, k.run, k.place, k.r), k.r + 1

    def padding(s, k, setup, ring, n, mod, group, where, *label):
        out = np.zeros((n,) + ring.vtail, ring.dtype); rule = "pads of Verdict from the chain" if label[0] == "verdict" else "pads of places from the chain"
        for l in set(group) - {s.j}:
            ends = (min(l, s.j), max(l, s.j))
            if k is not None: s.held(k.keys, l)
            full = s.net.pad[s.j, l, where, ring.name] = (k.keys[l], k.run, ends, k.place, k.r, *label) if k is not None and forms(s.net, rule) else (s.pair(setup, l), ends, *label)
            out = plus(ring, out, values(ring, n, mod, *full), mod, 1 if s.j < l else -1)
        s.net.term[s.j, where, ring.name] = out      # read by judges only, as the terms are
        return out

    # ---- key generation and batches
    @step("profile", "setup", "salts", "run?", "index?")
    def keygen(s, profile, setup, salts, run=None, index=None):
        p = s.held(s.profiles, profile); s.test(p, setup, range(1, len(p["servers"]) + 1), run, index)
        name = Server.keygen.__wrapped__(s, profile, setup, s.salted(salts, run, index))
        s.waiting[name] = s.move(run, index)[0] if run else None
        return name

    @step("name", "points", "A", "panel?")
    def open_t(s, name, points, A, panel=None):
        """The last round before the check. The ideal part hands out the points."""
        p, setup, _ = s.held(s.making, name); k = s.held(s.waiting, name); del s.waiting[name]
        s.need(no_panel_for_t=panel is None); N = tuple(range(1, len(p["servers"]) + 1)); t = (intt(mat(A, ntt(points["q1"]))) + points["q2"]).ravel() % Q; out = {}
        for i in range(len(N)):
            who, x = panel or senders(p, N, ("t", i)), t[len(t) * i // len(N):len(t) * (i + 1) // len(N)]
            if s.j in who:
                term = s.net.term[s.j, (name, ("t", i))] = P.sc(weight(2, 0, s.j, who), x)
                out[i] = plus(P, term, s.padding(k, setup, P, len(x), None, who, (name, ("t", i)), "pad", name, i))
        s.turn_keys(k)
        if k: s.old.append(k.keys)      # the keys of the next round
        return out

    @step("kid", "setup", "prep", "O", "salts", "count", "run?", "index?")
    def join(s, kid, setup, prep, O, salts, count, run=None, index=None):
        s.test(s.held(s.keys, kid).p, setup, prep, run, index)
        rid = Server.join.__wrapped__(s, kid, setup, prep, O, s.salted(H(salts, count), run, index))      # count is the number of attempts, a field of the base
        s.waiting[rid] = s.move(run, index, count) if run else [None] * count
        return rid

    @step("rid", "last", "items")
    def passed(s, rid, last, items):
        if len(s.held(s.waiting, rid)) != sum(kind == "attempt" for kind, _ in items): raise Refused("count")
        Server.passed.__wrapped__(s, rid, last, items)
        s.akeys |= {(last, "attempt", a): k for a, k in enumerate(s.waiting.pop(rid)) if k}

    @step("rid")
    def fail(s, rid):
        s.batches.pop(rid, None); keys = s.waiting.pop(rid, None)
        if not s.keeps("keys go at fail"): s.old.append(keys)

    def shut(s):
        for a in [a for a in s.akeys if s.items[a].state == "closed"]:
            if s.keeps("keys go at a close"): del s.akeys[a]

    @step("last")
    def close_batch(s, last): Server.close_batch.__wrapped__(s, last); s.shut()

    @step("kid", "O", "attempt", "gate", "ak?", "mu?", "panel?")
    def start(s, kid, O, attempt, gate, ak=None, mu=None, panel=None):
        s.need(no_panel_in_a_run=panel is None); s.told = dict(panel=panel, ak=ak)
        return Server.start.__wrapped__(s, kid, O, attempt, gate, ak, None, mu)

    @step("run")
    def close(s, run): Server.close.__wrapped__(s, run); s.shut()


class Run(base.Run):
    def __init__(s, me, k, g0, O, attempt, *more):
        s.told, s.at = me.told, attempt
        super().__init__(me, k, H(g0, me.told["panel"]) if me.told["panel"] else g0, O, attempt, *more)
        s.name = g0

    def panel(s, name, size):
        if name[0] not in PLACES: return super().panel(name, size)
        whole = name[0] == "top" and not (s.k.p["named"] or s.k.p["T"] == s.k.p["M"])      # a free O sends Top whole
        return s.told["panel"] if s.told["panel"] and not whole else senders(s.k.p, s.prep, name, s.told["ak"])

    def place(s, kind, ring, name, n, who, msg, *more, **k):
        s.where = (s.name, name)
        def term():
            s.me.net.term[s.j, (s.name, name)] = x = msg()
            return x
        return super().place(kind, ring, name, n, who, term, *more, **k)

    def pads(s, ring, n, mod, group, *label):
        where = (s.name, ("verdict", s.rid[-1], label[-1])) if label[0] == "verdict" else s.where
        return s.me.padding(s.me.held(s.me.akeys, s.at) if s.k.p["erased"] else None, s.me.items[s.at].setup, ring, n, mod, group, where, *label)

    def next(s, reply):
        out = super().next(reply)
        if out is None: s.me.shut()
        else: s.me.turn_keys(s.me.akeys.get(s.at), isinstance(out, dict) or any(x["msg"] is not None for x in out))
        return out


base.Run = Run      # the servers of this file start these runs


class Servers(World):
    """The world of the base, with the rule for senders, fresh runs and falls."""

    def __init__(w, net, N=4, bad=(1,), **over):
        super().__init__(net, N, bad, **dict(t="all", top="all", rest="all", erased=False, step=8, flat=N == 4 and "T" not in over) | over)
        w.v = {j: Erasing(net, j, j in bad) for j in range(1, N + 1)}
        w.setup("own", None); w.run, w.index, w.t = None, 0, None
        for j in bad: net.tell(*w.v[j].setups["own"].pairs.values())

    def fresh(w, setup="own", parties=None, salts=None, keys=None, sealed=None):
        """keys(l, j, ek) and sealed(l, j, name, pair) may change what goes from l to j."""
        parties = parties or tuple(w.v); w.salts = salts or [w.v[j].fresh1(setup=setup) for j in parties]; got = {j: w.v[j].fresh2(setup=setup, parties=parties, salts=w.salts) for j in parties}
        if None in got.values(): return None
        run = got[parties[0]][0]; out = {j: w.v[j].fresh3(name=run, eks={l: keys(l, j, got[l][1]) if keys else got[l][1] for l in parties if l != j}) for j in set(parties)}
        w.net.tell(*[ct for x in out.values() for ct, _ in x.values()])
        if not all([w.v[j].fresh4(name=run, got={l: sealed(l, j, run, out[l][j]) if sealed else out[l][j] for l in parties if l != j}) for j in set(parties)]): return None
        w.run, w.index = run, 0
        return run

    def chain(w, index=None):
        if not w.over["erased"]: return {}
        w.index = w.index + 1 if index is None else index
        return dict(run=w.run, index=w.index)

    def key(w, seed=11, panel=None, halt=False, **more):
        """Key generation, with t from the servers. halt stops after t."""
        members = w.x[:2] + w.h; p = w.profile(members)
        if not w.give(p, members) or p["erased"] and not (w.run or w.fresh()): return None
        g, salts, c = group(w.N, 1, seed), w.net.rng.bytes(64), w.chain(); at = lambda j: flat(g.keys.mem[j]["key"])
        names = {v.keygen(profile=tag(p), setup="own", salts=salts, **c) for v in w.v.values()}
        if len(names) > 1 or None in names: return None
        name = names.pop(); sent = {j: v.open_t(name=name, points=at(j), A=g.pub.A, **({"panel": panel} if panel else {})) for j, v in w.v.items()}
        if None in sent.values(): return None
        t = np.concatenate([sum(x[i] for x in sent.values() if i in x) % Q for i in range(w.N)]); w.t = Box(name=name, sent=sent, true=(t == (g.mv(g.s1) + g.s2).ravel() % Q).all())
        if halt or not w.t.true: return None
        kid = {v.made(name=name, points=at(j), pub=flat(g.pub)) for j, v in w.v.items()}.pop()
        k = Box(p=p, kid=kid, pk=g.pub.pk, g=g, v=w.v, seed=seed, members=members, setup="own"); k.pf = pf_of(w.net, p); k.entry = J("entry", k.pf, k.kid)
        for i in w.h: w.enrol(i, p, k)
        return k

    def batch(w, k, count=2, prep=None, O=(), index=None, by={}, fail=False):
        prep = prep or tuple(k.v)[:k.p["M"]]; salts, c = w.net.rng.bytes(64), w.chain(index); n = w.made[k.seed, count] = w.made.get((k.seed, count), -1) + 1
        rid = {w.v[j].join(kid=k.kid, setup=k.setup, prep=prep, O=O, salts=salts, count=count, **c | by.get(j, {})) for j in prep}
        if len(rid) > 1 or None in rid: return None
        rid = rid.pop()
        if fail: return [w.v[j].fail(rid=rid) for j in prep]
        items, ys, ms = pool(k.g.N, k.g.f, k.seed, n, count); b = Box(last=H("last", rid), k=k)
        b.atts, b.gates = [(b.last, "attempt", i) for i in range(count)], [(b.last, "gate", i) for i in range(count)]
        w.true |= dict(zip(b.atts + b.gates, ys + ms)); [w.v[j].passed(rid=rid, last=b.last, items=items[j]) for j in prep]
        return b

    def fall(w, j):
        v = w.v[j]; w.net.tell(*strings({x: y for x, y in vars(v).items() if x != "net"}, set())); v.corrupt = True


class Watch(Lead):
    """The coordinator of a run, which keeps each message."""

    def go(s, rounds=99, until=None):
        s.raw = getattr(s, "raw", {})
        for _ in range(rounds):
            for j, x in s.out.items():
                out = x and x["out"]; s.g0 = x["run"] if x else getattr(s, "g0", None)
                for m in out if isinstance(out, list) else ():
                    if m["msg"] is not None: s.raw[m["name"], j] = RING[m["ring"]], m["msg"]
                for v, m in out.items() if isinstance(out, dict) else (): s.raw.setdefault(("verdict", v, j), m)
            if until and any(x[0] == until or x[0][:1] == until for x in s.raw) or not any(x and x["out"] is not None for x in s.out.values()): break
            super().go(1)
        return s


def bare(n, j, where, ring, msg, group):
    """The message of j less all its pads, if their keys follow from the view."""
    known = n.close()
    for l in set(group) - {j}:
        label = n.pad.get((j, l, where, ring.name))
        if label is None: continue
        if label[0] not in known: return None
        msg = plus(ring, msg, values(ring, len(msg), None, *label), None, -1 if j < l else 1)
    return msg
