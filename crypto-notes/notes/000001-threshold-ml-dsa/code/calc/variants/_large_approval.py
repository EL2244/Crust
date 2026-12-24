"""Parties for large_approval_inputs.py: the tests of Table C of proofs/large-others-adaptive.md, on the holders of _exact_large_inputs.py.

These holders add the round of approval, approvals that a later run names, panels of f' + 1 or more, and the fresh runs and chains of keys for pads (rule (Y3) of proofs/seed-engine-adaptive.md).
Real: all steps after the message on ML-DSA-65 values, with pads, MACs and chains from SHAKE256 and check rings of degree three (24 to 69 bits).
Ideal: pair keys, key generation, batches and the KEM. A batch passes if all holders join it under one name.
A fall shows the byte strings in the store and the memory of a holder. Each derived key is noted with its parents, so the net finds all keys that follow from a leak.
"""
import sys
from collections import Counter

import _exact_large_inputs as base
from _exact_large_inputs import *

PROFILE = dict(result="8a", approval=True, chains=False, top="turn", rest="turn", tsize=3, step=8)
WIDTH = 11      # bits of the field of the index


class Met(set):
    """The rules that the code of this file tests. Those of the base have their rows there."""

    def add(s, rule):
        at = sys._getframe(1)
        while at.f_code.co_name in ("keeps", "need", "forms"): at = at.f_back
        if at.f_code.co_filename != base.__file__ or rule == "own pass 1": super().add(rule)      # a test of the base that row C1 keeps by name


def senders(c, O, S, i, n):
    """The senders of Top (n = 0), Low, Band and Release for attempt i."""
    kind, size = (c["top"], c["tsize"]) if n == 0 else (c["rest"], c["panel"])
    turn, half = tuple(O[(i + 2 * n + k) % len(O)] for k in range(size)), len(O) // 2
    return dict(S=S, all=O, turn=turn, halves=(O[:half], O[half:])[(i + n) % 2], repeat=turn[:-1] + turn[:1])[kind]


def strings(x, seen):
    if isinstance(x, bytes): yield x
    elif id(x) not in seen and isinstance(x, (dict, list, tuple, set, Box)):
        seen.add(id(x))
        for y in ([*vars(x).values()] if isinstance(x, Box) else [*x.keys(), *x.values()] if isinstance(x, dict) else x): yield from strings(y, seen)


class Voter(Holder):
    def __init__(s, net, j, M, corrupt):
        super().__init__(net, j, M, corrupt)
        s.M, s.kept, s.new, s.chains, s.akeys, s.old = M, {}, {}, {}, {}, []
        if corrupt: net.tell(*s.disk.pairs.values())

    @step("c")
    def profile(s, c):
        d, O, eight = c["f"] + KAPPA - 1, tuple(range(1, c["M"] + 1)), c["result"] != "6"
        Holder.profile.__wrapped__(s, c | dict(panel=d + 1))
        panels = [senders(c, O, None, i, n) for i in range(c["cap"]) for n in range(4) if n or c["top"] != "S"]
        if not s.forms("own rows") and not (c["approval"] and c["chains"] and c["top"] == "all"): raise Refused("rows of another result")
        if not (eight and s.forms("wider panels")) and any(len(x) != d + 1 for x in panels): raise Refused("panels of the base")
        if c["step"] < 1: raise Refused("step")
        s.need(size_of_panels=all(len(x) > d for x in panels), distinct_holders=all(map(once, panels)), takes_Y1=c["approval"] or not eight,
               Top_from_S_in_6=eight or c["top"] == "S" and not c["approval"], takes_Y3=c["chains"] or c["result"] != "8b", Top_from_all=c["result"] != "8b" or c["top"] == "all")
        return True

    @step()
    def restart(s):
        Holder.restart.__wrapped__(s)
        s.kept, s.new, s.akeys, s.old = {} if s.keeps("a restart drops approvals") else s.kept, {}, {}, []
        s.chains = copy.deepcopy(getattr(s.disk, "chains", {}))

    # ---- fresh runs
    @step()
    def fresh1(s):
        s.new["salt"] = s.fresh(64)
        return s.new["salt"]

    @step("parties", "salts")
    def fresh2(s, parties, salts):
        if s.j not in parties or len(salts) != len(parties): raise Refused("not held")
        s.need(own_salt="salt" in s.new and salts[parties.index(s.j)] == s.new["salt"], all_holders=parties == tuple(range(1, s.M + 1)))
        s.new.pop("salt", None); name, seed = kit.H("fresh", parties, salts), s.fresh(64); dk = s.net.F(seed, "kem seed", name, s.j); ek = kit.flow(32, "kem", dk)
        s.net.sks[ek], s.new[name] = dk, Box(parties=parties, seed=seed, dk=dk, ek=ek, eks=None)
        return name, ek

    def seal(s, name, a, b, x, ct):
        keys = (x.ek, x.eks[b]) if a == s.j else (x.eks[a], x.ek)
        return kit.H(s.held(s.disk.pairs, b if a == s.j else a), "fresh", name, a, b, keys if s.forms("both keys in the MAC") else (), ct)

    @step("name", "eks")
    def fresh3(s, name, eks):
        x = s.held(s.new, name)
        if x.eks is not None or set(eks) != set(x.parties) - {s.j}: raise Refused("order")
        x.eks, x.out = eks, {l: s.net.encaps(ek, s.net.F(x.seed, "coins", name, s.j, l, ek)) for l, ek in eks.items()}
        return {l: (ct, s.seal(name, s.j, l, x, ct)) for l, (ct, _) in x.out.items()}

    @step("name", "got")
    def fresh4(s, name, got):
        x = s.held(s.new, name); del s.new[name]
        if x.eks is None or set(got) != set(x.eks): raise Refused("order")
        s.need(MACs_of_a_fresh_run=all(mac == s.seal(name, l, s.j, x, ct) for l, (ct, mac) in got.items()))
        keys = {}
        for l, (ct, _) in got.items():
            parts = (x.out[l][1], s.net.decaps(x.dk, ct))[::1 if s.j < l else -1] + (s.disk.pairs[l],) * s.forms("pair key in the first key")
            keys[l] = kit.H("first", name, sorted((s.j, l)), parts); s.net.rule(parts, keys[l])
        s.chains[name] = Box(parties=x.parties, at=1, keys=keys)
        if not s.keeps("fresh bytes go"): s.old.append(x)
        if not s.keeps("chains in memory only"): s.disk.chains = s.chains if s.net.overwrite else copy.deepcopy(s.chains)      # the store follows each step, or keeps what it was given
        return True

    # ---- batches
    @step("kid", "prep", "O", "salts", "K", "F", "gates", "atts", "wires?", "run?", "index?")
    def join(s, **r):
        c = s.held(s.disk.keys, r["kid"]).c
        if c["chains"] != ("run" in r and "index" in r): raise Refused("fields")
        if not c["chains"]: return Holder.join.__wrapped__(s, **r)
        run, i = r["run"], r["index"]; ch = s.held(s.chains, run)
        if not 0 <= i < 2**WIDTH: raise Refused("field")
        s.need(run_of_all_preparers=set(r["prep"]) <= set(ch.parties), index_above=i >= ch.at, step_of_the_index=i < ch.at + c["step"])
        keys = ch.keys
        out = Holder.join.__wrapped__(s, **{k: v for k, v in r.items() if k not in ("run", "index") or s.forms("rid reads the " + k)})
        on = lambda use, ks, *place: {l: s.net.F(k, use, run, sorted((s.j, l)), *place) for l, k in ks.items()}
        for at in range(ch.at, i): keys = on("step", keys, at); s.net.steps[s.j] += 1
        first = lambda a: on("first" if s.forms("own use for first keys") else "step", keys, i, *[a] * s.forms("attempt in the label"))
        s.jobs[out["rid"]].keys = {a: Box(run=run, place=(i, a), r=0, keys=first(a)) for a, x in enumerate(r["atts"]) if any(x)}
        if not s.keeps("old chain keys go"): s.old.append(keys)
        ch.keys, ch.at = on("step", keys, i), max(ch.at, i + 1)
        return out

    @step("rid", "ok", "dg", "wires", "pub", "named")
    def verdict(s, rid, ok, dg, wires, pub, named):
        keys = getattr(s.held(s.jobs, rid), "keys", {}); out = Holder.verdict.__wrapped__(s, rid, ok, dg, wires, pub, named)
        s.akeys |= {(dg, "A", a): k for a, k in keys.items() if (dg, "A", a) in s.items}
        if not ok and not s.keeps("keys go at fail"): s.old.append(keys)
        return out

    def erase(s, name):
        super().erase(name)
        if name in s.akeys and s.keeps("keys go at a close"): del s.akeys[name]

    # ---- runs
    @step("kid", "mu", "hM", "O", "S", "atts", "gates", "named?", "panel?")
    def start(s, kid, mu, hM, O, S, atts, gates, named=None, panel=None):
        lent = False
        if named is not None:
            if not s.held(s.disk.keys, kid).c["approval"]: raise Refused("fields")
            was = s.held(s.kept, named) if not s.corrupt else None
            s.need(same_kid=lambda: was.kid == kid, same_S=lambda: was.S == S, same_message=lambda: was.msg == (mu, hM))
            if (kid, hM) not in s.approved and not s.keeps("lookup at a named approval"): lent, s.approved[kid, hM] = True, mu
        if s.j in S and (kid, hM) in s.approved:      # the test of the base on the copy, and then its own mu in place of the copy
            s.need(mu=s.approved[kid, hM] == mu)
            if s.keeps("mu from the approval"): mu = s.approved[kid, hM]
        s.named, s.asked = named, (mu, hM)
        try: return Holder.start.__wrapped__(s, kid, mu, hM, O, S, atts, gates, {"named": named} if named and s.forms("name reads the approval") else None, panel)
        finally:
            if lent: del s.approved[kid, hM]

    def vouch(s, a, v, g0): return np.frombuffer(kit.H(s.disk.pairs[a if v == s.j else v], "approve", g0 if s.forms("name in the MAC") else 0, (a, v) if s.forms("ends in the MAC") else sorted((a, v))), np.uint8)

    def go(s, R):
        R.used, msg = s.named, s.asked
        if R.c["approval"] and not R.used:
            R.used, kid = R.g0, s.items[R.atts[0]].kid; keep = lambda: s.kept.update({R.g0: Box(kid=kid, S=R.S, msg=msg)})
            if not s.keeps("own pass of a named approval"): keep()
            got = yield s.send(R, "approve", macs={v: s.vouch(s.j, v, R.g0) for v in R.O if v != s.j} if s.j in R.S else {})
            if not {"sum"} <= got.keys() <= {"sum", "who"}: raise Refused("fields")
            who = R.S if "who" not in got or s.keeps("all members of S") else got["who"]
            try:
                s.need(sum_of_approvals=lambda: (got["sum"] == B.sum(np.stack([s.vouch(l, s.j, R.g0) for l in who if l != s.j] + [np.zeros(32, np.uint8)]))).all())
                keep()
            except Refused:
                if s.keeps("pass before Top" if any(s.j in s.panel(R, Box(A=s.items[a]), 0) for a in R.atts) else "pass before the reply"): raise
        return (yield from super().go(R))

    @step("run", "vals")
    def reply(s, run, vals):
        R = s.held(s.runs, run)
        if not R.closed and R.stage in ("approve", "list") and (getattr(vals.get("sum"), "shape", 0), getattr(vals.get("sum"), "dtype", 0)) != ((32,), np.uint8):
            s.shut(R)
            raise Refused("length")
        if R.closed or R.stage != "approve": return Holder.reply.__wrapped__(s, run, vals)
        R.old, R.g = R.g, H("chain", R.r, R.g)
        return s.push(R, vals)

    def panel(s, R, t, n): return R.panel if R.panel and not s.forms("panels formed") else senders(R.c, R.O, R.S, t.A.i, n)
    def values(s, R, ring, name, terms, who, shape): super().values(R, ring, name, terms, s.panel(R, Box(A=s.items[R.atts[name[1]]]), 0) if name[0] == "top" else who, shape)

    def place(s, R, ring, name, term, who, shape, top=None):
        if not R.c["chains"] or not s.forms("pads from the chain"): return super().place(R, ring, name, term, who, shape, top)
        val, top = None, top or ring.top
        if s.j in who:
            val = R.log["term", name] = term(); k = s.held(s.akeys, R.atts[name[1]])
            for l in set(who) - {s.j}:
                label = s.net.pad[s.j, l, R.g0, name] = (s.held(k.keys, l), "pad", k.run, min(s.j, l), max(s.j, l), k.place, k.r, R.r + 1, R.g, name)
                val = (ring.add if s.j < l else ring.sub)(val, ring.prf(shape, *label, top=top))
        R.out.append(dict(name=name, ring=ring.name, val=val, shape=shape, top=top))

    def send(s, R, stage, **more):
        for i, a in enumerate(R.atts if stage != "approve" else ()):      # the round of approval takes no step
            k = s.akeys.get(a)
            if k and (s.forms("next key with no place") or any(x["name"][1] == i and x["val"] is not None for x in R.out)):
                if not s.keeps("keys of a round go"): s.old.append(k.keys)
                k.keys, k.r = {l: s.net.F(x, "next", k.run, sorted((s.j, l)), k.place, k.r) for l, x in k.keys.items()}, k.r + 1
        if stage == "end" and s.keeps("Release drops the approval"): s.kept.pop(R.used, None)
        return super().send(R, stage, **more)


class Group(Rig):
    """A group under a profile for Theorem 6, 8 (a) or 8 (b). yes notes each approval that an application has given, and pad the key and label of each pad, for the judges."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.pad, n.steps, n.yes, n.index, n.overwrite = Met(), {}, Counter(), set(), 0, False

    def group(n, C=(1,), keys=1, fresh=True, **c):
        n.c, n.C, n.true = BASE | PROFILE | c, set(C), {}; M = n.c["M"]
        n.h = {j: Voter(n, j, M, j in n.C) for j in range(1, M + 1)}
        if not all([h.profile(c=n.c) for h in n.h.values()]): raise Over
        n.kids = [H("kid", i, sorted(n.c.items())) for i in range(keys)]; n.kid = n.kids[0]
        for i, kid in enumerate(n.kids):
            k = signing(i); d = {a: W.deal(n.rng, [v % W.mod] * slots_, M, n.c["f"]) for a, W, v, slots_ in (("q1", F, k.s1, 1), ("q2", F, k.s2, 1), ("p1", P, k.s1, KAPPA), ("p2", P, k.s2, KAPPA))}
            for j, h in n.h.items(): h.store(kid=kid, c=n.c, key=i, share={a: v[j] for a, v in d.items()})
        return n.fresh() if n.c["chains"] and fresh else n

    def fresh(n, parties=None, salts=None, keys=None, sealed=None):
        """A fresh run. keys(l, j, ek) and sealed(l, j, pair) may change what goes from l to j."""
        parties = parties or tuple(n.h); n.salts = salts or [n.h[j].fresh1() for j in parties]; got = {j: n.h[j].fresh2(parties=parties, salts=n.salts) for j in parties}
        if None in got.values(): raise Over
        n.run, n.index = got[parties[0]][0], 0
        n.sealed = {j: n.h[j].fresh3(name=n.run, eks={l: keys(l, j, got[l][1]) if keys else got[l][1] for l in parties if l != j}) for j in parties}
        n.tell(*[ct for x in n.sealed.values() for ct, _ in x.values()])
        if not all([n.h[j].fresh4(name=n.run, got={l: sealed(l, j, n.sealed[l][j]) if sealed else n.sealed[l][j] for l in parties if l != j}) for j in parties]): raise Over
        return n

    def batch(n, *a, index=None, **more):
        if n.c["chains"]: n.index = index or n.index + 1; more |= dict(run=n.run, index=n.index)
        return super().batch(*a, **more)

    def ends(n, job, ok=True, to=None):
        if any(job.rid not in n.h[j].jobs for j in job.js): job.ok = False      # the ideal Join compares the names
        return super().ends(job, ok, to)

    def approve(n, j, msg, kid=None): n.h[j].approve(kid=kid or n.kid, msg=msg); n.yes.add((j, kid or n.kid, msg))
    def signed(n, msg, kid=None): return len(n.C | {j for j, k, x in n.yes if (k, x) == (kid or n.kid, msg)}) >= n.c["T"]

    def fall(n, j):
        h = n.h[j]; n.tell(*strings({k: v for k, v in vars(h).items() if k != "net"}, set())); h.corrupt = True; n.C.add(j)


class Ask(Talk):
    """The coordinator of one run with a round of approval."""

    def __init__(t, n, atts, gates, msg, S=None, kid=None, approve=True, **more):
        S = S or tuple(range(1, n.c["T"] + 1))
        for j in (set(S) if approve is True else set(approve or ())) & set(n.h): n.approve(j, msg, kid)
        super().__init__(n, atts, gates, msg, S=S, kid=kid, approve=False, **more)

    def step(t, change=None, to=None):
        if t.stage != "approve": return super().step(change, to)
        t.macs = {(j, v): x for j, m in t.sent.items() for v, x in m["macs"].items()}
        b = Box(stage=t.stage, now={}, vals={}, t=t, each={v: dict(sum=B.sum(np.stack([x for (j, w), x in t.macs.items() if w == v] + [np.zeros(32, np.uint8)]))) for v in t.sent})
        if change: change(b)
        t.hear({j: t.n.h[j].reply(run=t.all[j], vals=b.each[j]) for j in t.sent if j in (to or t.sent)})
        return t

    def g0(t): return next(iter(t.all.values()))[0]
