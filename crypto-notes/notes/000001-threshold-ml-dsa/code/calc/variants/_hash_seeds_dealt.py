"""The set-up on a family of sets: parties that take messages, a world that carries them, and plays on its counts.

One honest voter stands for the chain. There is one run with no block of nonces, and records have no tag.
A subclass gives profile(desc), which tests the description and returns the degree D, the count of acknowledgements, the cap on uncounted dealers and the number of second dealers.
"""
from _hash_seeds_parts import *


class Dealt(Keyed):
    def __init__(s, net, i, lasting, corrupt=False, disk=None):
        super().__init__(net, i, corrupt)
        s.i, s.lasting, s.disk = i, lasting, {} if disk is None else disk
        s.sk, s.vk = net.keys("sig", net.F(lasting, "party"))
        s.blocks, s.lists, s.sub, s.title = [], {}, None, None

    def fields(s, d): return [d[k] for k in ("tag", "epoch", "run", "f", "L", "vks")] + ([d[k] for k in ("form", "T", "pts", "fam")] if s.rule("form and family in cid") else [])

    @step("desc")
    def join(s, desc):
        s.desc = desc | s.profile(desc)
        s.base(s.i is None or desc["vks"][s.i] == s.vk)
        s.cid = H("cid", s.fields(desc))
        s.own = s.net.F(s.lasting, "own", s.cid)
        s.dk, s.ek = s.net.keys("kem", s.net.F(s.own, "kem"))
        s.lists = {k: wire(v) for k, v in s.disk.get(s.cid, {}).items()}
        return True

    def counted(s, a, blocks=None):
        """The digests that block a counts for each dealer, or None if there is no such block."""
        blocks = s.blocks if blocks is None else blocks
        return {d: {e["digest"] for e in blocks[a]["entries"] if e["d"] == d} for d in {e["d"] for e in blocks[a]["entries"]}} if a < len(blocks) else None

    def dealers(s, a, r, blocks=None):
        A = s.desc["fam"][r] if s.rule("dealers inside the set") else range(len(s.desc["pts"]))
        if a == 0:
            return [A[r % len(A)]]
        return [A[(r + k) % len(A)] for k in range(1, s.desc["again"] + 1)] if A[r % len(A)] not in s.counted(0, blocks) else []

    def sets(s, a, d, blocks=None): return [A for r, A in enumerate(s.desc["fam"]) if d in s.dealers(a, r, blocks)]
    def dealing(s, a, blocks=None): return sorted({d for r in range(len(s.desc["fam"])) for d in s.dealers(a, r, blocks)})
    def started(s, a): return a == 0 or a == 1 and len(s.blocks) > 0
    def digest(s, a, d, C): return H("commitments", s.cid, a, d, C)
    def commit(s, d, A, k): return H("commit", s.cid, d, A, k)
    def ack(s, a, d, c): return dict(v=s.i, a=a, d=d, digest=c, sig=s.net.sign(s.sk, "ack", s.cid, a, d, c))

    def holds(s, a, d):
        L, c = s.lists.get((a, d)), s.counted(a)
        return L is not None and (c is None or s.digest(a, d, L["C"]) in c.get(d, ())) and (s.corrupt or all(A in L["keys"] for A in s.sets(a, d) if s.i in A))
    def lacks(s, a): return [d for d in (s.dealing(a) if s.counted(a) is None else sorted(s.counted(a))) if not s.holds(a, d)] if s.started(a) else []

    @step("a")
    def deal(s, a):
        s.base(s.started(a) and s.i in s.dealing(a))
        keys = {A: s.net.F(s.own, "key", s.cid, A) for A in s.sets(a, s.i)}
        s.lists[a, s.i] = dict(C=[s.commit(s.i, A, k) for A, k in keys.items()], keys=keys)
        return s.ack(a, s.i, s.digest(a, s.i, s.lists[a, s.i]["C"]))

    @step("a")
    def ask(s, a):
        D = s.lacks(a)
        s.base(D)
        return dict(v=s.i, ek=s.ek, a=a, D=D, sig=s.net.sign(s.sk, "ask", s.cid, s.i, s.ek, a, D))

    def answer(s, v, ek, a, d, C, keys):
        ct, ss = s.net.encaps(ek, s.net.F(s.own, "coins", s.cid, v))
        body = dict(j=s.i, v=v, a=a, d=d, C=C, ct=ct, sealed=[s.net.x(k, s.net.F(ss, "pad", s.cid, ct, s.i, v, s.digest(a, d, C), t)) for t, k in enumerate(keys)])
        return body | dict(sig=s.net.sign(s.sk, "give", s.cid, body))

    @step("v", "ek", "a", "D", "sig")
    def give(s, v, ek, a, D, sig):
        s.base(v != s.i and 0 <= v < len(s.desc["vks"]) and s.net.valid(s.desc["vks"][v], sig, "ask", s.cid, v, ek, a, D) and s.started(a))
        return [s.answer(v, ek, a, d, L["C"], [L["keys"][A] for A in s.sets(a, d) if v in A and A in L["keys"]])
                for d in D if s.holds(a, d) and (d == s.i or s.counted(a) is not None) for L in [s.lists[a, d]]]

    @step("j", "v", "a", "d", "C", "ct", "sealed", "sig")
    def take(s, j, v, a, d, C, ct, sealed, sig):
        s.base(v == s.i and s.started(a) and d in s.lacks(a))
        mine = [(t, A) for t, A in enumerate(s.sets(a, d)) if (j in A or j == d) and v in A]
        s.need(whole_answer=len(C) == len(s.sets(a, d)) and len(sealed) == len(mine))
        s.base(s.net.valid(s.desc["vks"][j], sig, "give", s.cid, dict(j=j, v=v, a=a, d=d, C=C, ct=ct, sealed=sealed)))
        c, final = s.digest(a, d, C), s.counted(a)
        s.base(j == d if final is None else c in final[d])
        ss = s.net.decaps(s.dk, ct)
        keys = {A: s.net.x(x, s.net.F(ss, "pad", s.cid, ct, j, v, c, t)) for t, (x, (_, A)) in enumerate(zip(sealed, mine))}
        s.need(key_opens=all(C[t] == s.commit(d, A, keys[A]) for t, A in mine if A in keys))
        old = s.lists.get((a, d))
        s.lists[a, d] = dict(C=C, keys=(old["keys"] if old and old["C"] == C else {}) | keys)
        s.disk.setdefault(s.cid, {})[a, d] = wire(s.lists[a, d])
        return s.ack(a, d, c) if final is None else True

    def closed(s, blocks): return len(blocks) == 2 or len(blocks) == 1 and not s.dealing(1, blocks)

    @step("block", "before")
    def judge(s, block, before):
        a, E = len(before), block["entries"]
        s.base(block["a"] == a and not s.closed(before) and all(e["d"] in s.dealing(a, before) for e in E))
        s.need(one_digest_for_a_dealer=rising([e["d"] for e in E]))
        for e in E:
            signed = lambda k, b: s.net.valid(s.desc["vks"][k["v"]], k["sig"], "ack", s.cid, b, e["d"], e["digest"])
            s.base(all(0 <= k["v"] < len(s.desc["vks"]) and (signed(k, 0) or signed(k, 1)) for k in e["acks"]))
            s.need(attempt_of_the_block=all(signed(k, a) for k in e["acks"]), distinct_acknowledgers=rising([k["v"] for k in e["acks"]]), count_of_acknowledgements=len(e["acks"]) == s.desc["count"])
        if a == 0:
            s.need(cap_on_uncounted=len(set(s.dealing(0)) - {e["d"] for e in E}) <= s.desc["cap"])
        else:
            s.need(pending_sets_dealt=all(not D or set(D) & {e["d"] for e in E} for r in range(len(s.desc["fam"])) for D in [s.dealers(1, r, before)]))
        return True

    @step("blocks")
    def final(s, blocks):
        s.base(H(blocks) in s.net.finals)
        s.blocks = blocks
        return True

    def ready(s):
        """Forms the name and the subkeys, once the set-up has closed and the party lacks no list."""
        s.base(s.closed(s.blocks))
        s.need(all_keys_held=not any(s.lacks(a) for a in range(len(s.blocks))))
        s.title, s.sub = (s.cid, H("blocks", s.cid, s.blocks)), {}
        for r, A in enumerate(s.desc["fam"]):
            if s.i in A:
                a = int(bool(s.dealers(1, r)))
                D = [d for d in s.dealers(a, r) if d in s.counted(a)]
                ks = [s.lists[a, d]["keys"][A] for d in D if s.holds(a, d) and A in s.lists[a, d]["keys"]]
                s.need(all_keys_held=len(ks) == len(D) > 0)
                if ks:
                    s.sub[A] = s.subkeys(s.title, A, functools.reduce(s.net.x, ks), D)


class World:
    """Carries messages, and shows each one to the adversary. kind is the class of the parties, and desc lacks only the keys."""

    def __init__(w, n, kind, desc, bad=(), lasting=None):
        w.n, w.kind, w.bad, w.N = n, kind, tuple(bad), len(desc["pts"])
        w.lasting = lasting or [n.rng.bytes(32) for _ in range(w.N)]
        n.tell(*(w.lasting[i] for i in bad))
        w.P = [kind(n, i, w.lasting[i], i in bad) for i in range(w.N)]
        w.desc = dict(vks=tuple(p.vk for p in w.P)) | desc
        w.voter = kind(n, None, n.rng.bytes(32))
        w.up = all([p.join(desc=w.desc) for p in (w.voter, *w.P)])
        w.chain, w.acks, w.honest = Chain(n, w.voter), [], [p for p in w.P if not p.corrupt]

    def restart(w, i, lose=False):
        """Party i starts again, from its record or with none, and reads the final blocks."""
        p = w.P[i] = w.kind(w.n, i, w.lasting[i], i in w.bad, None if lose else w.P[i].disk)
        w.honest = [q for q in w.P if not q.corrupt]
        p.join(desc=w.desc)
        if w.chain.blocks:
            p.final(blocks=w.chain.blocks)
        w.acks += [m for a in (0, 1) if p.started(a) and i in p.dealing(a) for m in [p.deal(a=a)]]
        return p

    def keep(w, m):
        if isinstance(m, dict):
            w.acks.append(w.n.show(m))

    def attempt(w, a, silent=(), tap=lambda g: g):
        """Dealers deal, parties ask, and answers pass through tap, which may change or drop them."""
        on = [p for p in w.P if p.i not in silent]
        for p in on:
            if p.i in p.dealing(a):
                w.keep(p.deal(a=a))
        for v in on:
            m = w.n.show(v.ask(a=a))
            for j in on if m else ():
                for g in w.n.show(j.give(**m) if j is not v else []) or []:
                    if g := tap(g):
                        w.keep(v.take(**g))

    def entry(w, a, d, c, count): return dict(d=d, digest=c, acks=list({k["v"]: dict(v=k["v"], sig=k["sig"]) for k in sorted(w.acks, key=lambda k: k["v"]) if (k["a"], k["d"], k["digest"]) == (a, d, c)}.values())[:count])
    def entries(w, a, count=None):
        count = count or w.voter.desc["count"]
        return [e for d, c in sorted({(k["d"], k["digest"]) for k in w.acks if k["a"] == a}) for e in [w.entry(a, d, c, count)] if len(e["acks"]) == count]
    def close(w, entries):
        m = w.chain.offer(dict(a=len(w.chain.blocks), entries=entries))
        if m:
            [p.final(**m) for p in (w.voter, *w.P)]
        return bool(m)
    def late(w, silent=()): [w.attempt(a, silent) for a in range(len(w.chain.blocks))]

    def setup(w, silent=(), tap=lambda g: g):
        """An honest schedule. True if the set-up closes."""
        for a in (0, 1):
            if not w.up or w.voter.closed(w.chain.blocks):
                break
            w.attempt(a, silent, tap)
            if not w.close(w.entries(a)):
                return False
        w.late(silent)
        return w.up

    def finish(w, silent=()):
        """Honest writers go on from the final blocks, with one digest for each dealer, and late asks are answered."""
        for a in range(len(w.chain.blocks), 2):
            if not w.up or w.voter.closed(w.chain.blocks):
                break
            w.attempt(a, silent)
            if not w.close(list({e["d"]: e for e in w.entries(a)}.values())):
                break
        w.late(silent)

    def lost(w):
        """The cheaters fall silent and honest parties go on. True if the set-up has closed and an honest party lacks a key for good."""
        w.finish(w.bad)
        return w.voter.closed(w.chain.blocks) and any(A not in L for p in w.honest for L in [p.held()] for A in w.desc["fam"] if p.i in A)


def held(s):
    """The sets whose keys party s holds, as a judge of plays reads them."""
    return {A for r, A in enumerate(s.desc["fam"]) for a in [int(bool(s.dealers(1, r)))] for D in [[d for d in s.dealers(a, r) if d in s.counted(a)]]
            if D and all(s.digest(a, d, L["C"]) in s.counted(a)[d] and A in L["keys"] for d in D for L in [s.lists.get((a, d), dict(C=0, keys={}))])}
Dealt.held = held


def plays(make):
    """Rows on the counts of the set-up. make(n, bad) gives a world whose cheaters deal a set each, and whose methods two() and early() tell if a view has two seeds, or opens one vote early.
    The profile forms the number of second dealers under the rule "second dealers", and takes one fewer without it."""
    def second(w, d, A):
        """A second list of the corrupt dealer d, with another key for A."""
        p = w.P[d]; p.deal(a=0); L = p.lists[0, d]; keys = L["keys"] | {A: p.fresh()}
        return L, dict(C=[p.commit(d, B, keys[B]) for B in p.sets(0, d)], keys=keys)
    def hand(w, d, L, v, C=None, skip=()):
        p = w.P[d]; w.keep(w.P[v].take(**w.n.show(p.answer(v, w.P[v].ek, 0, d, C or L["C"], [L["keys"][B] for B in p.sets(0, d) if v in B and B not in skip]))))
    def others(w, d): return lambda g: g if g["d"] != d else None

    def two_digests(n):
        w = make(n); d = w.bad[0]; A = w.P[d].sets(0, d)[-1]; one, two = second(w, d, A); h = [i for i in A if i not in w.bad]; out = [p.i for p in w.honest if p.i not in A]
        w.attempt(0, tap=others(w, d)); [hand(w, d, one, v) for v in h[:1] + out]; [w.restart(v, lose=True) for v in out]; w.attempt(0, tap=others(w, d)); [hand(w, d, two, v) for v in h[1:] + out]
        w.acks += [w.P[c].ack(0, d, w.P[d].digest(0, d, L["C"])) for c in w.bad for L in (one, two)]
        w.P[d].lists[0, d] = one
        w.close(w.entries(0)) or w.finish()
        return w.two()
    def two_keys(n):
        w = make(n); d = w.bad[0]; A = w.P[d].sets(0, d)[-1]; one, two = second(w, d, A); h = [i for i in A if i not in w.bad][0]
        w.attempt(0, tap=lambda g: g if (g["d"], g["v"]) != (d, h) else None); hand(w, d, two, h, one["C"])
        return w.close(w.entries(0)) and w.two()
    def short(n):
        w = make(n); d = w.bad[0]; p = w.P[d]; w.attempt(0, tap=others(w, d)); [hand(w, d, p.lists[0, d], q.i, skip=p.sets(0, d)[-1:]) for q in w.honest]
        w.close(w.entries(0)); return w.lost()
    def few(repeat):
        def run(n):
            w = make(n); d = w.bad[0]; p = w.P[d]; A = p.sets(0, d)[-1]; w.attempt(0, tap=lambda g: g if g["d"] != d or g["v"] not in A or g["v"] in w.bad else None)
            e = w.entry(0, d, p.digest(0, d, p.lists[0, d]["C"]), w.N)
            if repeat: e["acks"] = (e["acks"] * w.N)[:w.voter.desc["count"]]
            w.close(sorted([x for x in w.entries(0) if x["d"] != d] + [e], key=lambda x: x["d"])); return w.lost()
        return run
    def left_out(w):
        """Block 0 leaves out an honest dealer of a set that misses the cheaters."""
        w.attempt(0); d = next(q.i for q in w.honest if missing(q.sets(0, q.i), w.bad)); w.close([e for e in w.entries(0) if e["d"] != d])
    def replay(n): w = make(n); left_out(w); w.close([e for e in w.entries(0) if e["d"] in w.voter.dealing(1)]); return w.lost()
    def empty(n): w = make(n); left_out(w); w.close([]); return w.lost()
    def too_few(n):
        """The cheaters are the first of the second dealers of a set whose first dealer is left out, and they fall silent."""
        w = make(n); A = w.desc["fam"][0]; w = make(n, bad=A[1:1 + len(w.bad)]); w.attempt(0); w.close([e for e in w.entries(0) if e["d"] != A[0]]); w.attempt(1, w.bad)
        return not w.close(w.entries(1))
    def outsider(n): return any(w.setup() and w.early() for c in range(len(make(n).P)) for w in [make(n, bad=tuple((c + k) % len(make(n).P) for k in range(len(make(n).bad))))])
    def nobody(n):
        """Block 0 counts no dealer, and all sets are dealt again."""
        def again(): w = make(n); w.attempt(0); return [w] if w.close([]) and (w.attempt(1) or w.close(w.entries(1))) and w.voter.closed(w.chain.blocks) else []
        return any(judge(w) for judge in (lambda w: w.lost(), lambda w: w.two(), lambda w: w.early()) for w in again())
    rows = [("dealers inside the set", "dealers inside their sets (opens early)", [outsider]), ("one digest for a dealer", "one digest for a dealer (two seeds, beside lost records)", [two_digests]), ("key opens", "a key opens its commitment (two seeds)", [two_keys]),
            ("whole answer", "the count of keys in an answer (a key is lost)", [short]), ("count of acknowledgements", "the count of acknowledgements (a key is lost)", [few(False)]),
            ("distinct acknowledgers", "distinct acknowledgers (a key is lost)", [few(True)]), ("attempt of the block", "the attempt in an acknowledgement (a key is lost)", [replay]),
            ("pending sets dealt", "a dealer for each pending set (a key is lost)", [empty]), ("second dealers", "the number of second dealers (stall)", [too_few])]
    return rows, [("cap on uncounted", "the cap on uncounted dealers", [nobody])]
