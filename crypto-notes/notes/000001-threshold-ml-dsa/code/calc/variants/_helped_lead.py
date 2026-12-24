"""An honest coordinator of helped Whiteout (Table B of proofs/whiteout-helped.md), and the links between it and the holders."""
from itertools import combinations
from math import ceil

from _whiteout_variants import FINE, Base, Sizes
from _inputs_kit import H, wire


class Crash(Exception):
    pass


class Links:
    """cut drops a request, lie changes the reply of a cheater, swap puts another reply in place, and stop ends the coordinator after a step. A notice of Confirm goes to the operator."""

    def __init__(x, g): x.g, x.cut, x.lie, x.swap, x.stop, x.log = g, lambda i, name, m: False, lambda name, m, r: r, lambda i, name, out: out, None, []

    def send(x, i, name, **m):
        if x.cut(i, name, m) or i not in x.g.p:
            return None
        r = getattr(x.g.p[i], name)(**m)
        if name == "confirm":
            return x.g.tell(r) and None
        out = dict(to=H(i, name, m), body=x.lie(name, m, r) if i in x.g.C else r)
        x.log.append((i, name, out))
        return wire(x.swap(i, name, out))


class Lead(Base, Sizes):
    def __init__(s, links, rec, kid, passes, disk=None):
        super().__init__(links.g.w, "coordinator")
        s.links, s.rec, s.h, s.kid, s.passes, s.R = links, rec, rec["head"], kid, passes, links.g.w.ar.roots
        s.m, s.all, s.P = s.h["sizes"][0][0], list(range(1, s.h["N"] + 1)), ceil(s.rows()["P"] * FINE)
        s.d = disk or dict(U=(0,) * 2 * s.R, O=frozenset(), M={}, kept={}, added={}, seen={}, figure={}, due=[], asked={})
        s.named, s.signed, s.tried, s.spent, s.wanted, s.low, s.bad, s.last, s.good, s.turns = set(), 0, 0, [0] * s.R, set(), set(), set(), (), (), {}

    def again(s):
        """A restart, from the disk."""
        d = dict(s.d, figure={})
        if not s.keeps("co count on disk"):
            d.update(U=(0,) * 2 * s.R, O=frozenset())
        if not s.keeps("co replies on disk"):
            d.update(kept={}, due=[])
        new = Lead(s.links, s.rec, s.kid, s.passes, d)
        new.spent = s.spent
        [new.close(t) for t in sorted(d["O"], key=repr) if s.keeps("co closes at restart")]
        return new

    def send(s, i, name, **m):
        out = s.links.send(i, name, **m)
        if out and s.keeps("co bound replies") and out["to"] != H(i, name, m):
            out = None
        if (not out or out["body"] is None) and name not in ("settle", "confirm", "close", "answer") and not s.keeps("co refusal names nobody"):
            s.named.add(i)
        return out and out["body"]

    def sets(s, t):
        got, f = s.d["kept"].get(t, {}), s.h["f"]
        fair = lambda l: all(a <= b for a, b in zip(got[l]["rep"], s.d["figure"].get(t, [t[2] * s.P] * s.R)))
        return sorted(combinations(sorted(got), f + 1), key=lambda R: s.keeps("co within figure") and sum(not fair(l) for l in R))

    def grow(s, t, add):
        d = s.d
        old = d["added"].get(t, [0] * s.R) if t not in d["O"] else [0] * s.R
        d["added"][t] = list(map(max, old, add))
        d["U"] = tuple(u + a - b for u, a, b in zip(d["U"], s.charge(d["added"][t], s.m, "merge"), s.charge(old, s.m, "merge")))

    def settle(s, t, R, to):
        d, got = s.d, s.d["kept"].get(t, {})
        add = [min(max(c), t[2] * s.P) for c in zip(*[got[l]["rep"] for l in R])] or [t[2] * s.P] * s.R
        if s.keeps("co count grows") if R else s.keeps("co counts reserve") if t in d["O"] else not s.keeps("co later empty set"):
            s.grow(t, add)
        d["O"] -= {t}
        [s.send(j, "settle", triple=t, R={l: dict(rep=got[l]["rep"], tag=got[l]["tags"][j]) for l in R}) for j in to]

    def flush(s, but=()):
        while s.d["due"]:
            t = s.d["due"].pop()
            s.settle(t, (s.sets(t) + [()])[0], [j for j in (s.all if s.keeps("co all holders") else s.d["M"][t]) if j not in but])

    def within(s, r):
        U, O = r["ledger"]
        return not any([len(U) != len(s.d["U"]), s.keeps("co sums") and any(a > b for a, b in zip(U, s.d["U"])), s.keeps("co triples") and bool(O - s.d["O"])])

    def hello(s, j):
        """The newest Hello of j, and whether it passes."""
        r = s.send(j, "hello", by="lead")
        for t in sorted(r["ledger"][1] - s.d["O"], key=repr) if r and s.keeps("co settles again") else ():
            sets = s.sets(t)
            for R in (sets if s.keeps("co other sets") else sets[:1]) + [()]:
                if r and t in r["ledger"][1]:
                    s.settle(t, R, [j])
                    r = s.send(j, "hello", by="lead")
        if not r:
            return None, False
        U, O = r["ledger"]
        for t in [t for t in s.d["kept"] if t not in O and t not in s.d["due"]]:
            s.d["seen"].setdefault(t, set()).add(j)
            if len(s.d["seen"][t]) >= (s.h["N"] if s.keeps("co keeps for each holder") else s.m):
                del s.d["kept"][t]
        return r, s.within(r)

    def paid(s, j, r):
        """True if the sums lie within those of a stored request that lists j, with the reserves of its triples that have left the count. These triples then add their reserves."""
        top = lambda U, O: [sum(x) for x in zip(U, *[s.charge([t[2] * s.P] * s.R, s.m, "merge") for t in O])]
        fits = [(O | {t}) - s.d["O"] for t, (U, O) in s.d["asked"].items() if j in s.d["M"][t] and len(r["ledger"][0]) == len(s.d["U"]) and all(a <= b for a, b in zip(r["ledger"][0], top(U, (O | {t}) - s.d["O"])))]
        if fits and r["ledger"][1] <= s.d["O"]:
            [s.grow(t, [t[2] * s.P] * s.R) for t in fits[-1] if s.keeps("co reserve adds once")]
            return True

    def failed(s):
        s.keeps("co other helpers") and s.bad.add(frozenset(s.last))

    def gather(s, S, want):
        good, high = {}, {}
        head = list(dict.fromkeys(list(S) + [j for j in want if j not in s.low and (s.turns.get(j, 0) < 3 or not s.keeps("co rank has a cap")) and s.keeps("co recovering first")]))
        rest = [j for j in s.all if j not in head]
        new = [x for x in combinations(rest, s.m - len(head)) if frozenset(head) | set(x) not in s.bad]
        pick = [j for j in s.last + tuple(rest) if j in rest]
        if frozenset(head) | set(list(dict.fromkeys(pick))[:s.m - len(head)]) in s.bad:
            pick = list(new[s.net.rng.integers(len(new))]) if new else [j for j in s.good if j in rest]
        order = list(dict.fromkeys(head + pick + rest))
        for j in order:
            if len(good) < s.m:
                r, ok = s.hello(j)
                r and (good if ok else high).update({j: r})
        if len(good) < s.m and s.keeps("co raises when short"):
            [good.update({j: r}) for j, r in high.items() if (j in S or len(good) < s.m) and s.paid(j, r)]
        if len(good) < s.m and not s.keeps("co stops when short"):
            good.update(high)
        return {j: good[j] for j in [j for j in order if j in good][:s.m]} if len(good) >= s.m and set(S) <= good.keys() else None

    def deal(s, hello, S, K, want=()):
        M, d = sorted(hello), s.d
        q = dict(kid=s.kid, M=M, S=list(S), K=K, n=[hello[j]["n"] for j in M], ledger=(tuple(map(max, zip(*[hello[j]["ledger"][0] for j in M]))), frozenset().union(*[hello[j]["ledger"][1] for j in M])))
        t = (H("request", q), tuple(S), K, s.m)
        need = [sum(x) for x in zip(q["ledger"][0], *[s.charge([x[2] * s.P] * s.R, s.m, "merge") for x in q["ledger"][1] | {t}])]
        if max(need) > s.limit(s.m, "merge")[0] and s.keeps("co tests room"):
            return None
        store = lambda: (d.update(U=tuple(map(max, d["U"], q["ledger"][0])), O=d["O"] | {t}), d["M"].update({t: M}), d["asked"].update({t: q["ledger"]}), d["figure"].update({t: [0] * s.R}))
        s.keeps("co stores first") and store()
        s.last = tuple(M)
        s.turns.update({j: s.turns.get(j, 0) + 1 for j in want if j in M})
        got = {j: s.send(j, "deal", by="lead", **q) for j in M}
        if s.links.stop == "deal":
            raise Crash
        store()
        if None in got.values():
            s.failed()
            s.keeps("co closes failed deal") and s.close(t)
            return None
        [s.send(i, "admit", rid=t[0], tags={j: r["tags"][i] for j, r in got.items() if j not in S}) for i in S]
        [s.send(i, "confirm", rid=t[0], tags={j: r["tags"][i] for j, r in got.items() if j != i}) for i in want if i in M and s.keeps("co sends confirm")]
        return dict(t=t, got=got)

    def open(s, S, K, want=()):
        s.wanted & set(want) & set(s.last) and s.failed()
        s.wanted = set(want)
        first = s.keeps("co settles first")
        first and s.flush()
        hello = s.gather(S, want)
        s.keeps("co holds settle") or s.flush()
        b = hello and s.deal(hello, S, K, want)
        first or s.flush()
        return b

    def meanwhile(s, S, K, t):
        """The batch of the triple t ends after the first Hello for a new request."""
        hello = {S[0]: s.hello(S[0])[0]}
        s.close(t)
        s.keeps("co holds settle") or s.flush(but=S[:1])
        hello |= {j: s.hello(j)[0] for j in [j for j in list(S) + [j for j in s.all if j not in S] if j not in hello][:s.m - 1]}
        return s.deal(hello, S, K)

    def both(s, S, other, K, away):
        """Two batches that its caller asks for at once. away names a holder that the first or the second cannot reach."""
        def at(n, f):
            s.links.cut = lambda i, name, m: i == away[n] and name == "hello"
            return f()
        if s.keeps("co one in hand"):
            return [at(0, lambda: s.open(S, K)), at(1, lambda: s.open(other, K))]
        hello = [at(0, lambda: s.gather(S, ())), at(1, lambda: s.gather(other, ()))]
        return [s.deal(hello[0], S, K), s.deal(hello[1], other, K)]

    def sign(s, b, k, msg=b"m"):
        """One place. It gives True if a signer is lost."""
        ar, (rid, S, _, m), fig = s.net.ar, b["t"], s.d["figure"]
        at = {j: r["places"][k] for j, r in b["got"].items()}
        F, total = [at[i]["cm"] for i in S], ar.add(s.ring("w", m), *[(1, x["v"]) for x in at.values()])
        pay = lambda x: fig.update({b["t"]: [a + c for a, c in zip(fig[b["t"]], x)]})
        ops = [s.send(i, "reveal", rid=rid, k=k, F=F, total=total, msg=msg) for i in S]
        false = {i for i, o, c in zip(S, ops, F) if o is not None and H("com", rid, k, i, o) != c}
        s.named |= false
        if false or None in ops:
            return pay([s.P] * s.R) or None in ops
        w = s.opened(rid, k, S, m, F, total, ops)
        ch = s.challenge(ar.mu(s.rec["pk"], msg), w)
        if not ch and not s.keeps("co forwards at peak"):
            return pay([s.P] * s.R)
        z = [s.send(i, "answer", rid=rid, k=k, ops=ops) for i in S]
        if ch:
            s.spent[:] = [a + c for a, c in zip(s.spent, ch["spec"])]
            pay([s.P] * s.R if all(x is None for x in z) else [ceil(c * FINE) for c in ch["spec"]])
            s.tried += 1
            ok = all(x is not None for x in z) and s.passes(msg, w, ch, ar.add(s.ring("p"), *[(1, x) for x in z], *[(1, x["d"]) for x in at.values() if "d" in x]))
            s.signed += bool(ok)
            if not ok and not s.keeps("co retry names nobody"):
                s.named |= set(S)
            return any(x is None for x in z)

    def close(s, t):
        kept = s.d["kept"].setdefault(t, {})
        got = {i: s.send(i, "close", by="lead", rid=t[0]) for i in t[1] if i not in kept}
        kept.update({i: r for i, r in got.items() if r and len(r["rep"]) == s.R})
        t in s.d["due"] or s.d["due"].append(t)

    def run(s, S, K, use=None, want=()):
        b, before = s.open(S, K, want), (s.signed, s.tried)
        if b:
            for k in range(K if use is None else use):
                if s.sign(b, k):
                    s.failed()
                    s.low |= {j for j in want if s.keeps("co rank is lost")}
                    if s.keeps("co closes at lost signer"):
                        break
            s.signed == before[0] and s.tried > before[1] and s.failed()
            if s.signed > before[0]:
                s.good = s.last
                s.keeps("co rank returns") and s.low.clear()
            s.keeps("co closes after use") and s.close(b["t"])
        return b

    def tidy(s):
        s.flush()
        [s.hello(j) for j in s.all]
