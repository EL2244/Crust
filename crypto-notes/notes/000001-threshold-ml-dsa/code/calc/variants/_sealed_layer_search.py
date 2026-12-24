"""Random schedules for sealed_layer_inputs.py: copies at any round, other lists, changed ciphertexts, false sums, End, and copies inside phases. Copies may follow the chain."""
import collections

from _sealed_layer_world import *


def other(n, ek, a, b):
    def change(r, inner):
        ct, ss = n.encaps(ek(b), n.show(n.rng.bytes(32)))
        p = r.P.get(a)
        if p and p.corrupt and r.h[a] in p.runs:
            p.runs[r.h[a]]["made"][b] = (ct, ss)      # the cheater goes on under the new ciphertext
        inner[a] = inner[a] | dict(cts=inner[a]["cts"] | {b: n.show(ct)})
    return change


def schedule(n, first, hit, ek, steps, count):
    rng, live, phases, sent = n.rng, [first], [], {}
    at = lambda r, j: (r.round, j, r.th if r.round > 2 else None)
    for _ in range(steps):
        r, u = live[rng.integers(len(live))] if rng.random() < 0.6 else first, rng.random()
        side = r is not first
        for j, m in r.m.items():
            if m:
                sent.setdefault(at(r, j), m)
        if u < 0.22 and len(live) < 10:
            live.append(c := r.fork(*hit))
            phases += [(c, Q | dict(m=dict(Q["m"]))) for x, Q in phases if x is r]
        elif r.round > 6 and r.t["kind"] == "batch":
            mine = [Q for x, Q in phases if x is r]
            if mine and rng.random() < 0.7:
                Q = mine[rng.integers(len(mine))]
                Q["m"] = {j: Q["m"].get(j) or sent.get((Q["ph"], Q["path"], j)) for j in r.t["W"]}
                shift = 5 * int(rng.integers(3)) * (Q["kind"] == "pads")
                if any(not m or "z" in m for m in Q["m"].values()) or not r.go(Q, shift):
                    continue
                Q["path"] += (shift,)
                count["replies in phases at copies"] += side
            else:
                Q = r.begin(int(rng.integers(K)), (b"A", b"B")[rng.integers(2)], ("echoes", "pads")[rng.integers(2)]) | dict(path=())
                phases.append((r, Q))
            for j, m in Q["m"].items():
                if m:
                    sent.setdefault((Q["ph"], Q["path"], j), m)
        elif u < 0.30 and r.t["kind"] == "batch" and r.round >= 2 and (side or rng.random() < 0.2):
            r.end()
            count["End"] += 1
        elif r.round <= 6:
            r.m = r.m | {j: sent[at(r, j)] for j in taggers(r.t, r.all, r.round) if not r.m.get(j) and at(r, j) in sent}
            pairs = [(a, b) for a in r.all for b in (r.m.get(a) or {}).get("cts", {}) if b in r.P and not r.P[b].corrupt and (side or r.P[a].corrupt)]
            change = other(n, ek, *pairs[rng.integers(len(pairs))]) if pairs and rng.random() < 0.5 else None
            count["changed ciphertexts"] += bool(change)
            r.step(shift=5 * int(u > (0.8 if side else 0.97)), other=side and 0.5 < u < 0.7, change=change)
    return live


def batch(n, count, form, N, T, f, e, W=None):
    """True if the key shows."""
    g = Group(n, "K", N=N, T=T, f=f, C=range(1, f + 1), form=form)
    g.keygen(), g.approve(b"A"), g.approve(b"B")
    live = schedule(n, g.batch(0, W=W), list(range(f + 1, f + 1 + e)) + [j for j in g.p if W and j not in W], None, 70, count)
    count["ready"] += live[0].round > 6
    return n.spans(g.key())


def split(n, count, live, dh):
    """True if a key or a share shows, or a party holds two shares under one identifier."""
    got = {(p.name, n.stored[x["name"]], x["s"], x["pk"]) for r in live for p in r.P.values() if not p.corrupt for x in [p.store["shares"].get(dh)] if x}
    count["stored"] += bool(got)
    return len({x[:2] for x in got}) < len(got) or any(n.spans(s) or n.spans(pk) for _, _, s, pk in got)


def make(n, count, form, N, f, e):
    g = Group(n, "K", N=N, T=N, f=f, C=range(1, f + 1), form=form)
    return split(n, count, schedule(n, g.keygen(0), range(f + 1, f + 1 + e), lambda j: g.d["eks"][j - 1], 45, count), g.dh)


def move(n, count, form, good):
    g, to = Group(n, "K", form=form), Group(n, "L", form=form)
    g.keygen()
    live = schedule(n, g.move(to, 0), {2, 3, NEW + 2, NEW + 3} - {good}, lambda j: to.d["eks"][j - NEW - 1] if j > NEW else g.d["eks"][j - 1], 45, count)
    return split(n, count, live, to.dh) or n.spans(g.key())


def wide(n, count, form):
    """Batches with the clock, restarts, other stores under live processes, repeated bytes, old lists of nonces and two keys on one description. True if a claim breaks inside its budget."""
    rng, g = n.rng, Group(n, "K", form=form)
    pick = lambda xs: xs[rng.integers(len(xs))]
    g.keygen()
    A = g.stores()
    g.restart(g.empty), g.keygen()
    B = g.stores()
    g.restart(A)
    recs, procs, pool, lists, live, phases, sent = [A[2]["shares"][g.dh], B[2]["shares"][g.dh]], {i: [g.p[i]] for i in (2, 3)}, {2: [], 3: []}, [], [], [], {}
    at = lambda r, j: (r.round, j, r.rid if r.round == 2 else r.th)
    some = lambda: (2, 3) if rng.random() < 0.15 else (pick((2, 3)),)
    for _ in range(110):
        u = rng.random()
        if u < 0.05 or not live:
            old = pick(lists) if lists and rng.random() < 0.5 else None
            rec = old[0] if old else pick(recs)
            home, who = A if rec is recs[0] else B, some() if old else (2, 3)
            P, used = {j: pick(procs[j]) for j in who} | {1: Host(n, ("K", 1), copy.deepcopy(home[1]), True)}, {}
            for j in who:
                if not old:
                    P[j].store = copy.deepcopy(home[j])
                used[j] = old[2][j] if old else pick(pool[j]) if pool[j] and rng.random() < 0.2 else n.show(rng.bytes(64))
                pool[j].append(used[j])
                P[j].supply = [used[j]]
            r = Run(n, g.task() | dict(name=rec["name"], kh=tr(rec["pk"])), P, nonces=old and old[1])
            r.all, r.rec, r.side = [1, 2, 3], rec, bool(old)
            if old:
                r.m = {j: r.m.get(j) or dict(nonce=old[1][j], cts={}) for j in r.all}
                count["old nonces"] += any(j in r.h and r.m[j]["nonce"] == old[1][j] for j in who)
            elif all(r.m.values()):
                lists.append((rec, {j: m["nonce"] for j, m in r.m.items()}, used))
            live.append(r)
        elif u < 0.085:
            wait(n, pick((2, 3, 6, 12, 31, 45)))
        elif u < 0.11:
            procs[j := pick((2, 3))].append(Host(n, ("K", j), copy.deepcopy(pick((A, B))[j])))
        elif u < 0.16:
            r, j = pick(live), pick((2, 3))
            if j in r.P:
                r.P[j].store = copy.deepcopy(pick((A, B))[j])
        elif u < 0.26 and len(live) < 16:
            r = pick(live)
            live.append(c := r.fork(*some()))
            c.side = True
            phases += [(c, Q | dict(m=dict(Q["m"]))) for y, Q in phases if y is r]
        else:
            main = [y for y in live if not y.side]
            r = main[-1] if main and rng.random() < 0.55 else pick(live)
            if r.round > 6:
                mine = [Q for y, Q in phases if y is r]
                if mine and rng.random() < 0.7:
                    Q = pick(mine)
                    Q["m"] = {j: Q["m"].get(j) or sent.get((Q["ph"], Q["path"], j)) for j in r.t["W"]}
                    shift = 5 * int(rng.integers(3)) * (Q["kind"] == "pads")
                    if any(not m or "z" in m for m in Q["m"].values()) or not r.go(Q, shift):
                        continue
                    Q["path"] += (shift,)
                else:
                    msg = pick((b"A", b"B"))
                    g.approve(msg, r.P, tr((pick(recs) if rng.random() < 0.2 else r.rec)["pk"]))
                    Q = r.begin(int(rng.integers(K)), msg, pick(("echoes", "pads"))) | dict(path=())
                    phases.append((r, Q))
                for j, m in Q["m"].items():
                    if m:
                        sent.setdefault((Q["ph"], Q["path"], j), m)
            elif rng.random() < (0.3 if r.side else 0.02) and r.round >= 2:
                r.end()
            else:
                if r.round > 1:
                    r.m = r.m | {j: sent[at(r, j)] for j in r.all if not r.m.get(j) and at(r, j) in sent}
                v = rng.random()
                r.step(shift=5 * int(v > (0.7 if r.side else 0.98)), other=r.side and 0.5 < v <= 0.7)
            for j, m in r.m.items():
                if m and r.round > 1:
                    sent.setdefault(at(r, j), m)
    J = Judge(n)
    shown, cov, clock = [n.spans(y["pk"]) for y in recs], [J.covered(y["name"]) for y in recs], J.clocked(g, SET["period"] + SET["life"])
    hit = any(J.apart([s for s in steps if s["who"] == ("K", j)]) for y in recs for steps in J.sessions(y["name"]) for j in (2, 3))
    count["a key shows"] += any(shown)
    count["covered with a hit"] += all(cov) and hit
    forged = any(c and J.forged(g, y["name"], m) and any(signs(n, y["pk"], m, Q["W"]) for _, Q in phases) for y, c in zip(recs, cov) for m in (b"A", b"B"))
    return any(s and c for s, c in zip(shown, cov)) or all(cov) and n.spans(recs[0]["pk"] - recs[1]["pk"]) or clock and (any(shown) or not all(cov)) or forged


def searches(check, each=20):
    for text, run, inside, outside in (("batches", batch, ((3, 3, 1, 1), (5, 5, 2, 2), (4, 3, 1, 1, (1, 2, 3))), (3, 3, 1, 2)), ("key generations", make, ((3, 1, 1), (5, 2, 2)), (3, 1, 2)), ("resharings", move, ((3,), (NEW + 3,)), (None,))):
        for cases, wanted in ((inside, False), ((outside,), True)):
            count = collections.Counter()
            out = [run(View(i), count, form, *c) for form in ("sealed", "nodes", "th") for c in cases for i in range(each * (1 + 2 * wanted))]
            check("random %s, %s: broken in %d of %d (%s)" % (text, "control with no good party" if wanted else "one good party", sum(out), len(out), ", ".join("%s %d" % x for x in sorted(count.items()))), any(out) == wanted)
    for drop in ((), ("share kept",)):
        count = collections.Counter()
        out = [wide(View(i, drop), count, form) for form in (("sealed",) if drop else ("sealed", "nodes", "th")) for i in range(5 * each)]
        check("random batches with clock and stores%s: broken inside the budget in %d of %d (%s)" % (", control with the share read again" * bool(drop), sum(out), len(out), ", ".join("%s %d" % x for x in sorted(count.items()))), any(out) == bool(drop))
