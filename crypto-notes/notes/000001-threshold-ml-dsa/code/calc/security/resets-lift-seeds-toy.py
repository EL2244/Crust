"""Two steps of proofs/resets-lift-seeds.md on toys: readings of a name, and sums that close beside copies, seals and falls.

Run: python3 resets-lift-seeds-toy.py        (a few minutes)
Part 1 lists all graphs of conflicts that unlike copies of seeds can make, and counts the readings of a name: the largest sets with no
conflict that f falls can leave. Part 2 is an exact count on the tiny engine of variants/engine_adaptive_exact.py, with processes that are
copied, seals under tags of the guards, a sealed list, a fresh place and falls. real: the protocol. late: sums are shifted when they close.
Tags and seals are ideal: a sealed message shows once each other guard has sent this round on this view or has fallen. Tests are ideal too.
"""
import importlib.util
import os
import sys
from collections import defaultdict
from itertools import combinations
from multiprocessing import Pool

import numba  # the engine below needs it
import numpy as np

spec = importlib.util.spec_from_file_location("exact", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "variants", "engine_adaptive_exact.py"))
ex = sys.modules["exact"] = importlib.util.module_from_spec(spec); spec.loader.exec_module(ex)
add, num, scale, p = ex.add, ex.num, ex.scale, ex.p


# Part 1.
def partitions(xs):
    if not xs: yield []; return
    for rest in partitions(xs[1:]):
        yield [[xs[0]]] + rest
        for i in range(len(rest)): yield rest[:i] + [[xs[0]] + rest[i]] + rest[i + 1:]


def readings(n, holders, least, multipartite=True):
    """n listed parties; each seed has one of these sets of holders; survivors number least or more. Gives the largest count of readings."""
    bit = {e: 1 << i for i, e in enumerate(combinations(range(n), 2))}
    reach = np.zeros(1 << len(bit), bool); reach[0] = True
    for W in holders:
        options = {sum(bit[min(a, b), max(a, b)] for A, B in combinations(P, 2) for a in A for b in B) for P in partitions(list(W))}
        if not multipartite: options = {bit[e] for e in combinations(W, 2)}
        old = np.flatnonzero(reach)
        for h in options: reach[old | h] = True
    g = np.flatnonzero(reach); free = {}
    for Y in range(1 << n):
        if bin(Y).count("1") >= least: free[Y] = g & sum(b for (x, y), b in bit.items() if Y >> x & 1 and Y >> y & 1) == 0
    count = np.zeros(len(g), np.int64)
    for Y, ok in free.items():
        for v in range(n):
            if not Y >> v & 1: ok = ok & ~free[Y | 1 << v]
        count += ok
    return int(count.max())


def played(N, f, c):
    """c holders have fallen. A seed takes any values at the others if its maker and its next holder, by the rule of the specification, have both fallen."""
    best = 0
    for C in combinations(range(N), c):
        stand, loose = [j for j in range(N) if j not in C], []
        for U in combinations(range(N), f):
            out = [j for j in range(N) if j not in U]; s = sum(U)
            if out[s % len(out)] in C and out[(s + 1) % len(out)] in C: loose.append(tuple(stand.index(j) for j in out if j not in C))
        best = max(best, readings(len(stand), loose, N - f))
    return best


# Part 2.
class Game(ex.Game):
    def guards(g, r): return g.plan.get("guards", g.all) if r < g.prog.top else g.all
    def sealed(g, r, part): return (r, part) in g.plan.get("seal", ()) and part != "fresh"
    def out(g, l): return l in g.C and l not in g.safe                       # its pads and tags are known
    def parts(g, r): return ("main", "list", "fresh") if r == 1 and g.prog.top > 1 else ("main",)
    def who(g, r, part): return (2,) if part == "list" else g.senders(r)
    def mask(g, view):
        name = ("fresh", view if g.plan.get("fresh", 1) else None)
        if name not in g.extra:
            g.extra.append(name)
            for U in g.sets:
                if not g.C <= set(U): g.see((name, U), g.var(name, U))
        return name
    def pad(g, a, b, label):
        key = (min(a, b), max(a, b), label)
        if key not in g.set:
            g.set[key] = {}
            if g.known(a, b): g.see(("pad",) + key, g.var("pad", key)); g.told.add(key)
        return add(g.var("pad", key), g.set[key]) if g.set[key] else g.var("pad", key)
    def known(g, a, b): return g.out(a) or g.out(b) or a in g.C and b in g.C
    def content(g, r, part, j, view, v):
        if part == "list":                                                  # a value known to party 2, under a mask that it knows
            own = lambda name: {g.ids.setdefault((name, U), len(g.ids) + 1): 1 for U in g.sets if 2 not in U}
            return add(scale(own("y"), 1 + view[0]), own("m"), -1)
        if part == "main": return g.message(r, j, view, v)
        a = scale(add(g.mul(g.wire("y", j), g.prog.W(g, j, view)), g.wire(g.mask(view), j), -1), ex.weights(g.senders(r))[j])
        for l in g.senders(r):
            if l != j: ex.into(a, g.pad(j, l, ("fresh", view)), 1 if j < l else -1)
        return a
    def opens(g, r, view, j): return g.out(j) or all(l == j or g.out(l) or l in g.tags[r, view] for l in g.guards(r))

    def settle(g, fell=None, fresh=None):
        """Opens seals and closes places, in the order of rounds. A shift goes into a seal that opens, a message that leaves, or a pad of the party that falls."""
        for (r, part, view, v), box in sorted(g.box.items(), key=lambda x: x[0][0]):
            new = [j for j in sorted(box) if j not in g.shown[r, part, view, v] and (not g.sealed(r, part) or g.opens(r, view, j))]
            g.shown[r, part, view, v] |= set(new); got, d, h = g.shown[r, part, view, v], {}, None
            up = [j for j in got if j not in g.C]
            if part == "main" and (r, view, v) not in g.closed and up and all(g.out(j) or j in got for j in g.senders(r)):
                g.closed.add((r, view, v)); g.note(r, view, v)
                if v is None and r in g.prog.marked and any(x[0] == r and x[1] != view and x[2] is None for x in g.closed): g.flags.add("a designated place closes twice")
                if g.mode == "late":
                    d, h = g.shift(r, view, v), max([j for j in new if j not in g.C] or up); g.carry[r, view, v] = (h, d)
                    if h not in new: g.move((r, view, v), h, fell, d)
            for j in new:
                if j == h: box[j] = add(box[j], d)
                if g.sealed(r, part) or (r, part, view, v, j) == fresh: g.see((r, part, view, v, j), box[j])
    def send(g, r, j, view):
        kind = g.prog.rounds[r][0]
        if j in g.guards(r): g.tags[r, view].add(j)
        for part in g.parts(r):
            if j not in g.who(r, part): continue
            for v in g.all if kind == "verdict" else (None,):
                box = g.box.setdefault((r, part, view, v), {})
                if v == j or j in box: continue
                box[j] = g.content(r, part, j, view, v); g.settle(fresh=(r, part, view, v, j))
        g.settle()
    def fall(g, j):
        g.C.add(j); g.public.append(("fall", j))
        if j in g.plan.get("erased", ()): g.safe.add(j)
        for lab, (h, d) in list(g.carry.items()):
            up = [l for l in g.shown[lab[0], "main", lab[1], lab[2]] if l not in g.C]
            if h == j and j not in g.safe and up: g.move(lab, max(up), j, d); g.carry[lab] = (max(up), d)
        g.settle(fell=j)
        for key in list(g.set):
            if key not in g.told and g.known(*key[:2]): g.told.add(key); g.see(("pad",) + key, add(g.var("pad", key), g.set[key]))
        for name in g.prog.names(g) + ["m"] + g.extra:
            for U in g.sets:
                if j not in U and g.C - {j} <= set(U): g.see((name, U), g.var(name, U))
        g.prog.shows(g, j)
    def call(g, view):
        g.settled = m = view[g.prog.top]
        if any(m not in g.began[j] for j in g.plan.get("S", g.all) if j not in g.C): g.flags.add("called on a message that is not signed")
    def total(g, r, view):
        out = {}
        for l in g.senders(r): out = add(out, g.message(r, l, view) if g.out(l) else g.box[r, "main", view, None][l])
        return out
    def falls(g, *at):
        for x in g.plan.get("fall", ()):
            if x[:3] == at: g.fall(x[3])

    def lane(g, lane, procs, start):
        """Runs these processes from this round on. Lane 0 is the first run, and lane 1 holds the copies, which resume after it."""
        plan, saved = g.plan, None
        for r in range(start, len(g.prog.rounds)):
            kind = g.prog.rounds[r][0]
            if lane == 0 and plan["copy"][0] == r: saved = {j: procs[j] for j in plan["copy"][1] if j in procs}
            if kind == "request":
                for j in procs: m = plan.get("M", {}).get(lane, 0); g.began[j].add(m); procs[j] += (m,)
                continue
            g.falls(lane, r, "before")
            procs = {j: x for j, x in procs.items() if j not in g.C and (lane, r, j) not in plan.get("hold", ())}
            for j in sorted(procs): g.send(r, j, procs[j])
            g.falls(lane, r, "after")
            procs = {j: x for j, x in procs.items() if j not in g.C}
            if kind in ("release", "key"): continue
            for view in sorted(set(procs.values())):
                group = [j for j in sorted(procs) if procs[j] == view]
                if kind == "verdict":
                    for v in group:
                        ok = all(g.out(l) or l == v or l in g.box[r, "main", view, v] for l in g.all) and g.prog.true(g, r, view)
                        g.public.append((r, lane, v, int(ok))); procs[v] += ("pass",)
                        if not ok: del procs[v]
                    continue
                e = 0
                if (r, view, None) in g.closed: e = g.force(g.total(r, view)); g.public.append((r, view, e))
                else: e = plan.get("blind", {}).get(r, 0)
                for j in group:
                    x = (e + plan.get("err", {}).get((lane, r), 0)) % p; procs[j] = view + (x,)
                    if not g.prog.takes(r, x) or r == 1 and j == 2 and g.sealed(1, "list") and g.prog.top > 1 and not g.opens(r, view, j): del procs[j]
        return saved
    def run(g):
        g.box, g.shown, g.tags, g.began, g.extra, g.safe, g.told = {}, defaultdict(set), defaultdict(set), defaultdict(set), [], set(), set()
        saved = g.lane(0, dict.fromkeys(g.all, ()), 0)
        if saved: g.lane(1, saved, g.plan["copy"][0])
        g.falls(2, 0, "end")


def views(job):
    prog, mode, plan = job; path, out, flags = [], defaultdict(float), defaultdict(float)
    while True:
        g = Game(prog, mode, plan, path); g.run()
        forms = [g.norm(a) for _, a in g.seen]; col = {x: i for i, x in enumerate(sorted({x for a in forms for x in a if x}))}
        A, b = np.zeros((len(forms), len(col) + 1), np.int64), np.zeros(len(forms), np.int64)
        for i, a in enumerate(forms):
            for x, c in a.items():
                if x: A[i, col[x]] = c
                else: b[i] = c
        K = ex.checks(A.tobytes(), A.shape)
        out[(tuple(g.public), tuple(t for t, _ in g.seen)), K.tobytes(), (K @ b % p).tobytes()] += g.mass
        for x in g.flags: flags[x] += g.mass
        del path[g.at:]
        while path and path[-1][0] == path[-1][1] - 1: path.pop()
        if not path: return dict(out), dict(flags)
        path[-1][0] += 1


Nonce, Linear = ex.Nonce, ex.Linear
end = lambda *js: [(2, 0, "end", j) for j in js]
BATCH = {"seal": {(1, "main"), (1, "list")}, "copy": (0, (2, 3, 4)), "err": {(1, 0): 1}, "blind": {1: 1}}
RUN = {"seal": {(1, "main"), (1, "list")}, "copy": (3, (2, 3, 4)), "M": {1: 1}}
TOP = RUN | {"seal": RUN["seal"] | {(4, "main")}, "senders": {4: (2, 3)}, "S": (2, 3)}
FIVE = {"seal": {(1, "main")}, "senders": {1: (2, 3, 4)}, "S": (2, 3, 4), "copy": (0, (2, 3, 4, 5)), "M": {1: 1}}
GOOD = [(Nonce, "three copies on a false reply in the batch, nobody falls", BATCH),
        (Nonce, "the same, a hit sender falls at the end", BATCH | {"fall": end(3)}),
        (Nonce, "the same, the owner of the list falls at the end", BATCH | {"fall": end(2)}),
        (Nonce, "the same, a hit sender falls before the copies resume", BATCH | {"fall": [(1, 0, "before", 4)]}),
        (Nonce, "two guards, the hit one falls", BATCH | {"guards": (1, 2), "fall": [(0, 4, "after", 2)]}),
        (Nonce, "the seals open by the fall of a guard that held back", BATCH | {"hold": [(0, 1, 4)], "fall": [(0, 1, "after", 4)]}),
        (Nonce, "copies after the pass on another message, one falls", RUN | {"fall": end(4)}),
        (Nonce, "copies on a false Top, one falls after its test", RUN | {"M": {}, "err": {(1, 4): 1}, "fall": [(1, 6, "before", 3)]}),
        (Nonce, "Top from two under a seal of all, one of them falls", TOP | {"fall": end(3)}),
        (Nonce, "the sealed Top opens by a fall", TOP | {"hold": [(0, 4, 4)], "fall": [(0, 4, "after", 4)]}),
        (Linear, "four copies, Top from three under a seal, two fall", FIVE | {"fall": [(0, 1, "after", 4)] + end(3)}),
        (Linear, "the sealed Top opens by two falls", FIVE | {"hold": [(0, 1, 4), (0, 1, 5)], "fall": [(0, 1, "after", 4), (0, 1, "after", 5)]})]
LINK = [(Nonce, "the good guard falls at the end, batch", BATCH | {"fall": end(1), "erased": (1,)}),
        (Nonce, "the good guard falls before the copies resume, batch", BATCH | {"fall": [(1, 0, "before", 1)], "erased": (1,)}),
        (Nonce, "the same in a run, on another message", TOP | {"fall": [(1, 4, "before", 1)], "erased": (1,)}),
        (Linear, "the good guard falls, then a hit one", FIVE | {"fall": end(1, 3), "erased": (1,)}),
        (Linear, "two good guards fall", FIVE | {"copy": (0, (2, 3, 4)), "fall": [(1, 1, "before", 5)] + end(1), "erased": (1, 5)}),
        (Linear, "two good guards fall, and only one has erased", FIVE | {"copy": (0, (2, 3, 4)), "fall": [(1, 1, "before", 5)] + end(1), "erased": (1,)})]
BAD = [(Nonce, "the good guard falls at the end", BATCH | {"fall": end(1)}, None),
       (Nonce, "no seal on the small panel", BATCH | {"seal": {(1, "list")}}, None),
       (Nonce, "no seal on the list", BATCH | {"seal": {(1, "main")}, "fall": end(3)}, None),
       (Nonce, "the mask of the fresh place does not read the view", BATCH | {"fresh": 0}, None),
       (Nonce, "Top from two with no seal", TOP | {"seal": RUN["seal"]}, "a designated place closes twice"),
       (Nonce, "the good guard falls before the copies resume", RUN | {"fall": [(1, 4, "before", 1)]}, "released on another request"),
       (Linear, "both good guards fall with their keys", FIVE | {"copy": (0, (2, 3, 4)), "fall": end(1, 5)}, "a designated place closes twice")]

if __name__ == "__main__":
    done = []
    def say(good, text): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    print("Readings of a name among M preparers, u of them with no salt: the largest count over all conflicts, and the bound")
    for M, f, u in [(3, 1, 0), (4, 1, 0), (5, 2, 0), (6, 2, 0), (7, 2, 0), (7, 3, 0), (5, 2, 1), (7, 3, 1), (7, 3, 2), (8, 3, 1), (9, 4, 2)]:
        got, bound = readings(M - u, list(combinations(range(M - u), M - f - u)), M - f), (M - f - u) // (M - 2 * f)
        say(got == bound, f"M = {M}, f = {f}, u = {u}: {got}; bound {bound}")
    got = readings(6, list(combinations(range(6), 3)), 4, False)
    say(got > 3, f"control, conflicts on single pairs, M = 7, f = 3, u = 1: {got}")
    for N, f, c in [(7, 3, 2), (9, 4, 2), (9, 4, 3)]:
        got = played(N, f, c); say(1 < got <= f - c + 1, f"maker and next holder fallen, N = {N}, f = {f}, {c} falls so far: {got} readings")
    with Pool(6) as pool:
        jobs = [(P(), m, x) for P, _, x in GOOD + LINK for m in ("real", "late")] + [(P(), m, x) for P, _, x, flag in BAD for m in ("real", "late")[bool(flag):]]
        got = iter(pool.imap(views, jobs))
        for title, rows in (("Sums shifted when they close, beside a guard that is good and never falls: distance from the real game", GOOD), ("The same, where the good guard falls after it has erased the keys of its pads and tags", LINK)):
            print(title)
            for P, text, _ in rows:
                (X, _), (Y, flags) = next(got), next(got); d, exact = ex.distance(X, Y)
                say(d < 1e-9 and exact and not flags, f"{P.N} parties, {text}: {d:.3f} over {len(X)} classes of views")
        print("Controls")
        for P, text, _, flag in BAD:
            if flag: m = next(got)[1].get(flag, 0); say(m > 0.1, f"{text}: {flag} with chance {m:.2f}")
            else: d, exact = ex.distance(next(got)[0], next(got)[0]); say(d > 0.01, f"{text}: distance {'' if exact else 'at least '}{d:.3f}")
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
