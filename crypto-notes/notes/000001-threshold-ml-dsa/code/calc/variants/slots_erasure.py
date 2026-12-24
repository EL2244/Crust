"""Yedoma on slots with erased keys of pads (proofs/exact-on-slots-erasure.md).

Run: python3 slots_erasure.py        (about a minute on two cores)
1. Exact distances on a small run with bundles under long-term covers and all other places under pads whose keys are erased at the send.
2. The count of views in the strong game. 3. The terms that add, for classical and for quantum queries.
"""
import sys
from itertools import combinations
from math import comb, log2
from multiprocessing import Pool
from pathlib import Path

import engine_adaptive_exact as EA

HERE, plain = Path(__file__).resolve().parent, EA.rref
add, into, num, scale = EA.add, EA.into, EA.num, EA.scale
def field(p): EA.p, EA.INV = p, [0] + [pow(x, -1, p) for x in range(1, p)]; EA.rref = lambda A, m=p: plain(A, m); EA.checks.cache_clear()
def through(zeros, at, x):
    """The polynomial with these zeros and the value 1 at the point at, read at x."""
    out = 1
    for z in zeros: out = out * (x - z) * EA.INV[(at - z) % EA.p] % EA.p
    return out


class Run(EA.Game):
    """M parties at 1..M, two slots at 0 and -1. A request names a message and O. Round 1 opens y (Top). Round 2 keeps c s in each slot (Fetch), in a bundle if O holds all.
    Round 3 opens z + Y0 (Shift), round 4 opens d - z + its reply (Mark), round 5 is Verdict on these rows, round 6 opens y + c s, with parts in two slots, from a panel
    beside a second bundle, and round 7 opens s and X = d + c s. real: the protocol. first: the first honest sender under a label shifts to values on another nonce, key and X."""
    names = ("y", "s", "z", "d", "m0", "m1", "n0", "n1")
    def __init__(g, prog, mode, plan, path):
        g.M, g.f = prog; g.mode, g.plan, g.path, g.at, g.mass = mode, plan, path, 0, 1.0
        g.all, g.slots = tuple(range(1, g.M + 1)), (0, EA.p - 1); g.sets, half = list(combinations(g.all, g.f)), g.M // 2
        anchors = [a for part in (g.all[:half], g.all[half:]) for a in combinations(part, 2)]
        g.keys = sorted({tuple(sorted(a + (x,))) for a in anchors for x in g.all if x not in a})
        g.ids, g.sub, g.seen, g.public, g.C, g.flags = {}, {}, [], [], set(), set()
        g.view = {j: (plan.get("req", {}).get(j, (0, plan.get("O", g.all))),) for j in g.all}
        g.live = {j for j in g.all if j in g.view[j][0][1]}
        g.sent, g.pads, g.covers, g.gone, g.own, g.reply, g.memo = {}, {}, {}, set(), {}, {}, {}
    def pt(g, name, s, x):
        if (name, s, x) not in g.memo:
            g.memo[name, s, x] = out = {}
            for U in g.sets: into(out, g.var(name, U), through(U, g.slots[s], x))
        return g.memo[name, s, x]
    def c(g, view): return (1 + 2 * view[0][0] + view[1]) % (EA.p - 1) + 1
    def e(g, r, view): return g.reply[r, view[:r + 1]]
    def packed(g, view): return len(view[0][1]) == g.M
    def places(g, r, view):
        """Each place under pads: its senders, and its parts as pairs of a slot and a form on points."""
        O = view[0][1]; c = g.c(view) if r > 1 else 0
        if r == 1: return [(O, [(0, lambda x: g.pt("y", 0, x))])]
        if r == 2: return [] if g.packed(view) else [(O, [(s, g.kept("m", s, c))]) for s in (0, 1)]
        if r == 3: return [(O, [(0, lambda x: add(add(g.pt("z", 0, x), g.pt("m0", 0, x)), g.e(2, view)[0]))])]
        if r == 4: return [(O, [(0, lambda x: add(add(g.pt("d", 0, x), g.pt("z", 0, x), -1), g.e(3, view)[0]))])]
        if r == 6: return [(O[:g.f + 1], [(0, lambda x: g.pt("y", 0, x)), (1, lambda x: scale(g.pt("s", 1, x), c))])]
        return [(O[-g.f - 1:], [(1, lambda x: g.pt("s", 1, x))]), (O[:g.f + 1], [(0, lambda x: add(g.pt("d", 0, x), g.pt("s", 0, x), c))])]
    def kept(g, mask, s, c): return lambda x: add(scale(g.pt("s", s, x), c), g.pt(mask + str(s), s, x), -1)
    def true(g, r, i, view):
        if r == 2: return g.kept("m", i, g.c(view))(g.slots[i])
        out = {}
        for s, form in g.places(r, view)[i][1]: into(out, form(g.slots[s]))
        return out
    def shown(g, r, i, view):
        """The value of the outside process. It has one nonce for each request, and one X for each request and reply to Top."""
        if g.mode == "real" or r in (2, 3): return g.true(r, i, view)
        y, s, X = g.var("other y", view[0]), g.var("other s"), g.var("other X", view[:2])
        if r != 4: return y if r == 1 else add(y, s, g.c(view)) if r == 6 else (s, X)[i]
        for q in (2, 3):
            if q == 3 or g.plan.get("errors", 1): X = add(add(X, g.e(q, view)[0]), g.true(q, 0, view), -1)
        return X
    def rows(g, view, s, x):
        if (view, s, x) not in g.memo:
            a = scale(add(g.kept("m", s, g.c(view))(x), g.e(2, view)[s], -1), 2 + s)
            for r, w in ((1, 1), (3, 1), (4, 2)) * (1 - s): into(a, add(g.places(r, view)[0][1][0][1](x), g.e(r, view)[0], -1), w)
            g.memo[view, s, x] = g.force(a)
        return g.memo[view, s, x]
    def false(g, view): return int(any(g.force(add(g.shown(r, i, view), g.e(r, view)[i], -1)) for r, i in ((1, 0), (2, 0), (2, 1), (3, 0), (4, 0))))
    def pad(g, a, b, lb):
        key = (min(a, b), max(a, b), lb)
        if key not in g.pads:
            g.pads[key] = any((lb[0], x) not in g.gone for x in g.C & {a, b})
            if g.pads[key]: g.see(("pad",) + key, g.var("pad", key))
        return g.var("pad", key)
    def message(g, lb, j):
        r, i, view, v = lb; O, out = view[0][1], {}
        senders, parts = (O, [(s, lambda x, s=s: scale(g.pt(("b", v), s, x), g.rows(view, s, x))) for s in (0, 1)]) if r == 5 else g.places(r, view)[i]
        for s, form in parts: into(out, form(j), through([l for l in senders if l != j], j, g.slots[s]))
        for l in senders:
            if l != j: into(out, g.pad(j, l, lb), 1 if j < l else -1)
        return out
    def shift(g, lb):
        r, i, view, v = lb
        if r != 5: return add(g.shown(r, i, view), g.true(r, i, view), -1)
        return scale(g.pt(("b", v), 0, 0), g.false(view) - sum(g.rows(view, s, g.slots[s]) for s in (0, 1))) if g.plan.get("mend", 1) else {}
    def bundle(g, r, view, j):
        out = {}
        for s in (0, 1): into(out, g.kept("mn"[r == 6], s, g.c(view))(j), through([g.slots[1 - s]], g.slots[s], j))
        for B in g.keys:
            if j in B:
                if (B, r, view) not in g.covers:
                    g.covers[B, r, view] = bool(g.C & set(B))
                    if g.C & set(B): g.see(("cover", B, r, view), g.var("cover", B, r, view))
                into(out, g.var("cover", B, r, view), through(list(g.slots) + [l for l in g.all if l not in B], B[0], j))
        return out
    def send(g, r, j):
        view = g.view[j]
        if r in (2, 6) and g.packed(view): a = g.bundle(r, view, j); g.sent.setdefault((r, "bundle", view), {})[j] = a; g.see((r, "bundle", j), a)
        for lb in [(5, 0, view, v) for v in view[0][1]] if r == 5 else [(r, i, view, None) for i, (P, _) in enumerate(g.places(r, view)) if j in P]:
            a = g.message(lb, j)
            if lb[3] == j: g.own[j] = a; continue
            if g.mode == "first" and not g.sent.get(lb): into(a, g.shift(lb))
            g.sent.setdefault(lb, {})[j] = a; g.see((r, lb[1], j, lb[3]), a)
        if g.plan.get("erase", 1): g.gone.add((r, j))
    def fall(g, j):
        old = set(g.C); g.C.add(j); g.live.discard(j); g.public.append(("corrupt", j))
        for key in g.pads:
            if j in key[:2] and not g.pads[key] and (key[2][0], j) not in g.gone: g.pads[key] = True; g.see(("pad",) + key, g.var("pad", key))
        for key in g.covers:
            if j in key[0] and not g.covers[key]: g.covers[key] = True; g.see(("cover",) + key, g.var("cover", *key))
        if j in g.own: g.see(("own", j), g.own.pop(j))
        for name in g.names + tuple(("b", v) for v in g.all):
            for U in g.sets:
                if j not in U and old <= set(U): g.see((name, U), g.var(name, U))
    def total(g, lb, senders):
        """What the adversary adds up. It plays a corrupt sender that still has the key of this round."""
        out, got = {}, g.sent.get(lb, {})
        for l in senders:
            if l != lb[3]: into(out, got[l] if l in got else g.message(lb, l) if l in g.C and (lb[0], l) not in g.gone else {})
        return out
    def run(g):
        plan = g.plan
        for r in range(1, plan.get("stop", 8)):
            acted = set()
            for act, j in plan.get(r) or [("send", j) for j in g.all]:
                if act == "fall": g.fall(j if isinstance(j, int) else j[g.public[0][-1] % len(j)])
                elif j in g.live: g.send(r, j); acted.add(j)
            g.live &= acted
            for view in sorted({g.view[j] for j in g.live}) if r < 6 else ():
                group, O = [j for j in sorted(g.live) if g.view[j] == view], view[0][1]
                if r == 5:
                    for v in group:
                        if v not in plan.get("tell", g.all): g.live.discard(v); continue
                        lb = (5, 0, view, v); ok = not g.force(add(g.total(lb, O), g.own.pop(v)))
                        if ok and not (all(l in g.C or l == v or l in g.sent.get(lb, {}) for l in O) and not g.false(view)): g.public.append(("a false pass", 0)); raise EA.Halt
                        g.public.append((5, v, int(ok))); g.view[v] += (0,)
                        if not ok: g.live.discard(v)
                    continue
                if r == 2 and g.packed(view):
                    got, sums = g.sent[2, "bundle", view], [{}, {}]
                    for l in g.all:
                        a = got[l] if l in got else g.bundle(2, view, l) if l in g.C else {}
                        for s in (0, 1): into(sums[s], a, through([x for x in g.all if x != l], l, g.slots[s]))
                else: sums = [g.total((r, i, view, None), P) for i, (P, _) in enumerate(g.places(r, view))]
                read = r == 1 and plan.get("read")      # the challenge reads the value of this reply, and else only how far it is off
                if read: sums = [num(g.force(sums[0]))]; g.public.append((1, view, sums[0].get(0, 0)))
                for j in group:
                    off = plan.get("err", {}).get(r, 0) + plan.get("split", {}).get((r, j), 0)
                    g.view[j] = new = view + (((sums[0].get(0, 0) if read else 0) + off) % EA.p,)
                    g.reply[r, new] = [add(sums[0], num(off))] + sums[1:]
        g.see("s", g.shown(7, 0, ((0, g.all), 0)))      # the view is compared together with the key, and with y and X where Top and Mark have closed
        for lb, got in sorted(g.sent.items(), key=str):
            if lb[0] in (1, 4) and set(got) - g.C and all(l in g.C or l in got for l in lb[2][0][1]): g.see(("end", lb[0]), g.shown(*((1, 0), (7, 1))[lb[0] == 4], lb[2]))


def views(job): field(job[3]); EA.Game = Run; return EA.views(job[:3])[0]
S = lambda *js: [("send", j) for j in js]
F = lambda j: [("fall", j)]
A, B, D = ((4, 1), 7), ((5, 1), 7), ((6, 2), 11)
GOOD = [(A, "the first sender is corrupted at the end", {7: S(1, 2, 3, 4) + F(1)}),
        (A, "the victim is read off Top", {"read": 1, "stop": 5, 4: S(1, 2, 3, 4) + F((1, 2, 3, 4))}),
        (A, "the first sender of Top is corrupted after its send", {1: S(2) + F(2) + S(1, 3, 4)}),
        (A, "Top closes by a corruption", {1: S(1, 2, 4) + F(3)}),
        (A, "a party on another request is corrupted after its send", {"req": {4: (1, (1, 2, 3, 4))}, 1: S(4, 1, 2, 3) + F(4), "read": 1, "stop": 5}),
        (A, "a party on another request is corrupted before its send", {"req": {4: (1, (1, 2, 3, 4))}, 1: S(1, 2, 3) + F(4)}),
        (A, "the bundle closes by a corruption while one party lags", {2: S(1, 2) + F(3), "read": 1, "stop": 5}),
        (A, "a sender of the bundle is corrupted after it", {2: S(1, 2, 3) + F(1) + S(4)}),
        (A, "a false Fetch, the first sender of Mark is corrupted", {"err": {2: 3}, 4: S(1) + F(1) + S(2, 3, 4), "tell": (2,)}),
        (A, "a split Fetch, the odd party is corrupted after Shift", {"split": {(2, 4): 1}, 3: S(4, 1, 2, 3) + F(4), "read": 1, "stop": 5}),
        (A, "a false Shift, a target is corrupted before its test", {"err": {3: 2}, 5: S(1, 2, 3, 4) + F(2), "tell": ()}),
        (A, "the first sender of Verdict is corrupted after its send", {5: S(1) + F(1) + S(2, 3, 4)}),
        (A, "Verdict closes by the corruption of a target that has not sent", {5: S(1, 2, 3) + F(4)}),
        (A, "the release closes by a corruption, beside the second bundle", {6: S(1, 3, 4) + F(2)}),
        (A, "three of four online, the first sender of Mark is corrupted", {"O": (1, 2, 3), 4: S(1) + F(1) + S(2, 3)}),
        (A, "two sets O on two messages, a party in both is corrupted after its send", {"O": (1, 2, 3), "req": {4: (1, (2, 3, 4)), 3: (1, (2, 3, 4))}, 1: S(1, 2, 3, 4) + F(2), "stop": 5}),
        (B, "a first sender is corrupted after the release", {6: S(1, 2, 3, 4, 5) + F(1)}),
        (D, "the first sender of Top, then one that holds back", {1: S(1) + F(1) + S(2, 3, 4, 5) + F(6), "read": 1, "stop": 5}),
        (D, "the bundle closes by two corruptions, and a false Fetch goes on to Mark", {2: S(1, 2, 3) + F(4) + F(1) + S(5, 6), "err": {2: 5}, "read": 1, "stop": 5}),
        (D, "two first senders of Mark, one after the other", {4: S(6) + F(6) + S(1) + F(1) + S(2, 3, 4, 5), "read": 1, "stop": 5})]
BAD = [(A, "no erasure, the first sender is corrupted", {"erase": 0, "stop": 5, 4: S(1, 2, 3, 4) + F(1)}),
       (A, "no shift at Verdict", {"mend": 0, "tell": (1,)}),
       (A, "the value at Mark ignores the error of Fetch", {"errors": 0, "err": {2: 3}, "stop": 5}),
       (A, "two of four are corrupted", {7: S(1, 2, 3, 4) + F(1) + F(2)})]

if __name__ == "__main__":
    done = []
    def say(good, text): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    print("1. Distance from the real view, with real tests, both games cut at a false pass")
    with Pool(2) as pool:
        got = iter(pool.imap(views, [(size, mode, plan, p) for (size, p), _, plan in GOOD + BAD for mode in ("real", "first")]))
        for k, ((size, p), text, _) in enumerate(GOOD + BAD):
            X, Y = next(got), next(got); field(p); d, exact = EA.distance(X, Y)
            if k < len(GOOD): say(d < 1e-9 and exact, f"M, f = {size}, {text}: {d:.3f} over {len(X)} classes of views")
            else: say(d > 0.01, f"control, {text}: {'' if exact else 'at least '}{d:.3f}")

    print("\n2. The strong game: an answer that was not given, log2 of the chance over L")
    G, W = 523776, 1024
    part, none = 1536 * log2(16 * (G + W)) + 200 * log2(W) - 25600 - 1536 * log2(W), log2(31) - 25600
    say(part < -3629 and none < -25595, f"on the request that closes {part:.1f}; on up to 31 other requests {none:.1f}; their sum lies under -3600")

    print("\n3. Terms that add, log2, for one fresh run: 2^128 calls, 2^64 batches, 2^73 tests")
    q, P = 8380417, 1021
    link, key, core = q ** -9.0 + P ** -20.0 + (q + 1) * 2.0 ** (43 - 256), 2.0 ** -128, 2.0 ** -123.6
    src = (HERE / "falls_quantum_terms.py").read_text().split('print("1. Controls')[0]
    for a, b in (("log2(comb(N, f))\n    lk = luck([QT.CALL[\"Yedoma\"], QT.TREE]", "log2(comb(N, f) + COV)\n    lk = luck([CALL, QT.TREE]"),):
        assert src.count(a) == 1; src = src.replace(a, b)
    QT = {"__name__": "terms", "__file__": str(HERE / "falls_quantum_terms.py")}; exec(src, QT)
    QT.update(COV=0, CALL=QT["QT"].CALL["Yedoma"]); row = lambda M, f, D: [QT["up"](QT["erasure"](M, f, 128, D, x, y)) for x, y in ((0, 0), (0, 1), (1, 0))]
    say(row(25, 8, 64) == ["-45.9", "-53.2", "-40.3"], "with no covers the quantum count returns its row for 8 of 25: %s" % row(25, 8, 64))
    print("classical | quantum at depth 2^64: plain, both ciphertexts in the inputs of keys, priced | the same at depth 2^40")
    for M, f, keys, call, kmin in ((13, 4, 13 * 102, -251, q ** 11), (25, 8, 11792, -251, q ** 11), (25, 8, 11792, -248.9, q ** 11), (25, 8, 11792, -251, 2.0 ** 159.9)):
        tests, nct = 2.0 ** 73 * (2.0 ** -256 + 1 / kmin), 2 * M * (M - 1)
        total = 3 * 2.0 ** -256 + 2.0 ** (128 + call) + tests + 2.0 ** 64 * link + 7 * key + nct * (2.0 ** -174.8 + 2.0 ** -249 + 2.0 ** -256) + 1.07 * (core + tests)
        QT.update(COV=keys, CALL=call)
        print(f"{f} of {M}, a call at 2^{call}, a test at 2^%.1f: %.2f" % (-log2(kmin), log2(total)) + ("" if kmin < q ** 11 else " | %s | %s" % (", ".join(row(M, f, 64)), ", ".join(row(M, f, 40)))))
    print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
