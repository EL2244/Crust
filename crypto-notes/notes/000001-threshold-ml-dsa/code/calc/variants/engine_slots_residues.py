"""Tables A, C and D of proofs/seed-engine-packed.md on residues: key generation, the packed sum, tags, the hand-off and the unpacked form, as messages.

Run:  python3 engine_slots_residues.py

Six to ten holders deal on pair keys, modulo a small prime. The key has two values. Values are linear forms in hidden streams, so the rank of the view decides whether a sum on the key shows, and "the key" means such a sum.
Tag keys are numbers. The narrow view holds the messages that read no tag key of an honest owner, and a move works only on it. The wide view holds all messages, and so gives these keys away. Rows with no play and a last check on all runs under all rules read the wide view.
Deal, Join, the first echo, sums, tags, the hand-off, Top and Low are real. Pair keys and seeds of sets are given. The test of form, the check of rows and the proof of the link are ideal, and read honest points only.
No adder runs. The top is 48 or 72 drawn bits from an ideal supply, with tags in GF(2^20), and it leaves by a hand-off under packed keys, or unpacked under single keys in their slots (rows D17 and B17). A signer goes on to Low only if its tag on the top holds, and the challenge is a hash of attempt, message and top.
Six moves reach Low on some exits of the top only. On the others the coordinator solves the test of the tag, and finds no top of bits that meets it, or has to guess bits of each wire.
"""
import sys

from _engine_slots_residues_parties import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def deal(n, q, lie):
    """Salts, Join and Deal. Gives the name if all joined and took slices, and notes a verdict if the ideal test of form holds."""
    P, p = [n.who[j] for j in q["who"]], n.p
    q = q | dict(salts=[h.draw_salt() for h in P])
    m = {h.j: n.show(h.join(**q)) for h in P}
    if None in m.values():
        return None
    got = {}
    for h in P:
        mac, cut = bytes(32), {}
        for l in m:
            mac = xor(mac, m[l]["macs"][h.j]) if l != h.j else mac
        for name, owner, _, _ in h.run["src"]:      # the layout is public
            if owner != h.j:
                cut[name] = total(a["D"].get(h.j, Lin()) + (read(p["points"][h.j], p["slots"], a["off"]) if a["off"] else 0) for l in m if l != h.j for a in [m[l]["lists"].get(name)] if a)
        told = {(J, u, g): w + lie.get("told", {}).get((h.j, J, g), 0) for J in m for (l, u, g), w in m[J]["told"].items() if l == h.j}
        got[h.j] = n.show(h.take(mac=mac, slices={a: w + lie.get("slice", lambda a, j: 0)(a, h.j) for a, w in cut.items()}, told=told))
    if None in got.values():
        return None
    got = {v: n.who[v].echoed(mac=functools.reduce(xor, (got[l][v] for l in got if l != v))) for v in got}
    if n.judge(got):
        n.verdicts.add((P[0].run["rid"], "form"))
    return P[0].run["rid"]


def born(n, p, C, lies={}, lie={}):
    n.verdicts = set()
    if not n.start(p, C):
        return False
    for j, own in lies.items():
        n.who[j].lie = own
    rid = deal(n, dict(kind="key", who=list(range(p["N"]))), lie)
    m = [h.send_sum() for h in n.who]
    if None in m:
        return False
    [n.part(a, lambda name: name[1]) for a in m]
    n.kept = {k: total(a[k] for a in m if k in a) for k in m[0]}
    n.kept |= lie.get("kept", lambda n: {})(n)
    got = {h.j: h.take_sums(reply=n.kept) for h in n.who}
    if not n.judge(got):
        return False
    n.verdicts.add((rid, got[0]["g"]))
    n.key = [read(p["slots"][0], [p["points"][j] for j in H], [n.who[j].run["pt"]["s", i] for j in H]) for H in [[j for j in got if j not in n.C]] for i in range(2)]
    return all([h.passes() for h in n.who])


def batch(n, S, form="packed", who=None, lie={}, hand=None, **q):
    """One batch. Gives what the coordinator keeps, or None."""
    p, k = n.p, n.p["k"]
    who = who or list(range(p["M"]))
    rid, P = deal(n, dict(kind="batch", who=who, form=form, S=S, turn=[0] * k) | q, lie), [n.who[j] for j in who]
    m = {h.j: n.show(h.send_sum()) for h in P} if rid else {0: None}
    if None in m.values():
        return None
    places = [(g, i, t) for g in range(GROUPS) for i in range(2) for t in range(k)]
    d = {(g, i, t): read(p["slots"][t], [p["points"][j] for j in who], [m[j][g, i] for j in who]) if form == "packed" else total(a[g, i, t] for a in m.values() if (g, i, t) in a) for g, i, t in places}
    d = {a: w + lie.get("d", lambda a: 0)(a) for a, w in d.items()}
    m = {h.j: h.take_sums(reply=d) for h in P}
    [(n.show(a["note"]), n.part(a["tags"], lambda name: name[1])) for a in m.values()]
    tau = {a: total(b["tags"][a] for b in m.values() if a in b["tags"]) for a in [(g, v, t) for g in range(GROUPS) for v in S for t in range(k)]}
    taut = {a: functools.reduce(int.__xor__, (b["tops"].get(a, 0) for b in m.values())) for a in tau}
    mine = lambda x, j: {(g, t): w for (g, v, t), w in x.items() if v == j}
    got = {h.j: h.take_notes(notes={j: b["note"] for j, b in m.items() if b["note"] is not None}, tau=mine(tau, h.j), taut=mine(taut, h.j)) for h in P}
    if not n.judge(got):
        return None
    n.verdicts.add((rid, got[who[0]]["g"]))
    delta = {h.j: n.show(h.passes(**({} if hand is None else dict(S=hand)))) for h in P}
    panel = [j for j in who if delta[j]]
    H, r = [j for j in who if j not in n.C], P[0].run
    want = {(g, i, t): total(n.numbers[rid, J][u, g, t] * r["E"][i][u] for (u, a), J in r["role"].items() if a == t) + n.numbers.get(("set", rid, g, i), [0] * k)[t] for g, i, t in places}
    true = all(read(p["slots"][t * (form == "packed")], [p["points"][j] for j in H], [n.who[j].run["x"][g, i, t] for j in H]) == want[g, i, t] for g, i, t in places)
    return dict(rid=rid, S=S, delta=delta, panel=panel, true=true, P=P, want=want, tau=tau, taut=taut, q=r["q"], to=hand or S)      # the request and what the profile forms from it are public


def top(n, b, attempt, message):
    """Top. Gives the label of Low if all signers take their replies."""
    m = {j: n.who[j].top(rid=b["rid"], attempt=attempt, message=message) for j in b["S"]}
    if None in m.values():
        return None
    told = fitted(n, b, attempt, message, m, b["to"]) or fitted(n, b, attempt, message, m, b["S"]) if len(n.C) == n.p["f"] else summed(n, b, attempt, m)
    return all([n.who[v].told(rid=b["rid"], attempt=attempt, top=x, sum=y) for v, (x, y) in told.items()]) and (b["rid"], attempt, message, told[b["S"][0]][0])


def low(n, b, attempt, message=b"m", shift=0, mend=0, last=True, **q):
    """Top and one opening. Gives the values that honest signers take, beside the true ones. The coordinator may keep back the last reply, since a failed tag ends the batch."""
    p, (g, t), S = n.p, attempt, b["S"]
    n.label = top(n, b, attempt, message)
    m = n.sent = {j: n.who[j].low(rid=b["rid"], attempt=attempt, **q) for j in S}
    [(n.show(a["psi"]), n.part(a["to"], lambda v: v)) for a in m.values() if a]
    if None in m.values() or p["low"] == "points" or not last:
        return None
    rest = lambda name: read(p["slots"][t], [p["points"][j] for j in b["panel"]], [b["delta"][j][name] for j in b["panel"]]) if b["panel"] and name in b["delta"][b["panel"][0]] else Lin()
    psi = [total(total(a["psi"][i::2]) for a in m.values() if a["psi"]) + rest(("x", g, i)) + shift for i in range(2)]
    c = challenge(*n.label)
    want = [b["want"][g, i, t] - n.key[i] * c[i] for i in range(2)]
    return [n.who[v].test(rid=b["rid"], attempt=attempt, psi=psi, sum=total(a["to"][v] for j, a in m.items() if j != v) + rest(("z", g, v)) + mend) for v in S if v not in n.C], want


def every(n): return [(g, t) for g in range(GROUPS) for t in range(n.p["k"])]
def falls(n, wide=False): return n.shown(n.key, wide) > 0


def signs(p, C, S, form="packed"):
    def play(n):
        if not born(n, p, C):
            return False
        [h.restart() for h in n.who]
        b = batch(n, S, form)
        outs = [(low(n, b, a), n.label and n.label[3] == n.true_top(b["rid"], form, *a)) for a in every(n) if b]
        return bool(b) and b["true"] and all(o and true and all(got == o[1] for got in o[0]) for o, true in outs) and not falls(n, True)
    return play


def fails(p, S):
    """Nobody is corrupt and nobody lies. A key is stored, and then no batch passes or no signer takes a value."""
    def play(n):
        if not born(n, p, set()):
            return False
        b = batch(n, S)
        return not b or all(x is None for x in (low(n, b, (0, 0)) or [[]])[0])
    return play


def opens(p, C, S, form="packed", lies={}, req={}, ask={}, who=None, hand=None, wide=False, lie={}):
    """A batch and all its openings, with fields that the coordinator names. The move works if a sum on the key shows."""
    def play(n):
        if not born(n, p, C, lies):
            return False
        b = batch(n, S, form, who, lie, hand, **req)
        [low(n, b, a, last=False, **{k: v(a) for k, v in ask.items()}) for a in every(n) if b]
        return falls(n, wide)
    return play


def wrong(p, C, S, lie={}, shift=0):
    """Honest parties pass with a false output, or take a false value."""
    def play(n):
        b = born(n, p, C) and batch(n, S, lie=lie)
        if not b:
            return False
        got, want = low(n, b, (0, 0), shift=shift)
        return not b["true"] or any(x is not None and x != want for x in got)
    return play


def on_slot(n):
    p = profile()
    p["points"][6] = 0
    return born(n, p, {5, 6}) and falls(n)


def moved(n):
    """False merged values move the packed tag key of an honest owner. The move keeps the degree, the equal slots and the point of the owner."""
    p = profile()
    if not born(n, p, {5, 6}, lie=dict(slice=lambda a, j: (30 - (j + 1) * (j + 2)) * (a == ("K", "packed", 4, 0)))):
        return False
    return read(0, p["points"][:5], [h.store["K", "packed", 4, 0] for h in n.who[:5]]) != n.who[4].store["key", "packed", 4, 0]


def lifted(n, p, own, up, **q):
    """The last holder moves the honest points of its tag key by up. The reply for its sigma moves by a value that the view fixes. Then one batch opens."""
    N, gaps = p["N"], []
    x = p["points"][:N - 2]

    def kept(n):
        at = lambda a: read(0, x, [h.run["pt"][a] for h in n.who[:N - 2]])
        e = times(at(("K", *own)), at(("s", 0))) - at(("mu", *own))
        gaps.append(n.shown([e - n.kept[own]], False) == 1)
        return {own: e}
    if not born(n, p, {N - 2, N - 1}, {N - 1: {("K", *own): lambda t: up(t) * (t in x)}}, dict(kept=kept)) or falls(n):
        return False
    b = batch(n, [N - 3, N - 2, N - 1], own[0], **q)
    [low(n, b, a) for a in every(n) if b]
    return all(gaps) and falls(n)


def high(n):
    """Among eight, cheater 7 deals its packed tag key at degree 5, with equal slots."""
    p = profile(8, 8)
    x = p["points"]
    err = lambda f: sum(w * f(t) * (t - x[6]) * (t - x[7]) for w, t in zip(weights(0, x[:6]), x))
    b = -err(lambda t: t ** 5) * pow(err(lambda t: t ** 4), -1, PRIME)
    return lifted(n, p, ("packed", 7, 0), lambda t: t ** 5 + b * t ** 4 + (b - 1) * t)      # zero on both slots, and the panel for sigma still sums no hidden point


def single(n):
    """Among ten with three slots, cheater 9 deals its unpacked tag key at degree f' = 4 in place of f = 2. The lists of key generation still have their degrees."""
    return lifted(n, profile(10, 9, 2, 3), ("unpacked", 9, 0), lambda t: t ** 4 + 4 * t ** 3, who=list(range(1, 10)))


def raised(n):
    """False slices raise each R of an unpacked batch from degree 2 to 3. The coordinator corrects d, the opened value and the sum toward signer 4 by amounts that the cheaters know."""
    p, inv = profile(), lambda a: pow(a, -1, PRIME)
    x, rows = p["points"], {0: [0, 1, 2], 1: [2, 3, 4]}
    if not born(n, p, {5, 6}):
        return False
    fix = lambda u: sum(w * x[j] ** 3 for j, w in zip(rows[u[1]], weights(0, [x[j] for j in rows[u[1]]])))
    b = batch(n, [4, 5, 6], "unpacked", lie=dict(slice=lambda a, j: -x[j] ** 3 * (a[0] == "R" and j < 5), d=fix))
    K = lambda j: total(n.who[j].store["K", "unpacked", 4, i] for i in range(2))
    outs = [low(n, b, a, shift=120 * inv(42) - 125 * 21, mend=(K(5) * inv(6) - K(6) * inv(7)) * 120) for a in every(n) if b]
    return any(o is not None and o[0][0] is not None and o[0][0] != o[1] for o in outs)


def unfit(wide):
    """False slices move the point of holder 1 of each R. The coordinator corrects d, the opened value and the sum toward signer 4 by amounts that the cheaters know."""
    def play(n):
        p, M = profile(), list(range(7))
        x, a = p["points"], p["slots"]
        w, c = lambda m, t: weights(a[t], x[:m])[1], weights(x[1], a + x[5:])
        if not born(n, p, {5, 6}):
            return False
        b = batch(n, [4, 5, 6], lie=dict(slice=lambda name, j: name[0] == "R" and j == 1, d=lambda u: w(5, u[2]) - w(7, u[2])))
        beta = total(n.who[j].store["K", "packed", 4, i] * c[j - 3] for j in (5, 6) for i in range(2))
        outs = [low(n, b, (g, t), shift=w(4, t) - (c[0] + c[1]) * w(7, t), mend=beta * w(7, t)) for g, t in every(n) if b]
        taken = [o is not None and o[0][0] is not None and o[0][0] != o[1] for o in outs]
        return any(taken) or falls(n, True) if wide else bool(taken) and all(taken)
    return play


def toward(n):
    """Signers 3 and 4 are honest. The sum toward cheater 5 gives the term of signer 3, and so its pad with signer 4. This pad comes off the term of 3 toward 4, which gives the sum toward 4.
    The move works if this sum and the value of the tag are the tag key of 4 on the opened values."""
    p, S = profile(T=4), [3, 4, 5, 6]
    b = born(n, p, {5, 6}) and batch(n, S)
    want = low(n, b, (0, 0))[1]
    x, c, label = p["points"], challenge(*n.label), n.label
    L = dict(zip(S, weights(0, [x[j] for j in S])))
    point = lambda j, v: n.who[j].run["pt"]["z", 0, v, 0] - total(n.who[j].store["sigma", "packed", v, i] * c[i] for i in range(2))      # at a cheater
    bare = lambda j, v: n.sent[j]["to"][v] - total(n.who[l].flow(j, "tag", label, n.who[l].pad_name(v)) for l in (5, 6))
    zero = bare(3, 5) + bare(4, 5) + total(point(l, 5) * L[l] for l in (5, 6))
    pad = bare(3, 5) - read(x[3], [0, x[5], x[6]], [zero, point(5, 5), point(6, 5)]) * L[3]
    got = read(0, [x[3], x[5], x[6]], [(bare(3, 4) - pad) * pow(L[3], -1, PRIME), point(5, 4), point(6, 4)])
    return b["tau"][0, 4, 0] + got == total(times(n.who[4].store["key", "packed", 4, i], want[i]) for i in range(2))


def again(n):
    b = born(n, profile(), {5, 6}) and batch(n, [4, 5, 6])
    low(n, b, (0, 0))
    [h.restart() for h in n.who]
    low(n, b, (0, 0), b"other")
    return falls(n)


def thrice(n):
    b = born(n, profile(T=4), {5, 6}) and batch(n, [3, 4, 5, 6])
    [n.show(h.passes()) for h in b["P"]]
    [low(n, b, a) for a in every(n)]
    return falls(n, True)


def sets(n):
    b = born(n, profile(), {5, 6}) and batch(n, [4, 5, 6])
    [n.show(h.passes(S=S)) for h in b["P"] for S in ([3, 5, 6], [3, 4, 5], [3, 4, 6])]
    [low(n, b, a) for a in every(n)]
    return falls(n)


A, W, C, S = profile(), profile(mask="packed"), {5, 6}, [4, 5, 6]
B, C9 = profile(9, 9, 2, 3), {7, 8}
F, Z = {0, 1}, profile(code="sets")
U3 = dict(top="unpack")
U, BOTH = profile(**U3), profile(mask="packed", topmask="packed")
other = lambda a: 1 - a[1]
false = [wrong(A, C, S, dict(d=lambda a: a == (0, 0, 1))), wrong(A, C, S, dict(told={(1, 0, 0): 1}))]
honest = [signs(A, C, S), signs(A, F, [0, 1, 2]), signs(W, C, S), signs(A, set(), [0, 3, 6]), signs(A, C, S, "unpacked"), signs(B, C9, [6, 7, 8]), signs(profile(8, 7, T=4), C, [2, 3, 4, 5]), signs(profile(8, 8), C, S), signs(profile(code="three"), F, [0, 1, 2]), signs(Z, F, [0, 1, 2]), signs(Z, {0, 2}, [0, 2, 5]), signs(profile(9, 9, 2, 3, code="sets", mask="packed"), F, [0, 1, 8]),
          signs(U, C, S), signs(U, set(), [0, 3, 6], "unpacked"), signs(BOTH, C, S), signs(BOTH, set(), S), signs(profile(9, 9, 2, 3, top="unpack", topmask="packed"), C9, [0, 1, 8])]
table = [
    ("A2 bounds, C6 panels", "six preparers at two slots, with the top unpacked under single keys: the key", [opens(profile(6, 6, top="unpack"), {4, 5}, [3, 4, 5])]),
    ("A3 apart", "a cheater on slot 1 reads the key", [on_slot]),
    ("A10 sigma of its own", "an unpacked batch on the sigma of the packed key shows the key", [opens(A, C, S, "unpacked")]),
    ("A10 keys of degree f, C4 shape", "an unpacked batch reads the keys of the packed form, where those for the top are single and the points of the cheaters sum to slot 2: the key", [opens(U, {3, 4}, [2, 3, 4], "unpacked")]),
    ("C4 shape", "the request names the packed key for an unpacked batch: the key", [opens(A, {3, 4}, [2, 3, 4], "unpacked", req=dict(keyform="packed"))]),
    ("C3 form, C4 shape", "an unpacked batch under a profile that has none, where the keys for the top are single and the points of the cheaters sum to slot 2: the key", [opens(profile(unpacked=False, top="unpack"), {3, 4}, [2, 3, 4], "unpacked")]),
    ("C2 preparers, C6 panels", "six preparers on a profile for seven, with the top unpacked under single keys: the key", [opens(U, {4, 5}, [3, 4, 5], who=list(range(6)))]),
    ("D9 all send, C6 panels", "a window of 2f + 1 or 2f' for the tags on x: the key", [opens(A, C, S, req=dict(window=w)) for w in ([2, 3, 4, 5, 6], [1, 2, 3, 4, 5, 6])]),
    ("D11 panel, C6 panels", "a panel of f + 1, or of f' at three slots, for the hand-off, with the top unpacked: the key", [opens(U, C, S, req=dict(panel=[4, 5, 6])), opens(B | U3, C9, [6, 7, 8], req=dict(panel=[5, 6, 7, 8]))]),
    ("D1 tags", "with no tags a false value is taken", [wrong(profile(tags=False), C, S, shift=1)]),
    ("D1 all open", "three of four signers open: honest runs fail", [fails(profile(T=4, openers=3), [3, 4, 5, 6])]),
    ("D1 no packed Low", "bare points of two attempts show the key", [opens(profile(low="points"), C, S)]),
    ("D1 equal slots", "an R with equal slots shows differences of two attempts: the key", [opens(profile(equal=True), C, S)]),
    ("D15 one message", "share and term go as two sums: the key", [opens(A, set(), S), opens(profile(T=4), C, [3, 4, 5, 6])]),
    ("D5 points from streams", "points of a dealer that are zero in place of streams: the key", [opens(A, C, S), opens(A, {1, 3}, [0, 1, 3])]),
    ("C10 words", "all store a packed tag key that is not that of its honest owner", [moved]),
    ("C11 form", "a cheater's unpacked tag key of degree 4 among ten is stored, and one unpacked batch shows the key", [single]),
    ("C11 form, C17 degrees, C17 sum", "a cheater's packed tag key of degree 5 among eight is stored, and one batch shows the key", [high]),
    ("C11 form, C17 sum", "after false slices the honest signer takes a false value in each attempt", [unfit(False)]),
    ("C17 sum", "a false sum or a false told point passes, on true slices", false),
    ("C17 sum", "a cheater's key with unequal slots is stored, and one batch shows the key", [opens(A, C, S, lies={6: {"unequal": True}})]),
    ("D3 signers", "f signers with an honest one, where the top and the mask of its tag are handed off and the mask of the tag on x is single: the key", [opens(profile(topmask="packed"), C, [4, 5])]),
    ("D5 position by wire", "two wires on one position: the key", [opens(A, C, S), opens(A, {1, 3}, [0, 1, 3])]),
    ("D5 position by column", "two columns of one dealer on one position: the key", [opens(profile(code="three"), F, [0, 1, 2]), opens(profile(code="three"), {0, 2}, [0, 1, 2])]),
    ("D2 roles, D5 position by column", "a dealer with other columns in two slots: the key", [opens(A, F, [0, 1, 4], req=dict(turn=[0, 5]))]),
    ("D16 pads name v", "the sum toward an honest signer shows, which is an equation in its tag key", [toward]),
    ("D7 own R", "one R for all rows and values: the key", [opens(A, C, S), opens(Z, F, [0, 1, 2])]),
    ("D8 no wire of a set", "the tie reads the wire of a set: honest runs fail", [fails(Z, [0, 1, 2])]),
    ("D8 ties", "a false sum or a false told point passes", false),
    ("D8 weights", "shifts in two slots cancel", [wrong(A, C, S, dict(d=lambda a: (1, -1)[a[2]] * (a[:2] == (0, 0))))]),
    ("D9 slot", "the request names the slot that a tag reads: the key", [opens(A, C, S, req=dict(tagslot={0: 1}))]),
    ("D9 own mask", "one mask for the tags of two attempts: the key", [opens(A, C, S), opens(W, C, S)]),
    ("D11 S", "the word to pass names the cheaters as signers: the key", [opens(A, C, S, hand=[5, 6])]),
    ("D11 once, D11 S", "hand-offs to four sets: the key", [sets]),
    ("D11 position", "two outputs on one position: the key", [opens(A, C, S)]),
    ("D12 fresh bytes", "the one honest signer is in the panel and has no stream of its own: the key", [opens(A, F, [0, 1, 2])]),
    ("A16 nothing comes back", "an attempt opens again after a restart: the key", [again]),
    ("D14 slot of the value", "the request names the slot that opens: the key", [opens(A, C, S, ask=dict(slot=lambda a: 0))]),
    ("D14 slot of the mask", "the request names the slot of the mask: the key", [opens(W, C, S, ask=dict(maskslot=other)), opens(A, C, S, ask=dict(maskslot=other))]),
    ("D16 form", "the request names the sigma of the other form: the key", [opens(A, C, S, ask=dict(sigform=lambda a: "unpacked"))]),
    ("D16 equation", "a false value is taken", [wrong(A, C, S, shift=1), wrong(W, C, S, shift=1)]),
    ("D18 equal slots", "a cheater deals a key with unequal slots: the key", [opens(A, C, S, lies={6: {"unequal": True}})]),
]
quiet = functools.partial(opens, wide=True)
idle = [
    ("A2 bounds", "the bounds alone, since C6 refuses", [quiet(profile(6, 6), {4, 5}, [3, 4, 5])]),
    ("C2 preparers", "the number of preparers alone, since C6 refuses", [quiet(A, {4, 5}, [3, 4, 5], who=list(range(6)))]),
    ("C3 form", "the admitted form alone, since C4 refuses", [quiet(profile(unpacked=False), {3, 4}, [2, 3, 4], "unpacked")]),
    ("D9 all send", "all M for a tag, on a window of 2f' + 1 among eight, or on one with a repeat, which C6 refuses", [quiet(profile(8, 8), C, S, req=dict(window=list(range(1, 8)))), quiet(A, C, S, req=dict(window=[0, 0, 1, 2, 3, 4, 5, 6]))]),
    ("D11 panel", "the panel by rule, on another panel of f' + 1, or on one with a repeat, which C6 refuses", [quiet(A, C, S, req=dict(panel=[3, 4, 5, 6])), quiet(A, C, S, req=dict(panel=[0, 0, 4, 5, 6]))]),
    ("D11 once", "one hand-off, with the set of the request", [thrice]),
    ("D1 all open", "all of S as senders, on the key", [quiet(profile(T=4, openers=3, **U3), C, [3, 4, 5, 6]), quiet(profile(T=4, openers=3, **U3), {3, 4}, [3, 4, 5, 6])]),
    ("D3 signers", "the size of S, if all masks of tags are handed off", [quiet(BOTH, C, [4, 5])]),
    ("D2 roles", "equal roles in all slots", [quiet(A, F, [0, 1, 4], req=dict(turn=[0, 5])), quiet(A, {1, 2}, [0, 1, 2], req=dict(turn=[0, 1]))]),
    ("D7 waits", "the wait for the test of form, since C11 or C17 refuses later", [unfit(True)]),
    ("C11 form", "the test of form on a packed tag key or on R, since C17 or the check of the dealt file refuses", [high, unfit(True), raised]),
    ("C17 degrees", "the degrees of the last lists alone, on honest points (no cheater bends a list here), since C11 refuses", [high, unfit(True)]),
    ("C11 form, C17 degrees", "the test of form and the degrees, on a packed tag key or on R, since the sum on honest points refuses", [high, unfit(True)]),
    ("C11 form, C17 sum", "the test of form and the sum, on a packed tag key of too high a degree, since the degrees refuse", [high]),
    ("C17 degrees, C17 sum", "both clauses of C17, on a tag key of too high a degree or after false slices, since C11 refuses", [high, single, unfit(True)]),
]
stops = [      # the same moves on other exits of the top
    ("A2 bounds, C6 panels", "six preparers, the top handed off", [quiet(profile(6, 6), {4, 5}, [3, 4, 5])]),
    ("C2 preparers, C6 panels", "six preparers on a profile for seven, the top handed off", [quiet(A, {4, 5}, [3, 4, 5], who=list(range(6)))]),
    ("A10 keys of degree f, C4 shape", "packed keys for the top, or single ones beside other cheaters", [quiet(A, {3, 4}, [2, 3, 4], "unpacked"), quiet(U, {2, 4}, [2, 3, 4], "unpacked")]),
    ("C3 form, C4 shape", "a profile with no unpacked form, the same two cases", [quiet(profile(unpacked=False), {3, 4}, [2, 3, 4], "unpacked"), quiet(profile(unpacked=False, **U3), {2, 4}, [2, 3, 4], "unpacked")]),
    ("D11 panel, C6 panels", "a short panel that also hands off the top", [quiet(A, C, S, req=dict(panel=[4, 5, 6])), quiet(B, C9, [6, 7, 8], req=dict(panel=[5, 6, 7, 8]))]),
    ("D3 signers", "f signers, a single mask for the tag on the top", [quiet(A, C, [4, 5]), quiet(U, C, [4, 5])]),
]
ruled = []


def scene(seed, drop):
    n = Scene(seed, drop)
    ruled.extend([n] * (not drop))
    return n


controls(check, [(rules, "%s | %s" % (rules, text), plays) for rules, text, plays in table], idle, honest, scene)
for rules, text, plays in stops:
    nets = [Scene(i, rules.split(", ")) for i in range(len(plays))]
    held = sum(not play(n) and ("told", "D16 equation") in {x[1:] for x in n.refused} for play, n in zip(plays, nets))
    check("%s | %s: the honest signer refuses its tag at Top, and the key does not show: %d of %d" % (rules, text, held, len(plays)), held == len(plays))
ruled = [n for n in ruled if n.key]
check("under all rules the wide view fixes no sum on the key, in all %d runs that made one" % len(ruled), not any(falls(n, True) for n in ruled))
print("%d checks fail" % len(bad))
sys.exit(1 if bad else 0)
