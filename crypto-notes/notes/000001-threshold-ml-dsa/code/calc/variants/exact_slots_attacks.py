"""Attacks on Yedoma on slots (proofs/exact-on-slots.md, section 4 and Table 6), each under all rules and with the rules of its row dropped.

Run: python3 exact_slots_attacks.py        (about two minutes)
Runs are on real points, as in exact_slots_toy.py. Key generation, batches and the keys for covers are dealt, a close changes states and erases no wire, and the covers of a run go over its online set.
Party 1 is corrupt, and the moves read only its memory, messages and replies. Plays read true values to pick attempts and messages, in place of many more runs, and to judge what showed.
The last play is also given some true replies, in place of a guess, and counts the residues of this guess.
"""
import sys

from _exact_slots_group import *

done = []
def say(name, good, text):
    done.append(bool(good)); print("ok  " if good else "FAIL", name + ":", text, flush=True)
released = lambda out: [o for j, o in out.items() if j > 1 and not isinstance(o, str)]
FEW = dict(T=3, flat=False, packed=False, approve=False, late=False, spread=False)
class Pool:
    def __init__(s, *a, slot=None, **prof): s.g, s.atts, s.gates, s.slot = Slots(*a, **prof), [], [], slot
    def take(s, why=None, fit=lambda a: True):
        while True:
            if not s.atts: a, b = s.g.batch(24, 24, slot=s.slot); s.atts, s.gates = a, s.gates + b
            a = s.atts.pop(); m = s.g.find(a, why) if why else b"any %d" % len(s.atts)
            if m and fit(a): return a, s.gates.pop(), m
def both(name, rule, tries, attack, text):
    kept, lost = (sum(attack(d) for _ in range(tries)) for d in ((), (rule,)))
    say(name, kept == 0 and lost > 0, f"{text}: {kept} of {tries} under all rules, {lost} without")
def change(prefix, f): return lambda told, log: told.update({k: f(k, e) for k, e in told.items() if k[0] == prefix})
zeros = change("mark", lambda k, e: 0 * e)
refused = lambda out: any(abs(o.z).max() >= G1 - BETA for o in released(out))
def eliminate(M, m):
    """Solves the system whose last column is the right side, modulo a prime. None if it has no single solution."""
    M, n = M % m, M.shape[1] - 1
    for i in range(n):
        r = np.nonzero(M[i:, i])[0]
        if not len(r): return None
        M[[i, i + r[0]]] = M[[i + r[0], i]]; M[i] = M[i] * pow(int(M[i, i]), -1, m) % m
        x = M[:, i].copy(); x[i] = 0; M = (M - x[:, None] * M[i]) % m
    return None if M[n:].any() else M[:n, n]

pool = Pool(4, 1, 2, 1); g = pool.g
def other(drop):
    a, gate, m = pool.take("z"); t = g.true[a]
    return refused(g.run([a], [gate], m, drop=drop, slots={(t.K, "Kzeta"): 1 - g.true[t.K].sb, (a, "Fzeta"): 1 - t.sb})[0])
both("the slot of a carried wire", "slot of a wire", 8, other, "masks of test slots that are read in the other slot release a z that the standard refuses")
def pairs(drop):
    a, gate, m = pool.take("z"); d = lambda n: np.where(np.arange(n) == n - 1, 0, 500 - 1000 * (np.arange(n) % 2))
    return refused(g.run([a], [gate], m, drop=drop, move=change("shift", lambda k, e: e if k[1] == "w" else (e + d(len(e))) % p))[0])
both("weights by slot", "weights by slot", 8, pairs, "shifts of +500 and -500 in two slots cancel and release a refused z")

def top_coefficient(pl, O, known, over=None):
    """Nine runs up to Fetch. At empty test slots the top coefficient of the bundle is linear in s2. The cheater strips the covers in 'known', whose zeros lie at the other parties of 'over'."""
    def attack(drop):
        h, rows = pl.g, [[] for _ in range(6)]; a0 = h.keys.slots(3); inv = lambda x: pow(int(x) % p, -1, p)
        lead = lambda b: sum(int(np.prod([j - t for t in a0 + tuple(l for l in over or O if l not in b)], dtype=object)) * inv(np.prod([j - l for l in O if l != j])) for j in O if j in b) % p
        for _ in range(9):
            a, gate, m = pl.take(); mine = h.snapshot(1); out, log = h.run([a], [gate], m, O=O, drop=drop, move=zeros, rounds=4 + h.prof.approve)
            last = log.get("sent", [{}])[-1]
            if len(last) < len(O): return False
            T = sum(x.bundles[N_] * inv(np.prod([j - l for l in O if l != j])) for j, x in last.items()) % p
            for b in known if "covers" not in drop else (): T = (T - lead(b) * values(N_, len(T), None, h.keys.covers[b], b, "cover", 4, log["party"][1].log["g", 4])) % p
            c = mine[a].c = log["party"][1].mem[a].c; e = times(c, mine["key"].p2, p).reshape(2, 24, 64); Mc = times(c, np.eye(256, dtype=np.int64), p).T
            lam = [inv((a0[s] - a0[1 - s]) * (1 - a0[s])**2) for s in (0, 1)]
            for lane in range(5, 13):
                be = [lam[s] * (mine[a].wb.v[2 * lane + s] - np.eye(64, dtype=np.int64)[0]) % p for s in (0, 1)]
                for x in range(24): rows[x // 4].append(np.r_[(be[0] + be[1]) @ Mc[x % 4 * 64:x % 4 * 64 + 64] % p, (be[0] @ e[0, x] + be[1] @ e[1, x] - T[24 * lane + x]) % p])
        got = [eliminate(np.array(r), p) for r in rows]
        return all(x is not None and (centre(x, p) == s).all() for x, s in zip(got, h.s2))
    return attack
own = lambda h: [b for b in h.keys.covers if 1 in b]
both("covers", "covers", 1, top_coefficient(pool, g.all, own(g)), "nine runs up to Fetch give all of s2")
thin = Pool(4, 1, 2, 7); del thin.g.keys.covers[2, 3, 4]
say("  control", top_coefficient(thin, g.all, own(thin.g))(()), "the same move works once the honest holders lack the key of the one cover that the cheater does not hold, which row C2 refuses and this toy does not test")
five = Pool(5, 1, 2, 2, T=4, flat=True, approve=False, late=False); inside = lambda O: [b for b in five.g.keys.covers if set(b) <= set(O) and 1 in b]
both("packing only among all preparers", "packing among all", 1, top_coefficient(five, (1, 2, 3, 4), inside((1, 2, 3, 4))), "four of five pack under covers over these four, the cheater and the absent holder meet each anchor, and nine runs give all of s2")
say("  control", not top_coefficient(five, (1, 2, 3, 5), inside((1, 2, 3, 5)))(("packing among all",)), "the same move fails on an online set that holds an honest anchor")

def left(party, slot):
    """The public factor of each entry of a_j and b_j of part K, and of the last mask, in the value that Open shows modulo p."""
    L = party.log["P"]; plan = [b for b, _ in L.coins]; size = [len(x[2]) if x[0] == "a" else x[4] for x in L.left[slot]]; at, c = np.arange(sum(size) + 1), None
    for i, (b, z) in enumerate(L.coins):
        x = np.concatenate(basis(W_, b, z.tobytes()))[at // int(np.prod(plan[i + 1:], dtype=int)) % b]; c = x if c is None else W_.mul(c, x)
    A_, B_, at = np.zeros((17, 24, DEG), np.int64), None, 0
    for x, n in zip(L.left[slot], size):
        if x[0] == "a": A_[x[2], x[4]] = W_.mul(c[at:at + n], x[3])
        else: B_ = W_.mul(np.repeat(x[3], n, 0), np.tile(c[at:at + n], (17, 1))).reshape(17, n, DEG)
        at += n
    return A_, B_, c[-1:]
def places(A_, B_, aim):
    aim = (aim[0] - A_[:, 0].sum(0) - B_[:, 0].sum(0)) % p; D = (A_[:, :, None] - A_[:, :1, None] + B_[:, None] - B_[:, None, :1]).reshape(17, -1, DEG) % p
    key = lambda v: v % p @ p**np.arange(6); _, i, j = np.intersect1d(key(D[0][:, :6]), key(aim[:6] - D[1][:, :6]), return_indices=True)
    return list(zip(i, j))
few = Pool(4, 1, 2, 3, slot=(0, 1), **FEW); h = few.g; near = lambda a: h.true[h.true[a].K].slots.place; some = lambda a: (near(a) > 0).sum() in (1, 2)
def bare(drop):
    a, gate, m = few.take("sign", some); out, log = h.run([a], [gate], m, O=(1, 2, 3), drop=drop)
    return bool(released(out)) and [tuple(near(a)[:2])] == places(*left(log["party"][1], 1)[:2], log["open", "P", 1])
both("an x0 for each slot", "x0 for each slot", 2, bare, "Open in the slot of K gives the near places of K in a released attempt, where these are one or two")
def opens(drop):
    a, gate, m = few.take("sign", some); old = {1: h.snapshot(1)}; old[1]["approved"].add(m)
    one = h.run([a], [gate], m, O=(1, 2, 3), S=(1, 3), approve=False, who=(1, 2), drop=drop, mem=old, move=zeros, openers=(1, 2))[1]
    out, two = h.run([a], [gate], m, O=(1, 3, 4), drop=drop, openers=(1, 3))
    (A1, B1, u1), (A2, B2, u2) = left(one["party"][1], 1), left(two["party"][1], 1)
    mix = lambda x, y: W_.sub(W_.mul(x.reshape(-1, DEG), u2), W_.mul(y.reshape(-1, DEG), u1)).reshape(x.shape)
    return bool(released(out)) and [tuple(near(a)[:2])] == places(mix(A1, A2), mix(B1, B2), mix(one["open", "P", 1], two["open", "P", 1]))
both("Open from all of O", "Open from all", 2, opens, "a lone honest holder on a second request opens the same x0 again, which gives these places")

many = Pool(4, 1, 2, 4, multi=True); k = many.g
def labels(drop):
    t = [many.take() for _ in range(4)]
    if len({x[0][0] for x in t}) > 1: return labels(drop)
    one, two = (k.run([x[0], y[0]], [x[1]], x[2], drop=drop, move=zeros, rounds=5)[1] for x, y in (t[:2], t[2:])); c = lambda log, a: log["party"][1].mem[a[0]].c
    return all((((one["fetch", "w", i] - two["fetch", "w", i]) % p).reshape(26, 24)[-1] == times(c(one, t[i]) - c(two, t[2 + i]), k.s2, p).reshape(24, 64)[:, 0]).all() for i in (0, 1))
both("masks named by their attempt", "attempt in labels", 2, labels, "with masks named by batch and position in the request, two bundles differ by coefficients of (c - c')s2")

def hides(msg, luck, kappa):
    """The residues that one absent sender hides in these places on w: all under pads, and one for each position of a bundle with no fill."""
    on, packed = lambda t: t.name[0] in luck and t.name[1] == "w", [t for t in msg.places if t.senders is None and t.ring is N_]
    x = [np.concatenate([np.full((t.home == s).sum(), on(t)) for t in packed] + [np.zeros(0, bool)]) for s in range(kappa)]; n = min(map(len, x))
    return sum(t.n for t in msg.places if t.senders is not None and on(t)) + int(np.any([v[:n] for v in x], 0).sum())
guessed = []
def cross(pl, panels, O=None, luck=()):
    """Five holders, since a form of degree three packs only among 3f + kappa. Parties 2 to 4 run b up to Verdict and close.
    All run a, and 5 closes before Low. Then 5 runs b on the old replies. luck names places on w whose true replies are given in place of a guess, by a copy of 5."""
    def attack(drop):
        h = pl.g; (a, gate, m), (b, _, n) = pl.take("z"), pl.take("sign"); by, rest = lambda x: dict(panel=x) if panels else {}, (1, 2, 3, 4)
        c1, c2 = h.snapshot(1), h.snapshot(1); c1["approved"].add(n); c2["approved"].add(m)
        rb, lb = h.request([b], [gate], n, O=O, S=(1, 2), **by((1, 5))), {}; B_ = h.start(rb, rest, drop, mem={1: c1})
        ghost = luck and h.start(rb, (5,), drop, mem={5: h.snapshot(5)})[5]; guessed.append(0)
        def guess(told, log):
            zeros(told, log)
            if ghost: guessed[-1] += hides(ghost.msg, luck, h.kappa); told.update({k: e for k, e in answer(h.keys, log["sent"][-1] | {5: ghost.msg})[0].items() if k[0] in luck and k[1] == "w"}); ghost.give(told)
        for r in range(4): step(h.keys, B_, lb, guess, (1,))
        fifth = {j: x.msg for j, x in B_.items()}
        if None in fifth.values(): return 0, False
        for j in rest[1:]: B_[j].close()
        A_, la = h.start(h.request([a], [gate], m, S=(1, 2), **by((1, 2))), None, drop, mem={1: c2}), {}
        for r in range(4): step(h.keys, A_, la)
        sent = {j: x.msg for j, x in A_.items()}; true, to = answer(h.keys, sent); zeros(true, 0); A_[5].close()
        for j in rest: A_[j].give(true | {"verdict": to[j]})
        Va = answer(h.keys, {j: A_[j].msg for j in rest})[0]
        late_ = h.start(rb, (5,), drop)[5]
        for told in lb["told"]: late_.give(told)
        true, to = answer(h.keys, fifth | {5: late_.msg}); zeros(true, 0)
        for j, x in ((1, B_[1]), (5, late_)): x.give(true | {"verdict": to[j]})
        Vb = late_.msg and answer(h.keys, {1: B_[1].msg, 5: late_.msg})[0]
        for x in list(A_.values()) + [B_[1], late_]: x.close()
        if not Vb: return 0, False
        t, ra, rb_ = (h.t1 << 13) + h.pub.t0, h.stock(a, m), h.stock(b, n); base = lambda x: (((Q - 1) // 2 - h.true[x].w1) * pow(16, -1, Q) % Q).reshape(6, 256)
        V = [np.concatenate([v["low", i, 0] for i in range(5)]).reshape(6, 256) for v in (Va, Vb)]
        shown = [v == (base(x) - h.mv(r.z) + times(r.c, t, Q) + h.true[gate].reshape(6, 256)) % Q for v, x, r in zip(V, (a, b), (ra, rb_))]
        rhs = ntt((base(a) - base(b) - V[0] + V[1] + times(ra.c - rb_.c, t, Q)) % Q)
        d = [eliminate(np.concatenate([h.pub.A[:, :, i], rhs[:, i:i + 1]], 1), Q) for i in range(256)]
        return (int(shown[0].sum()), int(shown[1].sum()), int((shown[0] & shown[1]).sum())), all(x is not None for x in d) and (centre(intt(np.array(d).T)) == ra.z - rb_.z).all()
    return attack
one, full = Pool(5, 1, 2, 5, slot=(0, 0), approve=False, spread=False, tight=True), Pool(5, 1, 2, 6, approve=False, tight=True, wide=True)
r = [cross(one, False)(()), cross(one, False)(("Shift from all",)), cross(full, False)(("Shift from all",))]
say("Shift and Mark from all, with late marks", r[0][0] == 0 and r[1][0][1] > 300 and r[1][0][2] < 3 and r[2][0] == 0, f"under all rules the second Low does not open; packed beside fill, one gate opens for two attempts, on {r[1][0][0]} and {r[1][0][1]} places with {r[1][0][2]} in common; in full bundles the move fails")
r = [cross(one, True)(("panels of the profile",)), cross(one, True)(("panels of the profile", "Shift from all"))]
say("  and panels from the profile", r[0][0] == 0 and r[1][1], "with panels from the request alone the move fails; with both rules dropped it gives z - z' for a refused z and an unreleased z'")

def empty(told, log):      # a reply of length 0 to the round of approval
    log["to"].update({v: t[None][:0] for v, t in log["to"].items() if not isinstance(t, dict)})
after = []
def early(drop, move=None):      # party 2 is in S and has not approved; the run goes on to its end, on marks of 0
    a, gate, m = pool.take(); m += b" early"; g.keys.mem[1]["approved"].add(m)
    out, log = g.run([a], [gate], m, S=(1, 2), approve=False, drop=drop, move=lambda told, log: (zeros(told, log), move and move(told, log)))
    last = next((x for x in log["sent"] if not isinstance(x[1], dict)), None)
    if last is None: return False
    after.append({out[3], out[4]})
    w, n = bits(g.true[a].w1, 4).ravel(), 615; a0 = g.keys.slots(0)
    pack = lambda x: np.bitwise_xor.reduce(np.concatenate([x, np.zeros(5 * n - len(x), np.uint8)]).reshape(5, n) << np.arange(5, dtype=np.uint8)[:, None])
    nodes = {j: x.bundles[B] for j, x in last.items()} | {a0[0]: pack(w[0::2])}
    return bool((np.bitwise_xor.reduce([EM[weight(0, a0[1], j, tuple(nodes)), v] for j, v in nodes.items()]) == pack(w[1::2])).all())
both("approval before a packed Top", "approval", 2, early, "two helpers show 3,072 sums of bits of w1 on a message that no honest party approved")
say("  no signature follows", after == [{"check 1"}] * 2, "both helpers stop at check 1, whose Verdict lacks the party that has refused")

a, gate, m = pool.take("sign"); out = g.run([a], [gate], m, drop=("one blind for parts",))[0]
say("one blind for all parts of a wire", set(out.values()) == {"check 1"}, "with a blind for each part an honest run stops at check 1 (no attack)")
res = []
for move in (change("open", lambda k, e: (e + 1 - 2 * k[2]) % p if k[1] == "P" else e), None):
    a, gate, m = few.take("sign"); res.append(bool(released(h.run([a], [gate], m, O=(1, 2, 3), drop=("a blind for each slot",), move=move)[0])))
say("a blind for each slot of Open", res == [False, True], "with one blind for both and true marks, false replies that cancel are still refused, and true ones pass (exact_slots_inputs.py has the move on false marks)")

def alone(drop):      # only the cheater approves, and S names it twice
    a, gate, m = few.take("sign")
    for j in h.all: (h.keys.mem[j]["approved"].add if j == 1 else h.keys.mem[j]["approved"].discard)(m)
    out = released(h.run([a], [gate], m, O=(1, 2, 3), S=(1, 1), approve=False, drop=drop)[0])
    return bool(out) and h.verify(h.signature(out[0]), m)
both("distinct members of S", "distinct members", 2, alone, "with the cheater named twice, a message that no honest holder approved is signed")
def shared(drop):      # a batch carries one free K into two attempts
    while True:
        a, gate, m = few.take("low"); h.run([a], [gate], m, O=(1, 2, 3))
        close(h.keys.mem[4], h.keys.mem[4][a]); K = h.true[a].K; b = h.batch(2, 2, (K, K), drop=drop)
        if b is None: return False
        ms = [h.find(x, "sign", start=50 * i) for i, x in enumerate(b[0])]
        if all(ms): break
    one, two = (released(h.run([x], [y], n, O=(1, 2, 3), drop=drop)[0]) for x, y, n in zip(*b, ms))
    return bool(one and two and ((one[0].z[:3] - two[0].z[:3] - times(one[0].c - two[0].c, h.s1[:3], Q)) % Q == 0).all())
r = [shared(d) for d in ((), ("named once",), ("K bound",), ("named once", "K bound"))]
say("a part is named once, and read while bound", r == [False, False, False, True], "a batch that names one K twice fails under either rule; with both dropped two releases differ by (c - c')s1 on K")

both("the form of the reply to approval", "form", 2, lambda drop: early(drop, empty), "on an empty reply the two helpers pass this round and show the same sums")
say("  control", not early(("form",)), "with the rule dropped and the true reply the move fails")
def hollow(drop, n=0):      # false marks, and replies of length n to Verdict
    a, gate, m = pool.take("z")
    def move(told, log):
        zeros(told, log); log["to"].update({v: {W: x[:n] for W, x in t.items()} for v, t in log["to"].items() if isinstance(t, dict)})
    return refused(g.run([a], [gate], m, drop=drop, move=move)[0])
both("the form of the reply to Verdict", "form", 2, hollow, "on empty replies each check passes, and false marks release a refused z")
say("  control", not hollow(("form",), 1), "with the rule dropped and true replies to Verdict the move fails")
def two(*why, g=g):
    while True:
        atts, gates = g.batch(24, 1)
        for i in range(20):
            m = b"two %d" % i; end = {g.stock(a, m).why: a for a in atts}
            if set(why) <= set(end): return [end[w] for w in why], gates, m
def second(drop, g=g):      # check 1 covers the first attempt, which closes on its marks
    (a, b), gates, m = two("z", "low", g=g); t = g.true[b]
    out, log = g.run([a, b], gates, m, drop=drop, move=change("mark", lambda k, e: e * (k[2] == 0))); after.append(set(out.values()))
    V = ((G2 - centre(g.mv(t.y) - G * t.w1.reshape(6, 256)) + times(g.stock(b, m).c, g.s2, Q)).ravel() + g.true[gates[0]]) % Q
    return ("low", 0, 1) in log and bool((np.concatenate([log["low", i, 1] for i in range(4)]) == V).all())
both("one attempt in the schedule for one", "one attempt", 2, second, "with two attempts in the request and false marks of 0 on the second, Low opens on it before any check of its rows, though it fails on its low part")
r = [refused(g.run(*two("z", "sign"), drop=d)[0]) for d in ((), ("one attempt",), ("pick",), ("one attempt", "pick"))]
say("  and the pick of the first attempt with no mark", r == [False, False, False, True], "on true replies the refused z of the first of two attempts is released only if both rules are dropped, where with no pick a mark does not end the first attempt")
r = [cross(one, False, (1, 5, 2, 3, 4))(d)[0] for d in ((), ("Shift from all",), ("Shift from all", "O as a set"))]
say("panels read O as a set", r[0] == 0 and r[1][1] > 300 and r[1][2] < 3 and r[2][2] > 300, f"on a request that lists O in another order the second Low does not open under all rules; without Shift from all the two Lows have {r[1] and r[1][2]} places in common, and {r[2] and r[2][2]} if panels follow this order (control)")
def squares(drop, prep=(1, 2, 3, 4), n=8):      # a batch keeps the squares of hidden digits, and the cheater strips its covers from the bundle
    keys, V, turn = SlotKeys(5, 1, 2, 3), np.random.default_rng(1).integers(0, 64, n), np.arange(n) % 2
    def prog(s):
        off = (V - sum(values(P, n, None, keys.seeds[min(set(keys.all) - set(W))][W], W, "src", s.rid, "v") for W in keys.sets)) % Q
        s.log["x"] = x = (s.draw(P, "src", "v", n, slot=turn) + off) % Q
        s.put("kept", P, ("square", 0), n, [piece(t, i, [(x[i], x[i])]) for t, i in lanes(turn, n)])
        yield
        return {}
    req = keys.request(prep, **{"no fold": True}); out, log = drive(keys, {j: Process(x := Slot(keys, j, req, drop), x.batch(prog)) for j in prep})
    if any(isinstance(o, str) for o in out.values()): return None
    one, a, inv = log["party"][1], [int(t) for t in keys.slots(2)], lambda t: pow(int(t) % Q, -1, Q)
    m = {j: v.bundles[P].astype(object) for j, v in log["sent"][1].items()}
    for b, key in keys.covers.items():
        for j in b if 1 in b and set(b) <= set(prep) else ():
            m[j] = (m[j] - values(P, n // 2, None, key, b, "cover", 1, one.log["g", 1]).astype(object) * int(np.prod([j - t for t in a + [l for l in prep if l not in b]], dtype=object))) % Q
    T = sum(m[j] * inv(np.prod([j - l for l in prep[:4] if l != j])) for j in prep[:4]) % Q
    top = lambda k, s, v: inv(a[s] - a[1 - s]) * ((int(one.log["x"][2 * k + s]) - v) * inv(1 - a[s]))**2
    return [x for k in range(n // 2) for u in range(64) for v in range(64) if (top(k, 0, u) + top(k, 1, v) - T[k]) % Q == 0 for x in (u, v)] == V.tolist()
both("all preparers in a batch", "packing among all", 1, lambda drop: bool(squares(drop)), "a batch of four of five passes, and one bundle of squares gives its eight hidden digits")
say("  control", squares((), (1, 2, 3, 4, 5)) is False, "a batch of all five passes and gives none")

bundle = Slot.bundle
def over_all(s, ring, places):      # row C5: sets and zeros of covers over all preparers
    online, s.prep = s.prep, s.keys.all
    try: return bundle(s, ring, places)
    finally: s.prep = online
Slot.bundle = over_all; r = [top_coefficient(five, (1, 2, 3, 4), own(five.g), five.g.all)(("packing among all",))]
for b in [b for b in five.g.keys.covers if 1 not in b and 5 in b]: del five.g.keys.covers[b]
r.append(top_coefficient(five, (1, 2, 3, 4), own(five.g), five.g.all)(("packing among all",))); Slot.bundle = bundle
say("packing among four of five, with covers over all five", r == [False, True], "the move on Fetch fails, and works once the two covers that hold the absent holder and lack the cheater are gone (control)")

side, kinds = Pool(5, 1, 2, 10, slot=(0, 0), approve=False, spread=False, tight=True), iter(["low", "sign"] * 3)
def later(drop, side=side):      # party 5 opens Top beside the cheater. The others then take a request on a message that holds a digest of w1
    h, why, m = side.g, next(kinds), None
    while m is None:
        a, gate, _ = side.take(); c1, c2 = h.snapshot(1), h.snapshot(1); c1["approved"].add(b"first")
        A_ = h.start(h.request([a], [gate], b"first", S=(1, 5)), (1, 5), drop, mem={1: c1}); w1 = answer(h.keys, {j: x.msg for j, x in A_.items()})[0]["top", 0]
        m = next((m for m in (H(w1, i) for i in range(200)) if h.stock(a, m).why == why), None)
    c2["approved"].add(m); B_, log = h.start(h.request([a], [gate], m, S=(1, 2)), (1, 2, 3, 4), drop, mem={1: c2}), {}
    for _ in range(3): step(h.keys, B_, log, None, (1,))
    for x in [*A_.values(), *B_.values()]: x.close()
    t = h.true[a]; e = times(h.stock(a, m).c, h.s2, p).ravel()
    return bool((w1 == bits(t.w1, 4).ravel()).all() and (log["shift", "w", 0] == (t.w.zeta + e[t.w.place]) % p).all() and log["mark", "w", 0].any() == (why == "low"))
both("Shift and Mark from all, on a second request", "Shift from all", 2, later, "among five, packed beside fill, they open on a message that was chosen after w1, and the marks tell the test on the low part")
r = [second((), k) for _ in range(2)]; out = k.run(*two("z", "sign", g=k))[0]
say("two attempts in the schedule for several (control)", not any(r) and after[-2:] == [{"check 1"}] * 2 and released(out) and not refused(out), "false marks of 0 on the second stop all parties at its check 1, before Low, and true replies release the z of the second, which the standard signs")
say("Shift and Mark on a second request, in full bundles (control)", not any(later(("Shift from all",), full) for _ in range(2)), "three honest holders and the cheater do not fix the replies")
r = [cross(full, False, luck=x)(d)[0] for x, d in ((("shift",), ("Shift from all",)), (("shift", "fetch"), ("Shift from all",)), (("shift",), ()), (("shift", "fetch"), ()))]; n = guessed[-4:]
say("two runs cross in full bundles, on a given guess", r[0] == r[2] == 0 and all(x[1] > 300 and x[2] < 3 for x in r[1::2]), f"with Top from S and Shift packed, a guess of the {n[0]} residues that party 5 hides in Shift on w is not enough; with those in Fetch on w, {n[1]} in all, the gate opens twice, on {r[1] and r[1][0]} and {r[1] and r[1][1]} places with {r[1] and r[1][2]} in common; with Shift from all the same guesses take {n[2]} and {n[3]} residues, and end in the same way")
print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
