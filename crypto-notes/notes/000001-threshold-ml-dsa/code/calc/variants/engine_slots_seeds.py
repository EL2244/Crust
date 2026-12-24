"""Plays on Tables A and B of proofs/seed-engine-packed.md: the engine on seeds with slots, whose parties take messages.

Run:  python3 engine_slots_seeds.py

Set-up, covers, pads, chain, folds, Verdict and step 8 are real, at small sizes. Pair keys are given. The proof in the exponent is ideal (a batch ends unless a dealer's note reads the bits that it entered),
and the check on squares modulo 2^n runs with no fold only. The key s2 is one residue (up to fifteen in the plays on blocks), the challenge c is a hash of message and top, Low opens x - c s2, and nothing is signed. With tags a run ends at
the tag on the top. Bundles of bits fill four lanes of five, unless a row calls them full. Cheaters follow the code, and the coordinator adds their lies. A move reads messages and the records of
cheaters, and only its judge reads honest parties. A play gives True if its move worked.
"""
import random
import sys

from _engine_slots_seeds_parties import *
from _inputs_kit import controls

bad, LANES = [], 4


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def main(w, dealer=0, who=None, **k):
    who = list(who or range(w.T["M"]))
    w.S = sorted(set(w.C) | set([j for j in who if j not in w.C][:w.T["T"] - len(w.C)]))
    return w.batch(w.kid, dict(prog="main", dealer=dealer, S=w.S), who, **k) if w.kid else {}


def value(w, name, ring, t):
    who = [j for j in w.good if j in w.in_]
    xs, vs = [point(w.T, ring, j) for j in who], [w.p[j].get(w.p[j].cur, name, t) for j in who]
    return ring.at(slot(w.T, ring, t), xs, vs) if ring.fits(xs, vs, w.T["f"]) else None


def wrong(w, dealer=0):
    r = w.p[dealer].cur
    v = lambda n, t, i: (lambda x: 2 if x is None else x)(value(w, (n, t, i), E, t))
    return any(v("W", t, i) != (a & v("b", t, i) & (v("y", t, i) ^ 1 if w.T.get("split") else 1)) ^ (a & v("u", t, i)) for t, i in r["pos"] for a in [r["known"]["own", t, i]])


def passed(w, got): return bool(got) and all(got[j] for j in w.good if j in got)
def carried(w, g): return [(g, ("W", t, i)) for t in range(w.T["k"]) for i in range(w.T["lanes"])]
def view(w): return w.p[max(w.C)].cur      # the record of a cheater, with program, digests and coins


def ruled_out(w, rd, moved, n=12):
    """A judge: whether the bundles of this round rule out a false guess of hidden values. moved(name) gives the slot of a wire that the guess may change, or None.
    A guess stands if hidden pieces of masks and hidden covers can make up for the change in the honest messages."""
    last = w.net.trace[-1][1]["body"] if w.net.trace else None
    known = {k for c in w.C for u in w.p[c].store["setup"].values() for k in u["keys"].values()}
    seen = [x for x in w.net.trace if x[0].j in w.good and x[2] == rd and x[1]["body"] == last and x[3][0]["ring"] == "E"]
    var, C, rng, w.net.judged = {}, tuple(sorted(w.C)), random.Random(1), len(seen)
    for at, (s, r, _, ps, cov) in enumerate(seen):
        for k, label, z in cov:
            for i in range(5 * (k not in known)):
                var[k, label, i] = var.get((k, label, i), 0) ^ EM[z][1 << i] << 5 * at
        for p in ps:
            one = dict(r, w={p["mask"]: {p["t"]: s.phi(r, E, C, p["t"])}})
            var[r["rid"], p["mask"]] = var.get((r["rid"], p["mask"]), 0) ^ s.packs(one, [dict(p, form=[(p["t"], [], [])])]) << 5 * at
    for _ in range(n if seen else 0):
        flip, diff = {}, 0
        for at, (s, r, _, ps, cov) in enumerate(seen):
            new = {x: {t: v ^ flip.setdefault(repr(x), rng.getrandbits(1)) * s.phi(r, E, C, moved(x)) for t, v in pts.items()} if moved(x) is not None else pts for x, pts in r["w"].items()}
            diff ^= (s.packs(r, ps) ^ s.packs(dict(r, w=new), ps)) << 5 * at
        if solve(list(var.values()), diff) is None:
            return True
    return False


def factors(x): return x[1] if x[0] in ("b", "u") or isinstance(x[0], tuple) and x[0][0] == "a" else None
def flips(rd, *ids, to=None): return lambda st, v, m: {i: e ^ (i in ids) for i, e in m.items()} if st == rd and (to is None or v in to) else m
def leak(T, C, rd=2, moved=factors, world={}, **k): return lambda net: (lambda w: main(w, **k) is not None and bool(w.kid) and ruled_out(w, rd, moved))(World(net, T, C, **world))
def false(T, C, lie, world={}, **k): return lambda net: (lambda w: passed(w, main(w, lie=lie(w), **k)) and wrong(w))(World(net, T, C, **world))
def stall(T, **k): return lambda net: (lambda w: bool(w.ok and w.su) and not passed(w, main(w, **k)))(World(net, T))
A, B, D = profile(7, 7, 2, 3), profile(7, 7, 2, 3, fold=False), profile(6, 6, 2, 2)
C2, meets = (5, 6), lambda sets, C: [c for c in sets if set(c) & set(C)]
ON, full = dict(pts=[1] + A["pts"][1:]), lambda T, **more: dict(T, lanes=5, **more)
both = lambda play, T, *a, **k: [play(T, *a, **k), play(full(T), *a, **k)]
hidden = lambda x: x[1] if x[0] == "y" else None
split = lambda T, C, to: leak(T, C, 3, hidden, lie=flips(2, ("c", 0, 0), to=to))


def s2(w, name="s2"): return P.at(0, [j + 1 for j in w.good[:3]], [w.p[j].store["key"][w.kid]["w"][name][0] for j in w.good[:3]])


def other_f(net):
    """A set-up at f = 1, made for another profile, is admitted for a key at f = 2."""
    w = World(net, profile(7, 7, 2, 2), C2)
    [p.take_profile(name="Q", fields=profile(7, 7, 1, 2, anchors=w.T["anchors"])) for p in w.p]
    su = w.setup("Q")
    [p.admit(kid=w.kid, setup=su) for p in w.p]
    g = main(w, su=su)
    if not passed(w, g):
        return False
    psi = w.sign(g[0], w.S)[1][1][0]
    x = P.at(0, [6, 7], [w.p[c].mem["out"][g[0], "x"][0][0] for c in C2])
    return (x - psi) * P.inv(w.p[5].mem["att"][g[0]]["c"]) % PR == s2(w)


def on(T, **world):
    """A cheater whose point is a slot holds the value of each wire of a tag key in this slot. The owner's own copy differs: it also adds the pieces of sets that hold this cheater."""
    def play(net):
        w = World(net, T, (0, 1), **world)
        return bool(w.kid) and all(w.p[0].store["key"][w.kid]["w"]["K", v, 1][1] == value(w, ("K", v, 1), K, 1) for v in w.good)
    return play


def echo(net):
    def change(keys):
        n = next(n for n in keys[0] if n[0] == "cover")
        keys[0][n] = bx(keys[0][n], b"\1" + bytes(31))
    w = World(net, A, C2, change=change)
    return bool(w.su) and any(k != w.p[l].store["setup"][w.su]["keys"].get(n, k) for n, k in w.p[0].store["setup"][w.su]["keys"].items() for l in w.good)


def keygen(T, C, **world): return lambda net: ruled_out(World(net, T, C, **world), 1, factors)


def again(net):
    w = World(net, D, (4, 5))
    g, got = main(w)[0], []
    for msg in (b"one", b"two"):
        told = w.sign(g, w.S, msg)[1]
        if not told:
            return False
        got.append((told[1][0], w.p[4].mem["att"][g]["c"]))
        [p.restart() for p in w.p if not p.corrupt]
        w.p[4].mem["att"][g], w.p[5].mem["att"][g] = dict(step=0), dict(step=0)
    return (got[0][0] - got[1][0]) * P.inv(got[1][1] - got[0][1]) % PR == s2(w)


def carry(T, C, lie=lambda st, v, m: m, order=None):
    def play(net):
        w = World(net, T, C)
        g = main(w)[0]
        old = {c[1][1:]: w.true(g, c[1], E) for c in carried(w, g)}
        net.trace.clear()
        got = w.batch(w.kid, dict(prog="carry"), carried=(order or list)(carried(w, g)), lie=lie)
        if order:
            return ruled_out(w, 1, lambda x: x[1][1] if isinstance(x[0], bytes) else None)
        return passed(w, got) and any(value(w, ("t", t, i), E, t) != v for (t, i), v in old.items())
    return play


def zero(w): return bool(w.sums) and all(RING[n].add(x, view(w)["m"][n]) == RING[n].zero for n, x in w.sums[max(w.C)].items())      # the test of Verdict at a cheater
def across(w, pts, t, u): return [E.at(slot(w.T, E, u), [slot(w.T, E, t)] + [point(w.T, E, c) for c in C2], [x] + pts) for x in (0, 1)]      # a wire of slot t at slot u, for each value of its bit
def tops(w, g, t, i, u): return across(w, [w.p[c].mem["out"][g, ("W", t, i)][0][t] for c in C2], t, u)


def one_wire(net):
    """One carried wire goes to a slot where it is the other bit for one value and no bit for the other. All replies are true. Verdict then shows the bit, and a pass keeps a false output."""
    w, seen = World(net, full(A), C2), []
    for _ in range(10):
        g, h = main(w)[0], main(w)[0]
        pick = next(((t, i, u, x) for t in range(3) for u in range(3) for i in range(5) for x in (0, 1) for v in [tops(w, h, t, i, u)] if u != t and v[x] == 1 - x and v[1 - x] > 1), None)
        if pick:
            t, i, u, x = pick
            got = w.batch(w.kid, dict(prog="carry"), carried=[(h, ("W", t, i)) if c[1] == ("W", u, 0) else c for c in carried(w, g)])
            if w.sums is None:
                return False
            true = w.true(h, ("W", t, i), E)
            seen.append((zero(w) == (x == true), passed(w, got) and value(w, ("t", u, 0), E, u) != true))
    return all(a for a, _ in seen) and {b for _, b in seen} == {True, False}


def one_gate(T):
    """One input lies in the next slot, and is no bit in the slot of its two gates. All replies are true. Verdict then shows whether both hidden factors are zero."""
    def play(net):
        w, seen = World(net, T, C2), set()
        for _ in range(12):
            main(w, more=dict(layout=[(0, 0)]))
            pts = [w.p[c].cur["w"].get((("a", 0), 1, 0)) for c in C2]
            if None in pts or min(across(w, [p[1] for p in pts], 1, 0)) > 1:
                seen.add((zero(w), value(w, ("b", 0, 0), E, 0) == value(w, ("u", 0, 0), E, 0) == 0))
        return seen == {(True, True), (False, False)}
    return play


def one_slot(T):
    """The message names another slot for one place of the top, where the wire is the other bit for one of its values."""
    def play(net):
        w = World(net, T, C2)
        for _ in range(10):
            g = main(w)[0]
            pick = next(((t, i, u) for t in range(3) for u in range(3) for i in range(LANES) for x in (0, 1) if u != t and tops(w, g, t, i, u)[x] == 1 - x), None)
            good, told = w.sign(g, w.S, more=dict(slots={pick[:2]: pick[2]})) if pick else ([], None)
            if any(told[0][v][pick[:2]] != w.true(g, ("W",) + pick[:2], E) for v in good):
                return True
        return False
    return play


def nonbit(T): return lambda net: (lambda w: passed(w, main(w)) and any(value(w, ("bit", t), P, 0) > 1 for t in range(T["k"])))(World(net, T, C2))


def parity(net):
    """The lifted bits under squares modulo 4, from messages that are sent modulo 16. The value modulo 16 fixes the bit in three cases of four. The move wins if it names six or more of the twelve bits, all of them right."""
    w = World(net, dict(B, ring=2), C2)
    main(w)
    r, named = view(w), []
    shown = w.slots(r, R, {j: w.sent[1][j]["bundle", "rho2"] for j in r["who"]})
    mod = 16 if any(v > 3 for j in w.good for v in w.sent[1][j]["bundle", "rho2"]) else 4
    seeds = {U: k for c in C2 for (kind, U), k in w.p[c].cur["keys"].items() if kind == "seed"}
    for t, i in r["pos"]:
        known = sum(val(k, "src", r["rid"], ("rho", t, i), 0)[0] % 4 for k in seeds.values())
        fit = {(known + h) % 2 for h in range(4) if ((known + h) ** 2 + known + h - shown[t][i]) % mod == 0}
        named += [fit == {value(w, ("rho", t, i), R, t)[0] % 2}] * (len(fit) == 1)
    return len(named) >= 6 and all(named)


def ahead(w):
    """Flips in rounds 2 and 3 whose weights sum to zero, if the chain does not read the bundles."""
    memo = {}

    def lie(st, v, m):
        if st == 2 and not memo:
            s, r = w.p[max(w.C)], view(w)
            g = dict(g=H("chain", 3, H("chain", 2, r["g"], [m["e", 0, 0]]), []))
            al, be = s.coins(g, K, "alpha", 3), s.coins(g, K, "beta", 15)
            rows = [((n, t, i), km(al[a], be[i + 5 * t])) for a, n in enumerate("Wcd") for t, i in r["pos"]]
            pick = solve([om for _, om in rows[1:]], rows[0][1]) or 0
            memo["ids"] = [rows[0][0]] + [i for n, (i, _) in enumerate(rows[1:]) if pick >> n & 1]
        return flips(st, *memo["ids"])(st, v, m) if st in (2, 3) else m
    return lie


def error(w):
    """The error in K after a flip of the first place of round 3, as it stands after the levels so far."""
    c = view(w)["chk"]["K"]
    out = w.om
    for b, z in zip(c["counts"], c["zeta"]):
        out = km(out, K.w(z, 0, range(2 * b - 1)))
    return out


def last_y(w, t, bit):
    """The value of the last Y in slot t, if the right factors have the bits that bit(name) gives."""
    c = view(w)["chk"]["K"]
    size = c["counts"][0] * c["counts"][-1] ** (len(c["counts"]) - 1)
    v = ([bit((n, t, i)) for i in range(w.T["lanes"]) for n in "bu"] + [0] * size)[:size]
    for b, z in zip(c["counts"], c["zeta"]):
        v = Batch.fold(K, v, b, z)
    return v[0]


def mend(how):
    def make(w):
        memo = {}

        def lie(st, v, m):
            s, r = w.p[max(w.C)], view(w)
            if st == 3:
                return flips(3, ("W", 0, 0))(st, v, m)
            if st == 4 and v == 0:
                w.om = km(s.coins(r, K, "alpha", 3)[0], s.coins(r, K, "beta", 15)[0])
                b, z = r["chk"]["K"]["counts"][0], s.coins(dict(g=H("chain", 4, r["g"], [])), K, "zeta", 1)[0]
                memo["level"] = (("lev", "K", 1, 2 * b - 2), km(w.om, km(K.w(z, 0, range(2 * b - 1)), K.inv(K.w(z, 2 * b - 2, range(2 * b - 1))))))
            if st == 4 and how == "level":
                return dict(m, **{}) | {memo["level"][0]: m[memo["level"][0]] ^ memo["level"][1]}
            if st == r.get("open") and how in ("one", "two", "guess", "empty"):
                if v == 0:      # the right factors are known to this cheater, or guessed, or the slot has none
                    Y = lambda t: last_y(w, t, (lambda x: 1) if how == "guess" else r["known"].get)
                    memo["x"] = km(error(w), 1 if how == "empty" else K.inv(Y(0) ^ Y(1) if how == "two" else Y(1)))
                return m | {("x", "K", t): m["x", "K", t] ^ memo["x"] for t in dict(two=(0, 1), empty=(2,)).get(how, (1,))}
            if st == "verdict" and how == "target":
                c = max(w.C)
                return {n: RING[n].sub(x, RING[n].add(w.sums[c][n], w.p[c].cur["m"][n])) for n, x in m.items()}
            return m
        return lie
    return make


def guessed(net):
    """With one lane a slot has two right factors. The move guesses 1 for both, in up to 16 batches."""
    w = World(net, dict(A, lanes=1), C2)
    return any(passed(w, main(w, lie=mend("guess")(w))) and wrong(w) for _ in range(16))


def left(slots):
    """The bits of an honest dealer, from the replies to Open."""
    def play(net):
        w = World(net, A, C2)
        main(w)
        r = view(w)
        c, co = r["chk"]["K"], {}
        for t in slots:
            for n, (om, x) in enumerate(c["co"][t]):
                at = divmod(n, c["counts"][1])
                co[x] = co.get(x, 0) ^ km(om, km(*[K.w(z, m, range(b)) for z, m, b in zip(c["zeta"], at, c["counts"])]))
        got = solve(list(co.values()), xor(w.seen[r["open"]]["x", "K", t] for t in slots))
        return got == sum(w.p[0].cur["known"]["own", x[1], x[2]] << n for n, x in enumerate(co))
    return play


def tie(T):
    def play(net):
        w = World(net, T, C2)
        w.p[5].lie["tie"] = 1
        return passed(w, main(w, 5)) and value(w, (("B", 0), 0, 0), P, 0) != sum(value(w, (("a", 0), 0, i), E, 0) << i for i in range(LANES))
    return play


def signs(T, lie, C=C2, more=None, S=None, seed=None):
    """True if an honest signer takes true on a false top or low part."""
    def play(net):
        w = World(net, T, C)
        g = w.batch(w.kid, dict(prog="main", dealer=min(w.good), S=S)) if S else main(w)
        w.S, w.g = S or w.S, g[min(w.good)]
        good, told = w.sign(w.g, w.S, lie=lie(w), more=more, seed=seed)
        true = {p: w.true(w.g, ("W",) + p, E) for p in w.p[min(w.good)].cur["pos"]}
        low = lambda v: (w.true(w.g, "x", P) - w.p[v].mem["att"][w.g]["c"] * s2(w)) % PR
        return any(told[0][v] != true or told[1] and told[1][v] != low(v) for v in good)
    return play


def fit(at, degree, through, macs=True, psi=0, zero=False):
    """A false top or low part. The values of all signers outside through(v) are put on a polynomial through these, where MACs allow. With zero, a cheater moves its point of the low part until the list gives 0."""
    def make(w):
        def lie(st, v, m):
            if st == "top":
                return {p: e ^ (p in at) for p, e in m.items()}
            if st == "psi":
                return (m + psi) % PR
            if st == "points" and degree is not None:
                base = through(w, v)[:degree + 1]
                for l in set(w.S) - set(base):
                    if l in w.C or l == v or not macs:
                        m["vals"][l] = (K.at(point(w.T, K, l), [point(w.T, K, j) for j in base], [m["vals"][j][0] for j in base]), m["vals"][l][1])
            if st == "points" and zero:
                c, xs = max(w.C), [point(w.T, P, j) for j in w.S]
                m["vals"][c] = (m["vals"][c][0], (m["vals"][c][1] - P.at(0, xs, [m["vals"][j][1] for j in w.S]) * P.inv(P.w(0, point(w.T, P, c), xs))) % PR)
            if st == "points":
                m["macs"].update({l: w.p[l].cover_mac(w.p[l].mem["att"][w.g], l, v, m["vals"][l]) for l in w.C if l != v})
            return m
        return lie
    return make


honest_of, others = lambda w, v: [j for j in w.S if j not in w.C], lambda w, v: [j for j in w.S if j not in w.C and j != v]
gamma = lambda H_, t: EI[E.prod(A["a"][t] ^ A["pts"][j] for j in H_)]
DEP = next((H_, ts) for H_ in combinations(range(7), 3) for n in (2, 3) for ts in combinations(range(3), n) if xor(gamma(H_, t) for t in ts) == 0)
DEPC = tuple(j for j in range(7) if j not in DEP[0])[:2]


def kernel():
    """A string for the weights of step 8, and flips of the top that cancel under them on the honest signers 0, 1 and 2."""
    pos = [(t, i) for t in range(3) for i in range(LANES)]
    for n in range(1, 1 << 14):
        seed = n.to_bytes(8, "little")
        rows = [km(K.draw(val(seed, "chi", t, i)), UP[gamma((0, 1, 2), t)]) for t, i in pos]
        pick = solve(rows[1:], rows[0])
        if pick is not None:
            return seed, pos[:1] + [x for m, x in enumerate(pos[1:]) if pick >> m & 1]


def goes_on(to=None, all_=False):
    """Parties refuse an odd square, and the coordinator goes on. It wins if all pass, or else if one honest party passes or later bundles rule out a guess."""
    def play(net):
        w = World(net, dict(B, ring=2, split=True), C2)
        for p in w.p:
            p.take = lambda reply, p=p, take=p.take: (lambda o: p.cur["r"] < p.cur["last"] if o is None else o)(take(reply=reply))
        got = main(w, lie=flips(1, ("rho2", 0, 0), to=to))
        return passed(w, got) and all(w.p[j].cur["pub"]["rho2", 0, 0] % 2 for j in w.good) if all_ else any(got[j] for j in w.good) or ruled_out(w, 2, factors) or ruled_out(w, 3, hidden)
    return play


def square(net):
    """All pass on an even value that is not the square modulo 4."""
    w = World(net, dict(B, ring=2), C2)
    got = main(w, lie=lambda st, v, m: m | {("rho2", 1, 2): m["rho2", 1, 2] ^ 2} if st == 1 else m)
    rho = value(w, ("rho", 1, 2), R, 1)[0]
    return passed(w, got) and all(w.p[j].cur["pub"]["rho2", 1, 2] != (rho * rho + rho) % 4 for j in w.good)


def off_bits(net):
    """A reply that is no bit moves a hidden factor of the next round into the empty lane. Four batches show twelve bits."""
    w, read, true = World(net, dict(A, split=True), C2), [], []
    for _ in range(4):
        main(w, lie=lambda st, v, m: m | {("c", t, 0): m["c", t, 0] ^ 1 << LANES for t in range(3)} if st == 2 else m)
        if 3 not in w.sent or None in w.sent[3].values():
            return False
        ref = view(w)
        read += [v >> LANES ^ 1 for v in w.slots(ref, E, {j: w.sent[3][j]["bundle", "W"] for j in ref["who"]})]
        true += [value(w, ("y", t, 0), E, t) for t in range(3)]
    return read == true and set(true) == {0, 1}


def two_forms(net, T=A, count=8):
    """One honest party runs unpacked, on a view of its own. A place then completes in both forms, under one mask. Its factor is a public value of round 1, and its panel holds both cheaters."""
    w, X, who = World(net, dict(T, unpacked=True, lone=True), C2), 1, [1, 5, 6, 0, 2, 3, 4]
    salts = [w.p[j].salt(kid=w.kid, setup=w.su) for j in who]
    join = {j: w.p[j].join(kid=w.kid, setup=w.su, who=who, outs=[], form="unpacked" if j == X else "packed", body=dict(prog="main", dealer=5, S=[0, 1, 2, 5, 6]), carried=[], salts=salts) for j in who}
    if not all([w.p[v].joined(total=xor(num(join[j][v]) for j in who if j != v).to_bytes(16, "little")) for v in who]):
        return False
    m, ref = {j: w.p[j].send() for j in who}, view(w)
    told = {v: {p["id"]: m[5].get(p["id"], 9 if v == X else 4) for p in ref["pl"] if p["r"] == 1} for v in who}
    [w.p[v].take(reply=told[v]) for v in who]
    m, tau, left_, g = {j: w.p[j].send() for j in who}, {}, [], H("chain", 1, ref["rid"], list(told[X].values()))
    for t, i in ref["pos"]:
        tau[t, i] = m[X]["g", t, i]
        for pc in (w.p[5], w.p[6]):
            tau[t, i] ^= (E.draw(val(pc.pair[X], "pad", 2, g, ("g", t, i))) ^ EM[pc.L(pc.cur, E, who[:3], t)][pc.cur["w"]["y", t, i][t] ^ pc.cur["w"]["m", "g", t, i][t]]) & 1
    for u in range(32):
        sl = w.slots(ref, E, {j: u if j == X else m[j]["bundle", "g"] for j in who})
        left_ += [{(t, i): sl[t] >> i & 1 ^ tau[t, i] for t, i in ref["pos"]}] * all(v >> T["lanes"] == 0 for v in sl)
    w.in_ = who
    return len(left_) == count and {(t, i): value(w, ("y", t, i), E, t) for t, i in ref["pos"]} in left_


def two_views(net):
    """Bare points under two challenges, on a low part of one place."""
    w = World(net, A, C2)
    g = main(w)[0]
    top, psi = w.sign(g, w.S, lie=lambda st, v, m: 0 if st == "psi" else {p: e ^ (v == 0 and p == (0, 0)) for p, e in m.items()} if st == "top" else m)[1]
    if None in (w.pts[0], w.pts[1]):
        return False
    got = []
    for j in (0, 1):
        c, d = num(H("c", H(g, b"m"), top[j])) % PR, H(H(H(g, b"m"), top[j]), psi[j])
        own = lambda l: (w.p[l].mem["out"][g, "x"][0][0] - c * w.p[l].store["key"][w.kid]["w"]["s2"][0]) % PR
        got.append((P.at(0, [j + 1, 6, 7], [w.pts[j]["vals"][1] * P.inv(P.draw(val(d, "chi2"))) % PR, own(5), own(6)]), c))
    return (got[0][0] - got[1][0]) * P.inv(got[1][1] - got[0][1]) % PR == s2(w)


def on_blocks(low):
    """The same on five blocks, each opened by a run of three signers. Two blocks have honest openers on both challenges and stay shut. Each honest signer shows one sum, under weights of its own.
    The move looks for a combination of the three sums that reads no shut place. With six shut places one choice of replies in 2^80 has such a combination."""
    def play(net):
        w = World(net, dict(A, low=low), C2)
        g, at = main(w)[0], places(w.T)
        top, psi = w.sign(g, w.S, lie=lambda st, v, m: [v] * len(m) if st == "psi" else {p: e ^ (v == 0 and p == (0, 0)) for p, e in m.items()} if st == "top" else m)[1]
        if None in w.pts.values():
            return False
        c, d = {j: num(H("c", H(g, b"m"), top[j])) % PR for j in (0, 1, 2)}, {j: H(H(g, b"m"), top[j]) for j in (0, 1, 2)}
        own = lambda l, j, n: w.p[l].mem["out"][g, ("x", n)][0][0] - c[j] * w.p[l].store["key"][w.kid]["w"]["s2", n][0]
        opened = {}
        for n in at:
            O = openers(w.T, w.S, n)
            j = min(O)
            if len({d[l] for l in O if l not in C2}) == 1:
                opened[n] = j, sum(w.p[l].L(view(w), P, O, 0) * own(l, j, n) + w.p[l].pad(P, O, "low", d[j], n) if l in C2 else w.low[l]["low"][n] for l in O)
        rows = []      # weights on shut places of x, weights on s2, and the value
        for j in (0, 1, 2):
            chi = [P.draw(val(H(d[j], psi[j]), "chi2", n)) for n in at]
            v = P.at(0, [j + 1, 6, 7], [w.pts[j]["vals"][1]] + [sum(chi[n] * (own(l, j, n) - psi[j][n]) for n in at) % PR for l in C2])
            rows.append([chi[n] for n in at if n not in opened] + [chi[n] * ((c[opened[n][0]] if n in opened else 0) - c[j]) % PR for n in at]
                        + [(v + sum(chi[n] * (psi[j][n] - (opened[n][1] if n in opened else 0)) for n in at)) % PR])
        for i in range(len(at) - len(opened)):
            lead = next((x for x in rows if x[i]), None)
            rows = [[(a - b * x[i] * P.inv(lead[i])) % PR for a, b in zip(x, lead)] for x in rows if x is not lead] if lead else rows
        return any(any(x[-1 - len(at):-1]) and x[-1] == sum(a * s2(w, ("s2", n)) for n, a in zip(at, x[-1 - len(at):-1])) % PR for x in rows)
    return play


def shut_top(net):
    """Signer 0 gets another message, so Top stays shut. Its one value and those of the cheaters give a sum on the top, 20 bits on 12."""
    w = World(net, A, C2)
    g = main(w)[0]
    top, psi = w.sign(g, w.S, {j: b"n" if j == 0 else b"m" for j in w.S})[1]
    if None in w.pts.values():
        return False
    d, pos, xs = H(H(H(g, b"n"), top[0]), psi[0]), sorted(top[0]), [point(A, K, j) for j in (0, 5, 6)]
    chi = {p: K.draw(val(d, "chi", *p)) for p in pos}
    vals = [w.pts[0]["vals"][0]] + [xor(km(km(chi[t, i], UP[w.p[l].mem["out"][g, ("W", t, i)][0][t] ^ top[0][t, i]]), K.inv(point(A, K, l) ^ slot(A, K, t))) for t, i in pos) for l in C2]
    got = solve([km(chi[t, i], UP[gamma((0, 5, 6), t)]) for t, i in pos], xor(km(v, K.inv(K.prod(x ^ y for y in xs if y != x))) for x, v in zip(xs, vals)))
    return bool(got) and all(top[0][p] ^ got >> n & 1 == w.true(g, ("W",) + p, E) for n, p in enumerate(pos))


def whole(T, C=(), outs=(), who=None, form="packed", **world):
    """Set-up, key generation, a batch, a signature, a carried wire, a restart and a second batch."""
    def run(net):
        w = World(net, T, C, **world)
        w.T = dict(T)
        g = main(w, who=who, outs=outs, form=form, dealer=(who or [0])[0])
        h = g[w.good[-1] if who else 0]
        ok = passed(w, g) and not wrong(w, (who or [0])[0]) and all(value(w, ("bit", t), P, 0) in (0, 1) for t in range(T["k"]))
        good, told = w.sign(h, w.S)
        low = lambda x, k: (w.true(h, x, P) - w.p[good[0]].mem["att"][h]["c"] * s2(w, k)) % PR
        ok = ok and good == [j for j in w.S if j not in w.C] and (not told[1] or told[1][good[0]] == ([low(("x", n), ("s2", n)) for n in places(T)] if "low" in T else low("x", "s2")))
        ok = ok and passed(w, w.batch(w.kid, dict(prog="carry"), who, carried=carried(w, h), form=form))
        [p.restart() for p in w.p if not p.corrupt]
        ok = ok and not passed(w, w.batch(w.kid, dict(prog="carry"), who, carried=carried(w, h), form=form))
        g = main(w, who=who, form=form, dealer=(who or [0])[0])
        return ok and passed(w, g) and len(w.sign(g[w.S[0]], w.S)[0]) == len(good)
    return run


U, NINE = dict(A, unpacked=True), profile(9, 9, 2, 3, fold=False, anchors=[(0, 1, 2), (3, 4, 5), (6, 7, 8)])
same, TAG, BL, RT = lambda lie: lambda w: lie, dict(B, check="tags"), dict(A, check="blinds"), dict(A, right=6)
honest = [whole(A, C2), whole(dict(TAG, ring=2), C2), whole(dict(D, check="blinds"), (4, 5)), whole(profile(8, 7, 2, 3, split=True), (5, 6), outs=[7]), whole(profile(9, 7, 2, 3, fold=False), (7, 8), who=[1, 2, 3, 4, 6, 7, 8]),
          whole(dict(A, check="tags"), C2, how="deal"), whole(U, C2, form="unpacked", unpacked=True), whole(U, C2, form="unpacked"), whole(profile(4, 4, 1, 2, fold=False), (3,)),
          whole(full(A), C2), whole(full(TAG, ring=2), C2), whole(dict(A, low=2), C2)]
KER, turned = kernel(), lambda n: lambda c: c[n:] + c[:n]
every, LANE = lambda n: dict(layout=[(t, i) for t in range(3) for i in range(n)]), (6, [(t, 4) for t in range(3)])
off = lambda T, e: leak(T, C2, 3, hidden, lie=lambda st, v, m: m | {("c", 0, 0): m["c", 0, 0] ^ e} if st == 2 else m)
table = [
    ("A2 slots up to M - 2f", "A2, slots up to M - 2f: honest runs fail", [stall(profile(6, 6, 2, 3))]),
    ("A2 slots up to f + 1", "A2, slots up to f + 1: a split reply rules out guesses of a hidden factor", [split(profile(5, 5, 1, 3, use=[0], split=True), (4,), (2, 3))]),
    ("A2 slots up to f + 1", "A2, the same on full bundles whose places in two slots are open on bits that a cheater knows", [split(profile(5, 5, 1, 3, split=True, lanes=5, shown=(4, [(t, i) for t in (1, 2) for i in range(5)])), (4,), (2, 3))]),
    ("A3 distinct points and slots", "A3, a cheater on a slot: it holds values of the wires of tag keys", [on(dict(B, **ON))]),
    ("A4 size of an anchor", "A4, the size of an anchor: honest runs fail", [stall(dict(A, anchors=[(0, 1), (2, 3), (4, 5)]))]),
    ("A4 an anchor in each set", "A4, an anchor in each set: guesses are ruled out, also on full bundles", both(leak, dict(A, anchors=meets(A["anchors"], C2)), C2)),
    ("A5 family formed", "A5, the family from a list: guesses are ruled out, also on full bundles", both(leak, A, C2, world=dict(family=meets(family(A), C2)))),
    ("A6 terms of the caller, A9 terms of the key", "A6 with A9, a set-up or deal with a slot on a cheater: it holds values of the wires of tag keys", [on(B, terms=ON), on(B, terms=ON, how="deal")]),
    ("A6 terms of the caller, A9 terms of the key", "A6 with A9, a set-up on anchors that meet the cheaters: guesses are ruled out, also on full bundles", both(leak, A, C2, world=dict(terms=dict(anchors=meets(A["anchors"], C2))))),
    ("A9 terms of the key", "A9, the set-up of another profile: s2", [other_f]),
    ("A7 echo on keys for covers", "A7, the echo on keys for covers: all store unequal keys", [echo]),
    ("A8 a key for each set", "A8, one dealt key for all sets: guesses are ruled out, also on full bundles", both(leak, A, C2, world=dict(how="deal"))),
    ("A10 no bundle without anchors", "A10, bundles in a key generation on a set-up with no anchor: guesses are ruled out, also on full bundles", both(keygen, U, C2, unpacked=True)),
    ("A16 memory only", "A16, wires kept over a restart: s2", [again]),
    ("B2 number of preparers", "B2, eight preparers on a family for nine: guesses are ruled out, also on full bundles", both(leak, NINE, (3, 6), dealer=1, who=range(1, 9))),
    ("B3 keys for covers held", "B3, bundles on a set-up with no covers: guesses are ruled out, also on full bundles", both(leak, U, C2, world=dict(unpacked=True))),
    ("B3 form in the name", "B3, the form in the name: one place completes in both forms, and eight candidates are left for 12 bits", [two_forms]),
    ("B3 form in the name", "B3, the same on a full bundle: 32 candidates are left for 15 bits", [lambda net: two_forms(net, full(A), 32)]),
    ("B4 slots of carried wires", "B4, a list of carried wires in another order: guesses of their bits are ruled out", [carry(A, C2, order=turned(4))]),
    ("B4 slots of carried wires", "B4, one carried wire in another slot of a full bundle: Verdict shows its bit, and a false output passes", [one_wire]),
    ("B5 one slot for a gate", "B5, a factor from another slot: guesses are ruled out, also on full bundles with a lane open on known bits", [leak(A, C2, more=every(4)), leak(full(A, shown=LANE), C2, more=every(5))]),
    ("B5 one slot for a gate", "B5, one factor from another slot, on full bundles: Verdict shows whether two hidden factors are zero", [one_gate(full(A)), one_gate(full(B))]),
    ("B5 the same pieces in each slot", "B5, other pieces in the second slot: all pass on a value that is no bit", [nonbit(A), nonbit(B)]),
    ("B6 a mask for each place", "B6, one mask for two places: guesses are ruled out, also on full bundles", both(leak, A, C2)),
    ("B6 a position for each bundle", "B6, one cover for two bundles: guesses are ruled out, also on full bundles", both(leak, A, C2)),
    ("B7 a refusal ends the batch, B10 a row for each place", "B7 with B10, a batch goes on after a refusal, with no rows for bundles: all pass on an odd square", [goes_on(all_=True)]),
    ("B8 digest in covers", "B8, covers with no digest: a split reply rules out guesses, on a bundle that is not full", [split(dict(A, split=True), C2, (0, 1)), split(dict(A, use=[0], split=True), C2, (2, 3))]),
    ("B8 digest in covers", "B8, the same on full bundles with a lane open on known bits", [split(full(A, split=True, shown=LANE), C2, (0, 1))]),
    ("B8 sets among the preparers", "B8, sets with a holder that does not prepare: honest runs fail", [stall(profile(8, 7, 2, 3))]),
    ("B8 modulo 2^n", "B8, messages modulo 16 for squares modulo 4: six or more of twelve lifted bits are read", [parity]),
    ("B9 replies in the chain", "B9, replies outside the chain: flips cancel, and a false top passes", [false(A, C2, ahead), false(B, C2, ahead)]),
    ("B9 form of a reply", "B9, a reply that is no bit: hidden factors are read, on a bundle that is not full", [off_bits]),
    ("B9 form of a reply", "B9, the same reply on full bundles with a lane open on known bits: guesses are ruled out", [off(full(A, split=True, shown=LANE), 16)]),
    ("B10 a row for each place", "B10, the rows of bundles: a false top passes", [false(T, C2, same(flips(3, ("W", 2, 1)))) for T in (A, B)]),
    ("B10 a row for each place", "B10, the rows of bundles modulo 2^n: a false even square passes", [square]),
    ("B10 weights by slot", "B10, weights by slot: flips in two slots cancel", [false(T, C2, same(flips(3, ("W", 0, 1), ("W", 2, 1)))) for T in (A, B)]),
    ("B10 a last mask for each slot", "B10, one last mask for all slots: eight bits of a dealer are read", [left((0, 1))]),
    ("B10 room for the last mask", "B10, no room for the last mask: four bits of a dealer are read", [left((1,))]),
    ("B11 levels in the chain", "B11, a level outside the chain: one false value cancels the error", [false(A, C2, mend("level"))]),
    ("B12 each opened x", "B12, an opened x with no test: it cancels the error, if a cheater knows the right factors of its slot", [false(RT, C2, mend("one"))]),
    ("B12 each opened x", "B12, the same on a guess of two hidden right factors, in up to 16 batches", [guessed]),
    ("B12 a blind for each wire", "B12, one blind for all wires: two opened x cancel the error, if a cheater knows the right factors of their slots", [false(RT, C2, mend("two"))]),
    ("B12 a blind for each wire", "B12, one blind for all wires: the opened x of a slot with no product cancels the error", [false(dict(A, use=[0, 1]), C2, mend("empty"))]),
    ("B12 the sum over all slots", "B12, the sum over all slots: a false reply passes, with no product and with no fold", [carry(A, C2, flips(1, ("t", 2, 0))), false(B, C2, same(flips(3, ("W", 2, 1))))]),
    ("B12 the sum after folds", "B12, the sum after folds: a false top passes", [false(A, C2, same(flips(3, ("W", 2, 1))))]),
    ("B12 the gap of ties", "B12, the gap of ties: a false tie passes", [tie(A), tie(B)]),
    ("B12 a blind for each target", "B12, one blind for all targets: a cheater's test gives the error", [false(A, C2, mend("target")), false(B, C2, mend("target"))]),
    ("B12 one blind in all slots", "B12, other pieces of the blind in each slot: honest runs fail", [stall(A)]),
    ("B17 a key element of its own", "B17, one key element in all slots: flips in two slots pass the tags", [signs(TAG, fit([(0, 0), (1, 0)], None, None))]),
    ("B17 a tag over all slots", "B17, a tag on one slot: a false top is taken", [signs(TAG, fit([(1, 0)], None, None))]),
    ("B17 slots from memory", "B17, a slot from the message: a false top is taken, by points and by blinds", [one_slot(A), one_slot(BL)]),
    ("B18 MACs first", "B18, points before MACs, on a low part of one place: s2", [two_views]),
    ("B18 MACs first", "B18, the same on blocks of one place, with three sums and two shut places: a sum of values of s2", [on_blocks(1)]),
    ("B18 MACs first", "B18, points before MACs: a top of twelve bits that has not opened is read", [shut_top]),
    ("B18 2f + 1 signers", "B18, step 8 by points among 2f signers: a false top is taken", [signs(dict(A, T=4), fit([(1, 0)], 1, honest_of))]),
    ("B19 weights from its own digest", "B19, weights from a string in the message: a false top is taken", [signs(A, fit(KER[1], 1, honest_of), seed=KER[0])]),
    ("B19 its own value from memory", "B19, its own value from the list: a false top is taken", [signs(A, fit([(1, 0)], 1, others))]),
    ("B19 MACs on both values", "B19, MACs on one value: a false top is taken", [signs(A, fit([(1, 0)], 0, lambda w, v: [v], False))]),
    ("B19 a weight for each value in each slot", "B19 and B21, one weight for all slots: a false top is taken, by points and by blinds", [signs(A, fit([(t, 0) for t in DEP[1]], 1, honest_of), DEPC, S=sorted(DEP[0] + DEPC)), signs(BL, fit([(0, 0), (1, 0)], None, None))]),
    ("B19 degree f - 1", "B19, degree f: a false top is taken", [signs(A, fit([(1, 0)], 2, honest_of))]),
    ("B20 degree f, B20 the value 0", "B20, no test of the second wire: a false low part is taken", [signs(A, fit([], None, None, psi=1))]),
    ("B20 degree f", "B20, no test of the degree: a false low part is taken", [signs(A, fit([], None, None, psi=1, zero=True))]),
    ("B20 the value 0", "B20, no test of the value: a false low part is taken", [signs(A, fit([], None, None, psi=1))]),
    ("B21 a part in each slot", "B21, blinds on one slot: a false top is taken", [signs(BL, fit([(1, 0)], None, None))]),
]
idle = [
    ("A6 terms of the caller", "A6 alone", [on(B, terms=ON), on(B, terms=ON, how="deal")]),
    ("A10 no bundle among more holders", "A10, no bundle in a key generation with N > M", [keygen(profile(8, 7, 2, 3), (6, 7))]),
    ("B3 form admitted", "B3, the test that the form is admitted", [false(A, C2, same(flips(3, ("W", 1, 0))), form="unpacked")]),
    ("B7 a refusal ends the batch", "B7 alone, after an odd square (the check refuses)", [goes_on(), goes_on((0, 1))]),
    ("B17 slots from memory", "B17, slots from memory, by tags (the tag refuses)", [one_slot(TAG)]),
    ("B18 MACs first", "B18, MACs first, for s2 on blocks of three places, with three sums and six shut places", [on_blocks(3)]),
    ("A2 slots up to f + 1", "A2, slots up to f + 1, on full bundles of kept places", [split(profile(5, 5, 1, 3, split=True, lanes=5), (4,), (2, 3))]),
    ("B4 slots of carried wires", "B4, in the messages of a full bundle of kept places", [carry(full(A), C2, order=turned(5))]),
    ("B5 one slot for a gate", "B5, one slot for a gate, in the messages of full bundles of kept places", [leak(full(A), C2, more=every(5))]),
    ("B8 digest in covers", "B8, the digest in covers, on full bundles of kept places", [split(full(A, split=True), C2, to) for to in ((0, 1), (2, 3))]),
    ("B9 form of a reply", "B9, the form of a reply, on full bundles of kept places", [off(full(A, split=True), e) for e in (2, 16)]),
]
controls(check, table, idle, honest)
for name, play in [("a split reply on f + 1 slots among five", split(profile(5, 5, 1, 2, use=[0], split=True), (4,), (2, 3))), ("nine preparers on the family for nine", leak(NINE, (3, 6), dealer=1)),
                   ("carried wires in their slots", carry(A, C2, order=list)), ("a key generation with anchors", keygen(A, C2))]:
    net = Net(1)
    check("under all rules the judge reads the honest bundles and rules out no guess: %s" % name, not play(net) and net.judged > 0)
w = World(Net(1), B, (0, 1))
check("under all rules no point of a cheater is the value of a tag key in its slot", w.kid and all(w.p[c].store["key"][w.kid]["w"]["K", v, 1][1] != value(w, ("K", v, 1), K, 1) for c in w.C for v in w.good))
for T in (A, B):
    w = World(Net(1), T, C2)
    w.p[5].lie["tie"] = 1
    got = main(w, 5, lie=lambda st, v, m: m | {("e", 0, 0): (m["e", 0, 0] + view(w)["lam"][0]) % PR} if st == 2 else m)
    check("under all rules, a false tie with a note that makes up for it ends at the ideal proof, %s" % ("with folds" if T["fold"] else "with no fold"), not any(got.values()))
moves = [("a false square", 1, ("sq", 1, 0)), ("a false gate", 2, ("d", 2, 3)), ("a false level", 4, ("lev", "K", 1, 2)), ("a false level on residues", 4, ("lev", "P", 1, 1)), ("a false x", 6, ("x", "K", 2)), ("a false x on residues", 6, ("x", "P", 1))]
for name, rd, i in moves:
    for to in (None, (0, 1)):
        w = World(Net(3), profile(8, 7, 2, 3), (5, 6))
        got = main(w, outs=[7], lie=lambda st, v, m: m | {i: m[i] * 4 % PR if i[0] == "sq" else m[i] ^ 1} if st == rd and (to is None or v in to) else m)
        check("under all rules, %s, to %s: %d honest targets pass" % (name, "two" if to else "all", sum(bool(got[j]) for j in w.good)), not any(got[j] for j in w.good))
print("%d rows with %d plays, %d idle rows with %d plays; %d checks fail" % (len(table), sum(len(r[2]) for r in table), len(idle), sum(len(r[2]) for r in idle), len(bad)))
sys.exit(1 if bad else 0)
