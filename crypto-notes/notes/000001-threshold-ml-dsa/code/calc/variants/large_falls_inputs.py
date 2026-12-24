"""Batches and key generation of proofs/seed-engine-large-adaptive.md (Tables A and B) on holders that take messages, with falls.
Run: python3 code/calc/variants/large_falls_inputs.py (about five minutes).

Seven holders with two falls, or nine with three, on two slots. Dealings, slices, echoes, lists, link and check are real, with small check fields.
Each play of TABLE fails under all rules and works with the rules of its row dropped, and no play of IDLE works. Apart from its judge, a play reads the state of a holder once it has fallen,
and else its digests and names of wires only, which are public.
"""
from itertools import count, product
from math import comb

from _large_falls import *
from _inputs_kit import controls
from large_first_inputs import done, hand, hold, move, numbers, play, settle, solve, steer, zero_on

F, tally = BIG["F"], {}
names = lambda h, r: sum(h.w.p[0].tested(h.b(0), "y", r)[1:], [])      # the names only, which are public
slots = lambda pts: G("F").slots(np.asarray(pts)[..., None])
def coin(r, who, half=0): return G("E").slots(mm(np.concatenate([r.w.p[j].mem["wires"][r.g, ("kappa", half)]["pt"] for j in who], 1), G("E").through(0, who), 2).reshape(9, M, 8))[:, :8]


# ---- a list shows the masks of a response, and the response gives the key
def leak(how, c=BASE):
    """how: the second element of the list, its top coefficient, or a second list at Open or after a restart."""
    def run(n):
        w, got = Holders(n, c, bad=(0, 1)), []
        def listed(h):
            ph = h.pr.phases[h.at - 1]
            if "pts" in h.msgs[0]: got.append((np.concatenate(weigh(h.pr, h.on, "F", names(h, "F"), h.b(0)["lists"]["y"][0]), 1).T, np.array([h.view[ph][j]["pts"]["F"][:, 0] for j in range(M)]).T))
        r = Batch(w, "attempts", move={("stage", "list"): listed, ("stage", "form"): listed})
        if how == "restart":
            r.go(until="notes"); at, msgs, kept = r.at, r.msgs, [copy.deepcopy(p.mem, {id(b["pr"]): b["pr"] for b in p.mem["batches"].values()}) for p in w.p]
            r.go(until=("level", 0)); r.at, r.msgs = at, msgs
            for p, x in zip(w.p, kept): p.restart(x)
            r.move["notes"] = lambda h, pub: dict(notes=[bytes(32)] + pub["notes"][1:])
        if not done(r.go()): return False
        z = np.array([p.release(g=r.g, c=3) for p in w.p]).T; inv = pow(3, -1, Q)
        if how == "top":      # third differences, and the points of the cheaters
            d3 = lambda v: (v[..., 3] - 3 * v[..., 2] + 3 * v[..., 1] - v[..., 0]) * pow(6, -1, Q) % Q
            mu = solve(got[0][0], d3(got[0][1].astype(object)), Q)
            if mu is None: return False
            nodes = [0, -1, 1, 2]; cf = [pow(int(np.prod([a - b for b in nodes if b != a])), -1, Q) for a in nodes]
            top = [(int(d3(z[i].astype(object))) - int(mu[i])) * inv - sum(cf[2 + j] * int(w.p[j].store["lasting"][w.kid, ("s", i)]["pt"][0, 0]) for j in (0, 1)) for i in range(2)]
            return all((top[i] - cf[0] * int(w.key[i, 0]) - cf[1] * int(w.key[i, 1])) % Q == 0 for i in range(2))
        if how == "second": W, y = got[0][0][3:], slots(got[0][1][3:])
        elif len(got) < 2: return False
        else: W, y = (got[0][0] - got[1][0]) % Q, slots((got[0][1] - got[1][1]) % Q)
        mu = [solve(W, y[:, t], Q) for t in range(K)]
        return all(x is not None for x in mu) and ((slots(z) - np.array(mu).T) * inv % Q == w.key).all()
    return play(run)


def views(n):
    """Parties 5 and 6 get another first note. One blind stands in the lists on both views, so their difference gives the masks. The move reads lists, digests and the points of the cheaters only."""
    w, st = Holders(n, BASE, bad=(0, 1)), {}
    def split(h):
        for j in (5, 6): h.reps[j]["pub"] = dict(notes=[bytes(32)] + h.reps[j]["pub"]["notes"][1:])
    def listed(h):
        g = lambda j: h.b(j)["lists"]["y"][0]; xs = names(h, "F")      # each digest follows from the replies
        y = lambda who, at: np.array([(w.p[j].lists(dict(h.b(j), lists={}), "y", at) if j in w.bad else h.msgs[j])["pts"]["F"][:, 0] for j in who]).T
        full = lambda who: mm(y(who, g(who[-1])), G("F").through(0, who), Q); W = lambda j: np.concatenate(weigh(h.pr, h.on, "F", xs, g(j)), 1).T
        d = slots((full((0, 1, 2, 3)) - full((0, 1, 5, 6))) % Q); mu = [solve((W(2) - W(5)) % Q, d[:, t], Q) for t in range(K)]
        st["got"] = all(x is not None for x in mu) and (np.array(mu).T == slots(np.array([[h.b(j)["pt"][x][0, 0] for j in range(M)] for x in xs])) % Q).all()
    n.passed = Batch(w, "attempts", move={("stage", "notes"): split, ("stage", "list"): listed}).go().passed
    return st.get("got")


# ---- false points on the coin pass the test, and two sets of f + 1 read two coins
def unfit(how, c=BASE):
    """how: the coordinates of the coin that get an error at party 6, a search over the note of a cheater, a slice with the reply to the first level, or a reply for party 6 alone that runs through its own point."""
    def run(n):
        w, st, x = Holders(n, c, bad=(0, 1)), {}, ("kappa", 0)
        err = np.zeros((9, M, 8), np.int64); err[list(how) if isinstance(how, tuple) else [0], 6, 0] = 1
        def grind(h, pub):
            at = np.cumsum([0] + [h.pr.w[y]["n"] for y in names(h, "E")]); one, two = [at[i] for i, y in enumerate(names(h, "E")) if y == x]
            for i in range(3000):
                notes = [i.to_bytes(32, "little")] + pub["notes"][1:]; g = H("chain", h.at + 1, H("chain", h.at, h.b(0)["g"], dict(notes=notes)), {})
                if not any(KK.add(a[one], KK.sl(G("E").p[6], a[two])).any() for a in weigh(h.pr, h.on, "E", names(h, "E"), g)): break
            return dict(notes=notes)
        def own(h):
            part = "pub" if public(h.pr, h.pr.phases[h.at - 1], h.on) else "priv"; pts = h.reps[6][part]["pts"]
            seen = {r: mm(v.reshape(len(v), -1), G(r).through(0, tuple(range(D + 1))), RINGS[r].mod).reshape(len(v), M, -1)[:, 6] for r, v in pts.items()}
            h.reps[6][part] = dict(h.reps[6][part], pts={r: (v + (h.msgs[6]["pts"][r] - seen[r])[:, None]) % RINGS[r].mod for r, v in pts.items()})
        moves = {("stage", "deal"): lambda h: st.update(cut=h.cuts[x]) if how == "late" else h.shift(x, err, (6,))}
        if how == "own": moves["stage", "list" if c["attempts"] == "F" else "form"] = own
        if how == "grind": moves["notes"] = grind
        if how == "late": n.base, moves["stage", ("level", 0)] = True, lambda h: h.reps[6].update(slices={x: (st["cut"][:, 6] + err[:, 6]) % 2})
        r = Batch(w, "attempts", move=moves).go()
        return done(r) and (coin(r, (2, 3, 4)) != coin(r, (4, 5, 6))).any()
    return play(run)


# ---- weak rows, with weights 0 or 1. Three systems hold false copies, and each pair of weights is lucky for one of them
def systems(how, runs=40):
    """how: weights from the notes, from a reply that holds no points, or after a reply whose sum is held back. Where the weights read public points, the coordinator forms the reply of each system, hashes it and takes a lucky one."""
    def run(n):
        plain, n.early = F.rnd, "notes"
        F.rnd = lambda shape, *label: plain(shape, *label)[..., :1] % 2 * F.one if label[0] == "rows" else plain(shape, *label)
        try:
            for _ in range(runs):
                w, st = Holders(n, BASE, 9), {}; V = (0, 1, 2), (3, 4, 5), (6, 7, 8); g = G("F"); J = [tuple(j for j in range(9) if j not in v) for v in V]
                read = lambda S, at: RINGS["F"].lagrange(g.p[list(S[:5])], np.array(at)[:, None])[..., 0].astype(object)
                def off_(gaps):      # offsets at parties 3 to 8 that fit on each set, with these values in slot 0
                    rows = [np.r_[read(S, [S[5] + 1])[0], -1] for S in J] + [np.r_[read(S, [0])[0], 0] for S in J[:2]] + [np.r_[read(J[0], [-1 % Q])[0], 0]]
                    full = np.zeros((6, 9), object)
                    for i, (S, row) in enumerate(zip(J + J[:2] + J[:1], rows)): full[i, list(S)] = row
                    o = np.r_[0, 0, 0, solve(full[:, 3:], [0, 0, 0, *gaps, 0], Q)]
                    return o, [int(read(S, [0])[0] @ o[list(S[:5])] % Q) for S in J]
                third = lambda gaps: off_(gaps)[1][2]; a2 = -third((1, 0)) * pow(third((0, 1)), -1, Q) % Q; offs = [off_((1, a2)), off_((0, -a2 % Q))]
                def pick(h, digests):
                    l = [F.rnd((2,), "rows", "F", d)[:, 0] for d in digests]; i = next((i for i in range(3) if (int(l[i][0]) * offs[0][1][i] + int(l[i][1]) * offs[1][1][i]) % Q == 0), 0); w.fall(*V[i])
                    for (b, (o, _)), j in product(enumerate(offs), V[i]): move(h, ("x", b), j, (int(read(J[i], [j + 1])[0] @ o[list(J[i][:5])]) - int(o[j])) % Q)
                def listed(h):
                    b = h.b(0)
                    if how != "held":
                        m = h.view["list"]; reply = lambda S: {r: mm(np.stack([m[l]["pts"][r] for l in S], 1).reshape(len(x), -1), G(r).through(0, S), RINGS[r].mod).reshape(len(x), 9, -1)[:, :5] for r, x in m[0]["pts"].items()}
                        last = [H("chain", h.at - 1, b["g"], dict(pts=reply(S[:5])) if public(h.pr, "list", h.on) else {}) for S in J]
                        pick(h, last if h.on("weights last") else [b["gs"]["notes"]] * 3); return hand(h, "list", *h.again("list"))
                    pts = mm(np.stack([h.msgs[j]["pts"]["F"][:, 0] for j in J[0][:5]], 1), g.through(0, J[0][:5]), Q)[:, :5, None]      # public points name the first system
                    for j in range(9): h.reps[j].update(sum=None, priv={}, pub=dict(pts={"F": pts}) if public(h.pr, "list", h.on) else {})
                    st["held"] = 1
                def level(h):
                    if st.pop("held", 0):
                        pick(h, [h.b(0)["g"]] * 3); settle(h, "list")
                        if any(h.rid not in p.mem["batches"] for p in w.p): raise Over
                        h.msgs.update({j: w.p[j].check(h.b(j), "list", ("level", 0)) for j in w.bad}); h.at -= 1; h.step()
                moves = {("stage", "deal"): lambda h: [h.shift(("x", b), o.astype(np.int64).reshape(1, 9, 1), range(3, 9)) for b, (o, _) in enumerate(offs)], ("stage", "list"): listed, ("stage", ("level", 0)): level,
                         **{("z", b): lambda h, e, o=o: (e - [int(g.L[0, :, 0].astype(object) @ o % Q), 0]) % Q for b, (o, _) in enumerate(offs)}}
                r = Batch(w, "copies", move=moves).go()
                if not done(r) or all(r.out(("z", b))[0] == r.out(("x", b))[0] for b in range(2)): return False
            return True
        finally: F.rnd = plain
    return play(run)


# ---- notes of those who lag
def lag(c, bad=(), runs=1):
    """Some parties take their last slices and send their notes. The coordinator guesses the notes of the others, and fits their slices to the weights that follow.
    Those whose notes miss the guess fall, two at most, and the guess takes the place of their notes. Under (W) four lag, and four false squares cancel in the rows.
    Under (F) five lag, and seven single wires get the degree of packed ones, which cancels in the test."""
    def run(n):
        first = c["kits"] == "F"; early, k = ((0, 1), 7) if first else ((0, 1, 2), 4)
        for _ in range(runs):
            w = Holders(n, c, bad=bad); guess = {j: bytes(32) for j in range(len(early), M)}
            def last(h):
                sent = [x["note"] for x in h.give(*early).values()]; g = H("chain", h.at, h.b(0)["g"], dict(notes=sent + list(guess.values())))      # the digest follows from the replies
                if first:
                    xs = names(h, "F"); at = np.cumsum([0] + [h.pr.w[y]["n"] for y in xs]); up = [at[i] for i, y in enumerate(xs) if y[0] == "z"][k:]
                    a = np.concatenate(weigh(h.pr, h.on, "F", xs, H("chain", h.at + 1, g, {})), 1)[up]
                else: a = F.rnd((k,), "rows", "F", g)
                shape = zero_on((-1,) * first + early, Q).astype(object)
                for i, e in enumerate(np.r_[solve(a[:-1].T, -a[-1] % Q, Q), 1]): h.shift(("z", i), (int(e) * shape % Q).astype(np.int64).reshape(1, M, 1), guess)
            def notes(h, pub):
                miss = [j for j in guess if pub["notes"][j] != guess[j] and j not in w.bad]; w.fall(*miss[:f - len(w.bad)])
                return dict(notes=pub["notes"][:len(early)] + list(guess.values()))
            r = Batch(w, *(("copies",) if first else ("squares",)), move={("stage", 2): last, "notes": notes}, **(dict(n=k) if first else {})).go()
            if not done(r): continue
            read = lambda x, who: int(RINGS["F"].lagrange(G("F").p[who], G("F").a[:1])[0, :, 0].astype(object) @ [int(w.p[j].mem["wires"][r.g, x]["pt"][0, 0]) for j in who] % Q)
            if all(read(("z", i), w.good[:3]) != read(("z", i), w.good[-3:]) if first else (r.out(("z", i)) != r.out(("x", i)).astype(object) ** 2 % Q).all() for i in range(k)): return True
        return False
    return play(run)


# ---- ties
def link_coin(how, basis):
    """Errors at party 6 on these coordinates of the first coin of the link, a run of nine under layout 3. The move works if all pass the test on points that do not fit."""
    def run(n):
        w, st, x = Holders(n, dict(BASE, basis=basis), bad=(0, 1)), {}, ("coin", 0)
        err = np.zeros((9, M, 8), np.int64); err[list(how), 6, 0] = 1
        read = lambda who: G("E").slots(mm(np.concatenate([st[j] for j in who], 1), G("E").through(0, who), 2).reshape(9, M, 8))[:, :8]
        moves = {("stage", "deal"): lambda h: h.shift(x, err, (6,)), ("stage", "blind"): lambda h: st.update({j: h.b(j)["pt"][x] for j in w.good})}
        Batch(w, "keys", tie=True, move=moves).go()
        return bool(st) and (read((2, 3, 4)) != read((4, 5, 6))).any()
    return play(run)


def late_tie(c, runs=8):
    """A weak link, with one sum and weights 0 or 1. A fallen dealer turns one bit, and the mask of its sum has two systems. Each weight is lucky for one of them."""
    def run(n):
        old = SUMS["F"], FA.lam; SUMS["F"], FA.lam = (Q, 23, 1, 30), lambda rid, view, i, r: old[1](rid, view, i, r) % 2
        try:
            for _ in range(runs):
                w, st, x, V = Holders(n, c, 9, bad=(3,)), {}, ("nu", 3, "F"), ((7, 8), (0, 1))
                w.p[3].lie = {("bit", 0): lambda s, b, v: v ^ sel([0], 8)}
                def deal(h):
                    gap = 2 * (int(h.b(3)["own"]["xi", 0][0, 0]) % 2) - 1
                    st["P"] = (zero_on((2, 4, 5, 6), Q).astype(object) * gap * pow(zero_on((2, 4, 5, 6), Q, 0), -1, Q) % Q).astype(np.int64); h.shift(x, st["P"].reshape(1, M, 1), V[0])
                def pick(h, i):
                    w.fall(*V[i]); st["i"] = i
                    for j in V[i] + (3,) * i: move(h, x, j, (2 * i - 1) * int(st["P"][j]) % Q)
                def stage(h, ph):
                    if "i" in st: return
                    if ph == "list": pick(h, 0); hand(h, ph, *h.again(ph))      # the list comes before the coin, so it must choose now
                    elif ("coin", 0) in h.view: pick(h, int(FA.lam(h.rid, h.view, 0, "F")[0, 0]))
                r = Batch(w, "keys", tie=True, move={("stage", "deal"): deal, **{("stage", ph): lambda h, ph=ph: stage(h, ph) for ph in ["list", *range(2, 12)]}}).go()
                if not done(r) or numbers(r, "F")[0] == r.out(("xi", 0))[0]: return False
            return True
        finally: SUMS["F"], FA.lam = old
    return play(run)


# ---- key generation
def three(packed, runs=10):
    """Among seven, offsets at parties 2 and 3 fit degree three on three sets of five. The coordinator sees the sum for rho, takes the least of three values, and the two parties outside this set fall."""
    def run(n):
        for _ in range(runs):
            w, st, V = Holders(n, bad=()), {}, ((0, 5), (1, 4), (2, 3)); c = int(n.rng.integers(1, Q))
            fit = [lambda at=None: 3 * c * zero_on((1, 4, 6), Q, at) % Q, lambda at=None: c * zero_on((0, 5, 6), Q, at) % Q, lambda at=None: 0 * zero_on((), Q, at)]
            o = fit[0]() * np.isin(range(M), V[2])
            def reply(h, e):
                low = int(e[0]) - int(G("F").L[0, :, 0].astype(object) @ o); st["all"] = [(low + p(0)) % Q for p in fit]; i = int(np.argmin(st["all"])); w.fall(*V[i])
                for j in V[i]: move(h, "r", j, int(fit[i]()[j] - o[j]) % Q)
                return np.array([st["all"][i], 0])
            r = Batch(w, "keys", packed=packed, move={("stage", "deal"): lambda h: h.shift("r", o.reshape(1, M, 1), V[2]), "rho": reply}).go()
            if not done(r) or len(set(st["all"])) < 3 or not r.view["rho"][0] == r.out("r")[0] == min(st["all"]): return False
        return True
    return play(run)


def turns(c):
    """The coordinator takes the notes of the further test for those of the check, and fits the last slices to the weights of the rows."""
    def run(n):
        w, st = Holders(n, c, 9, bad=(0, 1, 2)), {}
        def fit(i):
            def reply(h, e):
                a = F.rnd((7,), "rows", "F", H("chain", h.at + 1, H("chain", h.at, h.b(0)["g"], {}), dict(notes=st["notes"])))
                return (e + [np.r_[1, solve(a[4:].T, -a[3] % Q, Q)][i], 0]) % Q
            return reply
        moves = {("stage", "note k"): lambda h: st.update(notes=h.reps[0]["pub"]["notes"]), "notes": lambda h, pub: dict(notes=st["notes"][:3] + pub["notes"][3:]), **{("copy", i): fit(i) for i in range(4)}}
        r = Batch(w, "keys", turns=4, move=moves).go()
        return done(r) and r.out(("copy", 0))[0] != r.out(("s", 0))[0]
    return play(run)


def det(m):
    m, d = [[int(x) % Q for x in row] for row in m], 1
    for c in range(len(m)):
        at = next((i for i in range(c, len(m)) if m[i][c]), None)
        if at is None: return 0
        if at != c: m[c], m[at], d = m[at], m[c], -d
        d, inv = d * m[c][c] % Q, pow(m[c][c], -1, Q)
        for i in range(c + 1, len(m)): k = m[i][c] * inv % Q; m[i] = [(x - k * y) % Q for x, y in zip(m[i], m[c])]
    return d
def common(a, b):
    """The monic gcd of two polynomials modulo Q, with the highest coefficient first."""
    cut = lambda p: p[next((i for i, x in enumerate(p) if x), len(p)):]
    a, b = cut([int(x) for x in a]), cut([int(x) for x in b])
    while b:
        while len(a) >= len(b): k = a[0] * pow(b[0], -1, Q); a = cut([(x - k * y) % Q for x, y in zip(a, b + [0] * (len(a) - len(b)))])
        a, b = b, a
    return [x * pow(a[0], -1, Q) % Q for x in a]


def one_blind(n):
    """An honest run. The difference of both lists shows twelve residues if one blind stands in both. Open and the sums of the levels fix y0 and the masks on a guess,
    so for each s1 the residues are affine in ten unknowns, and two minors share the true s1 as a root. The move reads lists, replies and the points of the cheaters only."""
    C = (0, 1, 2); w, st = Holders(n, BASE, 9, bad=C), {}
    def listed(h):
        k = "k" if h.pr.phases[h.at - 1] == "list k" else "y"; _, xs, up = w.p[0].tested(h.b(0), k, "F")
        st[k] = xs, up, np.concatenate(weigh(h.pr, h.on, "F", xs + up, h.b(0)["lists"][k][0]), 1), np.stack([h.msgs[j]["pts"]["F"][:, 0] for j in range(M)], 1)
    def last(h): st.update(mu=np.stack([h.msgs[j]["pts"]["F"] for j in range(M)], 1), at={x: np.stack([h.b(j)["pt"][x][:, 0] for j in C], 1) for x in h.b(0)["pt"]}, gs=dict(h.b(0)["gs"]), v=dict(h.b(0)["view"]))
    r = Batch(w, "keys", move={("stage", "list k"): listed, ("stage", "form"): listed, ("stage", "last"): last}).go()
    if not done(r): return False
    pr, v, gs, g, blank = r.pr, st["v"], st["gs"], G("F"), [Signer(n, j, {}, True) for j in range(M)]; a = [int(A(0, i)(v)[0]) for i in range(3)]
    for p in blank: p.pads = lambda b, r, shape, name, panel=None: np.zeros(shape, np.int64)      # the pads cancel in each sum
    poly = lambda x, s: g.poly(np.array(s, np.int64).reshape(len(st["at"][x]), -1) % Q, st["at"][x], pr.w[x]["single"], C)
    (c0, c1), (d0, d1), s2 = basis("F", 2, gs["level", 0]), basis("F", 2, gs["level", 1]), lambda s0, s1: (int(v["t", 0][0]) - a[0] * s0 - a[1] * s1) * pow(a[2], -1, Q) % Q
    def gap(s1, u):      # u holds s0, x0 (six) and beta (three)
        s0 = int(u[0]); pt = {x: poly(x, s) for x, s in {("s", 0): [s0], ("s", 1): [s1], ("s", 2): [s2(s0, s1)], "z": [s0 * s1 % Q], "r": [v["rho"][0]], ("x0", "F"): u[1:7], ("beta", "F"): np.repeat(u[7:], 2)}.items()}
        y0 = [F.lm(F.sub(F.lm(F.sub(v["form"]["shown"]["F"][t, 0], F.lm(d1, c1) * int(x) % Q), F.inv(d0)), c0), F.inv(c1)) for t, x in enumerate(g.slots(pt["s", 1])[0])]
        pt["y0", "F"], pt["mu", "F"], pt["masks", "F"] = poly(("y0", "F"), np.array(y0).T), st["mu"], np.zeros((6, M, 1), np.int64)
        bs = [dict(pr=pr, view=v, st={}, at=0, pt={x: y[:, j] for x, y in pt.items()}) for j in range(M)]
        hs = [sum(FA.Holder.check(p, dict(b, g=gs[d]), d, ("level", i))["terms"]["F"] for p, b in zip(blank, bs)) for i, d in enumerate(("notes", ("level", 0)))]
        pt["masks", "F"] = poly(("masks", "F"), np.concatenate([((h - v["level", i]["F"]) % Q).T for i, h in enumerate(hs)])); pt.update({x: poly(x, np.zeros(6)) for x in st["y"][0] if x not in pt})
        form = lambda k: mm(st[k][2].T, np.concatenate([pt[x][..., 0] for x in st[k][0]] + [pt[x][..., 0] * g.p[:, 0] % Q for x in st[k][1]]), Q)
        return g.slots(((st["y"][3] - st["k"][3] - form("y") + form("k")) % Q)[..., None]).ravel()
    def eqs(s1): z = gap(s1, np.zeros(10, np.int64)); return np.array([(gap(s1, e) - z) % Q for e in np.eye(10, dtype=np.int64)] + [z]).T
    ms, V = [eqs(x) for x in range(16)], [[pow(x, 15 - i, Q) for i in range(16)] for x in range(16)]
    root = common(*[solve(V, [det(np.delete(m, i, 0)) for m in ms], Q) for i in (0, 11)])
    if len(root) != 2: return False
    s1 = -root[1] % Q; m = eqs(s1); u = solve(m[:, :10], -m[:, 10] % Q, Q)
    return u is not None and [int(u[0]), s1, s2(int(u[0]), s1)] == [int(r.out(("s", i))[0]) for i in range(3)]


def failed_test(n, lie=False):
    """lie: the coordinator turns a reply that fails the test into one that meets it, since 10 is no square."""
    w, n.shown = Holders(n, bad=(0, 1)), 0
    for _ in range(8):
        r = Batch(w, "keys", test=True, move={"bit": lambda h, e: e if square(e[0]) else e * 10 % Q} if lie else {}).go()
        n.shown += "rho" in r.shown and not square(r.shown["bit"][0])
        if done(r) and not square(r.out(("s", 0))[0]): return True
    return False


def two_profiles(n): return done(Batch(Holders(n, dict(BASE, theorem=9), other={j: dict(BASE, hashed=True) for j in (4, 5, 6)}), "keys", tie=True).go())
def one_coin(n): r = Batch(Holders(n, dict(BASE, Q2=True), bad=(0, 1)), "attempts").go(); return done(r) and (coin(r, (2, 3, 4)) == coin(r, (2, 3, 4), 1)).all()
def moved(n, c=BASE):
    r = Batch(Holders(n, dict(c, forms="b"), bad=(0, 1)), "inputs", move={("stage", 2): lambda h: h.shift("la", h.bend("F", [1, 0], (3,)), range(M))}).go()
    return done(r) and list(r.out("la")) != [5, 6]
def echo_again(n):
    st = {}
    return done(Batch(Holders(n), "attempts", move={("stage", "echo n"): lambda h: st.update({j: x["sum"] for j, x in h.reps.items()}), ("stage", "echo"): lambda h: [h.reps[j].update(sum=st[j]) for j in st]}).go())
def stalls(c, rule="attempts", **a):
    def run(n):
        try: return Batch(Holders(n, c), rule, **a).go().passed < M
        except Over: return True
    return run


def honest(c, m, rule, falls=None, **a):
    def run(n):
        w = Holders(n, c, m)
        for i in count():      # a key that fails its test shows no rho
            r = Batch(w, rule, move={("stage", falls): lambda h: w.fall(*range(f))}, **a).go()
            if done(r) or not a.get("test") or "rho" in r.shown or i > 40: break
        tally[r.pr.c["form"]] = tally.get(r.pr.c["form"], 0) + 1
        if not done(r): return False
        if rule == "copies": return all(r.out(("z", b))[0] == r.out(("x", b))[0] for b in range(2))
        if rule == "keys":
            s = [int(r.out(("s", i))[0]) for i in range(3)]
            return r.view["rho"][0] == r.out("r")[0] and r.view["t", 0][0] == sum(int(A(0, i)(r.view)[0]) * x for i, x in enumerate(s)) % Q and r.out("z")[0] == s[0] * s[1] % Q and all(r.out(("copy", i))[0] == s[i] for i in range(2))
        halves, sets = range(1 + c["Q2"]), (tuple(w.good[:f + 1]), tuple(w.good[-f - 1:])); mu = np.array([r.out(("mu", i)) for i in range(2)])
        ok = all((coin(r, sets[0], h) == coin(r, sets[1], h)).all() for h in halves) and (r.out("u") == r.out("x") * w.small % P).all() and (r.out("z") == r.out("a") * r.out("b")).all()
        return ok and (slots(np.array([p.release(g=r.g, c=3) for p in w.p]).T) == (mu + 3 * w.key) % Q).all() and w.p[-1].release(g=r.g, c=4) is None
    return run


WIDE, LONG, BEHIND = dict(BASE, attempts="W", kits="W"), dict(BASE, theorem=9, Q1=True, Q2=True), dict(BASE, keys="F'", K=False)
NARROW = POWERS[[0, 0, 2, 3, 4, 5, 6, 7, 8]]      # no basis
HONEST = [honest(c, m, rule, falls, **a) for c in (PLAIN, WIDE, BASE) for m in (7, 9) for rule, a, falls in (("attempts", {}, None), ("attempts", {}, "notes"), ("copies", {}, "echo"))]
HONEST += [honest(c, m, "keys", falls, tie=True, test=True, turns=2) for c in (PLAIN, BASE, BEHIND) for m, falls in ((7, None), (9, None), (9, 4))]
HONEST += [honest(c, 7, "attempts", 2) for c in (LONG, dict(LONG, attempts="W"), dict(BASE, basis=POWERS), dict(BASE, hashed=True))] + [honest(c, 9, "keys", turns=2) for c in (LONG, dict(BASE, hashed=True))]
RHO, KEY, TWO, COPY = "rho is the smaller of two values in ten runs", "a response gives the key", "two sets of f + 1 read two coins", "false copies pass weak rows in forty runs"
TABLE = [
    ("fields in the name", "A1: holders under two profiles store one key", [play(two_profiles)]),
    ("no field from a request", "A1: " + RHO, [steer(BASE, 9, over=dict(K=False))]),
    ("own rows only", "A1: honest profiles are refused", [stalls(c) for c in (PLAIN, WIDE, BASE)]),
    ("way to the key", "A2: " + RHO, [steer(dict(BASE, way="dealer", K=False), 9), steer(dict(PLAIN, way="lists", K=False), 9)]),
    ("K named", "A2: " + RHO, [steer(dict(BASE, K=False), 9)]),
    ("turns before the notes", "A2: an honest key generation under (F') is refused", [stalls(BEHIND, "keys", tie=True, turns=2)]),
    ("size of the test", "A3: " + TWO, [unfit("grind", dict(BASE, width=dict(keys=2, attempts=0, kits=2)))]),
    ("no form b or c", "A5: a late input moves", [play(moved)]),
    ("layouts with no tie, basis of the test", "A5, B3: false points on a coin of the link pass the test", [link_coin((0, 1), NARROW)]),
    ("bytes of its own for each note", "A12: false turns are stored", [turns(BASE), turns(LONG)]),
    ("bytes of its own for each note, a label for each test", "A12: false turns are stored on notes from F", [turns(dict(BASE, hashed=True))]),
    ("length of a note", "A12, notes of two bits: after guessed notes and late falls false squares pass under (W), and single wires that do not fit under (F), within forty runs", [lag(WIDE, runs=40), lag(BASE, runs=40)]),
    ("no batch comes back", "A14: " + KEY, [leak("restart")]),
    ("single wires", "B1: " + RHO, [steer(BASE, 7, packed=True)]),
    ("single wires", "B1: rho is the least of three values in ten runs", [three(True)]),
    ("blind in the ring of the test", "B2: " + KEY, [leak("second"), leak("second", WIDE)]),
    ("packed blind", "B2: a response gives a sum on the slots of each wire of the key", [leak("top"), leak("top", WIDE), leak("top", PLAIN)]),
    ("a blind for each list", "B2: both lists of an honest run give the stored key", [one_blind] * 2),
    ("all coordinates", "B3: " + TWO, [unfit((1,)), unfit((1,), WIDE)]),
    ("a weight for each coordinate", "B3: " + TWO, [unfit((0, 1)), unfit((0, 1), WIDE)]),
    ("basis of the test", "B3: " + TWO, [unfit((0, 1), dict(BASE, basis=NARROW))]),
    ("weights last", "B4, B7: " + COPY, [systems("notes")]),
    ("sum of echo n", "B5: lists on two views show both masks", [play(views)] * 2),
    ("points in the public reply", "B6: " + COPY, [systems("private")]),
    ("pass before the first level, points in the public reply", "B6, B7: " + COPY + ", with falls after the first level", [systems("held")]),
    ("own point at y, MACs at y", "B6: " + TWO, [unfit((0,))]),
    ("MACs at y, points in the public reply", "B6: " + TWO + ", on a reply for one party", [unfit("own")]),
    ("MACs at form", "D17 of the engine, on private points under (W) and as printed: " + TWO, [unfit("own", WIDE), unfit("own", PLAIN)]),
    ("y listed once", "B8: " + KEY, [leak("again")]),
    ("no late slice, slices in their round", "B8, and D3 of the engine on the round of a slice: " + TWO, [unfit("late")]),
    ("bit before rho", "B10: a key that fails its test is stored", [failed_test]),
    ("rows of open places", "D14 of the engine, no rows of open places: the same, on a false reply to the key test", [lambda n: failed_test(n, True)]),
    ("pass before rho", "B10: " + RHO, [steer(BASE, 9, ph="list k", how=how) for how in ("wait", "held")]),
    ("two wires for the coin", "B11: both halves of the coin are equal", [one_coin]),
]
IDLE = [
    ("layouts with no tie", "the bar on layout 3 beside a tie", [link_coin((0,), POWERS), link_coin((0, 1), POWERS), link_coin((0, 1), NARROW)]),
    ("a note drawn in its act", "a note drawn in its act", [turns(BASE)]),
    ("a label for each test", "a label for each test", [turns(dict(BASE, hashed=True))]),
    ("bytes of its own for each note", "bytes of its own for each note, on notes from F", [turns(dict(BASE, hashed=True))]),
    ("fresh notes for 9", "fresh notes for Theorem 9", [turns(dict(BASE, theorem=9, hashed=True))]),
    ("names of echoes", "names of echoes", [echo_again]),
    ("own point at y", "the own point in the list of y", [unfit((0,))]),
    ("MACs at y", "the MACs on the list of y", [unfit((0,)), unfit("own")]),
    ("pass before the first level", "the pass before the first level", [systems("held")]),
    ("no late slice", "the bar on a later slice, for a slice at the first level", [unfit("late")]),
    ("slices in their round", "D3 of the engine on the round of a slice, for a slice at the first level under (F)", [unfit("late")]),
]

if __name__ == "__main__":
    MINE.update(r for row in TABLE + IDLE for r in row[0].split(", "))
    fails = []
    check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    controls(check, TABLE, IDLE, HONEST, Rig)
    check("the move on a weak link works as printed, under (W) and under (F) without its bar, and fails under (F')", late_tie(PLAIN)(Rig(0)) and late_tie(BASE)(Rig(0)) and late_tie(dict(BASE, keys="F"))(Rig(0, ["F with no tie"])) and not late_tie(BEHIND)(Rig(0)))
    one, both = Rig(0, ["basis of the test"]), Rig(0, ["layouts with no tie", "basis of the test"])
    check("the move on a coin of the link fails without the basis alone, and without both rules the last list ends the batch", not link_coin((0, 1), NARROW)(one) and link_coin((0, 1), NARROW)(both) and {x[2] for x in both.refused} == {"last sum"})
    one, split = Rig(0, ["points in the public reply"]), Rig(0, ["sum of echo n"])
    check("without public points alone the pass refuses a reply whose sum is held back", not systems("held")(one) and {x[2] for x in one.refused} == {"pass before the first level"})
    check("without the echo on the notes the masks show in a batch that no holder passes", views(split) and split.passed == 0)
    for text, move_, drop in (("(K), among nine", steer(BASE, 9), []), ("single wires, among seven", steer(BASE, 7), []), ("single wires, on three sets", three(False), []), ("the size of the test", unfit("grind"), []),
                              ("a basis", unfit((0, 1), dict(BASE, basis=POWERS)), []), ("form (b) under (W), with no bar", play(lambda n: moved(n, WIDE)), ["no form b or c"])):
        n = Rig(0, drop); won = move_(n)      # above, these controls end at the refusal of a profile or request
        check("on a profile with %s the same move fails, at: %s" % (text, ", ".join(sorted({x[2] for x in n.refused}))), not won and n.refused)
    n = Rig(0); won = failed_test(n, True)
    check("under all rules a false reply to the key test lets rho open in %d of 8 runs, and the last list ends each of them" % n.shown, not won and n.shown and [x[2] for x in n.refused] == ["last sum"] * 5 * n.shown)
    for text, c, k in (("(W), four lag", WIDE, 4), ("(F), five lag", BASE, 5)):
        got, aim = [sum(lag(c, bad)(Rig(i, ["length of a note"])) for i in range(400)) for bad in ((), (5, 6))], [400 * sum(comb(k, i) * 3 ** i for i in range(3)) / 4 ** k, 400 / 4 ** (k - 2)]
        check("notes of two bits under %s, and %d of their notes must be met: the move works in %d of 400 single runs with late falls, and in %d if two of them fall first; %.0f and %.0f are expected" % (text, k - 2, *got, *aim),
              got[0] > 2 * got[1] and all(abs(x - y) < 3 * y ** 0.5 for x, y in zip(got, aim)))
    print("under (F') the false tie passes the weak link in %d of 16 single runs" % sum(late_tie(BEHIND, 1)(Rig(i)) for i in range(16)))
    print("under all rules, false copies pass weak rows in %d of 40 single runs" % sum(systems("private", 1)(Rig(i)) for i in range(40)))
    print("%d rows with %d plays, %d idle rows, %d honest runs; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(HONEST), len(fails)))
    raise SystemExit(bool(fails))
