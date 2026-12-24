"""Batches and key generation of proofs/large-others-adaptive.md (Tables A and B) on holders that take messages, with falls.
Run: python3 code/calc/variants/large_first_inputs.py (three to five minutes).

Seven holders with two falls, or nine with three, on two slots. Dealings, slices, echoes, lists, link and check are real, with small check fields. Pair keys are dealt, and no signer runs.
Each play fails under all rules. With the rules of its row dropped, each play of TABLE works but for one of three fitted trees, and no play of IDLE works.
Where a rule refuses a profile or a program, the same move also runs on the nearest one that is admitted (ADMITTED). Apart from its judge and the opening in quotients(), a play reads the state of a holder once it has fallen, and else its digests only, which are public.
"""
from itertools import product

from _first_engine import *
from _inputs_kit import controls
from _large_rings import echelon

F, tally = BIG["F"], {}


def solve(A, b, m, one=True):
    """The one x with A x = b modulo the prime m, or any such x if one is false, or None."""
    A, n, piv, x = [[int(v) % m for v in row] + [int(y) % m] for row, y in zip(A, b)], len(A[0]), [], np.zeros(len(A[0]), np.int64)
    for c in range(n):
        k = len(piv); at = next((i for i in range(k, len(A)) if A[i][c]), None)
        if at is None and one: return None
        if at is None: continue
        A[k], A[at] = A[at], A[k]; inv = pow(A[k][c], -1, m); A[k] = [v * inv % m for v in A[k]]
        A = [row if i == k else [(v - row[c] * u) % m for v, u in zip(row, A[k])] for i, row in enumerate(A)]; piv.append(c)
    x[piv] = [row[n] for row in A[:len(piv)]]
    return None if any(row[n] for row in A[len(piv):]) else x


def play(fn):
    def run(n):
        try: return fn(n)
        except Over: return False
    return run


def zero_on(who, mod, at=None):
    """Points of the polynomial with these roots, at all parties or at one place."""
    ev = lambda x: int(np.prod([(x - j - 1) % mod for j in who], dtype=object)) % mod
    return ev(at) if at is not None else np.array([ev(j + 1) for j in range(M)])


def done(r): return r.passed == len(r.w.good)
def move(r, x, j, by, mod=Q): r.b(j)["pt"][x] = (r.b(j)["pt"][x] + by) % mod
def hand(h, ph, pts, sums, who=None):
    for j in who or range(M): h.reps[j].update(sum=sums[j], **({"pub": dict(h.reps[j]["pub"], pts=pts)} if public(h.pr, ph, h.on) else {"priv": dict(pts=pts)}))
def hold(h, ph):
    """Replies to a list with no sum of MACs, and with points only where they are public."""
    for j in range(M): h.reps[j].update(sum=None, priv={})
def settle(h, ph):
    pts, sums = h.again(ph)
    for j in range(M): h.w.p[j].settle(rid=h.rid, sum=sums[j], pts=pts)


# ---- points on two systems: the adversary sees the sum, picks the smaller value and corrupts those who do not fit
def steer(c, m, x="r", ph=None, how=None, mid=None, runs=10, **a):
    """ph names the list that stands before the place. how: wait (for the sum of MACs, where the holders go on without it), held (the same in each case), pass (lists as they come), own (a list through each own point, where no MAC covers it), each (the same in each case), early or fake (notes known before the slices)."""
    def run(n):
        for _ in range(runs):
            w = Group(n, c, m); V, mid_ = (tuple(range(M - f, M)), tuple(range(f))), mid or range(f, M - f); st, place = {}, "rho" if x == "r" else ("t", 0)
            if mid: V = (tuple(j for j in range(M) if j not in mid), ())
            shape, step_ = zero_on(mid_, Q), zero_on(mid_, Q, 0); L = G("F").L[0, :, 0]
            def pick(h, i):
                w.fall(*V[i][:f]); st["i"] = i
                for (y, cf), j in product(st["c"].items(), V[i][:f]): move(h, y, j, (2 * i - 1) * cf * int(shape[j]) % Q)
            def deal(h):
                st["c"] = {x: int(n.rng.integers(1, Q))}
                if how in ("early", "fake"):
                    notes = [h.msgs[j].get("early", bytes(32)) if how == "early" else bytes(32) for j in range(M)]; g = h.rid
                    for i, pub in enumerate(({}, {}, dict(notes=notes), {})): g = H("chain", i, g, pub)
                    N = len(h.pr.read); a_ = [F.rnd((2 * N,), "form", "F", i, g) for i in range(2)]; W = np.concatenate([u[k:k + N].T for u in a_ for k in (0, N)]); at = [i for i, y in enumerate(h.pr.read) if y not in (x, ("s", 0), ("s", 1))]
                    st["c"].update(zip([h.pr.read[i] for i in at], map(int, solve(W[:, at], -W[:, 0] * st["c"][x] % Q, Q))))
                for y, cf in st["c"].items(): h.shift(y, (cf * shape.astype(object) % Q).astype(np.int64).reshape(1, M, 1), V[0])
            def listed(h):
                rule = "pass before rho" if ph == "list k" else "pass before the coin"
                if how == "held" or how == "wait" and not h.on(rule): st["owed"] = 1; return hold(h, ph)
                if how == "each" or how == "own" and not h.on("MACs at k"):
                    for j in V[0]:
                        pts = h.reps[j]["priv"]["pts"]["F"]; mine = mm(pts[..., 0], G("F").through(0, tuple(range(D + 1))), Q)[:, j]
                        h.reps[j]["priv"] = dict(pts={"F": (pts + (h.msgs[j]["pts"]["F"][:, 0] - mine)[:, None, None]) % Q})
                elif how in ("wait", "own"): pick(h, 0); hand(h, ph, *h.again(ph))      # under the rules it must choose now
            def reply(h, e):
                cf = st["c"][x] * (1 if x == "r" else int(A(0, 2)(h.view)[0])) % Q; low = int(e[0]) if "i" in st else (int(e[0]) - cf * sum(int(L[j]) * int(shape[j]) for j in V[0])) % Q
                st["both"] = low, (low + cf * step_) % Q
                if "i" not in st: pick(h, int(st["both"][1] < low))
                return np.array([st["both"][st["i"]], 0])
            moves = {("stage", "deal"): deal, place: reply, ("stage", ph): listed, ("stage", 3 + (x != "r")): lambda h: st.pop("owed", 0) and settle(h, ph)}
            if how == "fake": moves["note k"] = lambda h, pub: dict(notes=[bytes(32)] * M)
            r = Batch(w, "keys", move=moves, **a).go()
            if not done(r) or r.view[place][0] != min(st["both"]): return False
            true = r.out("r")[0] if x == "r" else sum(int(A(0, i)(r.view)[0]) * int(r.out(y)[0]) for i, y in enumerate(r.pr.read[1:])) % Q
            if true != r.view[place][0]: return False
        return True
    return play(run)


# ---- the list of the further test shows the key
def key_shows(how):
    """how: first or second element of the list, top coefficient, or two views. On two views the key generation fails, and the move works if six sums give the values of the four tested wires."""
    def run(n):
        w, st = Group(n, PRINTED, 9), {}
        def split(h):
            for j in (6, 7, 8): h.reps[j]["pub"] = dict(notes=[bytes(32)] + h.reps[j]["pub"]["notes"][1:])
        def listed(h):
            w.fall(0, 1, 2); xs = h.pr.read; N = len(xs); lag = lambda who, at: RINGS["F"].lagrange(G("F").p[list(who)], np.array([[at]]))[0, :, 0].astype(object)
            wt = lambda g, i: F.rnd((2 * N,), "form", "F", i, g).astype(object); g = lambda j: h.b(j)["lists"]["k"][0]
            y = lambda who, gg: np.array([(h.msgs[j] if j > 2 else w.p[j].lists(dict(h.b(j), lists={}), "k", gg))["pts"]["F"][:, 0] for j in who], object)
            if how == "top":      # the fourth difference of the list is a sum of third differences of the wires
                d4 = lambda v: (v[0] - 4 * v[1] + 6 * v[2] - 4 * v[3] + v[4]) * pow(24, -1, Q) % Q; d3 = lambda v: (v[3] - 3 * v[2] + 3 * v[1] - v[0]) * pow(6, -1, Q) % Q
                known = np.array([d3([0] + [int(h.b(j)["pt"][x][0, 0]) for j in range(3)]) for x in xs], object); a = wt(g(3), 0)[N:]
                st["eq"] = a.T * d3([1, 0, 0, 0]) % Q, (d4(y(range(5), g(3)))[:3] - known @ a) % Q
            elif how == "views":
                who = (0, 1, 2, 3, 4), (0, 1, 2, 6, 7); v = [lag(u, 0) @ y(u, g(u[-1])) % Q for u in who]
                W, true = np.concatenate([(wt(g(3), i) - wt(g(6), i))[:N].T % Q for i in range(2)]), np.array([lag((3, 4, 5, 6), 0) @ np.array([int(h.b(j)["pt"][x][0, 0]) for j in (3, 4, 5, 6)], object) % Q for x in xs], object)
                got = solve(W, (v[0] - v[1]) % Q, Q); st["sums"] = got is not None and list(got) == list(true)
            else: i = how == "second"; st["eq"] = wt(g(3), int(i))[:N].T, (lag(range(5), 0) @ y(range(5), g(3)) % Q)[3 * i:3 * i + 3]
        r = Batch(w, "keys", move={("stage", "list k"): listed, **({("stage", "note k"): split} if how == "views" else {})}).go()
        if how == "views": return st.get("sums") and not r.passed
        if not done(r): return False
        W, v = st["eq"]; at = r.pr.read.index("r"); s = solve(np.delete(W, at, 1), (v - W[:, at] * int(r.view["rho"][0])) % Q, Q)
        return s is not None and list(s) == [r.out(x)[0] for x in r.pr.read if x != "r"]
    return play(run)


# ---- rho is named by the coordinator
def late_slice(n):
    st = {}
    def third(h):
        poly = G("F").poly(np.array([[-h.shown["rho"][0] % Q]]), np.zeros((1, f), np.int64), True)
        for j in range(M): h.reps[j]["slices"] = {"r": (st["cut"][:, j] + poly[:, j]) % Q}
    r = Batch(Group(n), "keys", tie=True, move={("stage", "deal"): lambda h: st.update(cut=h.cuts["r"]), "rho": lambda h, e: 0 * e, ("stage", 3): third}).go()
    return done(r) and r.shown["rho"][0] != 0 and r.view["rho"][0] == 0 == r.out("r")[0]


def early_weights(at, tie=True):
    def run(n):
        n.early = at
        def fit(k): return lambda h, e: (e - [solve(a(h)[2:].T, a(h)[1].astype(object) * int(h.shown["rho"][0]) % Q, Q)[k] * -1, 0]) % Q
        a = lambda h: F.rnd((5,), "rows", "F", h.b(0)["gs"][at])
        r = Batch(Group(n), "keys", rows=3, tie=tie, move={"rho": lambda h, e: 0 * e, **{("t", k): fit(k) for k in range(3)}}).go()
        return done(r) and r.view["rho"][0] == 0 != r.out("r")[0]
    return run


def kept_late(n, late=True):
    w = Group(n); r = Batch(w, "keys", late=late, tie=True, move={("stage", 4 if late else 2): lambda h: h.shift("z", zero_on((-1, 0, 1), Q).reshape(1, M, 1), range(M))}).go()
    read = lambda who: mm(np.array([[w.p[j].mem["wires"][r.g, "z"]["pt"][0, 0] for j in who]]), RINGS["F"].lagrange(G("F").p[list(who)], G("F").a[:1])[0], Q)
    return done(r) and (read((0, 1, 2)) != read((4, 5, 6))).all()


def moved(n):
    r = Batch(Group(n, bad=(0, 1)), "mixed_", move={("stage", 2): lambda h: h.shift("la", h.bend("F", [1, 0], (3,)), range(M))}).go()
    return done(r) and list(r.out("la")) != [5, 6]


# ---- the link
def numbers(r, ring): return sum(r.out(("bit", i)) << i for i in range(SUMS[ring][1]))


def quotients(n, runs=5):
    """After a pass each number opens less a sum on a small lasting secret, with public factors -1, 0 or 1. The play forms this opening itself, in place of a signer.
    Bare quotients give the weighted sums within q, and least squares gives the secret."""
    w, s, rows, rhs = Group(n, bad=(0, 1)), n.rng.integers(-4, 5, 4), [], []
    for _ in range(runs):
        r = Batch(w, "part", ring="F").go()
        if not done(r): return False
        C = n.rng.integers(-1, 2, (8, 4)); told = (numbers(r, "F") - C @ s) % Q; l = lam(r.rid, r.view, 0, "F").astype(object); kb = SUMS["F"][3]
        for t, e in enumerate(r.view["e", 3, "F"]):
            k = sum(int(x) << u for u, x in enumerate(r.view["k", 3, "F"].ravel()[t * kb:(t + 1) * kb])); rows.append((l[t] @ C) / Q); rhs.append((e + Q * (k - 1) + Q // 2 - l[t] @ told) / Q)
    return (np.rint(np.linalg.lstsq(np.array(rows, float), np.array(rhs, float), rcond=None)[0]) == s).all() and s.any()


def trees(n):
    """The last pair of a bare tree is linear in the bits of the dealer. It gives 144 sums modulo 2 on 149 bits: 80 of its numbers, 30 of the N and 39 of the quotients, which are under 2^13.
    A few solutions remain, and the notes e pick one."""
    w, st = Group(n, bad=(0, 1)), {}
    r = Batch(w, "part", move={("stage", 6): lambda h: st.update(g=h.b(0)["g"])}).go()
    if not done(r): return False
    coef, where, root = leaves(r.pr, r.rid, r.view, 3, True); d, tree = r.pr.dealers[3]["depth"], r.view["tree", 3]; u = eq(walk(d, root, st["g"], 3, lambda at, *_: tree[at])[3][:-1])
    (_, wide, sums, kb), sides, got = SUMS["P"], [], set()
    free = [i for i, (x, a, v) in enumerate(where) if x[0] != "k" or (8 * a + v) % kb < 13]
    for side in (0, 1):
        at = [i for i in free if i % 2 == side]
        S, piv = echelon(np.c_[KK.bits(KK.lm(u[[i // 2 for i in at]], coef[at])).reshape(len(at), 72).T, KK.bits(KK.add(tree[-1][side], KK.one)).ravel()], 2, range(len(at)))
        loose = [c for c in range(len(at)) if c not in piv]
        if S[len(piv):, -1].any(): return False
        sides.append([dict(zip([at[c] for c in loose + piv], map(int, np.r_[z, (S[:len(piv), -1] + S[:len(piv), loose] @ np.array(z, np.int64)) % 2]))) for z in product((0, 1), repeat=len(loose))])
    for even, odd in product(*sides):
        bit, num, N, k = even | odd, [0] * 8, [0] * sums, [0] * sums
        for i in free:
            x, a, v = where[i]; into, at, u_ = (num, v, x[1]) if x[0] == "bit" else (N, *divmod(8 * a + v, wide)) if x[0] == "N" else (k, *divmod(8 * a + v, kb))
            into[at] += bit[i] << u_
        if all(sum(int(l) * y for l, y in zip(lam(r.rid, r.view, 0, "P")[t], num)) == r.view["e", 3, "P"][t] + N[t] + P * (k[t] - 1) for t in range(sums)): got.add(tuple(num))
    return got == {tuple(numbers(r, "P"))}


def cheat(w, **more):
    """Dealer 0 turns a bit of its first number and fits its notes e to the row of ties."""
    def e(s, b, x):
        xi = np.stack([b["own"]["xi", k][0] for k in range(4)], 1).ravel(); l = lam(b["rid"], b["view"], 0, "P")
        new = [int((int(l[t] @ xi) - int(v)) % P) for t, v in enumerate(b["own"]["nu", 0, "P"].ravel()[:SUMS["P"][2]])]; b["rest"] = [(a - c) % P for a, c in zip(x, new)]
        return new
    w.p[0].lie = {("bit", 0): lambda s, b, x: x ^ sel([0], 8), ("e", "P"): e, **more}


def untrue(r): return done(r) and numbers(r, "P")[0] != r.out(("xi", 0))[0]


def fitted_tree(n):
    """The dealer fits the last pair of its tree to weights from the digest before the trees."""
    n.early = ("before", 6); w = Group(n, bad=(0, 1)); cheat(w); link = w.p[0].link
    def fit(b, i, out):
        link(b, i, out)
        if i != 4: return
        d, tree, root = b["pr"].dealers[0]["depth"], out["pub"]["tree", 0].copy(), leaves(b["pr"], b["rid"], b["view"], 0, True)[2]
        mask = KK.pack(b["own"]["tree", 0].reshape(-1, 9, K, 8)); val = lambda at: KK.add(tree[at], mask[[2 * (at // K), 2 * (at // K) + 1], :, at % K])
        first, (a, c), om = val(0), val(len(tree) - 1), lambda k: KK.rnd((), "whole", k, b["g"])
        error = lambda x: KK.add(KK.lm(om(1 + d), KK.add(KK.lm(x, x), KK.lm(KK.add(a, c), x))), KK.lm(om(2 + d), x))      # linear over GF(2)
        x = solve(np.array([KK.bits(error(KK.pack(u.reshape(9, 8)))).ravel() for u in np.eye(72, dtype=np.int64)]).T, KK.bits(KK.lm(om(2), KK.add(KK.lm(*first), root))).ravel(), 2, False)
        if x is None: raise Over
        tree[-1] = KK.add(tree[-1], KK.pack(x.reshape(9, 8))[None]); out["pub"]["tree", 0] = tree
    w.p[0].link = fit
    return untrue(Batch(w, "part", dealer=0).go())


def small_order(order=38737, **c):
    """The generator has a small order, and the dealer fits its quotients to it."""
    def run(n):
        w = Group(n, {**FIRST, "w": ORDER // order, **c}, bad=(0, 1)); cheat(w); w.p[0].lie["k", "P"] = lambda s, b, x: [a + y * pow(P, -1, order) % order for a, y in zip(x, b["rest"])]
        return untrue(Batch(w, "part", dealer=0).go())
    return play(run)


def three(ring):
    """Among nine: offsets on two wires that fit on each of three sets of six, with their values in slot 0 on each set, the falls that leave one set, the test of luck on two weights, and the sets."""
    g, mod, V = G(ring), RINGS[ring].mod, ((0, 1, 2), (3, 4, 5), (6, 7, 8)); J = [tuple(j for j in range(9) if j not in v) for v in V]
    read = lambda S, at: RINGS[ring].lagrange(g.p[list(S[:5])], np.array(at)[:, None])[..., 0].astype(object)
    def off_(gaps):      # offsets at parties 3 to 8, with these values in slot 0 on two sets and zero in slot 1 on the first
        rows = [np.r_[read(S, [S[5] + 1])[0], -1] for S in J] + [np.r_[read(S, [0])[0], 0] for S in J[:2]] + [np.r_[read(J[0], [-1 % mod])[0], 0]]
        full = np.zeros((6, 9), object)
        for i, (S, row) in enumerate(zip(J + J[:2] + J[:1], rows)): full[i, list(S)] = row
        o = np.r_[0, 0, 0, solve(full[:, 3:], [0, 0, 0, *gaps, 0], mod)]
        return o, [int(read(S, [0])[0] @ o[list(S[:5])] % mod) for S in J]
    third = lambda gaps: off_(gaps)[1][2]; a2 = -third((1, 0)) * pow(third((0, 1)), -1, mod) % mod; offs = [off_((1, a2)), off_((0, -a2 % mod))]      # gaps (1, a2, 0) and (0, -a2, any)
    def fall(h, i):
        h.w.fall(*V[i])
        for (b, (o, _)), j in product(enumerate(offs), V[i]): move(h, ("x", b), j, (int(read(J[i], [j + 1])[0] @ o[list(J[i][:5])]) - int(o[j])) % mod, mod)
    return offs, fall, lambda l, i: (int(l[0]) * offs[0][1][i] + int(l[1]) * offs[1][1][i]) % mod == 0, J


def false_copies(n, runs=40):
    """A batch with no tie and weak rows, with weights 0 or 1. Three systems hold false copies. The coordinator forms the reply of each system, hashes it, and takes a system that is lucky on its weights."""
    plain = F.rnd; F.rnd = lambda shape, *label: plain(shape, *label)[..., :1] % 2 * F.one if label[0] == "rows" else plain(shape, *label)
    try:
        for _ in range(runs):
            w = Group(n, FIRST, 9); offs, fall, lucky, J = three("F")
            def listed(h):
                m = h.view["list"]
                pts = lambda S: {r: mm(np.stack([m[l]["pts"][r] for l in S], 1).reshape(len(x), -1), G(r).through(0, S), RINGS[r].mod).reshape(len(x), 9, -1)[:, :5] for r, x in m[0]["pts"].items()}
                l = lambda i: F.rnd((2,), "rows", "F", H("chain", h.at - 1, h.b(0)["g"], dict(pts=pts(J[i][:5])) if public(h.pr, "list", h.on) else {}))[:, 0]
                fall(h, next((i for i in range(3) if lucky(l(i), i)), 0)); hand(h, "list", *h.again("list"))
            moves = {("stage", "deal"): lambda h: [h.shift(("x", b), o.reshape(1, 9, 1), range(3, 9)) for b, (o, _) in enumerate(offs)], ("stage", "list"): listed,
                     **{("z", b): lambda h, e, o=o: (e - [int(G("F").L[0, :, 0].astype(object) @ o % Q), 0]) % Q for b, (o, _) in enumerate(offs)}}
            r = Batch(w, "twins", move=moves).go()
            if not done(r) or all(r.out(("z", b))[0] == r.out(("x", b))[0] for b in range(2)): return False
        return True
    finally: F.rnd = plain


def false_tie(n, held=False, runs=8):
    """A weak link, with one sum and weights 0 or 1. Three systems hold false ties, and each pair of weights is lucky for one of them."""
    old = SUMS["P"], FA.lam; SUMS["P"], FA.lam = (P, 10, 1, 24), lambda rid, view, i, r: old[1](rid, view, i, r) % 2
    try:
        for _ in range(runs):
            w, st = Group(n, FIRST, 9), {}; g = G("P"); offs, fall, lucky, _ = three("P")
            def pick(h, i): fall(h, i); st["i"] = i
            def listed(h):
                if h.on("pass before the coin") and not held: pick(h, 0); hand(h, "list", *h.again("list"))
                else: hold(h, "list")
            def coin(h):
                if "i" not in st: pick(h, next(i for i in range(3) if lucky(FA.lam(h.rid, h.view, 0, "P")[0], i))); settle(h, "list")
            moves = {("stage", "deal"): lambda h: [h.shift(("x", b), o.reshape(1, 9, 1), range(3, 9)) for b, (o, _) in enumerate(offs)], ("stage", "list"): listed, ("stage", 5): coin,
                     **{("D", b): lambda h, e, o=o: (e - [int(g.L[0, :, 0] * In("P", [1, 0])[0, :, 0] % P @ o), 0]) % P for b, (o, _) in enumerate(offs)}}
            r = Batch(w, "rounds", move=moves).go()
            if not done(r) or all(numbers(r, "P")[b] % P == r.out(("x", b))[0] for b in range(2)): return False
        return True
    finally: SUMS["P"], FA.lam = old


# ---- own streams
def own_stream(n):
    """Two batches read one own column of a cover. The first shows it, and in the second it shows bits of a point, and so sums of values that are not named."""
    w = Group(n, bad=(5, 6), lasting=True); first = Batch(w, "made").go(); _, piv, who, _ = system("E", "cover", 1); col = next(c % 8 for c in piv if who[c] == 1)
    def bits(r):
        d = {(x, p): (RINGS[R].rnd((k, int((system(R, kind, p)[2] == 1).sum())), w.p[p].key[1] if p in w.bad else b"", "deal", r.rid, p, R, x) * (p in w.bad)).reshape(k, -1, RINGS[R].w) for x, R, kind, p, k in r.pr.deals}
        return np.array([(r.seen[2][1]["terms"]["o", t] + mixed(r.pr, lambda x, p: d[x, p])["E", "cover"][t, -1])[col] % 2 for t in range(8, 16)])
    one = Batch(w, "shows").go(); two = Batch(w, "shows", wires={"w": (first.g, "w")}, addrs=[(first.rid, v) for v in range(4)]).go()
    if not (done(one) and done(two)): return False
    got, held = (bits(one) + bits(two)) % 2, np.concatenate([w.p[j].mem["wires"][first.g, "w"]["pt"][0] for j in (5, 6)])[None]; named = [two.view["o", 7 + (1 << v)][v] for v in range(4)]
    at1 = lambda v: G("E").poly(emb("E", "lanes", np.array([named + list(v)])), held, False, (5, 6))[0, 1]
    fit = [v for v in product((0, 1), repeat=4) if all(E.mul(In("E", pl["terms"][0][0])[0, 1], at1(v))[col] == x for pl, x in zip(two.pr.places[8:], got))]
    return len(fit) == 4 and tuple(first.out("w")[4:]) in fit


# ---- honest runs, stalls and moves that show nothing
def stalls(c, rule, **a):
    def run(n):
        try: return Batch(Group(n, c), rule, **a).go().passed < M
        except Over: return True
    return run


def two_sets(n):
    """Points fit on two sets, and each set gets a list of its own. The move works if parties of both sets pass."""
    w = Group(n, dict(PRINTED, D=False)); shape = zero_on((2, 3, 4), Q).reshape(1, M, 1)
    def listed(h):
        for j in (5, 6): h.reps[j]["priv"] = dict(pts={r: mm(np.stack([h.msgs[l]["pts"][r][:, 0] for l in (2, 3, 4, 5)], 1), G(r).through(0, (2, 3, 4, 5)), Q)[:, :4, None] for r in h.pr.rings})
    return Batch(w, "mixed_", move={("stage", "deal"): lambda h: h.shift("b", shape, (5, 6)), ("stage", "form"): listed}).go().passed > M - f


def echo_again(n):
    st = {}
    return done(Batch(Group(n), "keys", tie=True, move={("stage", "echo n"): lambda h: st.update({j: x["sum"] for j, x in h.reps.items()}), ("stage", "echo"): lambda h: [h.reps[j].update(sum=st[j]) for j in st]}).go())


def honest(c, m, rule, falls=None, **a):
    def run(n):
        w = Group(n, c, m); r = Batch(w, rule, move={("stage", falls): lambda h: w.fall(*range(f))}, **a).go(); tally[c["order"]] = tally.get(c["order"], 0) + 1
        if not done(r): return False
        if rule == "keys": return r.view["rho"][0] == r.out("r")[0] and r.view["t", 0][0] == sum(int(A(0, i)(r.view)[0]) * int(r.out(("s", i))[0]) for i in range(3)) % Q and r.out("z")[0] == int(r.out(("s", 0))[0]) * int(r.out(("s", 1))[0]) % Q
        if rule == "mixed_": return (r.out("z") == r.out("a") * r.out("b") % Q).all() and (r.view["o"] == r.out("z") * [5, 6] % Q).all()
        return all(numbers(r, "P")[b] == r.out(("x" if rule == "rounds" else "xi", b))[0] for b in range(2))
    return run


EIGHT, SEVEN, SERAC = dict(PRINTED, result=8, K2=True), dict(PRINTED, result=7, K=False, D=False), dict(PRINTED, signer="Serac", result=5, D=False)
HONEST = [honest(c, m, rule, falls, **a) for c in (FIRST, PRINTED) for m in (7, 9) for rule, a, falls in (("keys", dict(tie=True), None), ("keys", dict(tie=True), 3), ("part", {}, "notes"), ("rounds", {}, 4), ("mixed_", {}, "echo"))]
HONEST += [honest(FIRST, 7, "keys", packed=True, tie=True), honest(EIGHT, 7, "keys", tie=True), honest(SEVEN, 9, "keys", packed=True), honest(SERAC, 9, "keys"), honest(dict(FIRST, signer="Serac", result=5), 7, "part")]
RHO, T, KEY = "rho is the smaller of two values in ten runs", "t is the smaller of two values in ten runs", "the list gives the key"
WAIT, HELD, PASS = (steer(FIRST, 7, ph="list", how=how, packed=True, tie=True) for how in ("wait", "held", "pass"))
TABLE = [
    ("own rows only", "A1: honest profiles are refused", [stalls(c, "keys", tie=True) for c in (FIRST, PRINTED, SERAC, SEVEN)]),
    ("K named", "A2: " + RHO, [steer(dict(PRINTED, K=False), 9)]),
    ("order of w", "A4: a false tie passes", [small_order()]),
    ("no other factor", "A4: a false tie passes", [small_order(primes=(38737,))]),
    ("factors are prime", "A4: a false tie passes", [small_order(primes=(ORDER,))]),
    ("w is not zero", "A4: a false tie passes", [small_order(w=None)]),
    ("rid in an own label", "A11: two sums of values that are not named show", [play(own_stream)]),
    ("tie in key generation", "B3: the coordinator names rho", [early_weights("list", False)]),
    ("single wires", "B1: " + RHO, [steer(PRINTED, 7, packed=True)]),
    ("blind of the further test", "B2: " + KEY, [key_shows("first")]),
    ("blind in the ring of the test", "B2: " + KEY, [key_shows("second")]),
    ("packed blind", "B2: " + KEY, [key_shows("top")]),
    ("slices by r0, no late slice", "B3, B15: two sets of f + 1 read two values of a single wire", [kept_late]),
    ("link outside the program", "B3: honest batches are refused", [stalls(FIRST, "part")]),
    ("sum of echo n", "B5: a late input moves", [moved]),
    ("words on the notes", "B5: a late input moves", [moved]),
    ("own point at y, MACs at y", "B7: " + RHO, [PASS]),
    ("points in the public reply", "B7: with no tie, false copies pass weak rows in forty runs", [false_copies]),
    ("pass before the coin, points in the public reply", "B7, B8: " + RHO, [WAIT, HELD]),
    ("pass before the coin, points in the public reply", "B7, B8: a false tie passes a weak link in eight runs", [false_tie, lambda n: false_tie(n, True)]),
    ("masked quotients", "B9: least squares gives the secret from five batches", [quotients]),
    ("masked trees", "B11: 144 sums modulo 2 on the bits of an honest dealer show, which give its eight numbers", [trees]),
    ("weights last", "B13: the coordinator names rho", [early_weights("notes"), early_weights("list")]),
    ("weights last", "B13: a false tie passes", [play(fitted_tree)] * 3),
    ("no late slice", "B15 and the test of the base on the round of a slice, both dropped: the coordinator names rho", [late_slice]),
    ("note after the slices", "B18: " + RHO, [steer(PRINTED, 9, how="early", n=14)]),
    ("own note of the further test", "B18: " + RHO, [steer(PRINTED, 9, how="fake", n=14)]),
    ("sum of echo k", "B19: six sums give the four tested values of a key generation that then fails", [key_shows("views")]),
    ("wire of rho in the list", "B20: " + RHO, [steer(PRINTED, 9)]),
    ("wires of t in the list", "B20: " + T, [steer(PRINTED, 9, ("s", 2))]),
    ("MACs at k", "B21: " + RHO, [steer(PRINTED, 9, ph="list k", how=how) for how in ("own", "each")]),
    ("pass before rho", "B22: " + RHO, [steer(PRINTED, 9, ph="list k", how=how) for how in ("wait", "held")]),
]
IDLE = [
    ("D named", "(D)", [play(two_sets)]),
    ("further test for 8", "(K') among seven", [steer(dict(EIGHT, K2=False), 7)]),
    ("owner in an own label", "the owner in an own label", [play(own_stream)]),
    ("slices by r0", "slices up to r0", [kept_late]),
    ("names of echoes", "names of echoes", [echo_again]),
    ("own point at y", "the own point in the list of y", [PASS]),
    ("MACs at y", "the MACs on the list of y", [PASS]),
    ("pass before the coin", "the pass before the coin", [WAIT]),
    ("raised entries", "raised entries in the further test", [steer(PRINTED, 9, mid=(0, 1, 2, 3))]),
    ("own point at k", "the own point in the further list", [steer(PRINTED, 9, ph="list k", how="pass")]),
]
ADMITTED = [steer(PRINTED, 9), small_order(w=1), early_weights("list"), steer(PRINTED, 7), lambda n: kept_late(n, False)]      # A2, A4, B3, B1, and B3 with B15


class Met(set):
    """The rules that the code of _first_engine.py tests, but for two tests of the base that it repeats. Those of the base have their rows there."""

    def add(s, rule):
        at = sys._getframe(1)
        while at.f_code.co_name in ("keeps", "need", "on", "<lambda>"): at = at.f_back
        if at.f_globals["__name__"] == "_first_engine" and rule not in ("own point at form", "MACs at form"): super().add(rule)


def rig(*a): n = Rig(*a); n.met = Met(); return n


if __name__ == "__main__":
    fails = []; check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    controls(check, TABLE, IDLE, HONEST, rig)
    nets = [rig(i) for i in range(len(ADMITTED))]
    check("on admitted profiles and programs %d moves fail, each at a test of a reply" % len(ADMITTED), not any([p(n) for p, n in zip(ADMITTED, nets)]) and all({at for _, at, _ in n.refused} == {"reply"} for n in nets))
    n = rig(0, ["no late slice"]); n.base = True
    check("with B15 dropped and the test of the base on the round of a slice kept, all holders refuse the slice", not late_slice(n) and [r for _, _, r in n.refused] == ["slices in their round"] * M)
    print("under all rules, false copies pass weak rows in %d of 40 single runs" % sum(false_copies(rig(i), 1) for i in range(40)))
    print("%d rows with %d plays, %d idle rows, %d honest runs; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(HONEST), len(fails)))
    raise SystemExit(bool(fails))
