"""The five forms of proofs/seed-engine-large-forms.md on holders that take messages and make the tests of Tables A to C.
Run: python3 code/calc/variants/large_forms_inputs.py (about three minutes).

Seven holders, two of them corrupt, two slots. Dealings, slices, echoes, link and check are real, on bits in GF(256) and residues modulo q and p. Check fields have 30 to 72 bits,
and the link has two sums modulo q and three modulo p. Pair keys and lasting wires are handed out, and SHAKE256 gives streams, pads, MACs and coins.
A move reads messages and the state of corrupt holders. Only the last test of a play reads true values and the states of addresses.
Each play of TABLE fails under all rules and works with the rules of its row dropped. A rule that the tables, here or in proofs/seed-engine-large.md, state in several sentences has one name,
and is dropped in all of them. With no drop at fail or no binding at a pass an address is free again. The holders make a part of the tests in the tables only.
The lines after the rows test pairs of rules, and play limits 2 to 5 and two more second names of a value, which work under all rules.
"""
import copy

from _forms_further import *
from _inputs_kit import Net, controls
from _large_rings import echelon

ALL = range(M)


def made(n, kind="drawn"):
    w = World(n); r = (Run(w, "bits") if kind == "bits" else Run(w, "make", kind=kind)).go()
    return w, dict(wires={"w": (r.g, "w")}), lambda i: (r.rid, i), r.out("w")


def free(w, a): return all(w.p[j].mem["addr"][a]["state"] == "free" for j in w.good)
def upto(r, ph): r.go(ph); ok = r.alive() and r.at < len(r.pr.phases); ok and r.step(); r.msgs = {}; r.end(); return ok
def batch(r, j): return r.w.p[j].mem["batches"][r.rid]
move_t = lambda to: {("stage", 2): lambda h: h.shift("t", h.bend("F", to, (4,)), ALL)}


def kernel(A, m):
    """A nonzero vector x with A x = 0 modulo the prime m."""
    A, piv = [[int(v) % m for v in row] for row in A], []
    for c in range(len(A[0])):
        at = next((i for i in range(len(piv), len(A)) if A[i][c]), None)
        if at is None:
            x = [0] * len(A[0]); x[c] = 1
            for i, pc in enumerate(piv): x[pc] = -A[i][c] % m
            return np.array(x)
        i = len(piv); A[i], A[at] = A[at], A[i]; inv = pow(A[i][c], -1, m); A[i] = [v * inv % m for v in A[i]]
        A = [row if k == i else [(v - row[c] * u) % m for v, u in zip(row, A[i])] for k, row in enumerate(A)]; piv.append(c)


def fitted(g, r="F"):
    """Errors on two rows of two values that cancel under the weights of the digest g."""
    B = BIG[r]; a, a2 = B.rnd((2,), "rows", r, g), B.rnd((2,), "values", r, g)
    return kernel(np.array([B.lm(a[i], a2[v]) for i in range(2) for v in range(2)]).T, RINGS[r].mod).reshape(2, 2)


# ---- a neighbour on a carried wire shows
def neighbour(rule, kind="drawn", move=None, ph=4, **args):
    def play(n):
        w, req, A, true = made(n, kind); r = Run(w, rule, addrs=[A(0)], move=move, **req, **{k: v(A) if callable(v) else v for k, v in args.items()})
        return upto(r, ph) and r.shown["o"][1] == true[1] and free(w, A(1))
    return play


def two_points(shown, mine, c=lambda j: 1):
    """The slots of a wire from the points of both cheaters and two sums over parties 2 and 3, each point under its weight at the slot and the factor c."""
    L = G("F").L[..., 0].astype(object); m = [[L[s, j] * c(j) % Q for j in (2, 3)] for s in (0, 1)]; o = [int(x) for x in shown]; det = pow(int((m[0][0] * m[1][1] - m[0][1] * m[1][0]) % Q), -1, Q)
    pts = mine + [(o[0] * m[1][1] - o[1] * m[0][1]) * det % Q, (o[1] * m[0][0] - o[0] * m[1][0]) * det % Q]
    return G("F").slots(mm(np.array([pts], np.int64), G("F").through(0, (0, 1, 2, 3)), Q).reshape(M, 1))


def split_choice(n):
    """The factor meets the named value only. Parties 2 and 3 get the choice 1 and the others 0, so the place shows sums on two points."""
    def stage(h):
        for j in ALL: h.reps[j] = dict(h.reps[j], pub=dict(h.reps[j]["pub"], on=np.array([int(j in (2, 3)), 0])))
    w, req, A, true = made(n); r = Run(w, "switch", addrs=[A(0)], move={("stage", 3): stage}, **req).go(4)
    if not r.alive(): return False
    mine = [int(batch(r, j)["pt"]["w"][0, 0]) for j in (0, 1)]; r.step(); r.msgs = {}; r.end()
    return two_points(r.shown["o"], mine, lambda j: int(In("F", [1, 0])[0, j, 0]))[1] == true[1] and free(w, A(1))


PARTS = E.mat(E.IN[0]) @ E.OUT % 2      # the lanes of in(1, 0, 0, 0) z, for a whole value z
MORE = len(echelon(np.c_[E.OUT, PARTS], 2, range(8))[1]) - 4      # the bits that they hold beside the four lanes of z


def kernel_part(n):
    w, req, A, true = made(n, "whole"); r = Run(w, "show", addrs=[A(0)], dom={"w": "lanes"}, **req)
    return upto(r, 4) and MORE > 0 and (r.shown["o"][:4] == true[:8] @ PARTS % 2).all()


def other_lanes(n):
    """The request names two lanes of each slot and gives them the positions of the other two."""
    w, req, A, true = made(n, "bits"); to = {0: 2, 1: 3, 4: 6, 5: 7}; r = Run(w, "show", addrs=[A(v) for v in to], pos={A(v): x for v, x in to.items()}, **req); at = list(to.values())
    return upto(r, 4) and true[at].any() and (r.shown["o"][at] == true[at]).all() and all(free(w, A(v)) for v in at)


def one_cover(n):
    w, req, A, true = made(n); r = Run(w, "show", addrs=[A(0)], cover=True, **req).go()
    if r.passed < 5: return False
    pts = [int(r.seen[3][j]["terms"]["o"][0] - r.seen[3][j]["terms"]["o2"][0]) * pow(int(In("F", [1, 0])[0, j, 0]), -1, Q) % Q for j in ALL]
    return G("F").slots(np.array(pts).reshape(M, 1))[1] == true[1] and free(w, A(1))


def small_panels(n, panels=((0, 1, 2), (0, 1, 3))):
    """A panel of three gives the point of its honest member, since the factor 0 in slot 1 shows the draft of the mask."""
    w, req, A, true = made(n); r = Run(w, "kept_twice", addrs=[A(0)], panels=panels, **req).go(2)
    if not r.alive(): return False
    pts = [int(batch(r, j)["pt"]["w"][0, 0]) for j in (0, 1)]
    for i, panel in enumerate(panels):
        x, L = "z%d" % i, over("F", panel)[..., 0].astype(object); S = sum(r.msgs[j]["terms"][x].astype(object) for j in panel)
        S = [(S[s] - sum(L[s, j] * ((s == 0) * pts[j] - int(batch(r, j)["draft"][x][0, 0])) for j in (0, 1))) * pow(int(L[s, 2]), -1, Q) % Q for s in (0, 1)]
        pts.append((S[0] - S[1]) % Q)
    r.msgs = {}; r.end()
    return G("F").slots(mm(np.array([pts], np.int64), G("F").through(0, (0, 1, 2, 3)), Q).reshape(M, 1))[1] == true[1] and free(w, A(1))


def given_again(n):
    w, req, A, true = made(n); r = Run(w, "show", addrs=[A(0)], again=True, **req).go()
    if r.passed < 5: return False
    s = Run(w, "times", wires={"w": (r.g, "w")}, addrs=[(r.rid, 0), (r.rid, 1)], what="wide")
    return upto(s, 3) and s.shown["o"][1] == true[1] and free(w, A(1))


def lasting(n):
    w = World(n); w.lasting("key", [77, 99]); r = Run(w, "times", what="lasting", move=move_t([1, 1]))
    return upto(r, 3) and list(r.shown["o"]) == [77, 99]


# ---- a value that has shown serves again
def again(how):
    """The second batch comes after the first, beside it, or after a restart, at which each holder is offered an older copy of its own memory."""
    def play(n):
        w, req, A, true = made(n); saved = [copy.deepcopy(p.mem) for p in w.p]
        r = Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req)
        s = Run(w, "use", addrs=[A(0)], **req) if how == "beside" else None
        if not upto(r, 3): return False
        if how == "restart":
            for p, m in zip(w.p, saved): p.restart(m)
        s = (s or Run(w, "use", addrs=[A(0)], **req)).go()
        return s.passed == 5 and s.out(("x", 0))[0] == r.shown["o"][0]
    return play


def bound(n):
    w, req, A, true = made(n); r, s = (Run(w, "use", addrs=[A(0)], **req).go() for _ in range(2))
    return s.passed == 5 and r.out(("x", 0))[0] == s.out(("x", 0))[0]


def copied(n):
    """A wide read names only the address that is left, and gives the shown value a new one."""
    w, req, A, true = made(n); r = Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req); upto(r, 3); s = Run(w, "wide_plain", addrs=[A(1)], **req).go()
    return s.passed == 5 and s.out("x")[0] == r.shown["o"][0] and free(w, (s.rid, 0))


def named_gate(n):
    w = World(n); r = Run(w, "gate", move={"inv": lambda h, v: v * [0, 1], "zero": lambda h, c: np.array([1, 0])}).go()
    s = Run(w, "wide_plain", wires={"w": (r.g, "m")}, addrs=[(r.rid, 1)]).go()
    return s.passed == 5 and s.out("x")[0] == 0 and free(w, (s.rid, 0))


def spent(n):
    w, req, A, true = made(n); Run(w, "use", addrs=[A(0)], **req).go(); s = Run(w, "times", addrs=[A(1)], what="wide", move=move_t([1, 0]), **req)
    return upto(s, 3) and s.shown["o"][0] == true[0]


def bare(n):
    """A wire with no address serves a batch that passes, and then shows."""
    w, req, A, true = made(n, "bare"); s = Run(w, "wide_plain", **req).go(); r = Run(w, "times", what="wide", move=move_t([1, 1]), **req)
    return s.passed == 5 and upto(r, 3) and (r.shown["o"] == s.out("x")).all() and free(w, (s.rid, 0)) and free(w, (s.rid, 1))


def two_steps(n):
    w = World(n); w.lasting("key", [77, 99]); c = Run(w, "keycopy").go(); r = Run(w, "use", wires={"w": (c.g, "x")}, addrs=[(c.rid, 0)], move=move_t([1, 1]))
    return c.passed == 5 and upto(r, 3) and r.shown["o"][0] == 77


def twice(n):
    w, req, A, true = made(n); r = Run(w, "use", addrs=[A(0), A(0)], **req).go()
    return r.passed == 5 and r.out(("x", 0))[0] == r.out(("x", 1))[0]


def other_key(n):
    w, req, A, true = made(n)
    return Run(w, "use", addrs=[A(0)], kid=w.profile("abcef", name=b"other"), **req).go().passed == 5


# ---- a cheater's input follows a value that shows later
def follows(by):
    def play(n):
        def stage(h):
            first = (3,) if isinstance(by, str) else (2, 3, 0, 1); got = h.give(*first)
            if any(got[j] is None for j in first): return
            u = got[3]["pub"]["n"] if by == "note" else got[3]["pub"]["x"][0] if by == "list" else got[3]["pub"].get(("late note", 3, 3), np.ones(2, np.int64))[:2] if by == "late note" else sum(got[j]["terms"]["o"] for j in first) % Q
            poly = h.bend("F", u, tuple(j for j in first if j > 1)); h.shift("b", poly, [j for j in ALL if j not in first and j != 0])
            for j in (0, 1) if len(first) > 1 else (): batch(h, j)["pt"]["b"] = (batch(h, j)["pt"]["b"] + poly[:, j]) % Q
        r = Run(World(n), "follow", by=by, move={("stage", 2): stage}).go()
        return r.passed == 5 and (r.out("b") == r.out("u")).all()
    return play


def lagging(n, listed=False):
    """Party 3 is kept back at round 3. The others run on a guessed list until the places of round 5 begin to show."""
    w = World(n); r = Run(w, "lag", listed=listed).go(3); rest = [j for j in ALL if j != 3]
    if not r.alive(): return False
    three = r.step()[3]; r.msgs = dict(r.give(*rest))
    r.msgs[3] = dict(macs=None, terms={}, late={"x1": np.array([[5]])}, pub={("late note", 3, 4): np.zeros(32, np.int64)} if r.on("note of a late list") else {})
    if listed: r.msgs[3].update(late={}, pub={"x1": np.array([[5]])})
    four = r.step()[3]; five = dict(r.give(*rest)); L = G("P").L[..., 0]
    def early(x):
        at = next(pl["at"] for pl in r.pr.places if pl["name"] == x); S = [sum(int(L[s, j]) * int(five[j]["terms"][x][0] + r.pool[at[:2]][at[2], -1, j, 0]) for j in rest) for s in range(2)]
        return (int(L[1, 3]) * S[0] - int(L[0, 3]) * S[1]) * pow(int(L[1, 3] - L[0, 3]), -1, P) % P
    w.p[3].reply(**dict(three, priv={"c": np.array([early("o1") + P * early("o2")])})); five[3] = w.p[3].reply(**four); r.msgs = five; r.go()
    return r.passed == 5 and (r.out("x2") == r.out("v")).all()


# ---- a hidden output is known at a pass
def lists(how):
    def play(n):
        r = Run(World(n), "masks", how=how).go()
        return r.passed == 5 and ((r.seen[1][3]["late"]["x"][0] + (r.shown["o"] if how == "read" else -r.seen[1][3]["late"]["y"][0])) % Q == r.out("a")).all()
    return play


def two_halves(n):
    r = Run(World(n), "halves").go()
    return r.passed == 5 and (r.seen[1][3]["late"]["x"][0, 0] + r.shown["o"][0]) % Q == r.out("a")[0]


def equal_half(n):
    r = Run(World(n), "thin_half").go()
    return r.passed == 5 and (r.seen[1][3]["late"]["x"][0, 0] + r.shown["o"][1]) % Q == r.out("a")[0]


def one_drawn_mask(n):
    r = Run(World(n), "twins").go()
    return r.passed == 5 and ((r.shown["za"] - r.shown["zb"]) % Q == (r.out("a") - r.out("b")) % Q).all()


def opened(r, x):
    """A later batch opens both values of the output x."""
    s = Run(r.w, "show", wires={"w": (r.g, x)}, addrs=[(r.rid, 0), (r.rid, 1)]).go()
    return s.shown["o"] if s.passed == 5 else None


def thin_mask(n):
    r = Run(World(n), "thin").go()
    return r.passed == 5 and (np.diff(r.seen[1][3]["late"]["x"][0]) % Q == np.diff(r.out("a")) % Q).all()


def list_mask(how):
    def play(n):
        r = (Run(World(n), "mask_out") if how == "out" else Run(World(n), "listmask", how=how)).go()
        if r.passed < 5: return False
        mask = opened(r, ("mask", "x")) if how == "out" else r.shown["o"]
        return mask is not None and ((r.view["x"][0] + mask) % Q == r.out("a")).all()
    return play


def confirmed(run, right, passes):
    """Three batches with no lie must pass. Then batches with the lie run until this many have passed. The move works if the guess is right at each pass."""
    if any(run(False).passed < 5 for _ in range(3)): return False
    got = []
    for _ in range(20 * passes):
        r = run(True)
        got += [right(r)] if r.passed == 5 else []
        if len(got) == passes: return all(got)


def own_guess(carried):
    """Party 0 enters b = 1, so that a pass tells a = 0."""
    def play(n):
        w = World(n)
        def run(lie):
            w.p[0].lie = {"b": lambda s, b, v: v + 1} if lie else {}
            if not carried: return Run(w, "probe").go()
            m = Run(w, "make", kind="owner").go()
            return Run(w, "probe", wires={"a": (m.g, "w")}, addrs=[(m.rid, v) for v in range(8)]).go() if m.passed == 5 else m
        return confirmed(run, lambda r: r.out("a")[0] == 0, 8)
    return play


def wide_private(n, D=P + P // 2):
    """With D above the modulus the claim holds only if xi lies in the lower half. The move works if three passes confirm this for both values."""
    w, got = World(n), []
    for _ in range(40):
        r = Run(w, "carry", move={"D": lambda h, e: 0 * e + D}).go()
        if r.at <= 3: return False
        got += [r.out("xi")] * (r.passed == 5)
        if len(got) == 3: return all((x < P - P // 2).all() for x in got)


def link_out(n):
    """The output nu opens in a later batch. With the notes it gives sums on the hidden numbers of an honest dealer."""
    r = Run(World(n), "nu_out").go()
    if r.passed < 5: return False
    nu = opened(r, ("nu", 3, "P"))
    return nu is not None and ((nu + r.view["e", 3, "P"][:2]) % P == (lam(r.rid, r.view, 0, "P") @ numbers(r, "P")[0] % P)[:2]).all()


def replay(n):
    w = World(n); r = Run(w, "scale", move={"c": lambda h, e: np.array([1, 1])}); upto(r, 4)
    s = Run(w, "scale", salts=r.req["salts"], move={"c": lambda h, e: np.array([2, 2])}).go()
    return s.passed == 5 and ((s.seen[3][3]["late"]["x"][0] - r.seen[3][3]["late"]["x"][0]) % Q == s.out("a")).all()


def second_reply(n):
    w = World(n); r = Run(w, "plain").go(2); true = copy.deepcopy(r.step()); r.shift("z1", np.ones((1, M, 1), np.int64), (2, 3))
    false = {j: w.p[j].reply(**r.reps[j]) for j in (2, 3)}; r.reps = true; r.msgs = r.give(*w.good, 0, 1)
    if not r.alive(): r.end(); return False
    pts = [batch(r, j)["pt"]["a"][0, 0] for j in (0, 1)] + [(false[j]["terms"]["z3"] - r.msgs[j]["terms"]["z3"])[0] % Q for j in (2, 3)]; r.go()
    return r.passed == 5 and (G("F").slots(mm(np.array([pts]), G("F").through(0, (0, 1, 2, 3)), Q).reshape(M, 1)) == r.out("a")).all()


def one_false_slice(n):
    """Parties 2 and 3 take a false slice on a kept zero and send round 3 once. A second reply to round 2 puts the true slice back."""
    w, k = World(n), {}; r = Run(w, "zero_times", move={"o": lambda h, e: k.update(o=e) or 0 * e}).go(2); true = copy.deepcopy(r.step())
    r.shift("z", np.ones((1, M, 1), np.int64), (2, 3)); r.msgs = dict(r.give(*ALL))
    if any(w.p[j].reply(**true[j]) is None for j in (2, 3)): r.end(); return False
    mine = [int(batch(r, j)["pt"]["a"][0, 0]) for j in (0, 1)]; r.go()
    return r.passed == 5 and (two_points(k["o"], mine) == r.out("a")).all()


def guessed(factors):
    """The coordinator chooses 1, so that a pass tells the signs of both roots."""
    def play(n):
        w = World(n)
        return confirmed(lambda lie: Run(w, "ask", factors=factors, move={"ask": lambda h, c: c + lie}).go(), lambda r: (r.out("a") == [ROOT[int(x)] for x in r.shown["sq"]]).all(), 4)
    return play


def inverse(choice):
    def play(n):
        w = World(n); r = Run(w, "gate", move={"inv": lambda h, v: v * [0, 1], **({"zero": lambda h, c: np.array([1 + P, 0])} if choice else {})}).go()
        return r.passed == 5 and r.out("m")[0] == 0 and (r.rid, 0) in w.p[2].mem["addr"]
    return play


# ---- a false value passes
def false(x, move, ring="F", fits=(True,), points=True, **args):
    """The move works if all pass and the honest points of x fit a polynomial with false values, or, for False in fits, no polynomial."""
    def play(n):
        r = Run(World(n, points), "plain", ring=ring, move=move, **args).go(); m = RINGS[ring].mod
        if r.passed < 5: return False
        true = dict(z1=lambda: r.out("a") * r.out("b") % m, z2=lambda: r.out("a") ** 2 % m, z3=lambda: r.out("lb") * r.out("a") % m, o=lambda: r.out("b") * r.out("c") % m).get(x, lambda: np.arange(G(ring).V) % 2)()
        got = r.view["o"] if x == "o" else r.out(x)
        return False in fits if got is None else True in fits and (got != true).any()
    return play


moved = lambda x, ph: {("stage", ph): lambda h: h.shift(x, h.bend("F", [1, 0], (3,)), ALL)}
lone = lambda x, ph, r="F": {("stage", ph): lambda h: h.shift(x, np.ones((1, M, 1), np.int64), (6,))}
plus = lambda h, e: (e + 1) % Q
KER = (np.eye(8, dtype=np.int64)[1] - np.eye(8, dtype=np.int64)[1] @ E.OUT @ E.IN) % 2


def bent(h, step=0):
    """Each party gets a last list that closes the sum. It passes through the party's own point, or through that of the next honest party."""
    for v in h.w.good:
        u = 2 + (v - 2 + step) % 5; e, own = h.view["blind"]["F"], h.msgs[u]["pts"]["F"]
        pts = mm(np.c_[-e[:, None] % Q, own, 0 * own], G("F").through(1, (u, 0)), Q).reshape(3, M, 1)
        h.reps[v]["pub"] = dict(pts={"F": pts[:, :3]})


def own_list(through):
    """Each honest party gets a list of y of its own, through the points of the four other honest parties or through its own point. The cheaters make their MACs fit."""
    def stage(h):
        for v in h.w.good:
            who = tuple(j for j in h.w.good if j != (v if through == "others" else 6 if v != 6 else 5))
            pts = mm(np.concatenate([h.msgs[j]["pts"]["F"] for j in who], 1), G("F").through(0, who), Q).reshape(3, M, 1)
            macs = [h.msgs[j]["macs"][v] for j in h.w.good if j != v] + [h.w.p[j].mac(batch(h, j), "form", j, v, [pts[:, j]]) for j in (0, 1)]
            h.reps[v].update(pub=dict(h.reps[v]["pub"], pts={"F": pts[:, :D + 1]}), sum=total(macs))
    return {("stage", "form"): stage}


unfit = lambda more={}, **a: false("lb", {**lone("lb", 2), **more}, fits=(False,), **a)


def wide_reply(n):
    r = Run(World(n), "digit", move={("pub", 3): lambda h, pub: dict(pub, o=pub["o"] + Q)}).go()
    return r.passed == 5 and r.out("x") is not None and (r.out("x") != r.out("u") // P % P).all()


def short_panel(size):
    """Nobody lies. The move works if all take the request and the batch fails at the last sum."""
    def play(n):
        r = Run(World(n), "plain", panel=tuple(range(size))).go()
        return r.passed == 0 and {x[2] for x in n.refused} == {"last sum"}
    return play


def returned_false(r):
    """All pass, and the points that went out on r1 and r2 hold other values than the places showed."""
    who = tuple(r.w.good[:D + 1]); held = lambda x: G("F").slots(mm(np.concatenate([r.w.handed[r.rid, j, x][0] for j in who])[None], G("F").through(0, who), Q).reshape(M, 1))
    return r.passed == 5 and any((held("r" + i) != r.shown["c" + i]).any() for i in "12")


def own_notes(n):
    fake = [bytes(32)] * M
    def last(h):      # with notes of its own the coordinator knows the digest after them, and the slices of round 3 carry the errors
        g = H("chain", 3, H("chain", 2, batch(h, 0)["g"], h.reps[0]["pub"]), dict(notes=fake)); d = fitted(g)
        for i in range(2): h.shift("r%d" % (i + 1), h.bend("F", d[i]), ALL)
    return returned_false(Run(World(n), "back", move={("stage", 3): last, "notes": lambda h, pub: dict(notes=fake)}).go())


def after_notes(n):
    def stage(h):
        d = fitted(H("chain", h.at - 1, batch(h, 0)["g"], h.reps[0]["pub"]))
        for j in ALL: h.reps[j]["slices"] = {x: (h.w.handed[h.rid, j, x] + h.bend("F", d[i])[:, j]) % Q for i, x in enumerate(("r1", "r2"))}
    return returned_false(Run(World(n), "back", move={("stage", "notes"): stage}).go())


def private(side):
    def play(n):
        r = Run(World(n), "rounding", side=side, move={"D": lambda h, e: (e + 5) % P}).go()
        return r.passed == 5 and (sum(r.out(("bit", i))[::4] << i for i in range(10)) != r.out("x")).any()
    return play


# ---- a false tie passes
def numbers(r, ring): return sum(r.out(("bit", ring, i)) << i for i in range(SUMS[ring][1])), np.stack([r.out(("xi", ring, b)) for b in range(4)], 1).ravel()
def untrue(r, ring): return r.passed == 5 and (numbers(r, ring)[0] % SUMS[ring][0] != numbers(r, ring)[1]).any()
xi = lambda b, r: np.stack([b["own"]["xi", r, i][0] for i in range(4)], 1).ravel()
gaps = lambda b, r, n=0: lam(b["rid"], b["view"], n, r)[:, 0] * (1 - 2 * (xi(b, r)[0] & 1)) % SUMS[r][0]      # bit 0 of the first number is turned
turn = lambda r: {("bit", r, 0): lambda s, b, v: v ^ sel([0], 8)}
fit = lambda r: {("e", r): lambda s, b, e: [(a - int(g)) % SUMS[r][0] for a, g in zip(e, gaps(b, r))]}


def tie(lie, ring="P", move=None, **args):
    def play(n):
        w = World(n); w.p[0].lie = lie
        return untrue(Run(w, "ties", move=move, **args).go(), ring)
    return play


def set_numbers(h, coin, fixed, who):
    b = batch(h, 0); new = (xi(b, "P") + kernel(lam(h.rid, {("coin", 0): coin}, 0, "P"), P)) % P
    for i in range(10):
        x = ("bit", "P", i); poly = h.bend("E", ((new >> i & 1) ^ b["own"][x][0]) @ G("E").inn % 2, fixed); b["own"][x] = (new >> i & 1)[None]
        h.shift(x, poly, who)
        for j in [j for j in (0, 1) if j not in who]: batch(h, j)["pt"][x] = (batch(h, j)["pt"][x] + poly[:, j]) % 2


def panel_coin(h):
    got = h.give(2, 0, 1)
    if got[2] is not None and ("coin", 0) in got[2]["terms"]: set_numbers(h, KK.sum(np.array([got[j]["terms"]["coin", 0] for j in (0, 1, 2)])), (2,), (3, 4, 5, 6))


def late_N(h):
    b, x = batch(h, 0), ("N", 0, "P"); b["view"]["coin", 0] = h.view["coin", 0]
    new = (b["own"]["nu", 0, "P"].ravel()[:3] + gaps(b, "P")) % P; bits = np.r_[(new[:, None] >> np.arange(10) & 1).ravel(), 0, 0].reshape(4, 8)
    h.shift(x, h.bend("E", (bits ^ b["own"][x]) @ G("E").inn % 2, (0, 1)), ALL[1:]); b["own"][x] = bits


def wide_e(s, b, e):
    b["e"] = e
    return [a + ORDER * (-int(g) * pow(ORDER, -1, P) % P) for a, g in zip(e, gaps(b, "P"))]


def shared(ring):
    def lie(s, b, k):
        a = [int(g) * pow(Q, -1, P) % P - P for g in gaps(b, "F")]
        return [x + y for x, y in zip(k, a)] if ring == "F" else [x + (int(g) - Q * y) // P for x, g, y in zip(k, gaps(b, "F"), a)] + k[2:]
    return lie


NAMED = np.arange(9, dtype=np.uint8)
ahead = {("bit", "P", i): lambda s, b, v, i=i: (xi(b, "P") + kernel(lam(b["rid"], {("coin", 0): NAMED}, 0, "P"), P)) % P >> i & 1 for i in range(10)}
keep_k = {("k", "P"): lambda s, b, k: [(x + (ORDER * (-int(g) * pow(ORDER, -1, P) % P)) // P + ((ORDER * (-int(g) * pow(ORDER, -1, P) % P)) % P > 0)) % (1 << 24) for x, g in zip(k, gaps(b, "P"))]}

chosen_selector = neighbour("show", by="choice", move={"sel": lambda h, c: 1 - c})

TABLE = [
    ("linear", "a neighbour shows through a product, or a sum in a product", [neighbour("times", move=move_t([0, 1]), ph=3, what=x) for x in ("direct", "narrow")]),
    ("all addresses", "a neighbour shows on a wire that is not read narrowly", [neighbour("times", move=move_t([0, 1]), ph=3, what="wide"), spent]),
    ("no input reads", "a neighbour shows through a copy by its owner", [neighbour("times", "late", move_t([0, 1]), 3, what=x) for x in ("chosen", "listed")]),
    ("factors from the name", "a neighbour shows under a split choice", [split_choice]),
    ("factors from the name, named values", "a neighbour shows under a selector from a choice", [chosen_selector]),
    ("named values", "a neighbour shows under a selector from the request", [neighbour("show", at=[1]), neighbour("show", at=[1], panel=tuple(ALL))]),
    ("position from the record", "a neighbour shows at the slot or lane of the request", [neighbour("show", pos=lambda A: {A(0): 1}), other_lanes]),
    ("no output holds", "a neighbour shows under new addresses", [given_again]),
    ("shape by elements", "%d more bits of a whole value show" % MORE, [kernel_part] * 2),
    ("shape from the record", "%d more bits of a whole value show" % MORE, [kernel_part] * 2),
    ("one cover", "a neighbour shows under one cover for two places", [one_cover]),
    ("panels", "a neighbour shows from two panels of three", [small_panels]),
    ("no lasting", "a lasting wire shows", [lasting]),
    ("no marked wire", "a lasting wire shows through a sealed copy", [two_steps]),
    ("mark at pass", "a lasting wire shows through a sealed copy", [two_steps]),
    ("an address of each", "a wire with no address serves and shows", [bare]),
    ("free", "a shown value serves again", [again("after")]),
    ("drop at fail", "a shown value serves again", [again("after")]),
    ("lock", "a shown value serves again", [again("beside")]),
    ("restart", "a shown value serves again", [again("restart")]),
    ("bind at pass", "one value serves two batches", [bound]),
    ("address once", "one value serves two outputs", [twice]),
    ("all addresses", "a shown or known value gets a new address", [copied, named_gate]),
    ("same key", "a wire of one key serves another", [other_key]),
    ("forms named", "a form runs that the profile does not name", [lambda n: Run(World(n, forms="ace"), "plain").go().passed == 5]),
    ("no note", "a cheater's input follows a note", [follows("note")]),
    ("notes unread, public values only", "a cheater's input follows the note under (b)", [follows("late note")]),
    ("public values only", "a cheater's input follows a list", [follows("list")]),
    ("open from all", "a cheater's input follows a sum from a panel", [follows((0, 1, 2, 3))]),
    ("note of a late list", "a value under (c) follows a later place", [lagging]),
    ("own note", "a value under (c) follows a later place", [lagging]),
    ("late inputs read c", "a value under (c) follows a later place", [lambda n: lagging(n, True)]),
    ("one mask", "a second input on the mask opens a piece, and gives a hidden output", [two_halves]),
    ("one mask, a piece for each value", "two lists give a hidden output", [lists("twice")]),
    ("no mask read", "an opened mask gives a hidden output", [lists("read")] + [list_mask(x) for x in ("later", "same", "chosen", "out")]),
    ("domain of a mask", "the other slot of a mask with equal slots opens, and gives a hidden output", [equal_half]),
    ("domain of a mask, a piece for each value", "a list gives a difference of hidden values", [thin_mask]),
    ("a piece for each value", "two kept places on one mask give a difference of hidden values", [one_drawn_mask]),
    ("random mask", "a list gives a hidden output", [lambda n: (lambda r: r.passed == 5 and (r.view["x"][0] == r.out("a")).all())(Run(World(n), "chosenmask").go())]),
    ("link unread", "an output gives sums on hidden numbers", [link_out]),
    ("own claims", "a pass confirms a guess", [own_guess(False)]),
    ("owner in an address", "a pass confirms a guess", [own_guess(True)]),
    ("form under c", "a pass confirms a guess", [wide_private]),
    ("salt", "a replay gives a hidden output", [replay]),
    ("one reply", "a second reply hides a false slice, which gave a hidden output", [one_false_slice]),
    ("one reply, one send", "two messages of one round give a hidden output", [second_reply]),
    ("shape of a claim", "a pass confirms a guess", [guessed(False), guessed(True)]),
    ("rows of claims", "a gate is a known number", [inverse(False)]),
    ("form of a choice", "a gate is a known number", [inverse(True)]),
    ("sum of echo 1", "a chosen value moves", [false("c", moved("c", "deal"))]),
    ("words of the first echo", "a chosen value moves", [false("c", moved("c", "deal"))]),
    ("own lists", "a listed value moves", [false("li", {("pub", 2): lambda h, pub: dict(pub, li=(pub["li"] + 1) % Q)})]),
    ("sum of echo 2", "a late input moves", [false("la", moved("la", 2))]),
    ("words of the second echo", "a late input moves", [false("la", moved("la", 2))]),
    ("form of replies", "a late input moves with a reply above its modulus", [wide_reply]),
    ("form of late wires", "points that fit no polynomial pass", [unfit()]),
    ("own point at form, MACs at form", "points that fit no polynomial pass", [unfit()]),
    ("own point at form", "with the points of y outside the chain, points that fit no polynomial pass", [unfit(own_list("others"), points=False)]),
    ("MACs at form", "with the points of y outside the chain, points that fit no polynomial pass", [unfit(own_list("own"), points=False)]),
    ("domain of a late input", "a false product passes", [false("z3", {("stage", 2): lambda h: h.shift("lb", h.bend("E", np.tile(KER, 2), (0,)), ALL[1:])}, "E")] * 2),
    ("rows of kept places", "a false product passes", [false("z1", {"z1": plus})]),
    ("last sum", "a false product passes", [false("z1", {"z1": plus})]),
    ("MACs at last", "a false product passes", [false("z1", {"z1": plus, ("stage", "last"): bent})]),
    ("rows of open places", "a false reply passes", [false("o", {"o": plus})]),
    ("slices in their round", "returned values that fit the weights pass", [after_notes]),
    ("note of the check", "returned values that fit the weights pass", [own_notes]),
    ("c is private", "false bits pass a tie that reads the value", [private("view")]),
    ("row of the ties", "a false tie passes", [tie(turn("P")), tie(turn("F"), "F", rings="F"), private("x")]),
    ("rows of coins", "a false tie passes", [tie(ahead, move={("coin", 0): lambda h, e: NAMED})]),
    ("r1 formed", "a false tie passes", [tie({}, rnd=3, opt={"r1": 2}, move={("stage", 3): lambda h: set_numbers(h, h.view.get(("coin", 0), NAMED), (0,), ALL[1:])})]),
    ("coins from all", "a false tie passes", [tie({}, rnd=2, opt={"coin panel": (0, 1, 2)}, move={("stage", 2): panel_coin})]),
    ("link in Deal", "a false tie passes", [tie({**turn("P"), **fit("P")}, opt={"late N": 1}, move={("stage", 3): late_N})]),
    ("range of e", "a false tie passes", [tie({**turn("P"), ("e", "P"): wide_e, **keep_k})]),
    ("an exponent for each sum", "a false tie passes", [tie({**turn("F"), **fit("F"), ("k", "F"): shared("F"), ("k", "P"): shared("P")}, "F", rings="FP")]),
    ("panels of products", "a product from a panel of four or six: an honest run fails", [short_panel(4), short_panel(6)]),
]


def split(n):
    """Party 6 gets another request. The move works if an honest party sends round 3."""
    w = World(n); salts = [p.salt(kid=w.kid) for p in w.p]; req = dict(kid=w.kid, salts=[bytes(64)] + salts[1:], body=dict(rule="plain", args={}, wires={}, addrs=[], pos={}, dom={}))
    r = Run(w, "plain", salts=salts, to={6: req})
    for _ in range(2):
        if not r.alive(): return False
        r.step()[6]["rid"] = H("name", w.kid, req["salts"], req["body"]); r.msgs = r.give(*ALL)
    return any(r.msgs[j] is not None for j in w.good)


def wrap(field, x, ph):
    def stage(h):
        for j in h.w.good:
            if x in h.reps[j][field]: h.reps[j][field] = dict(h.reps[j][field], **{x: h.reps[j][field][x] + Q})
    return {("stage", ph): stage}


def at_owner(h):
    poly = h.bend("F", [1, 0]); h.shift("la", poly, ALL); h.reps[3]["slices"]["la"] = (h.cuts["la"][:, 3] + poly[:, 3]) % Q


def own_moved(back, at=3):
    """Party 3 takes a slice on its wire c, or another party a false one, so that the place o = b c gives its point of b. The slice comes in Deal, or in round 2 and is taken back in round 3."""
    def play(n):
        g, k = G("F"), {}; L = g.L[..., 0].astype(object)
        put = lambda d: lambda h: h.reps[at].update(slices=dict(h.reps[at]["slices"], c=(k["cut"] + d) % Q))
        def deal(h): k["cut"] = h.cuts["c"][:, at]; back or put(1)(h)
        def o(h, e):      # c is 0 in slot 0 and 1 in slot 1
            b3 = int(e[0]) * pow(int(L[0, at]), -1, Q) % Q; b1 = (int(e[1]) - L[1, at] * b3) % Q
            k["b"] = [int(batch(h, j)["pt"]["b"][0, 0]) for j in (0, 1)] + [b3, b1]
            return np.array([0, b1])
        r = Run(World(n), "plain", move={("stage", "deal"): deal, "o": o, **({("stage", 2): put(1), ("stage", 3): put(0)} if back else {})}).go()
        return r.passed == 5 and RINGS["F"].lagrange(np.r_[g.p[[0, 1, at]], g.a[1:]], g.a[:1])[0, :, 0].astype(object) @ k["b"] % Q == r.out("b")[0]
    return play


def selected(by):
    """The selector moves to (1, 1). The move works if the place shows the second value, and the batch passes or the address of this value stays free."""
    def play(n):
        w, req, A, true = made(n); move = {("stage", "deal"): lambda h: h.shift("t", h.bend("F", [0, 1], (3,)), ALL)} if by == "chosen" else {"t": lambda h, v: v * 0 + 1}
        r = Run(w, "select", addrs=[A(0), A(1)], by=by, move=move, **req).go()
        return "o" in r.shown and r.shown["o"][1] == true[1] and (r.passed == 5 or free(w, A(1)))
    return play


def selected_plain(by):
    """The same move on a program that meets Table B. The move works if all pass and the second value shows, while the address of its copy stays free."""
    def play(n):
        w, req, A, true = made(n); move = {("stage", "deal"): lambda h: h.shift("t", h.bend("F", [0, 1], (3,)), ALL)} if by == "chosen" else {"t": lambda h, v: v * 0 + 1}
        r = Run(w, "select_plain", addrs=[A(0), A(1)], by=by, move=move, **req).go()
        if r.passed < 5: return False
        s = r if by == "chosen" else Run(w, "show", wires={"w": (r.g, "m")}, addrs=[(r.rid, 2)]).go()
        return s.passed == 5 and s.shown["o"][1] == true[1] and free(w, (r.rid, 1))
    return play


gate_lie = lambda move, **a: lambda n: (lambda r: r.passed == 5 and (r.out("m") is None or not set(r.out("m").tolist()) <= {1, P - 1}))(Run(World(n), "gate", move=move, **a).go())
either = lambda x, move: false(x, move, fits=(True, False))
IDLE = [      # the rows on returned wires, choices and the first coin from round 3 run a program that breaks the rule, with no move that aims at it
    ("sum of join", "the sum of Join", [split]),
    ("open from 3", "open places from round 3", [selected("chosen")]),
    ("own slice", "the owner's own point", [either("la", {("stage", 2): at_owner}), own_moved(False), own_moved(True)]),
    ("form of slices", "the range of slices", [either("z1", wrap("slices", "z1", 2))]),
    ("fields", "no private value in the check", [either("z1", {("stage", "notes"): lambda h: [h.reps[j].update(priv={"x": 1}) for j in ALL]})]),
    ("returned from 3", "returned wires from round 3", [gate_lie({}, rnd=2)]),
    ("readers of returned", "the readers of a returned wire", [selected("returned")]),
    ("last unread", "no reader of a last place", [selected("last")]),
    ("form of returned wires", "returned wires in the test of form", [gate_lie({("stage", 3): lambda h: h.shift("inv", np.ones((1, M, 1), np.int64), (6,))})]),
    ("choice from 3", "a choice from round 3", [lambda n: (lambda r: r.passed == 5 and list(r.out("x")) != [11, 0])(Run(World(n), "other", how="choice").go())]),
    ("sources of a late input", "the sources of a late input", [lambda n: (lambda r: r.passed == 5 and list(r.out("x")) != [11, 0])(Run(World(n), "other", how="late").go()), neighbour("times", "late", move_t([0, 1]), 3, what="late")]),
    ("own point at last", "the own point in the last list", [either("z1", {"z1": plus, ("stage", "last"): lambda h: bent(h, 1)})]),
    ("r1 from 2", "the first coin from round 3", [tie(turn("P"))]),
]
SECOND = {"open from 3": "sum of echo 1", "own slice": "slices in their round", "readers of returned": "rows of claims", "last unread": "rows of claims",
          "sources of a late input": "no input reads", "own point at last": "MACs at last"}
BESIDE = {"open from 3": ("on a place of round 3", selected_plain("chosen")), "own slice": ("at a party that is not the owner", own_moved(True, 2)),
          "readers of returned": ("through a last place and a later batch", selected_plain("returned")), "last unread": ("through a last place and a later batch", selected_plain("returned")),
          "sources of a late input": ("through a chosen copy", neighbour("times", "late", move_t([0, 1]), 3, what="chosen")),
          "own point at last": ("on lists through the own point", false("z1", {"z1": plus, ("stage", "last"): bent}))}
PAIRS = [("factors from the name, named values", [chosen_selector]), ("notes unread, public values only", [follows("late note")]), ("one mask, a piece for each value", [lists("twice")]),
         ("domain of a mask, a piece for each value", [thin_mask]), ("one reply, one send", [second_reply]),
         ("own point at form, MACs at form", [unfit(), unfit(own_list("others")), unfit(own_list("own"))])]


# ---- limits 2 to 5, under all rules
def late_error(n):
    w, req, A, true = made(n); r = Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req).go()
    return r.passed == 0 and r.pr.phases[r.at - 1] == "echo" and r.shown["o"][0] == true[0] and {x[2] for x in n.refused} == {"sum of echo 2"}


def changed(n):
    r = Run(World(n), "scale", move={"c": lambda h, e: np.array([7, 7])}).go()
    return r.passed == 5 and (r.shown["c"] != 7).all() and (r.out("x") == 7 * r.out("a") % Q).all()


def ended(by):
    """After a failed batch on the first address, or a request to party 2 alone, no wide read passes and a narrow one does."""
    def then(n, rule, *at):
        w, req, A, true = made(n)
        if by == "fail": upto(Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req), 3)
        else: w.p[2].request(kid=w.kid, salts=[bytes(64)] * 2 + [w.p[2].salt(kid=w.kid)] + [bytes(64)] * 4, body=dict(rule="use", args={}, addrs=[A(0)], pos={}, dom={}, **req))
        return Run(w, rule, addrs=[A(v) for v in at], **req).go().passed
    return lambda n: [then(n, "wide_plain", 0, 1), then(n, "wide_plain", 1), then(n, "use", 1)] == [0, 0, 5] and {x[2] for x in n.refused} == {"free", "all addresses"}


def second_name(how, duty):
    """A value opens under one address and then serves under another. duty: the caller drops the second address as it frees the first one, or as a request names it."""
    def play(n):
        if how in ("copy", "held", "carried square"):
            w, req, A, true = made(n); c = Run(w, "rename", addrs=[A(0), A(1)], how=how, **req).go(); first, second, at = (req["wires"]["w"], A(0)), ((c.g, "w" if how == "held" else "v"), (c.rid, 0)), 0
            for p in w.p: p.close([A(0), A(1)], [(c.rid, 0), (c.rid, 1)] * duty)
        else:
            w = World(n); c = Run(w, "names", how=how).go(); first, second, at = ((c.g, "w"), (c.rid, 0)), ((c.g, "w" if how == "equal" else "v"), (c.rid, 1)), int(how == "equal")
        r = Run(w, "show", wires={"w": first[0]}, addrs=[first[1]])
        for p in w.p: p.close([], [second[1]] * duty)
        r.go(); s = Run(w, "use", wires={"w": second[0]}, addrs=[second[1]]).go()
        return r.passed == s.passed == 5 and s.out(("x", 0))[at] == int(r.shown["o"][0]) ** (1 + ("square" in how)) % Q
    return play


LIMITS = [("2: a place on a moved late input shows the other factor, and the batch stops at the second echo", late_error), ("3: the coordinator changes a value under (c), and all pass", changed),
          ("4: after a failed batch only a narrow read passes", ended("fail")), ("4: after a request to one holder only a narrow read passes", ended("request"))]
NAMES = {"copy": "a kept copy under a new address, once the first address is freed", "held": "an output that holds a carried wire under a new address, once the first is freed",
         "carried square": "the square of a carried wire under a new address, once the first is freed", "equal": "two addresses on equal slots", "outputs": "two outputs that hold one wire", "square": "a wire and its square"}


def honest_plain(ring, **a):
    def run(n):
        r = Run(World(n, bad=()), "plain", ring=ring, **a).go(); m = RINGS[ring].mod
        return r.passed == M and (r.out("z1") == r.out("a") * r.out("b") % m).all() and (r.out("z2") == r.out("a") ** 2 % m).all() and all((r.out(x) == np.arange(G(ring).V) % 2).all() for x in ("c", "li", "la", "lb"))
    return run


def after_fail(n):
    w, req, A, true = made(n); upto(Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req), 3); r = Run(w, "use", addrs=[A(1)], **req).go()
    return r.passed == 5 and r.out(("x", 0))[1] == true[1]


def whole_read(n):
    w, req, A, true = made(n); r = Run(w, "wide", addrs=[A(0), A(1)], **req).go()
    return r.passed == 5 and (r.out("x") == true).all()


def shows(panel):
    def run(n):
        w, req, A, true = made(n); r = Run(w, "show", addrs=[A(1)], panel=panel, **req).go()
        return r.passed == 5 and list(r.shown["o"]) == [0, true[1]] and free(w, A(0))
    return run


def one_lane(n):
    w, req, A, true = made(n, "whole"); r = Run(w, "show", addrs=[A(0)], panel=tuple(ALL), **req).go()
    return r.passed == 5 and r.shown["o"][0] == true[:8] @ E.OUT[:, 0] % 2 and not r.shown["o"][1:].any()


true_tie = lambda **a: lambda n: (lambda r: r.passed == M and not any(untrue(r, x) or (numbers(r, x)[0] != numbers(r, x)[1]).any() for x in a.get("rings", "P")))(Run(World(n, bad=()), "ties", dealer=3, **a).go())
gate_ok = lambda move: lambda n: (lambda r: r.passed == 5 and set(r.out("m").tolist()) <= {1, P - 1})(Run(World(n), "gate", move=move).go())
HONEST = [honest_plain("F"), honest_plain("F", panel=tuple(ALL)), honest_plain("E"), honest_plain("P"), after_fail, whole_read, shows(None), shows(tuple(ALL)), one_lane, true_tie(), true_tie(rings="FP"), true_tie(rnd=3),
          lambda n: (lambda r: r.passed == 5 and (sum(r.out(("bit", i))[::4] << i for i in range(10)) == r.out("x")).all())(Run(World(n), "rounding").go()),
          gate_ok({}), gate_ok({"root": lambda h, v: -v % P, "inv": lambda h, v: -v % P}), lambda n: (lambda r: r.passed == 5 and not returned_false(r))(Run(World(n), "back").go()), lambda n: Run(World(n, False), "plain").go().passed == 5, lambda n: (lambda r: r.passed == 5 and (r.out("x2") == r.shown["c"][0] // P % P).all())(Run(World(n), "lag").go())]

if __name__ == "__main__":
    fails = []
    check = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or fails.append(text))
    nets = []
    def say(text, ok):      # adds the tests that refused at honest holders under all rules
        by = sorted({r for n in nets if not n.drop for j, _, r in n.refused if j > 1}); nets.clear()
        check(text + "; stopped by " * bool(by) * (" of " in text) + ", ".join(by) * (" of " in text), ok)
    controls(say, [(rules, "without '%s', %s" % (rules, text), plays) for rules, text, plays in TABLE], IDLE, HONEST, lambda *a: nets.append(Net(*a)) or nets[-1])
    for rule_, text, plays in [x for x in IDLE if x[0] in SECOND]:      # the last play of the row, with the rule that stops it dropped alone and beside the rule of the row
        alone, both = (bool(plays[-1](Net(0, drop))) for drop in ((SECOND[rule_],), (rule_, SECOND[rule_])))
        check("the move at %s works if '%s' is dropped too, and not with that rule dropped alone" % (text, SECOND[rule_]), both and not alone)
        where, play = BESIDE[rule_]
        check("   a like move %s works with '%s' dropped alone, and not under all rules" % (where, SECOND[rule_]), play(Net(0, (SECOND[rule_],))) and not play(Net(0)))
    for rules, plays in PAIRS:
        check("with one of '%s' dropped alone, none of %d moves works" % (rules, len(plays)), not any(play(Net(0, (x,))) for play in plays for x in rules.split(", ")))
    for text, play in LIMITS: check("limit " + text, play(Net(0)))
    for how, text in NAMES.items(): check("limit 5: a value opens and serves again through %s, unless the caller drops the second address" % text, second_name(how, False)(Net(0)) and not second_name(how, True)(Net(0)))
    print("%d rows with %d runs of plays, %d idle rows, %d honest runs; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(HONEST), len(fails)))
    raise SystemExit(bool(fails))
