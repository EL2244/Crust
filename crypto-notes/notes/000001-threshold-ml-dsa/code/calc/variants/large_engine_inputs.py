"""The engine for large groups (proofs/seed-engine-large.md) on holders that take messages and make the tests of Tables A to D.
Run: python3 code/calc/variants/large_engine_inputs.py (about five minutes).

Seven holders, two of them corrupt, two slots (three in the runs on the bound on slots). Dealings on pair keys and by the wedge on columns, slices, echoes, lifts, link and check are real, on bits in GF(256),
values modulo 16 and residues, with small check rings. Streams, pads, MACs and coins come from SHAKE256. The runs for pair keys, the set-up of keys of three, the links and the dealer of a key are ideal.
The parties 0 and 1 are those that get no slice on each wire, and most plays corrupt these two. No signer runs on top.
Each play fails under all rules and works with the rules of its row dropped. Where a test refuses the profile or the program, the move does not start, so the last lines run such moves on a profile and a program that pass all tests.
"""
from _engine_inputs_moves import *
from _inputs_kit import Net, controls

# ---- ties: party 0 deals one column and its bits
xi = lambda b: np.stack([b["own"][("xi", i), 0, 0][0] for i in range(4)], 1).ravel()
bit0 = lambda b: larger(int(xi(b)[0])) & 1
gaps = lambda b: lam(b["rid"], b["view"]["coin", 0], 0)[:, 0] * (1 - 2 * bit0(b)) % Q      # bit 0 of the first number is turned
TURN = {("bit", 0, 0): lambda s, b, v: v ^ sel([0], 8)}
FIT = {"e": lambda s, b, e: [(a - int(g)) % Q for a, g in zip(e, gaps(b))]}
NAMED = np.arange(9, dtype=np.uint8)
numbers = lambda r, js: (sum(r.out(("bit", j, u)) * GAMMA[u] for j in js for u in range(23)) % Q, np.stack([r.out((("xi", b), 0)) for b in range(4)], 1).ravel())
off = lambda b, coin: np.array([larger(int(v)) for v in (xi(b) + kernel(lam(b["rid"], coin, 0), Q)) % Q])
AHEAD = {("bit", 0, u): lambda s, b, v, u=u: off(b, NAMED) >> u & 1 for u in range(23)}
far = lambda g: ORDER * (-int(g) * pow(ORDER, -1, Q) % Q)
WIDE = {"e": lambda s, b, e: [a + far(g) for a, g in zip(e, gaps(b))], "k": lambda s, b, k: [(x + far(g) // Q + 1) % (1 << SUMS[3]) for x, g in zip(k, gaps(b))]}
SHORT = {**TURN, **FIT, "k": lambda s, b, k: [x + int(g) * pow(Q, -1, 38737) % 38737 for x, g in zip(k, gaps(b))]}
LONG = {**TURN, **FIT, "k": lambda s, b, k: [(x - 1 + int(g) * pow(Q, -1, ORDER)) % ORDER + 1 for x, g in zip(k, gaps(b))]}


def tie(lie, move=None, terms={}, **a):
    def play(n):
        w = World(n, **terms); w.p[0].lie = lie; r = Run(w, "lines", dealers=(0,), move=move, **a).go()
        return r.all and (numbers(r, (0,))[0] != numbers(r, (0,))[1]).any()
    return play


def near(c0, c1, t, mid):
    """A pair (j0, j1) near (mid, mid) with c0 j0 + c1 j1 = t modulo ORDER, by reducing a basis in the plane, or None."""
    a = next((a for a in range(64) if gcd(c0 + a * c1, ORDER) == 1), None)
    if a is None: return None
    i = pow(c0 + a * c1, -1, ORDER); x, y = -c1 * i % ORDER, t * i % ORDER
    u, v, p = (ORDER, a * ORDER), (x, 1 + a * x), (y - mid, a * y - mid); dot = lambda b, c: b[0] * c[0] + b[1] * c[1]; div = lambda b, c: (2 * b + c) // (2 * c)
    while True:
        m = div(dot(u, v), dot(v, v)); u = (u[0] - m * v[0], u[1] - m * v[1])
        if dot(u, u) >= dot(v, v): break
        u, v = v, u
    det = u[0] * v[1] - u[1] * v[0]; b, c = div(p[0] * v[1] - p[1] * v[0], det), div(u[0] * p[1] - u[1] * p[0], det)
    return [p[s] - b * u[s] - c * v[s] + mid for s in (0, 1)]


def one_coin(kb, opt={"one coin": 1}):
    """Both coins lie in one packed wire, which opens by elements on a zero cover. The first opening shows both slots, so the dealer reads the second coin before it gives its quotients. It has four batches."""
    def play(n):
        w, hub = World(n, kb=kb), []
        def aim(s, b, k):
            both = hub[-1].shown.get("both")
            if both is None: return k
            c0, c1 = chis(b["rid"], {("coin", 1): both[1]}); g = [int(x) for x in gaps(b)]
            j = near(c0, c1, (c0 * g[0] + c1 * g[1]) * pow(Q, -1, ORDER) % ORDER, 1 << kb - 1)
            return k if j is None else [(x + y) % (1 << kb) for x, y in zip(k, j)]
        w.p[0].lie = {**TURN, **FIT, "k": aim}
        for _ in range(4):
            hub.append(Run(w, "lines", dealers=(0,), opt=opt)); r = hub[-1].go()
            if r.all and (numbers(r, (0,))[0] != numbers(r, (0,))[1]).any(): return True
        return False
    return play


def set_numbers(h, coin, fixed, who):
    b = h.batch(0); new = off(b, coin)
    for u in range(23):
        x = ("bit", 0, u); poly = h.bend("E", ((new >> u & 1) ^ b["own"][x][0]) @ h.pf.G("E").inn % 2, fixed); b["own"][x] = (new >> u & 1)[None]; h.shift(x, poly, who)
        for j in [j for j in (0, 1) if j not in who]: h.batch(j)["pt"][x] = (h.batch(j)["pt"][x] + poly[:, j]) % 2


def panel_coin(h):
    got = h.give(2, 0, 1)
    if got[2] is not None and ("coin", 0) in got[2]["terms"]: set_numbers(h, KK.sum(np.array([got[j]["terms"]["coin", 0] for j in (0, 1, 2)])), (2, 0), (3, 4, 5, 6))


def late_N(h):
    b, x = h.batch(0), ("N", 0); b["view"]["coin", 0] = h.view["coin", 0]
    new = (b["own"]["nu", 0].ravel()[:2] + gaps(b)) % Q; bits = np.r_[(new[:, None] >> np.arange(23) & 1).ravel(), 0, 0].reshape(6, 8)
    h.shift(x, h.bend("E", (bits ^ b["own"][x]) @ h.pf.G("E").inn % 2), ALL[1:]); b["own"][x] = bits


def thin_dither(xs, ys, cut=None):
    def play(n):
        w = World(n); r = Run(w, "dither", xs=xs, ys=ys, cut=cut).go(2)
        if not r.alive(): return False
        X = small_mix(xs, ys)[:cut]; l = kernel(X[:, 6:].T, 2); own = np.array([r.batch(j)["own"]["u", j, t][0] for j in (0, 1) for t in range(3)]); r.go()
        return r.all and l is not None and (l @ np.array([r.out(("u", i)) for i in range(len(X))]) % 2 == l @ X[:, :6] @ own % 2).all()
    return play


def twins(n):
    w = world(n); r = Run(w, "copy_", how="twin").go()
    if not r.all: return False
    s = Run(w, "show", how="slot", wires={"w": (r.g, "z")}, addrs=[(r.rid, 1)]).go()
    return s.all and (r.view["x"][0] + s.view["o"][0]) % Q == 4242


def pads(n):
    w = World(n); r = Run(w, "both").go(); L = w.pf.G("F").L[0, :, 0]
    return r.all and at_slot(w, [(r.seen[2][j]["terms"]["ou"] - r.seen[2][j]["terms"]["ov"])[0] % Q * inv(L[j]) % Q for j in range(4)], range(4), 1) == (r.out("u") - r.out("v"))[1] % Q


def split(n):
    """Two programs on the same two addresses, each requested at two honest parties, open two sums in round 2. Both values follow, and party 6 still holds both addresses free."""
    w, req, A, true = made(n); got = []
    for c, who in HALVES.items():
        salts = [w.p[j].salt(kid=w.kid, run=w.run) if j in who else bytes(64) for j in ALL]
        body = dict(rule="half", args=dict(c=c), wires=req["wires"], addrs=[A(0), A(1)], pos={}, shape={}, panel=None)
        m = {j: w.p[j].request(kid=w.kid, run=w.run, salts=salts, body=body) for j in who}
        if any(v is None for v in m.values()): return False
        rid, out = H("name", w.kid, w.run, salts, body), {}
        for j in who:
            b = w.p[j].mem["batches"][rid]; cuts = {x: 0 * b["draft"][x] for x in b["pr"].sliced(1) if j not in b["pr"].w[x]["turn"]}
            out[j] = w.p[j].reply(rid=rid, at=0, sum=total(m[l]["macs"][j] for l in who if l != j), pub={}, slices=cuts, priv={})
        if any(v is None for v in out.values()): return False
        got.append(int(sum(out[j]["terms"]["o"] for j in who)[0]))
    return [(2 * got[0] - got[1]) % Q, (got[1] - got[0]) % Q] == list(true) and all(w.p[6].mem["addr"][A(i)]["free"] for i in (0, 1))


def astray(n):
    """The slices hold the aimed slots in full. The batch passes just when the two bits of a lasting wire are equal."""
    def full(h):
        v = h.slots["y"] @ aims("E", "stray", h.pf.shape)[0][0] % 2
        h.shift("y", h.bend("E", v - v[0] * h.pf.base("E", "equal", False)[0]), ALL)
    for k in ((0, 0), (0, 1), (1, 0), (1, 1)) * 2:
        w = World(n); w.key(k=("E", "plain", False, list(k))); r = Run(w, "lasting_", how="stray", move={("stage", 2): full})
        if not r.alive() or r.go().all != (k[0] == k[1]): return False
    return True


def three_slots(n, K=3):
    """The square of a lift has degree 8 among 7 holders. It leaves 256 of the 4,096 values of 12 lasting bits. On two slots the move works if it rules out any value."""
    key = n.rng.integers(0, 2, 4 * K); w = World(n, K=K); w.key(k=("E", "lanes", False, key)); r = Run(w, "lasting_", how="lift").go(2)
    if not r.alive(): return False
    mine = np.concatenate([r.batch(j)["pt"]["rho", "l"][0] % 2 for j in (0, 1)])
    if not r.upto(2): return False
    g, ps = w.pf.G("E"), np.arange(1 << 4 * K)[:, None] >> np.arange(4 * K) & 1
    x = g.poly(ps @ g.inn % 2, np.tile(mine, (len(ps), 1))); sq = g.values((g.R.mul(x, x) + x) % 2)
    fit = (ps[(sq == r.shown["sq", "l"] % 2).all(1)] + r.shown["e", "l"]) % 2
    return (len(fit) == 256 if K == 3 else len(fit) < 256) and (fit == key).all(1).any()


def passes(M):
    """The number of holders that pass an honest batch on three slots, which copies a lasting wire, with the bound on slots dropped."""
    w = World(Net(0, ("degree",)), bad=(), K=3, M=M, ids=tuple(range(M))); w.key(packed=("F", "whole", False, [77, 99, 5]))
    return Run(w, "copy_", how="elements", key="packed").go().passed


def wrap(field, x, ph):
    def stage(h):
        for j in h.w.good:
            if x in h.reps[j][field]: h.reps[j][field] = dict(h.reps[j][field], **{x: h.reps[j][field][x] + Q})
    return {("stage", ph): stage}


def at_owner(h): poly = h.bend("F", [1, 0]); h.shift("la", poly, ALL); h.reps[3]["slices"]["la"] = (h.cuts["la"][:, 3] + poly[:, 3]) % Q
def on_slot(n): w = world(n, bad=(0, 6), moved=((6, -1),)); return w.ok and w.p[6].store["lasting"][w.kid]["packed"]["pt"][0, 0] == 99
def unequal(rule, x, **a): return lambda n: (lambda w: (w.p[0].lie.update(a.get("lie", {})), (lambda r: r.all and len(set(r.out(x, "whole"))) == 2)(Run(w, rule, move=a.get("move"), **a.get("args", {})).go()))[1])(World(n))


def tags(*keys, how=None):
    """After the pass four holders open both values by weighted points, and party 0 adds 5 and -5 to its terms. The judge tests the tag against these values under the true keys."""
    def play(n):
        w = world(n); r = Run(w, "tag", keys=keys, how=how).go()
        if not r.all: return False
        L = w.pf.over("F", range(4))[..., 0].astype(object); terms = [L[:, j] * int(w.p[j].mem["wires"][r.g, "w"]["pt"][0, 0]) % Q for j in range(4)]
        opened = (sum(terms) + np.array([5, -5])) % Q
        return (opened != r.out("w")).all() and sum(KEY[k][3][0] * int(v) for k, v in zip(keys, opened)) % Q == r.out("tag")[0]
    return play


def product(how, c=1, **terms):
    """One of four batches passes with a false product."""
    def play(n):
        w = World(n, **terms)
        return any(r.all and (r.out("z") != c * (1 if how == "public" else r.out("a")) * r.out("w", "lanes")).any() for r in (Run(w, "guess", how=how).go() for _ in range(4)))
    return play


def mine(r): r.own = r.batch(3)["own"] if r.alive() else None; return r      # for the judge only
ker = lambda x, ph: moved(x, ph, "E", KER, (0, 1))
one = {"c": lambda h, e: np.array([1, 1])}
STRANGE = tuple("uvwdxyz")
sliced = {("stage", 2): lambda h: [h.reps[j].update(slices=dict(h.reps[j]["slices"], x=c[:, j])) for c in [h.hand("x")] for j in ALL if j not in (0, 1)]}
with_e = lambda r, b: (r.shown["o"] + r.shown["e", "l"]) % 2
covered = shows("cover", "packed", 2, lambda r, b: [at_slot(r.w, [(r.seen[1][j]["terms"]["x"] - r.seen[1][j]["terms"]["y"])[0] for j in range(4)], range(4), s) for s in (0, 1)], [77, 99])
into_drawn = copied("into drawn", "shown")
traces = shows("lanes", "whole", 2, lambda r, b: r.shown["t"] @ E.off % 2, np.array(KEY["whole"][3][:8]) @ E.off % 2)

TABLE = [
    ("degree, degree of a form", "A2, a lift shows sums of lasting bits", [three_slots]),
    ("slots apart", "A2, a cheater holds a lasting value", [on_slot]),
    ("embedding", "A3, a false product passes", [product("lanes", bent=True)]),
    ("aims into domains", "A4, a pass tells a sum of lasting bits", [astray]),
    ("information sets", "A5, chosen values show", [learns(terms=dict(info=((("F", ("src", "whole", True), 3), (0, 1)),)), single=True)]),
    ("points of the mix", "A6, a sum of drawn values is known", [mixes(ys=(5, 5))]),
    ("rows of the mix", "A6, a drawn value is known", [mixes((0, 6), xs=tuple(range(6)), ys=(6,))]),
    ("dealers of the mix", "A6, a drawn value is known", [mixes(xs=(0,), ys=(1, 2), dealers=(0, 1, 0))]),
    ("end beside layout 4", "C13, the lists give a lasting value", [by_lists]),
    ("order of w", "A9, a false tie passes", [tie(SHORT, terms=dict(power=ORDER // 38737))]),
    ("width of quotients", "A9, a false tie passes", [tie(LONG, terms=dict(kb=74))]),
    ("names of groups", "A10, chosen values show", [learns(bad=(0, 6), terms=dict(cols=COLS("F")), owners=(2,), n=3, single=True)]),
    ("holders of the run", "A12, a lasting value shows", [strangers(STRANGE)]),
    ("dealer of the profile", "A12, a lasting value shows", [strangers(origin="X")]),
    ("dealer of the key", "A14, a batch runs on a lasting value that another dealer chose", [planted("own")]),
    ("dealer of the key, dealer in the name", "A14, another dealer comes first under the name of the key", [planted("first")]),
    ("dealer of the key, dealer in the name, taken once", "A14, another dealer replaces a lasting value", [planted("after")]),
    ("restart", "A17, a shown value serves again", [again("restart")]),
    ("admitted run", "B1, a lasting value shows", [strangers(origin="X", admit=False)]),
    ("own salt", "B2, a replay gives a hidden value", [replay]),
    ("key of a wire", "B5, a wire of one key serves another", [other_key]),
    ("free addresses", "B5, a shown value serves again", [again("after")]),
    ("named values if sealed", "B5, a value shows under the address of its neighbour and serves again", [unnamed(0)]),
    ("named values if sealed", "B5, a product with a whole factor shows other lanes, or values show in the other slot of a wire with equal slots", [other_lanes, equal_slots(False)]),
    ("named values if sealed, two factors", "B5, a product under a public factor shows other lanes", [three_factors]),
    ("an address for a wire", "B5, an output with no address shows and serves again", [no_address]),
    ("an address for a wire, named values if sealed", "B5, a value shows with no address and serves again", [unnamed()]),
    ("addresses of outputs if sealed", "B5, a value shows under a new address and serves again", [relayed("out"), relayed("sum")]),
    ("addresses of own reads if sealed", "B5, a value shows through its owner and serves again", [relayed("private"), relayed("note"), relayed("input")]),
    ("all addresses", "B5, a neighbour shows", [neighbour(how="wide", move=move_t([0, 1]))]),
    ("all addresses", "B5, a value under form (a) shows through its owner and serves again", [relayed(x, True) for x in ("private", "note", "input")]),
    ("shape from the record", "B6, a neighbour shows", [few("packed"), few("called single")]),
    ("slot from the record", "B6, a neighbour shows", [neighbour(pos=lambda A: {A(0): 1})]),
    ("fresh own key", "B8, eight lasting bits show", [own_columns]),
    ("one use", "C1, a lasting value shows", [*[shows(x, "packed", 3, lambda r, b: r.shown["x"] + r.shown["o"], [77, 99]) for x in ("twice", "own twice")],
        shows("mu", "single", "last", lambda r, b: r.view["x"] + at_slot(r.w, [r.seen[-1][j]["pts"]["F"][1, 0] for j in range(3)], range(3), 0), [4242])]),
    ("one use", "C1, a mask stands as a column of a mixed row and a lasting value shows", [in_column]),
    ("one use, code of a wire", "C1, a wire on a zero cover shows a neighbour, which serves again", [cover_read]),
    ("one use, code of a wire", "C1, a wire on the cover of a bundle or of a lift gives a lasting value", [shows("last part", "packed", 3, lambda r, b: r.shown["x"] + r.shown["o"], [77, 99]), shows("aimed", "bits", 3, with_e, KEY["bits"][3])]),
    ("code of a wire", "C2, a mask on a zero cover or on a source with equal slots gives a lasting value or a difference", [*[shows(x, "packed", 2, lambda r, b: r.shown["x"], [77, 99]) for x in ("zero mask", "own zero")], shows("equal mask", "packed", 2, lambda r, b: np.diff(r.shown["x"]), [22])]),
    ("domain of a lift", "C2, a false lift passes", [lifted(wrong, off_rho, public=True, how="whole rho")]),
    ("masks of this batch, drawn mask", "C1, a lasting value shows", [carried_mask]),
    ("factors in lanes", "C2, a false product passes, of a whole wire with a drawn or a public wire", [product("whole"), product("public", sel([0, 4], 8))]),
    ("two factors", "C3, a false product passes under a public factor", [product("factor", sel([0, 4], 8))]),
    ("two factors, degree of a form", "C3, a pass tells a sum of lasting bits", [steep_form(False)]),
    ("domain of an output", "C2, a pass tells a lasting bit, a false product passes or a neighbour shows", [sums("equal"), sums("lanes"), few("shapes")]),
    ("slot of a single wire", "C3, a hidden value shows", [other_slot]),
    ("power of two", "C3, a lifted value that is no bit passes", [lifted(lambda r: (r.out("y") > 1).any(), k=1)]),
    ("panels", "C4, a neighbour shows", [few("open")]),
    ("senders of a sum", "C4, a neighbour shows", [few("sum")]),
    ("covered from all", "C4, the coordinator picks a covered value", [follows("covered")]),
    ("loose from all", "C4, the coordinator picks what a loose place shows", [follows("loose")]),
    ("one cover, one use", "C5, two open places on one zero cover give a hidden value", [one_zero_cover]),
    ("one cover, one use, a piece for each value, one wire for a mask", "C5, two kept places on one bundle give a lasting value", [covered]),
    ("one cover, a piece for each value", "C5, a place by values under the wire of a bundle gives a lasting value", [under_bundle(True), under_bundle(False)]),
    ("kind of a cover", "C5, a kept place on a zero cover or on a source gives a lasting value", [shows("on zero", "packed", 2, lambda r, b: r.shown["x"], [77, 99]), on_source]),
    ("kind of a cover, one use", "C5, an open place on the mask of a kept place gives a lasting value", [shows("on mask", "packed", 3, lambda r, b: r.shown["x"] - r.shown["o"], [77, 99])]),
    ("kernel of a cover", "C5, a square leaves two guesses for four lifted bits", [lifted(parities, m=1, how="whole")]),
    ("drawn mask", "C5, a lasting value shows", [shows(x, "packed", 2, lambda r, b: r.shown["x"] + b["own"]["m"][0], [77, 99]) for x in ("owned", "into owned")]),
    ("random mask", "C5, a list gives a hidden value", [hidden("inputs", lambda r: r.view["x"][0], how="chosen"), hidden("inputs", lambda r: r.seen[1][3]["late"]["x"][0], how="late")]),
    ("domain of the mask", "C5, unequal slots pass", [unequal("inputs", "y", lie={"y": lambda s, b, v: v + [0, 5]}, args=dict(how="free"))]),
    ("domain of the mask", "C5, a new wire in another ring than its bundle gives lasting bits", [wide_wire]),
    ("a piece for each value", "C5, a lasting value or a difference of hidden values shows", [shows("slots", "equal", 2, lambda r, b: np.diff(r.shown["x"]) * inv(9), [555], moved("u", "deal", to=(0, 9), zero=(0, 1))),
        *[shows(x, "packed", 2, lambda r, b: np.diff(r.shown["x"]), [22]) for x in ("thin", "one piece")], shows("two factors", "single", 2, lambda r, b: np.diff(r.shown["x"]), [4242]),
        *[hidden("inputs", lambda r: (r.view["x"] - r.view["y"])[0], how=x) for x in ("other", "under")],
        lambda n: (lambda r: r.upto(2) and np.diff(r.view["x"][0]) % Q == np.diff(r.own["a"][0]) % Q)(mine(Run(World(n), "inputs", how="thin")))]),
    ("a piece for each value, one wire for a mask", "C5, a list of two words on a mask of one word gives a hidden value", [hidden("inputs", lambda r: r.view["x"][1] - r.view["x"][0], how="rows")]),
    ("one round for a mask", "C5, a lasting value shows", [shows(x, "single", 3, lambda r, b: r.shown["x"], [4242], ratio(1, 0)) for x in ("rounds", "rounds by slices")]),
    ("one wire for a mask", "C5, a hidden value shows", [twins, later("inputs", "x", [1], lambda r, o: r.view["y"][0] + o, lambda r: r.out("a")[1:], how="twin")]),
    ("one wire for a mask", "C5, the row lies on a lasting wire and a pass tells its bit", [old_wire(False)]),
    ("one wire for a mask", "C5, a kept wire takes two rows and a pass tells a lasting bit", [two_rows_(x) for x in ("mask", "cut", "second")]),
    ("one wire for a mask, named values if sealed", "C5, the row lies on a carried wire and a pass tells a bit whose address stays free", [old_wire(True)]),
    ("one wire for a mask, no reader of a mask", "C5, a place by elements names another mask and the wire of its bundle gives a lasting value", [shows("beside", "packed", 3, lambda r, b: r.view["x"] + r.shown["o"], [77, 99])]),
    ("no reader of a mask", "C6, a hidden value shows", [copied(x, "view") for x in ("read", "not named")] + [hidden("inputs", lambda r: r.view["x"][0] + r.view["o"], how=x) for x in ("input", "note", "column")]
        + [later("inputs", ("mask", "x"), [2, 3], lambda r, o: r.view["x"][0] + o, lambda r: r.out("a"), how="out")]),
    ("no reader of a mask, no slice before a reply", "C6, a place reads a mask whose reply comes as a slice and a lasting value shows", [into_drawn]),
    ("wires for loose places", "C6, a lasting value shows", [shows("loose", "single", 3, lambda r, b: r.shown["t"] + r.shown["x"], [4242], ratio(0, 1))]),
    ("wires for loose places, a place for a later wire", "C6, a wire on the mask of a loose place gives a lasting value", [shows("second", "packed", 3, lambda r, b: r.shown["t"] + r.shown["o"], [77, 99], sliced)]),
    ("whole masks, a piece for each value", "C6, four traces of a lasting value show", [traces]),
    ("readers of lasting wires", "C7, a lasting value shows", [shows(x, "packed", 3, lambda r, b: r.shown["x"], [77, 99], move_t([1, 1])) for x in ("open", "bare")]),
    ("no marked wire", "C7, a lasting value shows through a copy", [two_steps]),
    ("public values only", "C7, a cheater's input follows a list", [follows("list")]),
    ("readers of a lift", "C8, lifted bits show", [later("lifts", "copy", [("copy", v) for v in range(8)], lambda r, o: (o + r.shown["e", "l"]) % 2, lambda r: r.out("l"), how="copy")]),
    ("readers of a lift, a piece for each value, one use", "C8, the wire of a lift masks a place by values under a public reply and lasting bits show", [shows("rho", "bits", 2, with_e, KEY["bits"][3])]),
    ("readers of a lift, a piece for each value, one use, no slice before a reply", "C8, the same where the reply comes as a slice", [shows("into rho", "bits", 2, with_e, KEY["bits"][3])]),
    ("a drawn rho", "C8, a cheater knows the bits of a lifted source", [owned_rho]),
    ("a drawn rho, sources in Deal", "C8, the square of a lift gives lasting bits", [kept_rho]),
    ("open places wait", "C9, a cheater's input follows an open place", [follows("open")]),
    ("sums wait", "C9, a cheater's input follows a sum", [follows("sum")]),
    ("owner of a wire", "C10, a pass tells a hidden bit", [oracle("called, drawn"), oracle("called, listed")]),
    ("owner of a wire", "C10, a late input with no named owner moves", [false("la", moved("la", 2, zero=(0, 1)), unowned=True)]),
    ("own claims", "C10, a pass tells a hidden bit", [oracle("claim")]),
    ("own numbers", "C10, a pass tells a hidden bit", [oracle("number")]),
    ("owner in an address", "C10, a pass tells a hidden bit", [oracle("owner")]),
    ("r1 formed", "C11, a false tie passes", [tie({}, rnd=3, opt={"r1": 2}, move={("stage", 3): lambda h: set_numbers(h, h.view.get(("coin", 0), NAMED), (0, 1), ALL[1:])})]),
    ("r1 formed", "C11, a false tie passes under a late factor or a late part of a sum", [after_coin("factor"), after_coin("sum")]),
    ("coins from all", "C11, a false tie passes", [tie({}, rnd=2, opt={"coin panel": (0, 1, 2)}, move={("stage", 2): panel_coin})]),
    ("a wire for each coin", "C11, a false tie passes on quotients of 43 bits and coins by elements", [one_coin(43)]),
    ("link unread", "C11, an output gives sums on hidden numbers", [later("lines", ("nu", 3), [(3, 0), (3, 1)], lambda r, o: o + r.view["e", 3], lambda r: mm(lam(r.rid, r.view["coin", 0], 0), numbers(r, (3,))[0][:, None], Q)[:, 0], dealers=(3,), opt={"nu out": 1})]),
    ("no mask from link or check", "C11, a hidden value shows", [*[hidden("inputs", lambda r: r.view["x"][0] - np.array(r.view["e", 3]), how=x) for x in ("nu", "called link")], under_link]),
    ("no mask from link or check, one use", "C11, a drawn wire of the check or a coin masks a place and a lasting value shows", [shows("named", "single", "last", lambda r, b: r.view["x"] + at_slot(r.w, [r.seen[-1][j]["pts"]["F"][0, 0] for j in range(3)], range(3), 0), [4242]),
        shows("coin", "bits", 3, lambda r, b: r.view["x"] ^ (int(r.shown["coin", 0][0]) >> np.arange(8) & 1), KEY["bits"][3])]),
    ("random nu", "C11, the notes give sums on hidden numbers", [hidden("lines", lambda r: np.array(r.view["e", 3]), lambda r: mm(lam(r.rid, r.view["coin", 0], 0), numbers(r, (3,))[0][:, None], Q)[:, 0], dealers=(3,), opt={"chosen nu": 1})]),
    ("forms named", "C12, a form runs that the profile does not name", [lambda n, x=x: Run(World(n, forms="acd"), "basic", unlisted=x).go().all for x in (False, True)]),
    ("linear under a", "C12, a neighbour shows", [neighbour(how="times", move=move_t([0, 1]))]),
    ("factors from the name", "C12, a neighbour shows", [neighbour(how="note", lie={"n": lambda s, b, v: 1 - v})]),
    ("named values", "C12, a neighbour shows", [neighbour(at=[1]), lanes_named((0, 1)), lanes_named((0,), 3)]),
    ("named values", "C12, values show in the other slot of a wire with equal slots", [equal_slots(True)]),
    ("no output under a", "C12, a neighbour shows under a new address", [given_again]),
    ("all send after b", "C12, a cheater's input follows a later place", [follows("late"), follows("late sum")]),
    ("N in Deal", "C12, a false tie passes", [tie({**TURN, **FIT}, opt={"late N": 1}, move={("stage", 3): late_N})]),
    ("c is private", "C12, a false product passes", [lambda n: (lambda r: r.all and (r.out("y") != r.out("a") * r.out("u") % Q).any())(Run(World(n), "scale", how="factor", move=one).go())]),
    ("readers under c", "C12, a note gives a hidden value", [hidden("scale", lambda r: r.view["n"], move=one, how=x) for x in ("note", "chain", "longer")]),
    ("layout 4", "C13, the last list tells a lasting bit", [rings]),
    ("equal slots in a further row", "C13, a pass tells a lasting bit", [sums("plain")]),
    ("a sent form in a further row", "C13, a row on one wire with equal slots, and a pass tells a drawn or lasting bit", [oracle("nobody"), bare_row("bare row", 1), bare_row("two entries", 0), bare_row("no entry", 0)]),
    ("rows of the dither", "C14, a parity of the dither is known", [thin_dither((0, 1, 2, 3), (4,)), thin_dither((0, 1, 2, 3), (4,), 9)]),
    ("points of the dither", "C14, a parity of the dither is known", [thin_dither((0, 1, 2), (3, 3))]),
    ("one value for a key", "C14, a tag has one key on two values, and false values meet it", [tags("k1", "k1", how=x) for x in (None, "named", "turned", "joined")]),
    ("dealer in the position", "D1, sums of chosen values show", [learns(owners=(2, 3, 4, 5, 6))]),
    ("word in the position", "D1, sums of chosen values show", [learns(each=2)]),
    ("deal in the position", "D1, sums of chosen values show on columns", [learns(terms=dict(cols=COLS("F")), n=4)]),
    ("both columns in the position", "D1, chosen bits show on columns", [learns("E", terms=dict(cols=COLS("E")), n=16)]),
    ("sum of join", "D2, two addresses serve in two batches and both values show", [split]),
    ("one reply", "D, a second reply gives a hidden value", [second_reply]),
    ("slices in their round", "D3, false copies pass", [copies("late")]),
    ("slices in their round", "D3, a hidden value shows", [own_moved(True, 4)]),
    ("sources in Deal", "D3, the coordinator picks what an open place shows, or a mixed row follows it", [slowly("drawn"), slowly("mixed")]),
    ("a place for a later wire", "D3, the coordinator picks what an open place shows, or a wire of its own follows it", [slowly("kept"), slowly("back")]),
    ("a place for a later wire, random mask, all send after b", "D3, a late wire with no place follows an open place", [slowly("late")]),
    ("place in a pad", "D4, a difference of hidden values shows", [pads]),
    ("a square modulo its power", "D4, the high digits of a lifted wire show", [lifted(lambda r: all(x in (a, 15 - a) for x, a in zip(r.out(("rho", "s")), root(r.shown["sq", "s"], np.zeros(8, np.int64), 4))), public=True)]),
    ("sum of echo 1", "D5, a chosen value moves", [false("c", moved("c", "deal"))]),
    ("words of the first echo", "D5, a chosen value moves", [false("c", moved("c", "deal"))]),
    ("words on masks", "D5, a listed value moves", [false("li", moved(("mask", "li"), "deal"))]),
    ("replies lie in the domain", "D6, unequal slots pass", [unequal("keygen", "equal", move={"equal": lambda h, e: (np.resize(e, 2) + [0, 5]) % Q}), unequal("inputs", "y", lie={("list", "y"): lambda s, b, e: (np.resize(e, (1, 2)) + [0, 5]) % Q}, args=dict(how="equal"))]),
    ("range of replies", "D6, an input that reads digits of a reply moves", [digits(True), digits(False)]),
    ("own lists", "D7, a listed value moves", [false("li", {("pub", 2): lambda h, pub: dict(pub, li=(pub["li"] + 1) % Q)})]),
    ("range of the bit", "D9, a false lift passes", [lifted(wrong, {("e", "l"): lambda h, e: e + 2}, public=True)]),
    ("no test under c", "D10, a stop tells a hidden bit", [oracle("stop")]),
    ("range of e", "D12, a false tie passes", [tie({**TURN, **WIDE})]),
    ("fresh notes", "D13, false copies pass", [copies("foreseen")]),
    ("own note", "D13, false copies pass", [copies("fake")]),
    ("rows of kept places", "D14, a false product passes", [false("z1", {"z1": plus}), false("z2", {"z2": plus}, public=True)]),
    ("rows of open places", "D14, a false reply passes", [false("o", {"o": plus})]),
    ("rows of claims", "D14, a false claim passes", [false("g", lie={"g": lambda s, b, v: v + 2})]),
    ("row of the bits", "D14, a false lift passes", [lifted(wrong, {("e", "l"): lambda h, e: 1 - e}), lifted(wrong, {("e", "l"): lambda h, e: 1 - e}, public=True)]),
    ("row of the root", "D14, a false lift passes", [lifted(wrong, {("root", "l"): lambda h, v: (v + 2) % 16})]),
    ("row of iota", "D14, a false lift passes", [lifted(wrong, {("iota", "l"): lambda h, v: (v + 2) % 16})]),
    ("row of a square", "D14, a false lift passes", [lifted(wrong, {("sq", "l"): lambda h, v: (v + 2) % 16}, public=True)]),
    ("domain of sources", "D14, a false product passes", [false(("times", 0), ker("a", "deal"), "E")]),
    ("domain of chosen wires", "D14, a false product passes", [false(("times", 1), None, "E", {("slots", "d"): lambda s, b, v: v ^ KER})]),
    ("domain of mixed rows", "D14, a false product passes", [false(("times", 2), ker(("row", 0), "deal"), "E")]),
    ("domain of kept wires", "D14, a false product passes", [false(("times", 3), ker("z1", 2), "E")]),
    ("domain of late inputs", "D14, a false product passes", [false(("times", 4), ker("lb", 2), "E")]),
    ("domain of roots", "D14, a false lift passes", [lifted(wrong, {("stage", 2): off_iota})]),
    ("row of the ties", "D14, a false tie passes", [tie(TURN)]),
    ("rows of coins", "D14, a false tie passes", [tie(AHEAD, {("coin", 0): lambda h, e: NAMED})]),
    ("sum of echo 2", "D16, a late input moves", [false("la", moved("la", 2))]),
    ("words of the second echo", "D16, a late input moves", [false("la", moved("la", 2))]),
    ("form of sources", "D17, points that fit no polynomial pass", [false("ua", lone("ua", "deal"))]),
    ("form of chosen wires", "D17, points that fit no polynomial pass", [false("uc", lone("uc", "deal"))]),
    ("form of mixed rows", "D17, points that fit no polynomial pass", [false(("um", 0), lone(("um", 0), "deal"))]),
    ("form of kept wires", "D17, a kept single wire of degree f' passes", [false(("s", 0), moved(("s", 0), 3, to=(0, 1), zero=(0, 1)))]),
    ("form of late inputs", "D17, points that fit no polynomial pass", [false("ul", lone("ul", 2))]),
    ("raised entries", "D17, a single wire of degree f' passes", [false("us", moved("us", "deal", to=(0, 1), zero=(0, 1)))]),
    ("own point at form, MACs at form", "D17, points that fit no polynomial pass", [false("ua", lone("ua", "deal"))]),
    ("x0", "D14, a false copy passes", [false_copy({("stage", "form"): reopen})]),
    ("y0", "D14, Open gives a lasting factor", [shows("times", "packed", "form", factor, [[77, 0, 0], [99, 0, 0]])]),
    ("the blind", "D14, a false copy passes", [lambda n: (lambda r: r.all and r.out("r1")[0] != r.out("u1")[0])(Run(World(n), "back", move={"r1": plus, "blind": unblind}).go())]),
    ("the blind", "D14, the last list gives a lasting value beside a further row", [lambda n: by_lists(n, "blind")]),
    ("last sum in the digest", "D19, a false copy passes at four parties", [ends("late")]),
    ("ends of a MAC", "D19, a false copy passes at four parties", [ends("mirror")]),
    ("MACs at last", "D19, a false product passes", [false("z1", {"z1": plus, ("stage", "last"): bent})]),
    ("own point in the lists", "A9, a false copy passes at the other end of the check", [false_copy({("stage", "last"): free_line}, end="lists")]),
    ("last sum", "D19, a false product passes", [false("z1", {"z1": plus})]),
    ("later readers", "C4, the coordinator picks a reply that a later step reads", [follows("kept")]),
    ("mark at a pass", "D20, a lasting value shows through a copy", [two_steps]),
]

IDLE = [
    ("degree", "the bound on slots alone (the degree of the square refuses)", [three_slots]),
    ("degree of a form", "the degree of a form alone (the bound on slots or the test on two factors refuses)", [three_slots, steep_form(False)]),
    ("panel from the program", "the panel from the program (C4 tests each panel)", [false("z2", panel=x) for x in ((6, 5, 4, 3, 2, 1, 0), (0, 1, 2, 3, 4, 5))]),
    ("covered if sealed", "covered places in sealed programs only (no aimed move)", [lambda n: (lambda r: r.all and (r.out("v") != r.view["o"] * r.out("u") % Q).any())(Run(World(n), "follow", by="bare").go())]),
    ("lifts under d", "form (d) for lifts beside a bare place", [lifted(wrong, {("root", "l"): lambda h, v: 0 * v}, how="bare")]),
    ("taken once", "a key taken once alone (the test on the dealer refuses)", [planted("after")]),
    ("dealer in the name", "the dealer in the name of a key alone (the test on the dealer refuses)", [planted("first")]),
    ("masks of this batch", "masks of this batch alone (a drawn mask refuses)", [carried_mask]),
    ("one cover", "one cover alone (one use or a piece for each value refuses)", [covered, one_zero_cover, under_bundle(True), under_bundle(False)]),
    ("whole masks", "whole masks alone (a piece for each value refuses)", [traces]),
    ("no slice before a reply", "the rule on the slice of a mask alone (the test on readers refuses)", [into_drawn]),
    ("dealer in the position of a pair", "the dealer in the position of a pair", [pairs_of_covers]),
    ("own slice", "the owner's own point", [false("la", {("stage", 2): at_owner}), own_moved(False), own_moved(True)]),
    ("range of slices", "the range of slices", [false("z1", wrap("slices", "z1", 2))]),
    ("even squares", "even squares", [lifted(wrong, {("sq", "l"): lambda h, v: v + 1}, public=True)]),
    ("parity of a root", "the parity of the root of a lifted source (the other root is a shift)", [lifted(wrong, {("e", "s"): lambda h, e: 1 - e})]),
    ("domain of the blind", "the rows on the blind", [false("z1", {"z1": plus, **moved(("beta", "F"), "deal", to=[[0, 1]] * 3, zero=(0, 1))})]),
    ("form of roots", "roots in the test of form", [lifted(wrong, lone(("iota", "l"), 2))]),
    ("own point at last", "the own point in the list of D19 (the MACs refuse)", [false("z1", {"z1": plus, ("stage", "last"): lambda h: bent(h, 1)})]),
]

NEAR = [      # moves of rows whose test refuses the profile or the program, on a profile and a program that pass
    ("A2 (degree), two slots", lambda n: three_slots(n, 2)),
    ("A3 and C2, factors in lanes under the true embedding", product("lanes")),
    ("A5, the information sets of the profile", learns(single=True)),
    ("A6, five rows on seven dealers", mixes()),
    ("A9 (order of w), a generator", tie(SHORT)),
    ("A9 (width of quotients), 43 bits", tie(LONG, terms=dict(kb=43))),
    ("C3 (degree of a form), degree 6", steep_form(True)),
    ("C4 (covered from all), seven senders", follows("all")),
    ("C5 (kernel of a cover), a cover whose slots lie in the kernel", lifted(parities, m=1)),
    ("C11 (coins from all), seven senders", tie({}, rnd=2, move={("stage", 2): panel_coin})),
    ("C11 (a wire for each coin), two wires", one_coin(43, {})),
    ("C12 (N in Deal), N in Deal", tie({**TURN, **FIT}, move={("stage", 3): late_N})),
    ("C13 (layout 4), a factor in the ring of the row", lambda n: rings(n, "E")),
    ("C13 (end beside layout 4), the end on a blind", lambda n: by_lists(n, "blind")),
    ("C14 (rows and points of the dither), three groups of rows on five points", thin_dither((0, 1, 2), (3, 4))),
    ("C14 (one value for a key), two keys", tags("k1", "k2")),
]


def honest(ring, public, **terms):
    def run(n):
        r = Run(World(n, bad=(), **terms), "basic", ring=ring, public=public).go(); m = RINGS[ring].mod
        if r.passed < 7: return False
        a, b, l, one = r.out("a"), r.out("b"), RINGS[ring].l, np.arange(2 * RINGS[ring].l) % 2
        return all((x == y).all() for x, y in [(r.out("z1"), a * b % m), (r.out("z2"), a * b % m), (r.out("z3"), np.roll(a * a % m * b % m, 1)), (r.out(("s", 1)), a[l:]), (r.out("q"), a[:1]), (r.view["o"], b * one % m), (r.out(("row", 0)), 3 * one % m)] + [(r.out(x), one) for x in ("c", "li", "la")])
    return run


def key_made(n):
    r = Run(World(n, cols=COLS("F")), "keygen").go()
    return r.all and r.out(("single", 0))[0] == r.out("equal")[0] == r.out("key")[0] and (r.view["t"] == (r.view["rho"] * r.out("key") + r.out("e")) % Q).all()


def loose_tag(n): w = world(n); r = Run(w, "copy_", how="whole", key="whole").go(); return r.all and ((w.p[4].mem["kept"]["priv"]["t"] + r.out(("mask", "t"))[:8]) % 2 == KEY["whole"][3][:8]).all()
def after_fail(n): w, req, A, true = made(n); Run(w, "use", addrs=[A(0)], move=move_t([1, 1]), **req).upto(3); r = Run(w, "use", addrs=[A(1)], **req).go(); return r.all and r.out("x")[1] == true[1]
def dithered(n): w = World(n); r = Run(w, "dither").go(); return r.all and r.view["J"][0] % 16 == r.out(("u", 0))[0]
ok = lambda rule, judge, terms={}, **a: lambda n: (lambda r: r.all and bool(judge(r)))(Run(world(n, **terms), rule, **a).go())
HONEST = [honest(r, p, cols=c) for r in "FER" for p in (False, True) for c in ((), COLS(r))] + [honest("F", False, end="lists"), honest("E", True, xs=(0, 1), ys=(2, 3), dealers=(3, 4, 5, 6))]
HONEST += [ok("lifts", lambda r: not wrong(r), dict(cols=c), public=p) for p in (False, True) for c in ((), COLS("R", "E"))] + [ok("lifts", lambda r: (r.view["o"] == r.out("l")).all(), public=True, how="bare"), key_made, loose_tag, after_fail, dithered]
HONEST += [ok("lines", lambda r: (numbers(r, (2, 3, 4))[0] == numbers(r, ())[1]).all(), rnd=x) for x in (1, 2)]
HONEST += [ok("lines", lambda r: (numbers(r, (2, 3, 4))[0] == numbers(r, ())[1]).all(), dict(kb=43))] + [ok("digit", lambda r: (r.out("x") == r.out("u") // 1024).all(), late=x) for x in (True, False)]
HONEST += [ok("copy_", lambda r: [r.out(("x", i))[0] for i in (0, 1)] == [77, 99], how="cut", key="packed"), lanes_named((3,), 3), lanes_named(range(8))]
HONEST += [ok("copy_", lambda r: list(r.out("z")) == [r.out("u")[0], 4242], how="joint"), ok("follow", lambda r: (r.out("v") == r.view["o"] * r.out("u") % Q).all(), by="all")]
HONEST += [ok("copy_", lambda r: list(r.out("x")) == [77, 99], how="apart", key="packed")]
HONEST += [ok("copy_", lambda r: r.out("x")[0] == 4242), ok("tag", lambda r: r.out("tag")[0] == (31 * int(r.out("w")[0]) + 32 * int(r.out("w")[1])) % Q), ok("scale", lambda r: (r.out("x") == r.out("a") * r.out("u") % Q).all()),
           lambda n: (lambda w: (w.key(equal=KEY["equal"]), Run(w, "copy_", how="layout", key="equal").go().all)[1])(World(n))]

if __name__ == "__main__":
    fails = []
    named = [(rule_, text.replace(", ", " (%s), " % rule_, 1), plays) for rule_, text, plays in TABLE]
    say = lambda text, good_: (print("ok  " if good_ else "FAIL", text, flush=True), good_ or fails.append(text))
    controls(say, named, IDLE, HONEST)
    say("control: the search on pairs of columns finds a relation if a position names only the owners", pairs_of_covers(Net(0, ("both columns in the position",))))
    say("control: on three slots an honest batch passes among 9 holders and stops among 8 and 7", [passes(M) for M in (9, 8, 7)] == [9, 0, 0])
    for i, (text, play) in enumerate(NEAR):
        n = Net(i); won = play(n); say("control: the move runs under all rules and does not work, %s" % text, not won and not any(at in ("take", "request") for _, at, _ in n.refused))
    print("%d rows with %d plays, %d idle rows, %d honest runs, %d moves on sound programs; %d checks fail" % (len(TABLE), sum(len(x[2]) for x in TABLE), len(IDLE), len(HONEST), len(NEAR), len(fails)))
    raise SystemExit(bool(fails))
