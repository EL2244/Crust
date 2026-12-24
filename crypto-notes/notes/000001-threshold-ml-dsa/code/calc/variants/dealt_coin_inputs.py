"""The engine for coins on dealt bits as messages between parties, with the tests of step 2 in Table C of proofs/pingo-wider-check.md.

Run: python3 dealt_coin_inputs.py   (about five minutes)

Each play is a move of a lying coordinator beside cheaters, from the lines on step 2 in Table 2 there. It must fail under all rules and work with the rule of its row dropped.
The engine is real (_dealt_coin.py), among five signers at degree 2. Key generation is ideal, and the other steps are those of wider_check_inputs.py.
Plays run the circuit of the small attempt: seven fair bits, sums of eight bits and places in rounds 2 to 17. A move reads messages and the state of cheaters.
A judge reads the points of honest signers. It calls d false if d is not the coin plus the masks on the bits that these points hold, where a value off the domain counts by its low bit.
The moves on the last masks also run on the whole circuit for coins of 13 bits. The last part runs this circuit and signs at true sizes and the wider scales of section 3.4 for a stock verifier.
"""
import wider_check_inputs as WI
from _dealt_coin import *

WI.Signer, WI.Run = Coiner, Coined
ODD = next(v for v in range(2, 32, 2) if TIMES[v, v] & 1)  # off the domain, with a square that reads as the bit 1


class Inside(set):
    """The rules that the steps of the engine test. The other steps have the rows of wider_check_inputs.py."""
    on = False
    def add(s, x): return s.on and not x.endswith("in the name") and super().add(x)


class World(WI.World):
    def __init__(n, *a):
        super().__init__(*a)
        n.met = Inside()


def run(net, C, edit, sizes=(1,), lies={}):
    """Name and engine. edit(run, round, receiver, message) changes what the coordinator sends."""
    K = WI.born(net, "dealt", C)
    for i, lie in lies.items():
        K[i].lie = lie
    r = Coined(K, WI.ALL(5), list(sizes), lambda stage, i, m: edit(r, stage[1], i, m) if stage[0] == "coin" else edit(None, stage, i, m), run=WI.setup(K, WI.ALL(5)), active=WI.ALL(5))
    net.met.on = True
    r.done = r.engine(r.ask("listed", r.S, lambda i: dict(names=[r.h[j] for j in r.S])))
    net.met.on = False
    return r


def held(r):
    """The values that the honest points hold: drawn bits and owned bits."""
    value = lambda get: at(TWO, {r.S.index(i) + 1: get(r.o(i)["bits"]) for i in WI.good(r)[:3]})
    return value(lambda b: b[0]), {i: value(lambda b: b[1][i]) for i in r.S}


def true(r):
    (plain, own), sh = held(r), r.o(1)["shape"]
    return sh.clear(plain[:sh.fair * sh.K].reshape(-1, sh.K) & 1, {i: y & 1 for i, y in own.items()})


def direct(r):
    """The values d of a run with nobody corrupt by the definition: the coin of the held fair bits plus the masks that the signers keep. It reads no wire and no circuit."""
    o, out = r.o(1), {}
    sh, value = o["shape"], lambda bits: sum(int(y) << l for l, y in enumerate(bits))
    fair = held(r)[0][:sh.fair * sh.K].reshape(-1, sh.K) & 1
    for c, (b, k) in enumerate(sh.every):
        coin = value(fair[:, c])
        if sh.n == 13:
            zero = lambda x, no: next((n for n, y in enumerate(x) if not y), no)
            digit = lambda x, thr, to: value(x[:4]) if (n := zero(x[4:], None)) is not None and thr[value(x[:4])] >> 42 - n & 1 else to[value(x[:4])]
            coin = 256 * zero(fair[94:, c], sh.far) + sum(16**t * digit(fair[47 * t:47 * t + 47, c], *SC.TABLES[t][:2]) for t in range(2))
        out[b, k] = (coin + sum(value(r.K[i].rho(r.o(i)["passed"] | r.o(i), b, k)) for i in o["A"][b])) % 2**sh.n
    return out


def wrong(C, edit, sizes=(1,), lies={}): return lambda net: (r := run(net, C, edit, sizes, lies)).done and r.o(1)["passed"]["coin"] != true(r)
def poke(x, n, v): return np.append(x[:n], np.append(x[n] ^ v, x[n + 1:])).astype(np.uint8)
def top(r, n, m): return {**m, "reply": m["reply"] ^ np.eye(1, m["reply"].shape[1], dtype=np.uint8)} if n == 17 else m
def zero(nodes, x): return lag(TWO, (0, *nodes), x)[0]
def keep(r, n, i, m): return m


def flipped(when):
    """One false slice, handed with the reply of this round to the signer 2, which subtracts in the deal of the honest 1, moves the first bit of 1. The cheaters move their points along."""
    def play(net):
        first = {}

        def edit(r, n, i, m):
            first.update({i: m["slices"]} if n == 1 else {})
            if n != when or i in (1, 3):
                return m
            move = TIMES[inv(TWO, WI.ell(TWO, r, 2, 0)), WI.ell(TWO, r, 2, i)]
            return {**m, "slices": {**m.get("slices", {}), "owned": {**first[i]["owned"], 1: poke(first[i]["owned"][1], 0, move)}}}
        r = run(net, (4, 5), edit)
        return r.done and ints(poke(held(r)[1][1], 0, 1)) == r.o(1)["passed"]["own"]
    return play


def shifted(place, v, who):
    return lambda r, n, i, m: {**m, "slices": {**m["slices"], "drawn": poke(m["slices"]["drawn"], place, v)}} if n == 1 and i in who else m


def restored(when):
    """Nobody is corrupt. A mask leaves the domain in round 1, and the true drawn slices come with the reply of this round."""
    first = {}

    def edit(r, n, i, m):
        first.update({i: m["slices"]} if n == 1 else {})
        return shifted(8, ODD, WI.ALL(5))(r, n, i, m) if n == 1 else {**m, "slices": {"drawn": first[i]["drawn"]}} if n == when else m
    return wrong((), edit)


number = lambda u: num(np.packbits(rows(u), bitorder="little").tobytes())


def solve(columns, target):
    """A subset of the columns with this sum over GF(2), as a list of bits, or None."""
    found = {}
    for n, w in enumerate(map(number, columns)):
        m = 1 << n
        while w and w.bit_length() in found:
            w, m = w ^ found[w.bit_length()][0], m ^ found[w.bit_length()][1]
        found[w.bit_length()] = w, m
    m, target = 0, number(target)
    while target and target.bit_length() in found:
        target, m = target ^ found[target.bit_length()][0], m ^ found[target.bit_length()][1]
    return None if target else [m >> n & 1 for n in range(len(columns))]


def early_weights():
    """The top bit of the first d flips, and flips at places of the other attempts cancel it under the weights of round 2."""
    box = {}

    def edit(r, n, i, m):
        if n == 1:
            box.clear()
        if n == 3 and not box:
            o = r.o(5)
            sh = o["shape"]
            count = (sh.masks + sh.n) * sh.K
            w, free = weights(count + 4 * (sum(sh.own.values()) + sh.plain), count, o["g"], "rows"), [u for u in range(o["first"] * sh.K, count) if u % sh.K]
            box["flips"] = np.zeros(count, np.uint8)
            box["flips"][free], box["flips"][count - sh.K] = solve(w[free], w[count - sh.K]), 1
        return {**m, "reply": m["reply"] ^ box["flips"].reshape(-1, 12)[r.o(5)["first"]:][:len(m["reply"])]} if n in range(3, 18) else m
    return wrong((4, 5), edit, (12,))


def early_coin(r, n, i, m):
    """A false value at the last node of the first level cancels the error at a coin that is known."""
    if n != 18:
        return top(r, n, m)
    o, b = r.o(5), len(m["reply"]) // 2 + 1
    ell = basis(2 * b - 1, whole(1, "coin", o["g"])[0])
    return {**m, "reply": np.append(m["reply"][:-1], [m["reply"][-1] ^ over(times(ell[0], weights(o["rows"], len(o["places"]), *o["label"])[-1]), ell[-1])], 0)}


def bent(how):
    """After a flip of the top bit, the last lists are bent so that the trace of the product fits."""
    def edit(r, n, i, m):
        if n != "last" or how == "none":
            return top(r, n, m)
        move = {"own": lambda x: zero(tuple(j for j in (1, 2, 3) if j != i)[:2], x), "macs": lambda x: zero((i, i % 5 + 1), x), "degree": lambda x: (x == 5) * inv(TWO, lag(TWO, r.S, 0)[4])}[how]
        y = [np.append(u[:10], [u[10] ^ TIMES[move(x), gap(at_zero(m["points"]))]], 0) for x, u in enumerate(m["points"], 1)]
        return {**m, "points": y, "macs": r.toward(i, {j: r.K[j].mac("list", (2, r.o(j)["g"]), j, i, y[j - 1]) if j > 3 else r.sent[j]["macs"][i] for j in r.S if j != i})}
    return wrong((4, 5), edit)


def released(net):
    """The coordinator hands out d = 0 for all attempts, and calls in each block the first attempt whose scores alone lie in the window. The judge asks for a release on a true total outside it."""
    r = WI.fresh_run(net, "dealt", (3, 5), lambda r, stage, i, m: {**m, "reply": 0 * m["reply"]} if stage[0] == "coin" and stage[1] in range(10, 18) else m, (16, 16))
    if r.pool():
        WI.agree(r, (1,))
        for b in range(2):
            k, x = next(((k, x) for k, x in enumerate(r.scores(b, (1, 3, 5), WI.TEXT) or ()) if WI.inside(r, r.total(b, k, x))), (0, None))
            if x and r.call(b, k, x) and not WI.inside(r, r.total(b, k, x) + true(r)[b, k]):
                return True


def called(rule, edit, lie):
    """The pool goes on after the pass, and its one attempt is called under a window that takes each total.
    Gives four verdicts: d is false, the key of the honest keeper 1 opens in K, it opens in L, and the call signs."""
    r = WI.start(World(0, (rule,), WI.SMALL, (0, 256)), "dealt", (3, 5), (1,), lambda stage, i, m: edit(None, stage[1], i, m) if stage[0] == "coin" else m, lies={3: lie})
    WI.agree(r, (1,))
    sig, vw, keys = r.sign((1, 3, 5), WI.TEXT), r.got["answer"][1]["vw"], [(r.K[1].pair(j), j) for j in r.S[1:]]
    return [r.o(1)["coin"] != true(r), r.sums[1][0] == ints(sum(FK.coins(1, x, "key", vw, 1, j) for x, j in keys) % p), r.sums[1][1] == X(obj(big(x, "key", vw, 1, j) for x, j in keys)), bool(sig)]


def flip_first(r, n, i, m):
    """The move of flipped(1) beside the cheaters 3 and 5, whose points follow the false slice to 2."""
    ell = lambda x: lag(TWO, (1, 2, 4), x)[1]
    return {**m, "slices": {**m["slices"], "owned": {**m["slices"]["owned"], 1: poke(m["slices"]["owned"][1], 0, TIMES[inv(TWO, ell(0)), ell(i)])}}} if n == 1 and i in (2, 3, 5) else m


def reads(side):
    """Nobody is corrupt. In a run that passes, the coordinator solves a last list for hidden bits."""
    def play(net):
        box = {}
        r = run(net, (), lambda r, n, i, m: box.update(y=m["points"]) or m if n == "last" else m)
        o, (plain, own), c = r.o(1), held(r), ONE[None]
        for b, coin in o["coins"]:
            c = times(c[:, None], basis(b, coin)[None]).reshape(-1, 51)
        n, value = sum(len(q[0]) for q in o["places"]), at_zero(box["y"])
        if side == "Y":
            return r.done and (solve(c[:n], flip(value[5:10])[0] ^ c[n]) or [])[-7:] == ints(plain[:7])
        w, a, first = weights(o["rows"], o["rows"], *o["label"]), sum(map(len, own.values())), len(o["places"])
        columns = times(c[n], np.concatenate([w[first:first + a], w[first + 4 * a:first + 4 * a + len(plain)]]))
        return r.done and solve(columns, X(flip(value[:5]) * TRACE[TIMES[2, 1 << BIT]][:, None])) == ints(np.concatenate([*own.values(), plain]))
    return play


def solved(side, drop):
    """The same on the circuit for coins of 13 bits among five. Each wire is a sum of owned and drawn bits and of replies, which the coordinator finds by running the circuit on unit vectors.
    Gives the count of hidden bits that the solution has right and their number: all owned and drawn bits from the five rows of X, or the low 12 bits of the coin from the one row of Y."""
    box, full = {}, Full()
    r = run(World(0, drop, full, full.window), (), lambda r, n, i, m: box.update({n: m}) or m)
    o, (plain, own), c = r.o(1), held(r), ONE[None]
    sh, a = o["shape"], sum(map(len, own.values()))
    for b, coin in o["coins"]:
        c = times(c[:, None], basis(b, coin)[None]).reshape(-1, 51)
    unit = np.eye(a + sh.plain, a + sh.plain + 1, 1, dtype=np.uint8)  # the first column sets all bits to zero
    w = {name: y.ravel() for name, y in sh.wires(unit[a:a + sh.fair], {i: unit[sh.own[1] * (i - 1):sh.own[1] * i] for i in r.S}).items()}
    left, right, lin, at_, shown, masks = [], [], [], [], [], iter(unit[a + sh.fair:])
    for n in range(2, sh.rounds + 2):
        for (name, pairs, y, masked), e in zip(sh.circuit(w, n - 1, sh.A, sh.chain, sh.far, shown), box[n]["reply"]):
            u = next(masks) if masked else w[0]
            left, right, at_, lin = left + [x for x, _ in pairs], right + [x for _, x in pairs], at_ + [len(lin)] * len(pairs), lin + [y ^ u]
            w[name], shown = e ^ u, shown + [e] * (not masked)
    value, n, om = at_zero(box["last"]["points"]), len(left), weights(o["rows"], o["rows"], *o["label"])
    sums = lambda forms, values: (lambda y: (y[0], y[1:] ^ y[0]))((np.array(forms, float).T @ rows(values).reshape(len(values), 255) % 2).astype(np.uint8))  # the constant part, and the part of each bit
    if side == "Y":
        fixed, columns = sums(right, c[:n])
        v, E = solve(columns, rows(flip(value[5:10])[0] ^ c[n]).ravel() ^ fixed), (o["passed"]["coin"][0, 0] - sum(y << l for i in r.S for l, y in enumerate(ints(own[i][:13])))) % 2**13
        return sum(v is not None and (x[0] + (x[1:] ^ x[0]) @ np.array(v)) % 2 == E >> l & 1 for l, x in enumerate(right[-12:])), 12
    fixed, first = sums(left + lin, np.concatenate([times(c[:n], om[at_]), times(c[n], om[:len(lin)])]))
    other = [rows(times(c[n], np.concatenate([om[len(lin) + a * t:][:a], om[len(lin) + 4 * a + sh.plain * t:][:sh.plain]]))).reshape(-1, 255) for t in range(4)]
    seen = [rows(X(flip(value[:5]) * TRACE[TIMES[1 << t, 1 << BIT]][:, None])).ravel() for t in range(5)]
    v = solve(np.concatenate([first] + other, 1), np.concatenate([seen[0] ^ fixed] + seen[1:]))
    return sum(x == y for x, y in zip(v or (), ints(np.concatenate([*own.values(), plain])))), a + sh.plain


def unfit(net):
    """Beside one cheater, a false slice puts one point of a mask off the degree."""
    return run(net, (5,), shifted(7, 1, (2,))).done


def ahead(named):
    """The same, and the slice for the blind cancels it in the test of form, under weights formed in round 1 from notes of zeros and a guess of the reply of round 2.
    The coordinator puts zeros at these places of the notes. It runs new pools until the guess fits, and gives up once the notes differ from its guess."""
    def play(net):
        box = {}

        def edit(r, n, i, m):
            if n == 1 and i == 2:
                o = r.o(5)
                sh = o["shape"]
                a = sum(sh.own.values())
                box["guess"] = H("chain", 2, H("chain", 1, o["pid"]), np.zeros((2, 1), np.uint8), [bytes(32)] * 5, None)
                fix = weighted(np.eye(1, a + sh.plain + sh.wide - 51, a + 7, dtype=np.uint8)[0], box["guess"], "form")
                drawn = poke(m["slices"]["drawn"], 7, 1)
                return {**m, "slices": {**m["slices"], "drawn": np.append(drawn[:-51], drawn[-51:] ^ fix)}}
            if n == 2:
                m = {**m, "notes": [bytes(32) if j in named else y for j, y in zip(r.S, m["notes"])]}
                box["notes"] = not any(map(any, m["notes"]))
            if n == 3:
                box["fits"] = r.o(5)["g"] == box["guess"]
            return m
        for _ in range(40):
            box.clear()
            done = run(net, (5,), edit).done
            if done or box.get("fits", True) or not box["notes"]:
                return done
    return play


mirror = lambda r, i, m: {**m, "macs": r.toward(i, r.sent[i]["macs"])}
other_name = lambda r, n, i, m: {**m, "names": m["names"][:4] + [bytes(32)]} if n == "listed" and i == 1 else mirror(r, i, m) if n == 1 else m
def passes(C, edit): return lambda net: run(net, C, edit).done
def last_level(r, n, i, m): return {**m, "reply": m["reply"] ^ ONE} if r and i == 1 and n == 17 + len(r.o(5)["shape"].plan) else mirror(r, i, m) if n == "echo" else m


def bent_form(how):
    def edit(r, n, i, m):
        if n == 4:
            y, far = m["points"], 0 * ONE
            return {**m, "points": y[:1] + [at(TWO, {1: y[0], 3: y[2], 4: y[3]}, 2)] + y[2:] if how == "own" and i == 2 else [at(TWO, {i: y[i - 1], 6: far, 7: far}, x) for x in r.S]}
        return shifted(7, 1, (2,))(r, n, i, m)
    return passes((5,), edit)


TABLE = (
    ("words in the first echo", "slices in the first echo: an honest bit flips", [flipped(1)]),
    ("first echo", "the first echo: the same", [flipped(1)]),
    ("owned slices with the first reply only", "owned slices with the first reply only: the same, with the reply of round 4 or 16", [flipped(4), flipped(16)]),
    ("drawn slices with the first reply only", "drawn slices with the first reply only: all pass with a false d, with nobody corrupt", [restored(17)]),
    ("rows of the domain owned", "rows for owned bits: the same, beside two cheaters", [wrong((3, 5), keep, lies={3: dict(off=lambda v: poke(v, 0, ODD))})]),
    ("rows of the domain drawn", "rows for drawn bits and masks: the same, with nobody corrupt", [wrong((), shifted(8, ODD, WI.ALL(5)))]),
    ("kept places in the batch", "a row for each kept place: the same", [wrong((4, 5), lambda r, n, i, m: {**m, "reply": poke(m["reply"].ravel(), 0, 1)[:, None]} if n == 2 else m)]),
    ("open places in the batch", "a row for each open place: the same", [wrong((4, 5), lambda r, n, i, m: top(r, n, m))]),
    ("weights after the last reply", "weights after the last reply: the same", [early_weights()]),
    ("coin after the reply", "a coin after the reply of its level: the same", [wrong((4, 5), early_coin)]),
    ("own last list", "the own last list stands: the same", [bent("own")]),
    ("MACs on the last lists", "MACs on the last lists: the same", [bent("macs")]),
    ("degree of the last lists", "the degree of the last lists: the same", [bent("degree")]),
    ("trace of the product", "the trace of the product: the same, and a release outside the window", [bent("none"), released]),
    ("mask of X", "the mask of X: all owned and drawn bits show in a run that passes", [reads("X")]),
    ("mask of Y", "the mask of Y: the coin shows in a run that passes", [reads("Y")]))
IDLE = (
    ("join", "Join", [passes((4, 5), other_name)]), ("names in a MAC", "both ends in a MAC", [passes((4, 5), other_name), passes((4, 5), last_level)]),
    ("test of form", "the test of form", [unfit]),
    ("own point of form", "the own point in the test of form", [bent_form("own")]), ("MACs on the points of form", "MACs on these points", [bent_form("macs")]),
    ("own note", "the own note", [ahead(WI.ALL(5))]), ("fresh notes", "fresh notes", [ahead((5,))]),
    ("second echo", "the second echo", [passes((4, 5), last_level)]))
HONEST = [lambda net: (r := run(net, (), keep, (3, 2))).done and r.o(1)["passed"]["coin"] == direct(r) and all(ints(y) == r.o(i)["passed"]["own"] for i, y in held(r)[1].items())] + [
    WI.honest(form, V, **more) for form, V, more in (("dealt", (1, 2, 3), {}), ("dealt", (1, 2, 3), dict(a=2)), ("three", (1, 2, 3, 7), {}), ("pairs", (2, 4, 8), {}), ("dealt", (1, 2, 3), dict(blind=False)))]

if __name__ == "__main__":
    check = WI.check
    check.bad = 0
    controls(check, TABLE, IDLE, HONEST, World)
    nets = [(plays[0], World(0, (rule,))) for rule, _, plays in IDLE if "note" in rule]
    last = [play(net) or net.refused[-1][2] for play, net in nets]
    check("without the own note or fresh notes the weights formed ahead pass the test of form, and the degree of the last lists refuses in %d of 2" % (n := last.count("degree of the last lists")), n == 2)
    last = [play(net := World(0)) or net.refused[-1][2] for play, _ in nets]
    check("control: under all rules these two moves end at the tests named %s" % " and ".join(last), last == ["own note", "test of form"])
    traced = [plays[0] for rule, _, plays in TABLE if rule.startswith(("rows", "kept", "open", "weights", "coin"))]
    last = [play(net := World(0)) or {x[2] for x in net.refused} for play in traced]
    check("control: under all rules the moves on rows, weights and coins are refused by the trace of the product alone in %d of %d" % (n := last.count({"trace of the product"}), len(last)), n == len(last))
    drawn, owned = called("rows of the domain drawn", shifted(8, ODD, WI.ALL(5)), {}), called("rows of the domain owned", keep, dict(off=lambda v: poke(v, 0, ODD)))
    check("without the rows for drawn bits a later call on the false d opens both keys of an honest keeper and signs", all(drawn))
    check("without the rows for owned bits the key in L stays shut at this call, which does not sign", owned == [True, True, False, False])
    check("without the first echo d follows the flipped bit of the honest signer, and the key in L stays shut at a later call, which does not sign", called("first echo", flip_first, {}) == [False, True, False, False])
    for side, text in (("X", "all owned and drawn bits"), ("Y", "the low bits of the coin")):
        (n, count), (under, _) = solved(side, ("mask of " + side,)), solved(side, ())
        check("on the circuit for coins of 13 bits among five, without the mask of %s, %s: %d of %d show, and %d under the rule" % (side, text, n, count, under), (n, under) == (count, 0))
    lies = [WI.false(form, C, V) for form, C, V in (("dealt", (4, 5), (1, 4, 5)), ("three", (5, 6, 7), (1, 5, 6, 7)))]
    check("a false score under all rules: %d of 2 pass" % (n := sum(bool(x(World(i))) for i, x in enumerate(lies))), n == 0)
    full, signed, right = Full(), [], []
    for seed, a in enumerate((1, 2, 1, 2)):
        net = World(seed, (), full, full.window)
        r = WI.start(net, "dealt", (), (8,) * 4, a=a)
        right.append(r.o(1)["coin"] == direct(r))
        WI.agree(r, (1, 2, 3))
        while sig := r.sign((1, 2, 3), WI.TEXT):
            signed.append(full.verify(r.K[1].store["pk"], *WI.TEXT, sig) and not full.verify(r.K[1].store["pk"], b"", b"other", sig))
    check("at true sizes each d is the coin plus the masks in %d pools of %d, with 32 attempts each" % (sum(right), len(right)), all(right))
    wires = Shape.wires
    Shape.wires = lambda s, fair, own: wires(s, fair, {i: np.roll(y, -s.n) for i, y in own.items()})
    r = WI.start(World(0, (), full, full.window), "dealt", (), (3, 3), a=1)
    check("control: on wires that read the masks of the next attempt, %d of 6 values d are right" % (n := sum(r.o(1)["coin"][x] == y for x, y in direct(r).items())), n < 6)
    check("with three approvers and two helpers, the stock verifier accepts %d of %d" % (sum(signed), len(signed)), signed and all(signed))
    raise SystemExit(check.bad > 0)
