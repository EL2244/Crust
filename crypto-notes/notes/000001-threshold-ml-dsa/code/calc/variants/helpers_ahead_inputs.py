"""Pingo with helpers ahead, as messages between parties, with the tests of Tables A to C of proofs/pingo-helpers-ahead.md.

Run: python3 helpers_ahead_inputs.py   (about a minute)

Each play is a move of a lying coordinator beside f cheaters. It must fail under all rules and work with the rule of its row dropped.
The first four rows put a false value into the description, which all holders take from their callers. The row on the carrier needs two builds among honest parties, which lie outside the model.
Key generation, with no key check, and the engines for coins and powers are ideal. The attempt is the small one of _pingo_small.py, with a response of one residue and no stock verifier.
"""
from _ahead_parties import *
from wider_check_inputs import ALL, JOINED, LONG, SMALL, TEXT, World, agree, call, check, far, inside

FORMS = dict(five=((5, 5, 2, 3, "ramp", "seeds"), None), spare=((7, 5, 2, 3, "ramp", "seeds"), None), seven=((7, 7, 3, 4, "ramp", "seeds"), None), triangle=((5, 5, 2, 3, "triangle", "seeds"), ((1, 2), (3, 4, 5))))


class Here(World):
    def __init__(n, *a):
        super().__init__(*a)
        n.powers = Powers(n)


class Bare(Ahead):
    """For a control: both blinds are zero, so the check passes on all values."""

    def field(s, o, *label): return 0 if label == ("blind",) else super().field(o, *label)
    def twin(s, o, *label): return 0 if label == ("blind",) else super().twin(o, *label)


class Open(Here):
    party = Bare


def born(net, key, C, **change):
    net.C = set(C)
    return keygen(net, getattr(net, "party", Ahead), dict(row=FORMS[key][0], teams=FORMS[key][1], protocol="ahead", forms=("plain", "coin"), window=net.window) | change, C)


def make(net, key, C, form="plain", edit=None, S=ALL(5), A=(1, 2, 3), shape=(2, 2, 8), lies={}, name={}, **change):
    if K := born(net, key, C, **change):
        for i, lie in lies.items():
            K[i].lie = lie
        box = []
        box.append(Leave(K, S, A, form, *shape[:2], [shape[2]] * (shape[0] * shape[1]), edit and (lambda *a: edit(box[0], *a) if box else edit(None, *a)), **name))
        return box[0]


def start(*a, **more): return r if (r := make(*a, **more)) and r.pool() else None
def false(key="five", C=(2, 3), form="plain", edit=None, **more): return lambda net: bool(r := start(net, key, C, form, edit, **more)) and far(r, r.A, C[-1])
def on(stage, change, who=None): return lambda r, at_, i, m: change(r, i, m) if at_ == stage and (who is None or i in who) else m


def known(key, C, **change):
    """The cheaters add their own pieces, each 0 to 2 times. The move works if one of these sums has the public key as its image, which only the key has."""
    def play(net):
        if K := born(net, key, C, **change):
            own = list({G: x for c in C for G, x in K[c].store["pieces"]}.values())
            return any(SMALL.public(obj(times) @ np.stack(own), None) == K[C[0]].store["pk"] for times in product(range(3), repeat=len(own)))
    return play


def honest(key, form, **more):
    def play(net):
        r = start(net, key, (), form, **more)
        agree(r, r.A)
        return (sig := r.sign(r.A, TEXT)) and SMALL.verify(r.K[1].store["pk"], *TEXT, sig)
    return play


def signs(key, C, first=lambda r: agree(r, r.A), **more): return lambda net: bool(r := start(net, key, C, **more)) and not first(r) and bool(r.sign(r.A, TEXT))


# A key of the base: its description names no form of this protocol, and the approval of its host names no signers.
of_base = signs("five", (2, 3), lambda r: r.K[1].approved.add((r.kid, r.S, None, TEXT)), protocol="base", forms=())


def open_window(**more):
    def play(net):
        if r := start(net, "five", (2, 3), **more):
            agree(r, r.A)
            return any(bool(r.call(0, k, x)) for k, x in enumerate(r.scores(0, r.A, TEXT)) if not inside(r, r.total(0, k, x)))
    return play


def partial(key, C, A):
    """A release by signers whose shares no key check read."""
    return signs(key, C, lambda r: agree(r, r.A) or r.__dict__.update(pk=SMALL.public(sum(r.K[i].share(A) for i in A), None)), A=A)


def wished(how):
    """An honest signer marks a pool ready on a toss that the coordinator chose. Corrupt signers take the polynomial of signer 1, so their MACs hold."""
    def line(r, i, m):
        tau, j = r.got["toss"], i if how == "reflect" else 1
        return {**m, "line": coefficients(P, {0: 7, 1: tau[1], 4: tau[4]} if how == "few" else {0: 7, j: tau[j], 9: 0})}

    def edit(r, stage, i, m):
        if stage == "confirm" and how == "reflect":
            return {**m, "macs": {**r.left[i]["macs"], **{j: r.K[j].mac("echo", (r.o(i)["pid"], "toss"), j, i, r.o(i)["tr"]) for j in (4, 5)}}}
        return line(r, i, m) if stage == "ready" and (how == "few" or i < 4) else m

    def play(net):
        r = start(net, "five", (4, 5) if how == "reflect" else (2, 3), edit=edit, S=ALL(4) if how == "few" else ALL(5), shape=(2, 2, 16))
        return r if r and r.o(1)["line"][0] == 7 else None
    return play


def afterwards(how, rule):
    """After a toss of the coordinator: the number of values tr among the signers, and whether the pool then signs."""
    r = wished(how)(Here(0, [rule]))
    return len({r.o(i)["tr"] for i in r.A}), bool(agree(r, r.A) or r.sign(r.A, TEXT))


def early(net):
    """The helpers open the toss on a digest of the coordinator before any root is sent, and a cheater forms tr. The move works if the honest signer is then ready on this tr."""
    r, fixed = make(net, "five", (2, 3)), H("fixed ahead")
    r.ask("listed", r.S, lambda i: dict(names=[r.h[j] for j in r.S]))
    r.ask("roots", (4, 5), lambda i: {})
    o, tau = r.o(2), r.ask("toss", (4, 5), lambda i: dict(digest=fixed))
    lst = H("list", o["pid"], fixed)
    line = coefficients(P, {2: r.K[2].field(o, "toss", lst), **tau})
    tr = H("turn", lst, o["dig"], net.coins.result(o["pid"]), line)
    lists = r.ask("roots", r.A, lambda i: {})
    r.ask("toss", r.A, lambda i: dict(lists=lists, digest=fixed))
    left = r.ask("ready", r.S, lambda i: dict(line=line))
    return 1 in r.ask("confirm", (1,), lambda i: dict(macs={j: m["macs"][i] for j, m in left.items() if j != i})) and r.o(1)["tr"] == tr


def split(**other): return lambda net: bool(r := start(net, "five", (2, 3), edit=on("begin", lambda r, i, m: {**m, **other}, (4,)))) and far(r, r.A, 3)


def wrapped(net):
    """An approval on a context of 256 bytes serves the empty context and a longer message."""
    r = start(net, "five", (2, 3), edit=on("reveal", lambda r, i, m: {**m, "text": LONG}, (1,)))
    agree(r, (1,), LONG)
    return bool(r.sign(r.A, JOINED))


def twice(net):
    """Two calls in one series show the difference of two honest directions."""
    r = start(net, "five", (2, 3), shape=(1, 2, 16))
    agree(r, r.A)
    found = []
    for b, x in [(b, r.scores(b, r.A, TEXT)) for b in (0, 1)]:
        k = next(k for k, y in enumerate(x) if inside(r, r.total(b, k, y)))
        found.append((r.ask("prove", (1,), lambda i: dict(b=b, k=k, scores=x[k])).get(1), r.o(1)["blocks"][b]["tries"][k]["x"]))
    return all(m for m, _ in found) and ints(obj(found[0][0]["leaf"][1]) - obj(found[1][0]["leaf"][1])) == ints(obj(found[0][1]) - obj(found[1][1]))


def even(form):
    """Each chi travels as a number. One that exceeds a bit by two moves the score by 64, and the second field reads its parity."""
    def play(net):
        r = start(net, "five", (2, 3), form, shape=(3, 1, 12), lies={3: dict(chi=lambda x: x[:5] + [x[5] + 2] + x[6:])})
        return call(r, r.A, 3, lambda b, k, v: -64 * (1 - 2 * int(r.K[3].bit(r.o(3), P, 3, "series", b, whole=True)[5] % 2)))
    return play


class Word(Ahead):
    """chi travels as a word with three high bits. The relation reads the low bits, and the second field takes the whole word at the place of its signer."""

    def laid(s, o, b, k, i, ct, c, score, m, *rest): return super().laid(o, b, k, i, ct, c, score, {**m, "chi": m["chi"][:s.L.bits]}, *rest)


class Cut(Word):
    """The second field reads the low bits too."""

    def claimed(s, o, proofs): return super().claimed(o, {i: {"chi": m["chi"][:s.L.bits]} for i, m in proofs.items()})


def high(form, party):
    """Cheater 3 flips bit 2 of its chi, which moves its score by four, and a high bit in the word of cheater 2 falls on the same place in the second field."""
    def play(net):
        net.party = party
        r = start(net, "five", (2, 3), form, shape=(1, 1, 64), lies={2: dict(chi=lambda x: x + [0, 0, 1]), 3: dict(chi=lambda x: x[:2] + [1 - x[2]] + x[3:])})
        return call(r, r.A, 3, lambda b, k, v: 8 * r.K[3].rho(r.o(3), b, k)[2] - 4)
    return play


def two_leaves(net):
    """A second leaf for one attempt stands at the place of another block, with the opposite direction."""
    r = start(net, "five", (2, 3), shape=(2, 2, 16), lies={3: dict(direction=lambda b, k, st: dict(x=[1 - 2 * (b % 2)] * 6), named=lambda b: b - b % 2)})
    score = lambda b, k: r.o(3)["blocks"][b]["n"][k]
    return call(r, r.A, 3, lambda b, k, v: -2 * score(b, k), lambda b, k, move: b % 2 == 0 and move > 0 and not r.K[3].lie.update(other=b + 1, n=-score(b, k), more=dict(place=16 + k)))


def filled(net):
    """A direction ten times too long, repaired by values at the free places."""
    lie = dict(direction=lambda b, k, st: dict(x=[10] * 6), late=lambda x: [0, 0, 1] + x[3:], more=dict(free=squares(-594, P)[:2]))
    r = start(net, "five", (2, 3), "coin", shape=(3, 1, 16), lies={3: lie})
    return call(r, r.A, 3, lambda *a: 0, lambda b, k, move: abs(r.o(3)["blocks"][b]["n"][k]) > 12)


less = lambda *stages: lambda r, stage, i, m: {j: x for j, x in m.items() if j != 3} if stage in stages else m
flipped = on("proofs", lambda r, i, m: {**m, 1: {**m[1], "chi": [1 - v for v in m[1]["chi"]]}})
def changed(form, edit): return lambda net: bool(r := start(net, "five", (2, 3), form, edit)) and not agree(r, r.A) and bool(r.sign(r.A, TEXT))


def no_first(net):
    """The first part of the cheater is left out, on an attempt where its bits chi are zero. It opens pools until one has such an attempt."""
    K = born(net, "five", (2, 3))
    for _ in range(60):
        r = Leave(K, ALL(5), (1, 2, 3), "coin", 1, 1, [60], lambda *a: less("proofs")(None, *a))
        r.pool()
        x, o = K[3], r.o(3)
        zero = [k for k in range(60) if x.rho(o, 0, k) == ints(x.bit(o, P, 3, "series", 0, whole=True) % 2)]
        if zero and (call(r, r.A, 3, lambda b, k, v: 80 - v, lambda b, k, move: k in zero and abs((move + 128) % 256 - 128) > 45) or net.refused):
            return not net.refused


def two_sums(net):
    """The honest signers 1 and 2 get e + 1 and e + 3. The hidden part of each factor then cancels, and cheater 3 takes the known part off its messages."""
    held, move = {}, {1: 1, 2: 3}

    def edit(r, stage, i, m):
        if (stage, i) == ("ready", 4):
            held.update(r.K[4].pools[m["h"]])
        return {**m, "e": [(m["e"][0] + move[i]) % P, m["e"][1]]} if stage == "answer" and i in move else m
    r = start(net, "five", (3, 4), edit=edit)
    true = r.K[3].answer

    def answer(**m):
        out = true(**m)
        for i in r.A:
            nu = coefficients(P, {0: 0, **{j: r.K[j].field(o, "factor", m["b"] // o["m"], i) for j, o in ((3, r.o(3)), (4, held))}})
            out["keys"][i][0] = int(out["keys"][i][0] - sum(move[l] * w * value(P, nu, l) for l, w in zip(move, lag(P, r.A, 0)))) % P
        return out
    r.K[3].answer = answer
    return far(r, r.A, 3)


TABLE = (
    ("table", "A, the row stands in the table: cheaters hold all pieces, or a release passes no window", [known("five", (1, 2), row=(5, 5, 2, 2, "ramp", "seeds")), open_window(window=(0, 256))]),
    ("pairs and triangle", "A, the sizes of pairs and triangle, the triangle last: cheaters hold all pieces", [known("triangle", (1, 4), teams=((1, 2, 3), (4, 5))), known("triangle", (4, 5), teams=((1, 2, 3, 4), (5,)))]),
    ("disjoint, all holders", "A, disjoint and covering: the same", [known("triangle", (1, 3), teams=((1, 2), (1, 3, 4)))]),
    ("members are holders, all holders", "A, holders and covering: the same", [known("triangle", (1, 3), teams=((1, 2), (3, 8, 9)))]),
    ("the least holder carries", "A, the least holder carries a piece, under two builds: the hidden piece stays out of the key", [known("triangle", (1, 5))]),
    ("row from the store", "A, the row from the store: a release passes no window", [open_window(name=dict(row=dict(window=(0, 256))))]),
    ("protocol, form is served, approval names A", "B, a key under this protocol, with the form and the signers in the approval: one honest approval signs under a key of the base", [of_base]),
    ("count of holders", "B, 2f + 1 holders: the coordinator sets the toss", [wished("few")]),
    ("count of signers", "B, f + 1 signers: a release on shares that no key check read", [partial("five", (2, 3), (1, 2, 3, 4))]),
    ("worker set", "B, a worker set: the same", [partial("triangle", (4, 5), (1, 2, 3))]),
    ("a signer forms the digest", "B, a signer forms the digest: the toss opens before the roots", [early]),
    ("echo of the toss", "B, the echo of the toss: the coordinator sets the toss", [wished("lone")]),
    ("names in a MAC", "B, both ends in a MAC: the same", [wished("reflect")]),
    ("approval names A", "C, an approval names the signers: it is spent on other ones", [signs("five", (2, 3), lambda r: r.K[1].approved.add((r.kid, r.S, (1, 4, 5), TEXT)))]),
    ("short context", "C, the length of a context: a message that nobody approved is signed", [wrapped]),
    ("series is taken", "C, one call in a series: the difference of two directions shows", [twice]),
    ("chi are bits", "C, each chi is a bit, in a build that carries it as a number: a false score passes", [even("plain"), even("coin")]),
    ("chi are bits", "C, zero high bits in the word chi, in a build that adds the whole word in the second field: a score moved by four passes", [high("plain", Word), high("coin", Word)]),
    ("place of a leaf", "C, the place of a leaf: a direction is picked after the toss", [two_leaves]),
    ("free places are constants", "C, no value at a free place: a long direction passes", [filled]),
    ("one second part each", "C, one second part for each signer: a false score passes", [false(form="coin", edit=less("seconds"))]))
IDLE = (
    ("disjoint", "disjoint sets alone", [known("triangle", (1, 3), teams=((1, 2), (1, 3, 4)))]), ("members are holders", "members that are holders alone", [known("triangle", (1, 3), teams=((1, 2), (3, 8, 9)))]),
    ("all holders", "the cover of all holders alone", [known("triangle", (1, 3), teams=x) for x in (((1, 2), (1, 3, 4)), ((1, 2), (3, 8, 9)))]),
    ("protocol, form is served", "the protocol and the form", [of_base]), ("protocol, approval names A", "the protocol and the signers in the approval", [of_base]),
    ("form is served, approval names A", "the form and the signers in the approval, under a key of the base", [of_base]), ("form is served", "the test of the form", [false(form="coin", forms=("plain",))]),
    ("signers in the name", "the signers in the name", [split(A=(2, 3, 5))]), ("layout in the name", "form and series in the name", [split(series=4, m=1), split(form="coin")]),
    ("one first part each", "one first part for each signer", [no_first]), ("own chi", "the own chi", [changed(form, flipped) for form in ("plain", "coin")]),
    ("own second part", "the own second part", [changed("coin", lambda r, stage, i, m: {**m, 1: [[5, 5]] + m[1][1:]} if stage == "seconds" else m)]),
    ("the coin of the own step", "the coin of the own step", [false(form="coin", edit=on("z again", lambda r, i, m: 5))]),
    ("sums in the last view", "the sums in the last view", [two_sums]),
    ("chi are bits", "zero high bits in the word chi, where both fields read the low bits", [high("plain", Cut), high("coin", Cut)]))
KEPT = ("signers in S", "layout", "no empty block", "one root for each series")  # tests on counts that stand in all runs, like those named base
HONEST = [honest(key, form, **more) for form in ("plain", "coin") for key, more in (("five", {}), ("five", dict(A=(2, 4, 5))), ("spare", dict(S=(1, 3, 4, 6, 7), A=(1, 4, 7))), ("triangle", dict(A=(1, 3, 5))),
                                                                                  ("seven", dict(S=ALL(7), A=(1, 3, 5, 6))))]
LIES = [false(form=form, edit=edit) for form in ("plain", "coin") for edit in (None, on("answer", lambda r, i, m: {**m, "e": [0, 0]}))] + [false(form="coin", edit=lambda r, stage, i, m: 2 if stage == "z" else m)]
CHECKED = ("form is served", "own chi", "own second part", "the coin of the own step", "sums in the last view")  # idle rows whose moves only the check stops

if __name__ == "__main__":
    check.bad = 0
    rows = lambda text, ok: text.endswith("0 of 0") or check(text.replace("in a row,", "in a row or in all runs,"), ok)
    controls(rows, TABLE, IDLE + tuple((rule, rule, []) for rule in KEPT), HONEST, Here)
    after = [afterwards(*x) for x in (("few", "count of holders"), ("lone", "echo of the toss"), ("reflect", "names in a MAC"))]
    check("after the coordinator has set the toss (holders, echo, ends), values tr among the signers and whether the pool signs: %s" % after, after == [(1, False), (1, True), (3, False)])
    no_first(n := Here(0, ["one first part each"]))
    check("without one first part for each signer, the move ends at %s" % n.refused, n.refused == [(1, "last", "base")])
    for rule, text, plays in (x for x in IDLE if x[0] in CHECKED):
        kept, gone = (sum(bool(p(Open(i, drop))) for i, p in enumerate(plays)) for drop in ((), (rule,)))
        check("control, both blinds at zero, %s: %d of %d, and %d under the rule" % (text, gone, len(plays), kept), (kept, gone) == (0, len(plays)))
    check("a false score under all rules, also with sums or a coin of the coordinator: %d of %d pass" % (n := sum(bool(x(Here(i))) for i, x in enumerate(LIES)), len(LIES)), n == 0)
    raise SystemExit(check.bad > 0)
