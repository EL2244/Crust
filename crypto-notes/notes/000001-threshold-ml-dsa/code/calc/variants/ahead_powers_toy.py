"""The engine for the powers of proofs/pingo-helpers-ahead.md, section 5, as messages between holders, modulo 2^255 - 19.

Run: python3 ahead_powers_toy.py   (about a minute and a half)

Part 1 runs the engine at its true size, thirty powers for each series. Each play is a move of a lying coordinator beside cheaters. It must fail under all rules and work with the rule of its row dropped.
The engine for coins is ideal, except in the runs that put it beside this one on real messages.
Part 2, in the lines named joined, puts the engine in place of the ideal powers of helpers_ahead_inputs.py, on its small attempt with six powers. The engine for coins stays ideal.
Part 3 hands its points to the whole relation of helpers_ahead_coin.py, at true sizes, with no check in the second field. Key generation is ideal in parts 1 and 2.
"""
from pathlib import Path

import _ahead_powers as engine
import helpers_ahead_inputs as AI
from _ahead_powers import *
from wider_check_inputs import ALL, call, World, check, far

KEYS = {5: (5, 5, 2, 3, "ramp", "seeds"), 7: (7, 7, 3, 4, "ramp", "seeds"), 9: (9, 9, 4, 5, "ramp", "seeds")}


class Here(World):
    def __init__(n, seed=0, drop=(), top=30):
        super().__init__(seed, drop)
        n.powers = Own(top)


def born(net, T, C):
    net.C = set(C)
    return keygen(net, Powered, dict(row=KEYS[T], teams=None, protocol="ahead", forms=("plain", "coin"), window=net.window), C)


def run(net, T, C, edit=None, series=2, K=None, size=2):
    """Step 1 and the engine."""
    box, S = [], ALL(T)
    box.append(r := Drive(K or born(net, T, C), S, S[:T // 2 + 1], "coin", series, 1, [size] * series, edit and (lambda *a: edit(box[0] if box else None, *a))))
    r.ask("listed", S, lambda i: dict(names=[r.h[j] for j in S]))
    return r


def read(r, get): return at(P, {j: get(r.pw(j)["pw"]) for j in r.S if j not in r.net.C})
def truth(r): return int(read(r, lambda e: e["mu"][0][:1])[0]), ints(read(r, lambda e: e["z"]))


def true_powers(r):
    lam, zs = truth(r)
    good = [j for j in r.S if j not in r.net.C][:len(r.S) // 2 + 1]
    fit = lambda x: at(P, {j: sum(r.pw(j)["pw"]["mu"], []) for j in good}, x)
    return ints(fit(0)) == [lam * pow(z, u, P) % P for z in zs for u in range(31)] and all(ints(fit(j)) == sum(r.pw(j)["pw"]["mu"], []) for j in r.S if j not in r.net.C)


def passed(r): return [j for j in r.passed if j not in r.net.C]
def false(T=5, C=(), *edits, **more): return lambda net: bool(passed(r := run(net, T, C, both(*edits), **more))) and not true_powers(r)
def shown(find, T=5, C=(), *edits, **more): return lambda net: len((r := run(net, T, C, both(*edits), **more)).passed) == T and true_powers(r) and find(r)


def both(*edits):
    def edit(r, stage, i, m):
        for e in edits:
            m = e(r, stage, i, m)
        return m
    return edit


def on(stage, who, change): return lambda r, at_, i, m: change(r, i, m) if at_ == stage and (who is None or i == who) else m
def digest(r, n): return r.pw(min(r.net.C or r.S))["pw"]["g"][n]  # public: the chain on the replies
def weight(r, n): return weights(r.pw(min(r.net.C or r.S))["pw"]["calls"][n], 2, r.net.powers.top)
def over(x, y): return int(x) * pow(int(y) % P, -1, P) % P
plus = lambda n, *e: on("reply", n, lambda r, i, m: [(x + y) % P for x, y in zip(m, list(e) + [0] * len(m))])
cut = lambda n, k: on("reply", n, lambda r, i, m: m[:k])
wrong = plus(30, 1)


def solve(rows, rhs):
    a = [list(x) + [y] for x, y in zip(rows, rhs)]
    for c in range(len(a)):
        k = next((k for k in range(c, len(a)) if a[k][c] % P), None)
        if k is None:
            return None
        a[c], a[k] = a[k], a[c]
        a[c] = [v * pow(a[c][c], -1, P) % P for v in a[c]]
        a = [x if n == c else [(v - x[c] * w) % P for v, w in zip(x, a[c])] for n, x in enumerate(a)]
    return [x[-1] for x in a]


def split(r, get, j):
    """A value at place j is its value at 0 times the first number, plus the second, which the cheaters compute from their points."""
    C = sorted(r.net.C)
    return phi(P, tuple(C), j), int(at(P, {0: [0], **{c: [get(c)] for c in C}}, j)[0])


def cancel(r, i, m):
    t = weight(r, 29)
    return [(m[0] + t[1, 30]) % P, (m[1] - t[0, 30]) % P]


def mend(r, v, m):
    """A cheater reads blind times check value from the sum toward itself."""
    c = min(r.net.C)
    r.D = (sum(y[c] for j, y in r.y.items() if j != c) + r.pw(c)["pw"]["y"][c]) % P
    return {**m, "reply": (m["reply"] - r.D) % P}


def unnamed(r, v, m):
    """Pads that name no target. Three honest messages toward two cheaters give the check value, and one toward v then gives the difference of two blinds."""
    (c, c2), x, good = sorted(r.net.C), r.K, sorted(set(r.S) - r.net.C)
    if v not in good:
        return m
    g, L = digest(r, r.net.powers.top + 1), lambda j: lag(P, r.S, 0)[j - 1]
    b = lambda w, j: split(r, lambda l: int(x[l].drawn(r.pw(l), 1, "power-blind", g, w)[0] - x[l].drawn(r.pw(l), 1, "power-blind", g, c)[0]), j)
    d, gap = {j: split(r, lambda l: int(r.pw(l)["pw"]["D"][0]), j)[1] for j in good}, lambda w, j: over(r.y[j][w] - r.y[j][c], L(j))
    r.D = solve([[f * f, f * d[j], f * a] for j in good for f, a in [b(c2, j)]], [gap(c2, j) - b(c2, j)[1] * d[j] for j in good])[2]
    j = next(j for j in good if j != v)
    (f, a), (fv, av) = b(v, j), b(v, v)
    between = over(over(gap(v, j), r.D * f + d[j]) - a, f)
    return {**m, "reply": -(r.y[v][c] + L(v) * (between * fv + av) * (r.D * fv + d[v])) % P}


def bare(r, n=0):
    """Terms with no pad: four honest points give four linear equations, and so the coin of series n."""
    rows, rhs = [], []
    for j in set(r.S) - r.net.C:
        (f, a), (_, z), (_, m) = (split(r, lambda c: int(get(r.pw(c)["pw"])), j) for get in (lambda e: e["mu"][n][0], lambda e: e["z"][n], lambda e: e["kept"][1][n]))
        rows.append([f * f, f * z, f * a, -f]), rhs.append(r.first[j][n] * pow(lag(P, r.S, 0)[j - 1], -1, P) - a * z + m)
    return (solve(rows, rhs) or [0] * 4)[2]


def ratios(r): return [(c - b) * pow(b - a, -1, P) % P for a, b, c in zip(r.tau[1], r.tau[2], r.tau[3])]


def roots(d):
    """d_u = a z1^u - b z2^u obeys a recurrence, whose coefficients give both coins, but not their order. With no root the coefficients stand in."""
    s, t = solve([[d[1], -d[0]], [d[2], -d[1]]], [d[2], d[3]])
    x = D.sqrt_mod((s * s - 4 * t) % P, P)
    return sorted((s, t) if x is None else (over(s + e * int(x), 2) for e in (1, -1)))


def across(r): return roots([r.tau[u][0] - r.tau[u][1] for u in range(1, 5)])
def between(a, b): return roots([a.tau[u][0] - b.tau[u][0] for u in range(1, 5)])


def two_pools(net):
    a = run(net, 5, ())
    b = run(net, 5, (), K=a.K)
    return len(b.passed) == 5 and between(a, b) == sorted([truth(a)[1][0], truth(b)[1][0]])


def replay(net):
    a = run(net, 5, (1, 2))
    return bool(passed(run(net, 5, (1, 2), on("reply", None, lambda r, n, m: a.tau[n]), K=a.K)))


def tries(net):
    r = run(net, 5, (1, 2), wrong)
    return any(r.tell("again", "powers", lambda i: dict(reply=x), (3,)) for x in range(50))


def emptied(r, i, m):
    """With no mask the true reply of the last round is the check value."""
    r.D = m[0]
    return [0]


def blind(r): return over(-r.D, weight(r, r.net.powers.top)[0, -1])  # after an error of 1 in the last power of series 0
def read_off(T, C, *edits): return lambda net: len(passed(r := run(net, T, C, both(wrong, *edits)))) == T - len(C) and blind(r) == truth(r)[0]


def twice(r):
    """The sums of round 31 on a false and on the true reply of round 30 differ by a multiple of the blind."""
    n = r.net.powers.top
    t = weights((n, digest(r, n - 1), [(r.tau[n][0] + 1) % P] + r.tau[n][1:]), 2, n)
    return over(r.tau[n + 1][0] - r.sums(r.early)[0], t[0, n])


def again(r): return (r.sums(r.early)[0] - r.tau[2][0]) % P  # the coin of series 0, from the sums of round 2 on a false and on the true reply of round 1


def stray(net):
    """A pool of the plain form is sent a reply for the powers."""
    r = Drive(born(net, 5, (1, 2)), ALL(5), (1, 2, 3), "plain", 1, 1, [2])
    r.ask("listed", r.S, lambda i: dict(names=[r.h[j] for j in r.S]))
    return bool(r.tell("again", "powers", lambda i: dict(reply=[0]), (3,)))


def skipping(net):
    """A short reply in round 30, to a build that leaves a missing place out of the sum."""
    net.skips = True
    return false(5, (), cut(30, 1))(net)


def paired(C=(), *edits):
    """Both engines on real messages, round by round. It tells whether both passed with one list of coins, and whether an honest holder went on to step 3."""
    def play(net):
        net.both = True
        r = run(net, 5, C, both(*edits))
        on_ = r.ask("roots", [j for j in r.S if j not in C], lambda i: {})
        return len(r.passed) == len(r.minted) == len(on_) == 5 and len({tuple(r.pw(j)["cn"]["d"]) for j in r.S}) == 1 and true_powers(r) if not C else bool(on_)
    return play


flipped = lambda n: on("coins", None, lambda r, i, m: {**m, "reply": m["reply"] ^ (np.arange(m["reply"].size).reshape(m["reply"].shape) == 0).astype(np.uint8)} if r.rounds == n else m)
swapped = lambda stage, name: on(stage, None, lambda r, i, m: {**m, "engine": name})
PAIRED = [paired((1, 2), x) for x in (flipped(0), flipped(24), plus(1, 1), wrong, swapped("coins", "powers"), swapped("power", "coins"))]
VIEWS = "view in pads, view in blinds, view in pads of the verdict"


def spread(n, common=False):
    """In round n holder i gets the sum plus i, a shift that is zero at 0. The move works if all pass on five views, and the powers are then true.
    With common the weights read no view, as a control of the play."""
    def play(net):
        engine.weights = (lambda call, *size: weights(None, *size)) if common else weights
        r = run(net, 5, (), on("power", None, lambda r, i, m: {**m, "reply": [(m["reply"][0] + i * (r.n == n)) % P] + m["reply"][1:]}))
        engine.weights = weights
        return len(r.passed) == 5 == len({r.pw(j)["pw"]["g"][-1] for j in r.S}) and true_powers(r)
    return play


def zeroed(T, C):
    """Beside f cheaters the true reply of round 31 gives each point of the mask, and holder i gets minus its point. The move works if all honest holders pass on views of their own."""
    def minus(r, i, m):
        known = {0: [-r.tau[31][0] % P], **{c: [int(r.pw(c)["pw"]["kept"][31][0])] for c in C}} if r.n == 31 else None
        return {**m, "reply": [int(-at(P, known, i)[0]) % P]} if known else m

    def play(net):
        r = run(net, T, C, on("power", None, minus))
        return len(passed(r)) == T - len(C) == len({r.pw(j)["pw"]["g"][-1] for j in passed(r)}) and true_powers(r)
    return play


before = lambda n: on("before", n, lambda r, i, m: [(r.tau[n][0] + 1) % P] + r.tau[n][1:])
TABLE = (
    ("own term cancels", "the reply to Verdict: false powers pass", [false(5, (), wrong)]),
    ("count of values", "the length of a reply, in a build that leaves a missing place out of the sum: the same", [skipping]),
    ("one reply for each round", "one reply for each round: the coin shows", [shown(lambda r: again(r) == truth(r)[1][0], 5, (), before(1))]),
    ("one reply for each round", "the same rule, in round 30: the blind shows", [shown(lambda r: twice(r) == truth(r)[0], 5, (), before(30))]),
    ("weights after the last power", "weights after round 30: false powers pass", [false(5, (), on("reply", 30, cancel))]),
    ("each power in the sum", "each power in the sum: the same", [false(5, (), wrong)]),
    ("the blind tests its powers", "products with the blind, and not with the coin and 1: the same", [false(5, (), wrong, on("reply", 31, lambda r, i, m: [int(m[0] + weight(r, 30)[0, 30]) % P]))]),
    ("a blind for each target", "a blind for each target: the same, beside one cheater", [false(5, (1,), wrong, on("verdict", None, mend))]),
    ("a blind for each target, target in pads", "the target in either: the same, by the coordinator alone", [false(5, (), wrong, on("verdict", None, lambda r, v, m: {**m, "reply": -r.y[v][v % 5 + 1] % P}))]),
    ("view in pads of the verdict", "the view in the pads of Verdict: all honest holders pass on three views of round 31, with true powers, beside two cheaters", [zeroed(5, (1, 2))]),
    ("view in blinds, view in pads of the verdict", "the view in blinds and pads of Verdict: all pass on five views of round 31, with true powers, by the coordinator alone", [spread(31)]),
    ("mask of the sum", "the mask of round 31: false powers pass and the blind shows", [read_off(5, (), on("reply", 31, emptied))]),
    ("blind", "the blind of Verdict: the same, beside one cheater", [read_off(5, (1,), on("verdict", None, mend))]),
    ("target in pads", "the target in the pads: the same, beside two cheaters", [read_off(5, (1, 2), on("verdict", None, unnamed))]),
    ("pads", "pads on each message: the coin shows, beside three cheaters among seven holders", [shown(lambda r: bare(r) == truth(r)[1][0], 7, (1, 2, 3))]),
    ("round in masks", "the round in the label of masks: the coins show, to the coordinator alone", [shown(lambda r: ratios(r) == truth(r)[1])]),
    ("series in masks", "a place for each series: the same, up to their order", [shown(lambda r: across(r) == sorted(truth(r)[1]))]),
    ("name in masks", "the name in the label of masks: the same, over two pools", [two_pools]),
    ("labels of its own", "a mask that reads the stream of the coin: the blind shows once the coin opens", [shown(lambda r: (r.tau[1][0] * pow(truth(r)[1][0], -1, P) + 1) % P == truth(r)[0])]))
IDLE = (("values below P", "one form for each value", [false(5, (1, 2), on("reply", 30, lambda r, i, m: [m[0] + P + 1, m[1]]))]),
        ("count of values", "the length of a reply, where a missing value reads as zero",
         [false(5, (1, 2), *x) for x in ([cut(30, 1)], [cut(30, 0)], [cut(1, 1)], [wrong, cut(31, 0)], [wrong, on("reply", 30, lambda r, i, m: m + [5])])]),
        (VIEWS, "the view in all labels, on split views in round 1, 15 or 30, by the coordinator alone (the weights read the view)", [spread(n) for n in (1, 15, 30)]),
        ("view in blinds", "the view in the blinds of Verdict alone", [spread(31), zeroed(5, (1, 2))]),
        ("a refusal closes the pool", "the rule that a refusal closes the pool", [tries]),
        ("engine of the form", "the test that the form has this engine", [stray]))
HONEST = [lambda net, T=T, n=n: len((r := run(net, T, (), series=n, size=1)).passed) == T and true_powers(r) for T, n in ((5, 1), (5, 2), (5, 20), (7, 3), (9, 2))]
MOVES = [false(T, C, plus(n, 1)) for T, C in ((5, (1, 2)), (7, (2, 4)), (7, (1, 2, 3))) for n in (1, 2, 15, 30)] + [lambda net: bool(passed(run(net, 5, (4, 5), plus(31, 1)))), replay]


class Joined(Here):
    def __init__(n, seed=0, drop=()): super().__init__(seed, drop, 6)


def early(coins, *edits, key="five", C=(2, 3), **more):
    """The coin shows ahead, and the cheater moves one value of its first level."""
    def play(net):
        if r := AI.start(net, key, C, "coin", both(*edits), **more):
            r.K[C[-1]].lie = dict(coins=coins(r))
            return far(r, r.A, C[-1])
    return play


def unordered(net):
    """Both coins show up to their order. If the call in series 0 fails, the other order serves in series 1."""
    r = AI.start(net, "five", (2, 3), "coin")
    r.K[3].lie = dict(coins=across(r))
    return far(r, r.A, 3) or later(r.K[3].lie["coins"].reverse() or r)


def either_pool(net):
    """The coins of series 0 in two pools show up to their order, so one value serves in one of the pools."""
    K = AI.born(net, "five", (2, 3))
    a, b = (Drive(K, ALL(5), (1, 2, 3), "coin", 1, 1, [8]) for _ in range(2))
    a.pool(), b.pool()
    K[3].lie = dict(coins=between(a, b)[:1])
    return far(a, a.A, 3) or far(b, b.A, 3)


def cancelled(*edits, lam=blind):
    """The blind is known after step 2, so the coordinator takes blind times check value off the sum e of another series."""
    def clear(x, o, n, z):
        pid, i = o["pid"], x.i
        a, fm = list(x.masks(o, i, 6, ("early", pid, n, i), whole=True)) + [0, 0], x.masks(o, i, 13, ("fold", pid, n, i), "field", True)
        rest = [x.masks(o, i, 15, ("late", pid, n, i), whole=True), fm[-7:], x.bit(o, P, i, "series", n, whole=True), x.masks(o, i, 1, ("kappa", pid, i), whole=True), [1]]
        return np.concatenate([[sum(value(P, WIDE[t], z) * a[4 * k + t] for t in range(4)) for k in (0, 1)], [sum(value(P, c, z) * y for c, y in zip(SENT, fm))], *rest]) % P

    def change(r, i, m):
        o, b = r.o(3), m["b"]
        t = o["blocks"][b]
        delta = r.K[3].form(o, b, t, t["vw"], {j: dict(t["firsts"][j], fold=r.got["second"][j]) for j in (2, 3)}, (t["vw1"], t["z"]), lambda j: clear(r.K[j], r.o(j), b // o["m"], t["z"]))
        return {**m, "e": [int((m["e"][0] - lam(r) * delta) % P), m["e"][1]]}
    return both(*edits, on("answer", None, change))


def later(r): return bool(r) and call(r, r.A, 3, lambda b, k, v: 80 - v, lambda b, k, move: b >= 2 and abs((move + 128) % 256 - 128) > 45)
def elsewhere(*edits): return lambda net: later(AI.start(net, "five", (2, 3), "coin", cancelled(plus(6, 1), *edits)))
def anywhere(lam, *edits): return lambda net: bool(r := AI.start(net, "five", (2, 3), "coin", cancelled(*edits, lam=lam))) and far(r, r.A, 3)


def opened(r):
    """Step 8b of the call has opened its coin, and the reply of round 1 then gives the blind."""
    t = next(t for t in r.o(3)["blocks"].values() if "z" in t)
    return (over(r.tau[1][max(r.o(3)["spent"])], t["z"]) + 1) % P


def repeated(K, who, make):
    """The bytes of step 1 repeat at these holders while make runs."""
    for i, h in who.items():
        K[i].fresh = lambda size=32, h=h: h
    out = make()
    for i in who:
        del K[i].fresh
    return out


def one_helper(net):
    """The name repeats at a helper that has left, and it gets a changed reply."""
    r = AI.start(net, "five", (2, 3), "coin")
    x = r.K[5]
    h = repeated(r.K, {5: r.h[5]}, lambda: x.begin(kid=r.kid, S=r.S, A=r.A, form="coin", series=2, m=2, sizes=r.sizes))
    x.listed(h=h, names=[r.h[j] for j in r.S])
    got = x.reply(h=h, engine="powers", reply=[(v + 1) % P for v in r.tau[1]])
    r.K[3].lie = dict(coins=ints(at(P, {5: [over(a - b, lag(P, r.S, 0)[4]) for a, b in zip(got, r.log[0][5])], 2: r.pw(2)["pw"]["z"], 3: r.pw(3)["pw"]["z"]})))
    return far(r, r.A, 3)


def copied(net, form, same=True):
    """The name repeats at all holders, on fresh bytes in step 3. Both pools are ready, and a proof in each shows the difference of two honest directions."""
    K, found = AI.born(net, "five", (2, 3)), []
    fixed = {i: net.rng.bytes(32) for i in K} if same else {}
    for _ in range(2):
        r = repeated(K, fixed, lambda: Drive(K, ALL(5), (1, 2, 3), form, 1, 1, [48]))
        r.pool(), AI.agree(r, r.A)
        k, x = next((k, x) for k, x in enumerate(r.scores(0, r.A, AI.TEXT)) if AI.inside(r, r.total(0, k, x)))
        found.append(obj(r.ask("prove", (1,), lambda i: dict(b=0, k=k, scores=x))[1]["leaf"][1]) - obj(r.o(1)["blocks"][0]["tries"][k]["x"]))
    return ints(found[0]) == ints(found[1])


def all_repeat(net, same=True):
    """The name repeats at all holders: a run on a false reply, and then the true run. The move works if blind and coins show before any message, and a false score then passes."""
    K, box = AI.born(net, "five", (2, 3)), []
    fixed = {i: net.rng.bytes(32) for i in K} if same else {}

    def start(edit):
        box.append(repeated(K, fixed, lambda: Drive(K, ALL(5), (1, 2, 3), "coin", 2, 2, [8] * 4)))
        box[-1].edit = lambda *a, r=box[-1]: edit(r, *a)
        return box[-1].pool()

    def coins(r): return [(p - q) % P for p, q in zip(box[0].tau[2], r.tau[2])]

    def lam(r):
        def total(x):
            mu = [[x * z**u + z**(u - 1) if u else x for u in range(7)] for z in coins(r)]
            return sum(t[n, u] * (w[1] * w[u - 1] - x * w[u]) for n, w in enumerate(mu) for u in range(2, 7))
        return over(box[0].tau[7][0] - r.tau[7][0] - total(0), total(1) - total(0))
    failed = not start(plus(1, 1, 1))
    t = weight(box[0], 6)
    ready, r = start(cancelled(lam=lam)), box[1]
    seen = [lam(r)] + coins(r) == ints(at(P, {j: [e["mu"][0][0], *e["z"]] for j in r.A for e in [r.pw(j)["pw"]]}))
    return failed and ready and [seen, far(r, r.A, 3)]


def unchecked(net):
    if r := AI.start(net, "five", (2, 3), "coin", both(plus(6, 1), on("verdict", None, lambda r, v, m: None))):
        lam, z, last = ints(at(P, {j: [e["mu"][0][0], e["z"][0], e["mu"][0][6]] for j in r.A for e in [r.pw(j)["pw"]]}))
        return last != lam * z**6 % P


def four(net):
    """Four holders, on true sums: the honest holders that pass each engine."""
    net.both = True
    r = Drive(born(net, 5, (2, 3)), ALL(4), (1, 2, 3), "coin", 1, 1, [2])
    r.ask("listed", r.S, lambda i: dict(names=[r.h[j] for j in r.S]))
    other = Drive(r.K, ALL(4), (1, 2, 3), "plain", 1, 1, [2])
    other.ask("listed", r.S, lambda i: dict(names=[other.h[j] for j in r.S]))
    return len(r.h), passed(r), [j for j in other.minted if j not in net.C]


JOINED = (("one reply for each round", "joined, one reply for each round: a false score passes on the coin, and on the blind", [early(lambda r: [again(r), 0], before(1)), anywhere(twice, before(6))]),
          ("pads", "joined, pads on each message, seven holders: a false score passes", [early(lambda r: [bare(r), 0], key="seven", C=(2, 3, 4), S=ALL(7), A=(1, 2, 3, 4))]),
          ("round in masks", "joined, the round in the label of masks: the same", [early(ratios)]),
          ("series in masks", "joined, a place for each series: the same, in one of two calls", [unordered]),
          ("name in masks", "joined, the name in the label of masks: the same", [either_pool]),
          ("labels of its own", "joined, a mask that reads the stream of the coin: a false score passes in the call that opens the coin", [anywhere(opened)]),
          ("mask of the sum", "joined, the mask of the last round, beside two cheaters: a false score passes in another series", [elsewhere(on("reply", 7, emptied))]),
          ("blind", "joined, the blind of Verdict: the same", [elsewhere(on("verdict", None, mend))]),
          ("target in pads", "joined, the target in the pads: the same", [elsewhere(on("verdict", None, unnamed))]),
          ("view in pads", "joined, the view in the pads, where a name repeats at one helper: a false score passes", [one_helper]),
          ("pass of the powers", "joined, a holder goes on after its pass only: a pool is ready on false powers", [unchecked]))


def whole():
    """The engine on the blind and the coin of helpers_ahead_coin.py, in place of its dealt powers."""
    w, found = {"__file__": __file__}, {}
    exec((Path(__file__).absolute().parent / "helpers_ahead_coin.py").read_text().split("def say(")[0], w)

    def powers(pool, ser, drop):
        net = Here(0, drop or ())
        start = net.powers.start
        net.powers.start = lambda x, o, points: start(x, o, [w["shared"](x.i, "blind", pool), w["shared"](x.i, "coin", pool, ser)])
        r = run(net, 5, (), series=1)
        found[ser] = ratios(r)[0]
        return [{j: r.pw(j)["pw"]["mu"][0][u] for j in r.passed} for u in range(31)]
    first = w["first_part"]
    w["first_part"] = lambda p, ser, x, pub, know, fill: first(p, ser, x, pub, know and found[ser], fill)  # the cheater fits its proof to the ratio of the replies
    w["powers"], lie = powers, dict(lie=round(3 / w["STEP"]), provers=(1, 3), know=True)
    out = [w["run"]("pool", "s1")[0], w["run"]("pool", "s2", **lie)[0], w["run"]("pool", "s3", err=("round in masks",), **lie)[0]]
    check("true sizes: true proofs open all keys, a score of three nats fitted to the replies does not, and it does without the round in the label of masks: %s" % out, out == [True, False, True])


if __name__ == "__main__":
    check.bad = 0
    mine = {x for rules, *_ in TABLE + IDLE for x in rules.split(", ")}
    only = lambda rules: lambda text, ok: check(text, ok) if not text.startswith("each rule") else None
    controls(only(mine), TABLE, IDLE, HONEST, Here)
    check("split views in rounds 1, 15 and 30 pass once neither labels nor weights read the view, and not while the labels do",
          all(spread(n, True)(Here(n, d)) == bool(d) for n in (1, 15, 30) for d in (VIEWS.split(", "), [])))
    check("the split by the coordinator alone in round 31 fails while the blinds read the view", not spread(31)(Here(0, ["view in pads of the verdict"])))
    check("false replies and a replay under all rules: %d of %d pass" % (n := sum(bool(x(Here(i))) for i, x in enumerate(MOVES)), len(MOVES)), n == 0)
    check("both engines on real messages: all pass in an honest run, and honest holders go on beside cheaters that send true replies", bool(paired()(Here()) and paired((1, 2))(Here())))
    check("both engines, a false reply in one or a reply for the other: an honest holder goes on in %d of %d" % (n := sum(bool(x(Here(i))) for i, x in enumerate(PAIRED)), len(PAIRED)), n == 0)
    check("both engines among four holders, without the count of holders: holders that start, and honest ones that pass powers or coins on true sums: %s" % (x := four(Here(0, ["count of holders"])),), x == (4, [], []))
    probe, other = Here(), AI.Here()
    run(probe, 5, ()), AI.honest("five", "coin")(other)
    check("each rule of the engine stands in a row%s" % "".join(" [%s]" % x for x in sorted((probe.met - other.met) ^ mine)), probe.met - other.met == mine)
    r = run(Here(), 9, (), series=7, size=1)
    up, down = 32 * (sum(map(len, r.tau.values())) + len(r.y[1])), 32 * (sum(map(len, r.told.values())) + 1)
    check("nine holders and seven series: %d bytes sent and %d received in %d rounds, as 960 per series, 32T and 64 give" % (up, down, len(r.tau) + 1), (up, down) == (960 * 7 + 32 * 9, 960 * 7 + 64))
    AI.Ahead, AI.Leave = Powered, Drive
    controls(only(()), JOINED, (), AI.HONEST[5:], Joined)
    check("joined, a false score under all rules: %d of 3 pass" % (n := sum(bool(x(Joined(i))) for i, x in enumerate(AI.LIES[2:]))), n == 0)
    n = [[all_repeat(Joined(i), same) for i in range(2)] for same in (True, False)]
    check("joined, outside the model, the bytes of step 1 repeat at all holders: blind and coins show, and a false score passes under all rules, in two runs: %s; on fresh bytes: %s" % (*n,),
          n == [[[True, True]] * 2, [[False, False]] * 2])
    n = [sum(copied(Joined(), form, same) for form in ("plain", "coin")) for same in (True, False)]
    check("the same repeat on fresh bytes in step 3: two proofs show the difference of two directions in %d of 2 forms, and in %d on fresh bytes in step 1" % (*n,), n == [2, 0])
    whole()
    raise SystemExit(check.bad > 0)
