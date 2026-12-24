"""Rows 226 and 227 and the form with no check ahead as messages, with the tests of Table A of proofs/glaze-narrower-key.md and tests on seeds, salt and faults.

Run: python3 glaze_narrower_inputs.py   (from code/calc/variants; needs numpy, scipy, numba and cryptography; about nine minutes)
A lying coordinator beside T - 1 cheaters, at 3 of 5 and 17 of 17, on rows that only the toy admits (_narrower_inputs.py says what is ideal).
Each move must fail under all rules and work with the rules of its row dropped. The B of these rows lies near the rests of honest keys.
"""
import sys
from math import log2

from _narrower_inputs import *

LOW, HIGH, MANY = (1, 2), (4, 5), tuple(range(2, 18))
both = lambda body, *a, **b: [play(body, C, *a, **b) for C in (LOW, HIGH)]
late = lambda net: any(not x[3] for x in net.shown)
until = lambda net, body, tries=12: any(play(body)(net) for _ in range(tries))
lone = lambda K: K.near(K.good[0])


def released(K, row, why, **more):
    """A release of an honest party for which why holds, on the numbers of its signer and its tested values."""
    K.signs(row, lone(K), **more)
    return any(why(x, r, e) for _, x, r, e in K.net.released)


# Table A.
def low(net, C, how):
    r = {27: ROWS[27] | dict(level=-2.0)}
    K = Group(net, "3/5", C)
    K.deal([27], [lone(K)], records=r) if how == "deal" else K.make([27], "2", r)
    return released(K, 27, lambda x, r, e: r != ROWS[x])


def barless(net):
    """Dealer and holders fill in unlike bars."""
    K = Group(net, "17/17", MANY)
    play(lambda net: K.deal([25], dealer=type("Other", (Dealer,), dict(bar=1000))))(net)
    return hasattr(K, "handed") and K.p[1].key is not None and not K.p[1].values


def classes(net, C):
    K = Group(net, "3/5", C)
    return released(K.deal([27, 33], [lone(K)]), 33, lambda x, r, e: r["cls"] != K.c.cls)


def thin(net, cls, row, width, most):
    """The call names the second width. The judge reads the mean square of the pieces on the second part, over that of the class (0.717 of it at N = T)."""
    K = Group(net, cls, MANY if row == 26 else HIGH)
    K.deal([row], [lone(K)], widths=(700, width))
    return K.signs(row, lone(K)) and (np.array(net.dealt)[:, N1:] ** 2).mean() / K.c.piece[1] < most


def drawn(net, C):
    """Both rows sign. The judge takes share less rest of each honest entry, which releases show in the long run, less all draws under a set that holds a cheater, and fits the hidden piece.
    The entries of a cheater tell under which label the noises of a row were drawn."""
    K = Group(net, "3/5", C).deal([21, 27])
    U, w, seen, held = tuple(K.good), np.repeat(THIN, [N1, N2]) / 1000, [], lambda j: {G: x for G, x in net.seeds.items() if j in G}
    turn = {x: next(t for t in (0, x) if (split(net, K.c, C[0], held(C[0]), b"", S, t)[1] == e["rest"]).all()) for (S, x), e in K.p[C[0]].disk["entries"].items()}
    for j in U:
        for (S, x), e in K.p[j].disk["entries"].items():
            share, rest = split(net, K.c, j, held(j) | {U: None}, b"", S, turn[x])
            seen.append((e["share"] - e["rest"] - share + rest) / w)
    y, M = net.dealt[K.c.holders.index(U)] / w, np.array(seen).T
    net.left = np.linalg.norm(y - M @ np.linalg.lstsq(M, y, rcond=0.02)[0]) ** 2 / len(y)
    return all(K.signs(x, lone(K)) for x in (21, 27)) and net.left < 0.85


def second(net, C, how, rows=(27, 28)):
    def body(net):
        K = Group(net, "3/5", C)
        play(lambda net: K.deal(list(rows)) if how == "deal" else K.make(list(rows), "2").walk(rows[1]))(net)
        return late(net)
    return until(net, body)


def filed(net, C, rows, **more):
    K = Group(net, "3/5", C)
    return released(K.deal(rows, [lone(K)]), rows[0], lambda x, r, e: (e["row"]["dev"], e["row"]["B"]) != (r["dev"], r["B"]), **more)


def unlisted(net, C, row=28): return until(net, lambda net: Group(net, "3/5", C).make([27], "2").walk(row) and late(net))
def unasked(net, C): return (lambda K: K.deal([21, 27], [lone(K)]).pool(27, lone(K), 1, ask=False))(Group(net, "3/5", C))


def first(net, C):
    K = Group(net, "3/5", C)
    K.deal([21, 27], [lone(K)])
    return K.signs(21, lone(K)) and not play(lambda net: K.signs(27, lone(K)))(net)


def lost(net, C):
    """Both rows of a dealt key are loaded, and the values of the second take the place of the first."""
    K = Group(net, "3/5", C)
    K.deal([21, 27], [lone(K)])
    return K.signs(27, lone(K)) and not play(lambda net: K.signs(21, lone(K)))(net)


def twice(net, C, how):
    """One coin is scored in two blocks. The coordinator subtracts two scores of the honest party."""
    K = Group(net, "3/5", C)
    S, h = lone(K), K.good[0]
    sid = K.deal([21, 27], [S]).pool(21, S, 2)
    one = K.block(21, S, sid, 0, b"m")[0][h]
    if how == "size":
        two = K.block(21, S, sid, 1, b"m", size=2)[0][h]
    elif how == "row":      # the messages of the second block name the row with the smaller block
        two = K.block(27, S, sid, 1, b"m")[0][h]
    elif how == "take":
        K.ask(S, "hold", lambda j: dict(row=27, sid=sid))
        two = K.block(27, S, sid, 0, b"m")[0][h]
    else:      # another pool lies between the two takes
        K.pool(21, S, 1), K.ask(S, "hold", lambda j: dict(row=21, sid=sid))
        two = K.block(21, S, sid, 0, b"m")[0][h]
    at = 2 * (how in ("size", "row"))
    true = [[t for i, x, a, t in net.spent if (x, a) == (sid, at + k)] for k in range(len(two))]
    return any(len(t) == 2 and t[0] != t[1] and mid(one[at + k] - two[k], PF) == t[0] - t[1] for k, t in enumerate(true))


def unlike(net, C, told=False):
    """Two honest members start one pool on two rows."""
    K = Group(net, "3/5", C)
    S = K.near(*K.good[:2])
    K.deal([21, 27], [S])
    for _ in range(6):
        sid = K.pool(21, S, 1, {K.good[1]: (27, 2)}, told=told)
        play(lambda net: K.block(21, S, sid, 0, b"m", {K.good[1]: 27}))(net)
    return bool(net.released)


# Seeds, salt and faults.
def tight(net, C, rows, records=()): return until(net, lambda net: Group(net, "3/5", C).make(rows, "late", records).walk(rows[0]) and late(net))


def grind(K, out, salt, alone=False, tries=2500):
    """The cheaters pick seeds that they deal, for long rests in the set of all honest parties: all such seeds of one honest party, or with alone each seed that has one honest holder."""
    n, S = K.net, tuple(K.good)
    some = [j for j in S if any(tuple(sorted([j, *K.C])) in out[c]["to"][j] for c in K.C)]
    for h in some if alone else some[:1]:
        seeds = {U: None for U in K.c.holders if h in U}
        for c in K.C:
            seeds |= {U: x for l in K.p for U, x in ({} if l == c else out[l]["to"][c]).items() if h in U} | out[c]["to"][h]

        def length(x):
            k2 = np.frombuffer(check(n, split(n, K.c, h, x, salt, S)[1], K.c.D, ROWS[41])[0]) ** 2
            return 60 * k2.mean() + 54.9 * k2.std()
        for c, U in sorted(((c, U) for c in K.C for U in out[c]["to"][h] if not alone or set(U) & set(S) == {h}), key=lambda x: len(set(x[1]) & set(S))):
            seeds[U] = max([seeds[U]] + [n.rng.bytes(32) for _ in range(tries)], key=lambda x: length(seeds | {U: x}))
            [K.p[l].gen["seeds"].update({U: seeds[U]}) for l in K.C if U in K.p[l].gen["seeds"]]
            [box.update({U: seeds[U]}) for box in out[c]["to"].values() if U in box]


def ground(net, C): return until(net, lambda net: Group(net, "3/5", C).make([41], "late", grind=grind, tries=1).walk(41) and late(net), 6)


def withheld(net, C, how):
    """The cheaters send seeds after the coins. If a first run shows that such seeds are refused, they send all seeds in time, so keys are made in either case.
    Only a verdict on the set of all honest parties counts."""
    taken = play(lambda net: Group(net, "3/5", C).make([41], "late", late=how, tries=1))(net)

    def body(net):
        K = Group(net, "3/5", C).make([41], "late", grind=taken and grind, late=taken and how, tries=1)
        return not all([K.keys(K.p[j], 41, tuple(K.good)) for j in K.good])
    return until(net, body, 40) and late(net)


def centre(net, C, most=120):
    """With the rule dropped a rest takes u_0 at the weight 1/256."""
    K = Group(net, "3/5c", C).make([42], "late", add=net.rng.integers(-most, most + 1, N1 + N2))
    return bool(K.walk(42)) and late(net)


def faulty(net, C, by):
    K = Group(net, "3/5", C).make([41], "late")
    K.p[K.good[0]].fault = by
    return K, K.p[K.good[0]], [S for S in K.c.sets() if K.good[0] in S]


def long(net, C):
    K = faulty(net, C, 1.1)[0]
    return released(K, 41, lambda x, r, e: not check(net, e["rest"], e["D"], r)[1])


def after(net, C, how):
    """A fault lengthens all rests of one party. The move shows a verdict on another set after a refusal, or more verdicts on this set than loads allow."""
    K, p, sets = faulty(net, C, 1.2)
    q = p.twin() if how == "twin" else p
    q.load(), K.keys(p, 41, sets[0], crash=how == "crash")
    if how in ("crash", "load", "third"):
        p.load()
    if how in ("same", "twin", "third"):
        K.keys(q, 41, sets[0])
        how == "third" and p.load() and K.keys(p, 41, sets[0])
        return len(net.shown) > (how == "third") + 1
    K.keys(p, 41, sets[1])
    return len({x[1] for x in net.shown}) > 1


def pair(net, C, how):
    """A process with a lasting fault beside a sound one, which clears each mark, or clears one that was written during its own check."""
    K, p, sets = faulty(net, C, 1.2)
    q = p.twin()
    q.fault = 1
    if how == "turns":
        [(K.keys(p, 41, S), q.load() and K.keys(q, 41, S)) for S in sets]
        return sum(not x[3] for x in net.shown) > 3
    q.load()
    q.beside = lambda: K.keys(p, 41, sets[1])
    K.keys(q, 41, sets[0]), K.keys(p, 41, sets[2])
    return len({x[1] for x in net.shown if not x[3]}) > 1


def under(net, C, how):
    """A passing fault leaves a mark on another set, while a session is in flight, or before a restart."""
    K, p, sets = faulty(net, C, 1)

    def mark():
        p.fault = 1.2
        K.keys(p, 41, next(S for S in sets if S != lone(K)))
        p.fault = 1
    if how == "flight":
        return released(K, 41, lambda x, r, e: e["marked"], between=mark)
    K.keys(p, 41, lone(K)), mark(), p.restart(), p.load()
    return released(K, 41, lambda x, r, e: e["marked"], keys=False)


# With the rule dropped Keys also refuses a rest whose first coefficient is negative.
def signed(net, C): return bool(Group(net, "3/5", C).make([41], "late").walk(41)) and late(net)
def unapproved(net, C): return (lambda K: K.p[K.good[0]].keys(row=41, S=lone(K)))(Group(net, "3/5", C).make([41], "late"))


def honest(net, cls, rows, how, C=(), sets=()):
    K = Group(net, cls, C)
    K.deal(rows, sets) if how == "deal" else K.make(rows, how)
    some = K.c.sets(sets)
    return all(K.signs(x, some[0]) for x in rows) and all(K.again().signs(x, some[-1], b"later") for x in rows) and not late(net) and {x[1] for x in net.refused} <= {"three"}


def mended(net):
    """One passing fault, a new load, a pass on the marked set, and all sets serve again."""
    K, p, sets = faulty(net, HIGH, 1.3)
    one = K.keys(p, 41, sets[0])
    p.fault = 1
    return not one and not K.keys(p, 41, sets[0]) and p.load() and K.keys(p, 41, sets[0]) and all(K.walk(41)) and K.signs(41, sets[1])


TABLE = (
    ("record", "records from the build, against a low level: a release on numbers of no row", both(low, "deal") + both(low, "run")),
    ("bar", "no row without its bar, against two builds that fill one in: a key that its honest holder cannot load", [barless]),
    ("one class, length", "one class and the test on the length: the narrower key signs on a row of the wider", both(classes)),
    ("variances", "variances from the class, against the width 0.436 at 17 of 17 and 0.381 at 3 of 5: a narrower key signs", [play(thin, "17/17", 26, 436, 0.67)] * 2 + [play(thin, "3/5", 27, 381, 0.8)] * 2),
    ("variances, length", "the same with the test on the length, against 0.381 at 17 of 17: a far narrower key signs", [play(thin, "17/17", 26, 381, 0.35)] * 2),
    ("one draw", "one draw of the noises for both rows: the hidden piece keeps under 0.85 of rho^2", both(drawn)),
    ("each row", "the check at each row of the size, on rows with unlike B: a late verdict", both(second, "deal") + both(second, "run")),
    ("values by row", "tested values filed by set and row, on a dealt key with two rows: the first row never signs", both(lost)),
    ("values by row, values at a start", "the filing and the test of the row at a start, on rows with unlike deviations: a release on values of another row", both(filed, [27, 29])),
    ("listed row", "a listed row in Keys, against a row with a lower B: a late verdict", both(unlisted)),
    ("asked", "the approval of a request: a pool with none", both(unasked)),
    ("row named", "the row that the request names, against the first row of the size: the second row never signs", both(first)),
    ("block size", "the size of a block from the pool: the difference of two scores on one coin", both(twice, "size")),
    ("taken once", "one taker, against a pool taken again after another: the same", both(twice, "again")),
    ("pool row, taken once", "the test of the row at a take and one taker, against the signer of the other row: the same", both(twice, "take")),
    ("row from the pool", "the row of the pool in each step, on rows that differ in the block only, where the size of a block follows the row: the same", both(twice, "row")),
    ("row from the pool", "the same, on rows with unlike deviations: a release on values of another row", both(filed, [27, 29], named=29)),
    ("record", "no check ahead, the record from the build, against a lower B: a late verdict", both(tight, [41], {41: ROWS[41] | dict(B=0.0237)})),
    ("own rows", "no check ahead, one row of this form only: a late verdict", both(tight, [28]) + both(tight, [28, 41])),
    ("salt", "the salt in each draw, against picked seeds: a late verdict", both(ground)),
    ("none later", "no later seed, against a second seed with one honest holder, in up to 40 keys: the same", both(withheld, "again")),
    ("seeds first, none later", "this and seeds before the coin opens, against late seeds with one honest holder: the same", both(withheld, "one")),
    ("seeds first, none later, same", "these and (G4), against all seeds of cheaters late: the same", both(withheld, "all")),
    ("no centre", "no rest reads u_0, against a cheater's vector in it: a late verdict", both(centre)),
    ("approved", "the approval of row and set: tested values with none", both(unapproved)),
    ("one test", "no other test on a rest: a late verdict", both(signed)),
    ("check in keys", "the check in Keys, after a fault: a release on a rest past the bar", both(long)),
    ("mark first", "the mark before the refusal, with a crash: a verdict on another set", both(after, "crash")),
    ("marked set", "only the marked set after a load: the same", both(after, "load")),
    ("new load", "no check before a load has found the mark: a second verdict, in this process or in one that loaded before", both(after, "same") + both(after, "twin")),
    ("second failure", "the end at a second failure: a third verdict", both(after, "third")),
    ("cap on marks", "the cap on marks, against a sound process that clears each: more than three failed verdicts", both(pair, "turns")),
    ("own mark", "a pass clears only the mark that it found: a failed verdict on another set", both(pair, "side")),
    ("mark ends", "a mark ends sessions: a release under a mark", both(under, "flight")),
    ("memory only", "tested values in memory only: the same, after a restart", both(under, "restart")))
IDLE = (("one class", "one class alone", both(classes)), ("length", "the test on the length alone", both(classes) + [play(thin, "17/17", 26, 381, 0.35)]),
        ("each row", "the check at the second row, on rows that differ in the block only", both(second, "deal", (21, 27))), ("listed row", "a listed row in Keys, the same", both(unlisted, 21)),
        ("values by row, values at a start", "the filing and the test of the row at a start, the same", both(filed, [21, 27])),
        ("values at a start", "the test of the row at a start alone", both(filed, [27, 29])), ("pool row", "the test of the row at a take alone", both(twice, "take") + both(filed, [27, 29], taker=29)),
        ("task", "row and block in the task", both(unlike)), ("task equal", "the test of the task, against that of the other row", both(unlike, True)),
        ("seeds first", "seeds before the coin alone, against late or second seeds", both(withheld, "one") + both(withheld, "again")),
        ("none later", "the refusal of a later seed alone, against late seeds", both(withheld, "one")),
        ("same", "(G4) alone, against all seeds of cheaters late", both(withheld, "all")), ("seeds first, none later", "both clauses on seeds, the same", both(withheld, "all")),
        ("seeds first, same", "seeds before the coin and (G4), the same", both(withheld, "all")), ("none later, same", "the refusal of a later seed and (G4), the same", both(withheld, "all")),
        ("variances", "variances from the class alone, against 0.381 at 17 of 17", [play(thin, "17/17", 26, 381, 0.35)]),
        ("values by row", "the filing alone, on rows with unlike deviations", both(filed, [27, 29])), ("taken once", "one taker alone, against the signer of the other row", both(twice, "take")),
        ("no centre", "the rule on u_0, where no cheater adds a vector", both(centre, 0)))
HONEST = [play(honest, "3/5", [21, 27], "deal", LOW), play(honest, "3/5", [21, 27], "2", HIGH), play(honest, "7/10", [23, 24], "deal", (), [(1, 2, 3, 4, 5, 6, 7), (2, 3, 5, 6, 8, 9, 10)]),
          play(honest, "17/17", [26], "deal"), play(honest, "3/5", [41], "late", LOW), play(honest, "3/5c", [42], "late"), play(mended)]



def short(w, count):
    """log2 of the chance that an honest piece fails the test on the length, on one part, by an exact sum."""
    bar, k = count * w * w * 1000 // 10 ** 9 // 2, np.arange(-12, 13)
    p, one = np.exp(-k * k / (2 * w * w / 10 ** 6)), np.zeros(bar)
    np.add.at(one, k * k, p / p.sum())
    mass, shift = np.eye(1, bar)[0], 0.0
    for _ in range(count):
        mass = np.convolve(mass, one[:145])[:bar]
        shift, mass = shift + log2(mass.sum()), mass / mass.sum()
    return bar, shift


if __name__ == "__main__":
    failed = []
    note = lambda text, ok: (print("ok  " if ok else "FAIL", text, flush=True), ok or failed.append(text))
    controls(note, TABLE, IDLE, HONEST, Yard)
    (a, x), (b, y), (c, z) = short(700, N1), short(450, N2), short(663, N2)
    note("row 226: an honest piece lies under %d on the first part with chance 2^%.1f, and under %d on the second with 2^%.1f; control, at the width 0.663 under %d with 2^%.1f" % (a, x, b, y, c, z), x < -170 and -30 < y < -29 and z < -170)
    k = np.arange(-12, 13)
    mean = N2 * (k * k * np.exp(-k * k / 0.405)).sum() / np.exp(-k * k / 0.405).sum()
    note("row 226: the mean on the second part is %.0f, and one of 17 pieces fails with chance under 2^%.1f" % (mean, y + log2(17)), 296.5 < mean < 297.5 and y + log2(17) < -25)
    left = lambda *drop: [(drawn(n, C), n.left)[1] for n, C in ((Yard(0, drop), LOW), (Yard(1, drop), HIGH))]
    one, two = left(), left("one draw")
    note("the hidden piece keeps %.2f and %.2f of rho^2 under one draw of the noises, and %.2f and %.2f under a draw for each row" % (*one, *two), min(one) > 0.9 and max(two) < 0.65)
    print("all checks hold" if not failed else "A CHECK FAILS")
    sys.exit(bool(failed))
