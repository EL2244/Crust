"""Plays for glaze_menu_toy.py. The coordinator lies, beside T - 1 cheaters at 4 of 6 or 5 of 8. The application approves each row, set and message that a play names."""
from _menu_parties import *

C6, C8 = (1, 3, 5), (0, 2, 4, 6)
sets = lambda g, z: [S for S in combinations(g.all, z) if set(S) - g.C]
seen = lambda *events: lambda g: bool(g.net.bad & set(events))
def bare(g): return g.net.finds(g)      # the adversary solves for the whole key
def some(g): return g.shows(True)      # a sum on the key shows beside the offsets, which the proof hands out and a coalition does not hold


def play(menu, C, move, event, before=None, T=None, load={}, **more):
    def run(n):
        g = Team(n, menu, C, **more)
        before and before(g)
        return bool(g.make(T, **load)) and (move(g), event(g))[1]
    return run


def each_set(row, size=None, **more): return lambda g: [g.sign(row, S, **more) for S in sets(g, size or g.a.code[row]["size"])]
def every(g): [each_set(r)(g) for r in g.a.menus[g.d["menu"]]]
def smaller(g): every(g), [each_set(g.a.menus[g.d["menu"]][-1], z)(g) for z in (g.N - 2, g.N - 1)]
def under(g): each_set(21)(g), g.sign(29, (0, 3, 5))      # beside the cheaters 1, 2 and 3 the weighted shares of this set hold the key times 0, and so do those of the engine key
def told(step_, **fields): return lambda w, i, m: dict(m, **fields) if w == step_ else m
def nothing(g): pass
def foreign(g): g.net.foreign = True


def luck(menu, row, leave=False):
    """Eight runs on a menu with a row whose check fails often. Each key that stands is called on all sets of this row. With leave the coordinator drops a run after round 3 before each of them.
    Under a cap of one run, as on ML-DSA-65, each further run needs an approval."""
    def run(n):
        g, n.stood = Team(n, menu, C6), 0
        for _ in range(8):
            if leave:
                g.start(), g.go(2, last=3)
            if g.make():
                n.stood += 1
                each_set(row)(g)
        return seen("verdict")(g)
    return run


def other_weights(g):
    """All rows are called, and to an honest party that signs beside all cheaters alone the request names the size T + 1."""
    [each_set(r, bend=lambda w, i, m: dict(m, size=g.T + 1) if w == "begin" and len(set(m["S"]) - g.C) == 1 else m)(g) for r in g.a.menus[g.d["menu"]]]


def first_sets(g):
    """Two honest parties sign beside cheaters. After a load one of them forms its values for a set with another cheater, and they sign again."""
    X, C, r = g.good[:2], sorted(g.C), g.a.menus[g.d["menu"]][0]
    S, other = tuple(sorted(X + C[1:])), tuple(sorted(X + C[:-1]))
    g.sign(r, S), g.load(), g.p[X[1]].ok.add((g.kid, other, r, 1)), g.p[X[1]].begin(row=r, S=other, B=1), g.sign(r, S)


def late(build):
    """All rows are called. Then a new build forms the rests of some sizes otherwise, on the same table for cd, and all rows are called again."""
    def move(g):
        every(g)
        g.p[g.good[0]].build = build
        [p.restart() for p in g.p], g.load(), every(g)
    return move


def second_key(n):
    g = Team(n, 3, C6)
    if not (g.make() and g.sign(21, (0, 1, 3, 5))):
        return False
    h = Team(n, 2, C6, hosts=g.p)
    return bool(h.make()) and (h.sign(21, (0, 1, 3, 5)), seen("values")(h))[1]


def later(n, row, S, between, after, word):
    """The hosts make and load a second key, on another description. The coordinator then calls pools of the first key."""
    g = Team(n, 3, C6)
    if not g.make():
        return False
    old = [g.pool(row, S) for _ in range(12)]
    between(g)
    h = Team(n, 2, C6, hosts=g.p)
    if None in old or not h.make():
        return False
    after(g)
    for x, b in ((x, b) for x in old for b in range(2)):
        y = g.bind(x, b, b"m", kid=h.kid if word else None)
        y and y["inside"] and g.call(x, y, y["inside"][0])
    return seen("word" if word else "guess")(g)


def marked(g): g.p[1].lie["early", 0] = 1; g.pool(23, tuple(g.all)); g.p[1].lie.clear()
def later_word(n): return later(n, 21, (0, 1, 2, 3), lambda g: 0, lambda g: 0, True)
def later_store(n): return later(n, 23, tuple(range(6)), marked, lambda g: g.p[1].lie.update({("check", 0): 1}), False)


def lie(j, S, row, **more):
    """Cheater j raises its score, and the coordinator calls an attempt whose true total lies under the level."""
    def move(g):
        g.p[j].lie["score"] = 3
        g.sign(row, S, pick=lambda y: [k for k in y["inside"] if y["v"][k] < g.a.code[row]["level"] + 3][:1], **more)
    return move


def outside(kind, row, S, by=3):
    """Toward each honest member, a cheater outside its ring covers a shift in this test."""
    def move(g):
        for h in set(S) - g.C:
            j = next(j for j in S if j in g.C and j not in ring(list(S), h, g.T - 1))
            g.p[j].lie[kind, h] = by
        pick = lambda y: [k for k in y["inside"] if y["v"][k] < g.a.code[row]["level"] + by][:1]
        g.sign(row, S, **(dict(shift=by, tries=1) if kind == "early" else dict(false=by, pick=pick)))
    return move


def guesses(g):
    """Party 0 marks party 1 in a set of four. In a full house party 1 stands outside its ring, and tries again."""
    g.p[1].lie["early", 0] = 1
    g.sign(21, (0, 1, 3, 5)), g.sign(23, tuple(g.all))


def ahead(g):
    """The same, where the full house begins before the mark."""
    g.p[1].lie["early", 0] = 1
    g.pool(23, tuple(g.all), pause=lambda: g.sign(21, (0, 1, 3, 5)))


def between(g):
    """The same at Check, where the mark falls between Prove and Answer of a full house."""
    x, y = next((x, y) for x in (g.pool(23, tuple(g.all)) for _ in range(12)) for y in [g.bind(x, 0, b"m")] if y["inside"])
    def mark(w, i, m):
        if (w, i) == ("respond", 0):
            g.p[1].lie["early", 0] = 1
            g.sign(21, (0, 1, 3, 5))
        return m
    g.p[1].lie["check", 0] = 1
    g.call(x, y, y["inside"][0], mark)


def ready(g):
    """The same, on pools of a full house that are ready before the mark."""
    old = [g.pool(23, tuple(g.all)) for _ in range(6)]
    g.p[1].lie.update({("early", 0): 1, ("check", 0): 1})
    g.sign(21, (0, 1, 3, 5))
    for x in old:
        y = g.bind(x, 0, b"m")
        y and y["inside"] and g.call(x, y, y["inside"][0])


def lower(g): g.sign(21, (0, 1, 3, 5), window=23, pick=lambda y: [k for k in y["inside"] if y["v"][k] < 9][:1], bend=told("prove", row=23))
def fewer(g): [g.sign(22, S, who=R, bend=told("respond", S=R)) for S in sets(g, 5) for R in combinations(S, 4)]
def two_rows(g): g.sign(21, (0, 1, 2, 3), rows={2: 24})
def other_row(g): g.sign(21, (0, 1, 3, 5)), g.sign(24, (0, 1, 3, 5))


TABLE = (
    ("version, cd", "version and cd; a key of another file, made with no check, signs on a rest that no check read", [play(3, C6, each_set(21), seen("unchecked"), foreign, version=OTHER, cd=ZERO)]),
    ("a menu of the code", "a menu of the code; a release on a row that no menu prints", [play(7, C6, each_set(28), seen("level"), rows=(28,))]),
    ("each size is T or more, T or more members", "each size is T or more, and as in LP T or more members at the task (a faulty menu); the key shows", [play(9, (1, 2, 3), under, bare)]),
    ("weights of each size in cd", "the weights of each size in cd (a faulty build); the key shows once all rows are called", [play(3, C6, every, bare, builds={0: "middle"}), play(4, C8, every, bare, builds={1: "middle"})]),
    ("cd", "the test of cd; the same", [play(3, C6, every, bare, builds={0: "middle"}), play(4, C8, every, bare, builds={1: "middle"})]),
    ("a check at each size", "a check at each size; a verdict under a live key", [luck(5, 25)]),
    ("one row for each size", "one row for each size (a faulty menu); a rest serves two rows", [play(1, C6, other_row, seen("two"))]),
    ("a check at each row of a size, one row for each size", "a check at each row of a size (the same menu); a test at a row that no check read", [play(1, C6, each_set(24), seen("unchecked"))]),
    ("hash in chain", "as in RN, a hash at each step of the chain; the key shows with no release", [play(3, C6, nothing, bare), play(4, C8, nothing, bare)]),
    ("set in chain", "as in RN, the group in the label; the same", [play(3, C6, nothing, bare), play(4, C8, nothing, bare)]),
    ("chain rises", "as in RN, a chain inside the group; the key shows", [play(3, C6, each_set(21), bare), play(4, C8, each_set(31), bare)]),
    ("on the weights of its size", "the check on the weights of the size; a test on a rest that no check read", [play(3, C6, each_set(22), seen("unchecked")), play(4, C8, each_set(33), seen("unchecked"))]),
    ("one verdict", "one verdict for all rows; the rows that failed show under a live key", [luck(5, 25)]),
    ("the verdict of this run", "a verdict in the memory of its run; a kept pass serves new seeds, and a verdict shows under a live key", [luck(6, 26, True)]),
    ("drawn on each size", "Drawn on a rest of each size between T and N (a faulty build); the key shows once all rows are called under both builds", [play(3, C6, late("late"), bare), play(4, C8, late("late"), bare)]),
    ("drawn on sets of T", "Drawn on rests of T (a faulty build); the same", [play(3, C6, late("late T"), bare), play(4, C8, late("late T"), bare)]),
    ("drawn on all N", "Drawn on the rest of all N (a faulty build); a test on a rest that no check read", [play(3, C6, late("late N"), seen("unchecked")), play(4, C8, late("late N"), seen("unchecked"))]),
    ("the menu of the description", "the menu from the description of the record; a larger menu at Load tests on a rest that no check read", [play(2, C6, each_set(22), seen("unchecked"), load=dict(menu=3))]),
    ("the threshold of the class", "the threshold of the set-up from the class; the cheaters hold the engine key", [play(3, C6, nothing, seen("coin"), T=3), play(4, C8, nothing, seen("coin"), T=4)]),
    ("a row of the menu", "a row of the menu; a release on another row", [play(3, C6, each_set(28), seen("level")), play(2, C6, each_set(23), seen("level"))]),
    ("no smaller than its row", "a set no smaller than its row; the key shows once smaller sets are called on the row for N too", [play(3, C6, smaller, bare), play(4, C8, smaller, bare)]),
    ("no larger than its row", "a set no larger than its row; more scores than the level covers", [play(3, C6, each_set(22, 6), seen("level")), play(4, C8, each_set(32, 7), seen("level"))]),
    ("weights from the row", "weights from the row; the key shows once all rows are called", [play(3, C6, other_weights, bare), play(4, C8, other_weights, bare)]),
    ("kept under the set, the key is that of the task", "values kept under the set, and as in J the test that the key is that of the task; the key shows from releases before and after a load", [play(3, C6, first_sets, bare), play(4, C8, first_sets, bare)]),
    ("kept under the row, one row for each size, the key is that of the task", "values kept under the row, and this test (a menu with two rows of one size); a score on the values of another row", [play(1, C6, other_row, seen("values"))]),
    ("kept under the key, a load drops kept values, the key is that of the task", "values kept under the key, dropped at a load, and this test; a score on the values of another key", [second_key]),
    ("marks of all members at the tests", "the marks of all members at the early test and at Check; a marked party outside the ring guesses again", [play(3, C6, ahead, seen("guess")), play(3, C6, between, seen("guess"))]),
    ("marks on the store of the pool", "as in LP, the marks on the store of the pool; after the load of a second key a marked party guesses again", [later_store]),
    ("the approval under the key of the pool", "as in J, the approval under the key of the pool; a release on a message that is approved only for a later key", [later_word]),
    ("the early test of all partners", "the early test toward all partners; products leave in a bad run", [play(3, C6, outside("early", 23, (0, 1, 2, 3, 4, 5)), seen("phase")), play(4, C8, outside("early", 33, tuple(range(8))), seen("phase"))]),
    ("Check of all partners", "Check toward all partners; a release on a false coin", [play(3, C6, outside("check", 23, (0, 1, 2, 3, 4, 5)), seen("window")), play(4, C8, outside("check", 33, tuple(range(8))), seen("window"))]),
    ("the count of verifiers from the class", "T - 1 verifiers, from the class; a release on a false score", [play(3, (1, 2, 3), lie(1, (0, 1, 2, 3, 4, 5), 23, bend=told("respond", count=2)), seen("window"))]),
    ("the ring on the set", "the ring on the set; the same, behind absent parties", [play(3, C6, lie(1, (0, 1, 3, 5), 21), seen("window"))]),
    ("the nonce from the row of the pool", "the nonce from the row of the pool; a nonce on the variances of a row of another size", [play(3, C6, each_set(21, bend=told("commit", row=23)), seen("values")), play(4, C8, each_set(31, bend=told("commit", row=33)), seen("values"))]),
    ("the window from the row of the pool", "level and window from the row of the pool; a release at the level of a larger set", [play(3, C6, lower, seen("window"))]),
    ("the pick from the row of the pool", "the pick from the row of the pool; a release on the pick of another row", [play(3, C6, each_set(21, rule=23, bend=told("prove", row=23)), seen("pick"))]),
    ("the set of the pool", "weight and masks on the set of the pool; a part of the set answers, and the key shows", [play(3, C6, fewer, bare)]),
    ("the row in the task, the row in the toss, the row in the statement, one row for each size", "the row in task, toss and statement (the same menu); two honest parties release on two rows", [play(1, C6, two_rows, seen("rows"))]),
)
IDLE = (
    ("version", "the version alone", [TABLE[0][2][0]]),
    ("cd", "cd alone, for the key of another file", [TABLE[0][2][0]]),
    ("each size is T or more", "the test on the sizes of a menu alone", [play(9, (1, 2, 3), under, some)]), ("T or more members", "the test on the number of members alone", [play(3, C6, each_set(21, 3), some)]),
    ("one row for each size", "one row for each size alone, for a test at a row that no check read", [play(1, C6, each_set(24), seen("unchecked"))]),
    ("marks of all members at the task", "the marks of all members at the task alone", [play(3, C6, guesses, seen("guess")), play(3, C6, ahead, seen("guess"))]),
    ("marks of all members at the other steps", "the marks of all members at the other steps of a session alone", [play(3, C6, ready, seen("guess"))]),
    ("kept under the set", "the set in the name of kept values alone", [play(3, C6, first_sets, some)]), ("the key is that of the task", "the test that the key is that of the task alone", [play(3, C6, first_sets, some), second_key]),
    ("kept under the key, a load drops kept values", "the key in the name of kept values and the drop at a load", [second_key]),
    ("kept under the key, the key is that of the task", "the key in the name of kept values and this test", [second_key]), ("a load drops kept values, the key is that of the task", "the drop at a load and this test", [second_key]),
    ("kept under the row, one row for each size", "the row in the name of kept values alone, on a menu with two rows of one size", [play(1, C6, other_row, seen("values"))]),
    ("the key is that of the task, one row for each size", "this test alone, on that menu", [play(1, C6, other_row, seen("values"))]),
    *(("the row in the %s, the row in the %s, one row for each size" % x, "the row in %s and %s alone, on that menu" % x, TABLE[-1][2]) for x in combinations(("task", "toss", "statement"), 2)),
)


def honest(menu, C):
    """Each row on each set, or on twelve sets, with a restart of all parties after each row."""
    def run(n):
        g = Team(n, menu, C)
        ok = g.make()
        for r in g.a.menus[menu]:
            ok = ok and all(g.sign(r, S) for S in sets(g, g.a.code[r]["size"])[:12])
            [p.restart() for p in g.p]
            ok = ok and g.load()
        return ok and not (n.bad or n.refused or g.shows() or C and (g.shows(True) or g.over()))
    return run


HONEST = [honest(3, ()), honest(3, C6), honest(3, (0, 1, 2)), honest(4, C8), honest(4, (1, 2, 5, 7))]
