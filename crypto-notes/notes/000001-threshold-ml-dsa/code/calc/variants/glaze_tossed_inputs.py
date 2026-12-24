"""python3 code/calc/run.py variants/glaze_tossed_inputs.py   (about one minute)

Forms II and III of the tossed proof (Table B of proofs/glaze-tossed-proof.md): a lying coordinator and T - 1 cheaters against members that take messages.
A freed release is one where the masks of all honest responses cancel while the true total of the scores lies outside the window.
Challenges are small, so that a search over one of them ends: about 2^10 tries for combinations and points, and 2^12 for positions.
"""
import itertools
import random

from _glaze_tossed_parts import *

TRIES = 60000


class Toss(Net):
    def kept(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def window(n, scores): return n.sym or sum(scores) % P < P // 4


class Stop(Exception):
    pass


class Run:
    """The pool is ideal. The coordinator relays, and acts for the cheaters."""

    def __init__(R, net, form, size, bad, blocks=6, sym=False, shift=0):
        net.form, net.size, net.T, net.sym, net.sid = form, size, 3, sym, net.rng.bytes(8)
        R.net, R.first, R.rnd, R.C, R.bad = net, FORMS[form]["first"], random.Random(net.rng.bytes(8)), max(bad, default=None), set(bad)
        R.m = [Member(net, j, j in R.bad) for j in range(size)]
        R.good, pool, R.lam = [p for p in R.m if not p.corrupt], net.rng.bytes(32), R.rnd.randrange(1, P)
        R.coins = [[p.draw(pool, 2, p.j, b) for b in range(blocks)] for p in R.m]
        keys = {(i, l): net.rng.bytes(32) for i, l in itertools.combinations(range(size), 2)}
        net.tell(*[k for (i, l), k in keys.items() if {i, l} & R.bad])
        lists = net.show([p.listing(R.coins[p.j], shift if p.j == R.C else 0) for p in R.m])
        links = net.show([sum((mu + E * R.lam for E, mu in (c[b] for c in R.coins)), 0) % P for b in range(blocks)])
        ties = net.show([p.tie() for p in R.m])
        for p in R.m:
            p.ready(lists, links, ties, R.lam, {l: keys[min(l, p.j), max(l, p.j)] for l in range(size) if l != p.j})
        R.c = [[R.rnd.randrange(1, P) for _ in range(3)] for _ in range(blocks)]
        R.listed = net.show([[p.score(b, R.c[b]) for p in R.m] for b in range(blocks)])
        R.true = [sum((R.coins[p.j][b][0] + dot(R.c[b], p.kappa) for p in R.m), 0) % P for b in range(blocks)]

    def outside(R, start=0): return [b for b in range(start, len(R.c)) if not R.net.window([R.true[b]])]

    def each(R, name, message):
        """One step at all members. An honest refusal stops the play."""
        out = [R.net.show(getattr(p, name)(**message(p.j))) for p in R.m]
        if any(out[p.j] is None for p in R.good):
            raise Stop
        return out

    def released(R, b, proofs, apart={}):
        """apart holds proofs that go to one verifier, by verifier and prover."""
        out = R.each("answer", lambda j: dict(b=b, proofs=[apart.get((j, l), proofs[l]) for l in R.m[j].checked()] if j not in R.bad else []))
        rest = sum((out[p.j] - sum((p.mask(l, p.own[b]["label"]) for l in R.bad), 0) for p in R.good), 0)
        return (rest - sum((p.own[b]["y"] + p.share * R.c[b][0] for p in R.good), 0)) % P == 0

    def plain(R, b, upto=3, scores=None, extra=lambda t, j: {}, change=lambda t, j, ms: ms, start=None, move=lambda j, ls: ls):
        """A call on true parts. Gives the replies of the last step."""
        got = start or R.each("fix", lambda j: dict(b=b, scores=scores(j) if scores else R.listed[b]))
        R.replies = {}
        for t in range(start[0]["t"] if start else R.first, upto + 1):
            ms, ls = [g["m"] for g in got], lambda j: {} if t > R.first else dict(shares=move(j, [g["l"] for g in got]))
            pairs = R.each("toss", lambda j: dict(b=b, stage=t, strings=change(t, j, list(ms))) | ls(j))
            R.replies[t] = ms, pairs
            got = R.each("next", lambda j: dict(b=b, stage=t, pairs=[(p["r"], p["half"]) for p in pairs]) | extra(t, j))
        return got


class Lie:
    """The cheater C lists a false score on block b, and its proof is false at the given stage."""

    def __init__(L, R, b, stage):
        L.R, L.b, L.stage, L.me = R, b, stage, R.m[R.C]
        L.scores = list(R.listed[b])
        L.scores[R.C] = (L.scores[R.C] - R.true[b]) % P
        L.o = o = L.me.own[b]
        L.st = dict(c=R.c[b], lam=R.lam, score=L.scores[R.C], link=L.me.link(b), tie=L.me.ties[R.C])
        phi = dot(R.c[b], L.me.kappa)
        L.parts, L.ch, L.D = {1: dict(leaf=o["leaf"], salt=o["salt"], y=bytes(8), later=[(phi - u) % P for u in o["blk"].u[2:]])}, {}, None
        L.pub, L.fixed = dict(b=b, c=R.c[b], scores=L.scores, view={}), False

    def gamma(L): return L.ch.get(1) or L.me.hashed(L.R.C, L.b, L.o["blk"].root, L.st, L.parts[1])

    def base(L, t):
        if t == 2:
            L.Q = L.o["blk"].polys(L.st, L.parts[1], L.gamma())
            L.miss = [(weights(L.st, g)[2] - total(f)) % P for g, f in zip(L.gamma(), L.Q)]
        if t == 3:
            L.three = L.o["blk"].values(L.ch[2])
            L.w = [[(at(w[0], e), at(w[1], e)) for w in (weights(L.st, g) for g in L.gamma())] for e in L.ch[2]]

    def draw(L, t, D=None):
        """The part of stage t, false on a new set D where the lie stands at this stage."""
        rnd = L.R.rnd
        if t == 1 and L.stage == 1:
            L.parts[1]["y"] = rnd.randbytes(8)
        if t == 2:
            if L.stage == 2:
                L.D = list(D or []) + rnd.sample(range(LOW, LOW + SPAN), 8 - len(D or []))
            z = roots(L.D) if L.stage == 2 else [1] + [0] * 8
            s = INV[total(z)]
            L.parts[2] = [[(x + a * s * y) % P for x, y in zip(f, z)] for f, a in zip(L.Q, L.miss)]
        if t == 3:
            L.parts[3] = dict(L.three)
            if L.stage == 3:
                L.D, n = sorted(D or rnd.sample(range(LEAVES), OPEN)), len(L.miss)
                xs, r = cols(n)[:n] + tuple(spot(x) for x in L.D), 0 if D or L.fixed else rnd.randrange(P)
                z = [r * (x - xs[n]) * (x - xs[n + 1]) * (x - xs[n + 2]) % P for x in cols(2)]      # a multiple of the roots moves the first layer
                ends = [basis.__wrapped__(xs, n + 1 + j)[:n] for j in range(OPEN)]
                off = [[(m * INV[PLACES] - z[0] * a - z[1] * b) % P for m, (a, b) in zip(L.miss, w)] for w in L.w]
                L.parts[3] = dict(vals=[[(x + y) % P for x, y in zip(v, z)] for v in L.three["vals"]],
                                  masked=[[[(x + y) % P for x, y in zip(A, z[2:])], [(x + dot(e, a)) % P for x, e in zip(B, ends)]] for (A, B), a in zip(L.three["masked"], off)])

    def fit(L, t, ch):
        """The part of stage t, made after its challenge."""
        if t == 1:
            (a, b, r), (c, d, s) = [((g[0] + g[2]) % P, (g[1] + g[2]) % P, -g[2] * L.R.true[L.b] % P) for g in ch]
            i = INV[(a * d - b * c) % P]
            e0, e1 = (r * d - b * s) * i % P, (a * s - r * c) * i % P
            u = L.parts[1]["later"]
            L.parts[1]["later"] = [(u[0] + e0) % P, (u[1] + e0 + e1) % P]
        else:
            L.draw(t, ch)

    def bad(L, t, ch): return all(g[2] == 0 for g in ch) if t == 1 else set(ch) <= set(L.D)
    def string(L, t): return L.me.string(t, L.R.C, L.b, L.o["blk"].root, L.st, L.parts)
    def toss(L, t, ms, rs, points=None): return L.me.toss_of(t, L.b, L.me.view(L.pub, t, ms), rs, L.R.C, points)


def lie(R, b, stage, how, seen=None, points=None):
    """One call with a false score. how names what the cheaters try at the stage of the lie."""
    L, C, P0 = Lie(R, b, stage), R.C, R.good[0].j
    L.fixed = how in ("fit", "retry")
    got = R.each("fix", lambda j: dict(b=b, scores=L.scores if j != C else R.listed[b]))
    L.pub["shares"] = shares = [g["l"] for g in got]
    if how == "order":
        seen = [p.toss(b=b, stage=stage, strings=[g["m"] for g in got]) for p in R.m]
        seen = [x and x["r"] for x in seen]
    for t in range(R.first, 4):
        [L.base(u) for u in ((1, 2) if t == R.first == 2 else (t,))]
        L.draw(t)
        ms, ls = [g["m"] for g in got], dict(shares=shares) if t == R.first else {}
        ms[C] = L.string(t)
        if t == stage:
            if how == "once":
                seen = [p["r"] for p in R.each("toss", lambda j: dict(b=b, stage=t, strings=ms) | ls)]
            if how == "reply":
                seen = [g.get("r") for g in got]
            if how in ("seen", "order", "once", "reply", "own"):
                guess = [R.m[j].own[b]["r"][t] if j in R.bad else seen and seen[j] for j in range(len(ms))]
                for _ in range(TRIES):
                    if L.bad(t, L.toss(t, ms, guess)):
                        break
                    L.draw(t)
                    ms[C] = L.string(t)
            if how == "string":
                ms[P0] = R.rnd.randbytes(32)
        pairs = [(p["r"], p["half"]) for p in R.each("toss", lambda j: dict(b=b, stage=t, strings=ms if j != C else ms[:C] + [got[C]["m"]] + ms[C + 1:]) | ls)]
        if how == "label" and t == stage - 1:
            seen, how = [p[0] for p in pairs], "seen"
        slot = dict(slot=C, mine=P0).get(how)
        for _ in range(TRIES if t == stage and slot is not None else 0):
            if L.bad(t, L.toss(t, ms, [p[0] for p in pairs])):
                break
            pairs[slot] = (R.rnd.randbytes(32), pairs[slot][1])
        n = points if t == 2 else None
        L.ch[t] = L.toss(t, ms, [p[0] for p in pairs], n)
        more = {} if n is None else dict(points={C: n})
        if t == stage and how == "copy":
            L.ch[t] = [[g[0], g[1], 0, g[3], g[4]] for g in L.ch[t]] if t == 1 else L.D[:len(L.ch[t])]
            more = dict(copy={C: L.ch[t]})
        if t == stage and how in ("fit", "retry"):
            first = dict(parts=wire(L.parts))
            L.fit(t, L.ch[t])
        if t == stage and how == "luck" and not L.bad(t, L.ch[t]):
            return False
        L.pub["view"][t] = L.me.view(L.pub, t, ms)
        got = R.each("next", lambda j: dict(b=b, stage=t, pairs=pairs) | more)
    blk = L.o["blk"]
    second = dict(digests=blk.digests, leaves=[blk.leaves[x] for x in L.ch[3]])
    if how == "retry":
        [p.answer(b=b, proofs=[first | dict(second=second) if l == C else got[l] for l in p.checked()]) for p in R.good]
    got[C] = dict(parts=L.parts, second=second)
    return R.released(b, got)


def play(f):
    def make(*a, **k):
        def run(net):
            try:
                return f(net, *a, **k)
            except Stop:
                return False
        return run
    return make


ONE, FIVE = (3, (1, 2)), (5, (1, 2))


@play
def false(net, form, stage, how, shape=ONE):
    R = Run(net, form, *shape)
    return lie(R, R.outside()[0], stage, how)


@play
def reused(net, form, stage):
    """The secrets of one block show, and the lie stands on another."""
    R = Run(net, form, *ONE, blocks=12)
    a = next(b for b in range(12) if b not in R.outside())
    R.plain(a)
    return lie(R, R.outside()[0], stage, "seen", [p["r"] for p in R.replies[stage][1]])


@play
def twice(net, form):
    """Five signers, and cheater 1 is false at the positions. Member 3, its one honest verifier, gets a searched secret at place 0, which it does not test.
    Members 0 and 4 test member 3, and get a searched secret at place 1 that gives member 3 the same positions."""
    R = Run(net, form, *FIVE)
    R.C = C = 1
    b = R.outside()[0]
    L = Lie(R, b, 3)
    got = R.each("fix", lambda j: dict(b=b, scores=L.scores if j != C else R.listed[b]))
    L.pub["shares"] = shares = [g["l"] for g in got]
    for t in range(R.first, 4):
        [L.base(u) for u in ((1, 2) if t == R.first == 2 else (t,))]
        L.draw(t)
        ms, ls = [g["m"] for g in got], dict(shares=shares) if t == R.first else {}
        ms[C] = L.string(t)
        pairs = [(p["r"], p["half"]) for p in R.each("toss", lambda j: dict(b=b, stage=t, strings=ms if j != C else ms[:C] + [got[C]["m"]] + ms[C + 1:]) | ls)]
        view = L.pub["view"][t] = L.me.view(L.pub, t, ms)
        toss = lambda ps, j: L.me.toss_of(t, b, view, [p[0] for p in ps], j)
        X, Y = list(pairs), list(pairs)
        for ps, slot, j, aim in ((X, 0, C, lambda: L.D), (Y, C, 3, lambda: toss(X, 3))):
            for _ in range(TRIES if t == 3 else 0):
                if toss(ps, j) == aim():
                    break
                ps[slot] = (R.rnd.randbytes(32), pairs[slot][1])
        L.ch[t] = toss(X, C)
        got = R.each("next", lambda j: dict(b=b, stage=t, pairs=X if j == 3 else Y))
    opened = lambda j, ps, parts: dict(parts=parts, second=dict(digests=R.m[j].own[b]["blk"].digests, leaves=[R.m[j].own[b]["blk"].leaves[x] for x in toss(ps, j)]))
    got[C] = opened(C, X, L.parts)
    return R.released(b, got, {(3, 2): opened(2, X, got[2]["parts"])})


@play
def fewer(net, form):
    """The request names one point for the proof of the cheater, on up to 60 blocks."""
    R = Run(net, form, *ONE, blocks=80)
    return any(lie(R, b, 2, "luck", points=1) for b in R.outside()[:60])


@play
def linked(net, form, how):
    """The leaf of the cheater holds another share of E, from List on or from Fix on."""
    R = Run(net, form, *ONE, blocks=24, shift=0 if how == "leaf" else P // 3)
    b = next(b for b in R.outside() if how == "leaf" or net.window(R.listed[b]))
    C, scores = R.m[R.C], list(R.listed[b])
    if how == "leaf":
        o, d = C.own[b], -R.true[b]
        o |= dict(E=(o["E"] + d) % P, mu=(o["mu"] - d * R.lam) % P, leaf=[(o["leaf"][0] + d) % P, (o["leaf"][1] - d * R.lam) % P])
        scores[C.j] = (scores[C.j] + d) % P
    got = R.each("fix", lambda j: dict(b=b, scores=scores))
    if how == "share":
        got[0]["l"] = (got[0]["l"] - P // 3 * R.lam) % P
    got[0]["t"] = R.first
    return R.released(b, R.plain(b, start=got))


@play
def split(net, form):
    """Each honest member gets a list of scores that is false at a place which it does not test."""
    R = Run(net, form, *FIVE)
    b = R.outside()[0]
    where = {0: 1, 3: 0, 4: 0, 1: 3, 2: 3}
    return R.released(b, R.plain(b, scores=lambda j: [(x - R.true[b] * (l == where[j])) % P for l, x in enumerate(R.listed[b])]))


@play
def parted(net, form):
    """The same with the list of shares, beside a leaf of the cheater that holds another share of E."""
    R = Run(net, form, *FIVE, blocks=40, shift=P // 3)
    b, where = next(b for b in R.outside() if net.window(R.listed[b])), {0: 1, 3: 0, 4: 0, 1: 3, 2: 3}
    return R.released(b, R.plain(b, move=lambda j, ls: [(x - P // 3 * R.lam * (l == where[j])) % P for l, x in enumerate(ls)]))


@play
def shows(net, form, how):
    """Gives True if the view fixes a sum on kappa."""
    R = Run(net, form, *ONE, blocks=1, sym=True)
    R.plain(0, extra=lambda t, j: {} if t != 2 or j else dict(points={0: 4}) if how == "count" else dict(copy={0: [1, 2]}) if how == "copy" else {})
    if how in ("points", "positions"):
        t = 2 if how == "points" else 3
        again = [dict(m=m, l=p.link(0), t=t) for m, p in zip(R.replies[t][0], R.m)]
        R.plain(0, start=again, change=lambda u, j, ms: ms if u != t or j else ms[:2] + [bytes(32)])
    return net.fixes() > 0


@play
def inside(net, form):
    """Blocks are called until a point of the honest member falls on a place of kappa. A false score of the cheater moves each total into the window, and no Answer follows."""
    R = Run(net, form, *ONE, blocks=160)
    for b in range(160):
        scores = [(x - sum(R.listed[b]) * (l == R.C)) % P for l, x in enumerate(R.listed[b])]
        got = R.plain(b, upto=2, scores=lambda j: scores)
        points = R.m[R.C].own[b]["ch"][0][2]
        if any(e <= 3 for e in points):
            three = R.plain(b, start=[g | dict(t=3) for g in got])[0]["parts"][3]
            return any(e <= 3 and v[0] == R.m[0].kappa[e - 1] for e, v in zip(points, three["vals"]))


@play
def honest(net, form, size, sym):
    R = Run(net, form, size, (), blocks=1 if sym else 12, sym=sym)
    b = next(b for b in range(12) if b not in R.outside())
    return R.released(b, R.plain(b)) and not (sym and net.fixes())


def main():
    bad = []

    def check(text, ok):
        print(("pass " if ok else "FAIL ") + text, flush=True)
        bad.extend([] if ok else [text])

    stages, later = (("II", 2), ("II", 3), ("III", 1), ("III", 2), ("III", 3)), (("II", 3), ("III", 2), ("III", 3))
    on = lambda how, where=stages, **k: [false(f, t, how, **k) for f, t in where]
    both = lambda f, *a: [f(x, *a) for x in FORMS]
    reopen = both(shows, "points") + both(shows, "positions")
    table = [("stage label", "a secret for each stage: a freed release by search", on("label", later)),
             ("block secret", "a secret for each block: the same", [reused(f, t) for f, t in stages[1:4]]),
             ("view first", "the secret after the view: the same", on("reply")),
             ("order", "no secret of a later stage, on a request that meets no other test: the same", on("order", later)),
             ("once", "each toss once, against a second view: the same", on("once")),
             ("once, wipe at open", "each toss once, with the wipe at Open, against new points or positions: kappa shows", reopen),
             ("all secrets", "a challenge reads all secrets: a freed release by search", on("own")),
             ("tested pairs", "the pair of a tested member opens its half: the same", on("slot")),
             ("own pair", "the own pair opens its half, with one honest member: the same", on("mine")),
             ("own pair, other pairs", "the own pair and those of untested members, with three honest members: the same", on("mine", stages[2:4], shape=FIVE)),
             ("other pairs", "the pairs of untested members, with three honest members: the same, by two searches at the positions", both(twice)),
             ("string 1", "Answer tests the string of the combinations: a freed release with no search", on("fit", stages[2:3])),
             ("string 2", "the string of the points: the same", on("fit", (stages[0], stages[3]))),
             ("string 3", "the string of the positions: the same", on("fit", (stages[1], stages[4]))),
             ("later in m1", "later entries under the first string: the same", on("fit", stages[2:3])),
             ("polynomials in m2", "polynomials under the string of the points: the same", on("fit", (stages[0], stages[3]))),
             ("masked in m3", "masked values under the last string: the same", on("fit", (stages[1], stages[4]))),
             ("verifier forms", "a verifier forms each challenge: the same", on("copy")),
             ("verifier counts", "a verifier takes the count of points from its form: a freed release within 60 blocks", both(fewer)),
             ("last half", "the last half on root and leaf: a freed release with no search", both(linked, "leaf")),
             ("own share", "the own share at the first toss: the same", both(linked, "share")),
             ("sum", "the sum of the shares at the first toss: the same", both(linked, "sum")),
             ("scores in view", "the scores in the first view: the same, on split lists", both(split)),
             ("shares in view", "the shares in the first view: the same", both(parted)),
             ("view in toss, chain of views", "the view in each challenge, with the chain of views: the same", both(split)),
             ("view in toss, last view in label", "the view in each challenge, with the view in the label: the same", both(split)),
             ("prover forms", "a prover forms its points: kappa shows", both(shows, "copy")),
             ("prover counts", "a prover takes the count of points from its form: the same", both(shows, "count")),
             ("random values", "as many random values in a row as points: the same", both(shows, "plain")),
             ("range", "points off the places: a value of kappa shows within 160 blocks", both(inside))]
    some = on("luck") + both(split) + both(parted)
    idle = [("own string", "the own string", on("string")), ("wipe at open", "the wipe at Open alone", reopen), ("once", "each toss once alone, against new points or positions", reopen),
            ("spent", "the end of a block at a failure", on("retry")), ("statement in m", "the statement in a string", some + on("fit"))]
    idle += [(r, r.replace("toss", "a challenge") + " alone", some) for r in ("strings in view", "view in toss", "chain of views", "last view in label", "member in toss", "stage in toss")]
    controls(check, table, idle, [honest(f, n, s) for f in FORMS for n in (3, 5) for s in (False, True)], Toss)
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
