"""Plays for rows_move_toy.py: cheaters beside an honest coordinator, and moves of a lying one."""
from itertools import product

import _rows_move_lead as LD
from _rows_move_lead import *

FANO = sorted(tuple(sorted(1 + (i + k) % 7 for k in (0, 1, 3))) for i in range(7))


def keyed(K, pts, values):
    S = K.S
    return len(pts) > K.f and bool(fit(S, pts, K.f, len(pts))) and same(S.read(pts, 0), {y: Rg.elements(values[y][:S.size[y]]) for y, Rg in S.ring.items()})


def true(K, R, values):
    """All honest places that store R hold points of degree f with the values of the key."""
    return keyed(K, {j: K.p[j].rows[R]["point"] for j in K.good if R in K.p[j].rows}, values)


def made(r, R, values):
    """The same for the rows of all honest new places of the run r that gave R, also those that have not stored it."""
    row = lambda p, k: p.rows[R]["row"] if R in p.rows else p.runs[k]["row"]
    return keyed(r.B, {n - 128: r.S.add(r.D, row(r.who[n], r.key(n))[0]) for n in r.sets[1] if n - 128 in r.B.good}, values)


def turn(A, B):
    """B has voted after A. Three rounds of requests follow, in B and from A."""
    for _ in range(3):
        for p in B.p.values():
            repair(p)
    for p in A.p.values():
        p.see(A, B)
        for o in B.p.values():
            ask(p, o, [])
        settle(p)


LINES = sorted({tuple(sorted(1 + (x + t * u) % 3 + 3 * ((y + t * w) % 3) for t in range(3))) for x in range(3) for y in range(3) for u in range(3) for w in range(3) if u or w})
SHORT, pick = (36, 30, 24, 6), lambda rng, xs: xs[int(rng.integers(len(xs)))]


def world(seed, drop=(), real=False, size=1500, vals=1, **k):
    rng = np.random.default_rng(seed)
    net = Net(Shape(SHORT, **k) if real else Shape(vals, sym=size), rng, drop)
    net.key = {y: R.values(n, b"key", y) for (y, R), n in zip(net.S.ring.items(), SHORT)} if real else dict(s=np.eye(vals, size, 1, dtype=np.int64))
    return net


def born(net, N, f, C, **k):
    """A first committee with a generated key, on a set-up under all rules."""
    drop, net.drop = net.drop, set()
    K = Com(net, 0, N, f, C, **{x: v for x, v in k.items() if x != "tweak"})
    K.su = setup(K, "pairs" if K.large else "whole")[0]
    K.kid, net.drop, K.tweak = generate(K, K.su, net.key), drop, k.get("tweak")
    return K


def shut(K):
    """In each admitted set-up honest places hold equal keys, and no key of an honest pair and no seed that only honest places hold is known."""
    known = K.net.close()
    for su in {su for j in K.good for su in K.p[j].admitted}:
        x = {j: K.p[j].sets[su] for j in K.good if su in K.p[j].sets}
        for j, l in combinations(x, 2):
            if x[j]["pair"][l] != x[l]["pair"][j] or x[j]["pair"][l] in known or any(x[l]["keys"].get(W, k) != k for W, k in x[j]["keys"].items()):
                return False
        if any(k in known for v in x.values() for W, k in v["keys"].items() if K.C & set(v["L"]) <= set(W)):
            return False
    return True


def falls(*coms, whole=False):
    """The view fixes a sum of values of the key, or all of them. A key of one value is the default."""
    for K in coms:
        for c in K.C:
            K.p[c].read()
    return coms[0].net.fixes() >= (coms[0].S.size["s"] if whole else 1)


def right(K, kid):
    x = min(K.S.ring)
    pts, R = {j: K.p[j].work[kid]["pts"][x][0] for j in K.good if kid in K.p[j].work}, K.S.ring[x]
    d = next(K.p[j].sets[K.p[j].work[kid]["su"]]["y"]["d"] for j in pts)
    return len(pts) > d and all((R.read({j: pts[j] for j in c}, 0) == R.lift(K.net.key[x])).all() for c in combinations(pts, d + 1))


def lie(rng, kind, peers): return {k.rstrip("*"): {pick(rng, peers)} if k.endswith("*") else True for k in kind.split(", ")}


SEEDS = ("silent 0", "silent 1", "ciphertext*", "ciphertext*, no answer", "dispute*", "silent send", "part*", "part*, no answer", "part*, false half", "short part*", "tag part*", "complain*", "entry*", "entry*, no answer",
         "entry*, false half", "part*, entry*", "silent roots", "silent accept", "false root", "false dispute*", "false accept", "false name", "no admit")
OLD = ("silent 0", "ciphertext*", "dispute*", "silent deal", "deal*", "deal*, no answer", "deal*, false half", "tag bind*", "complain bind*", "silent coin", "coin", "comb", "silent comb", "silent commit", "tag commit*",
       "complain commit*", "offset", "silent offset", "tag offset*", "complain offset*", "confirm", "silent confirm", "false root", "false dispute*")
NEW = ("silent 1", "ciphertext*", "dispute*", "silent bind", "hash*", "tag bind*", "comb", "comb, no answer", "silent comb", "silent commit", "tag commit*", "cell", "sheet", "no answer", "false root", "false dispute*")


def complaints(drop):
    """A cheater among four complains, with its true tag key, in place of its message in one round of a first run, of a tag that it was not handed and of one that it was, where these exist. Counts the complaints, those after which
    the task ends with nobody else out, those that identify the cheater, those at Task, Confirm and Store, and those that stop the coordinator."""
    plain, count = Run.each, np.zeros(5, int)
    cases = ((False, 2, {}), (False, 2, {"entry": {1}}), (True, 2, {}), (True, 2, {"comb": True}), (True, 130, {}), (True, 130, {"comb": True}))
    for (rows, me, lies), handed in product(cases, (False, True)):
        for round_ in range(1, 99):
            net, runs, said = world(5, drop, size=2500), [], []
            A = born(net, 4, 1, {2} - {me - 128}) if rows else Com(net, 0, 4, 1, {2})
            B = Com(net, 1, 4, 1, {2} & {me - 128})
            (B if me > 128 else A).p[2].lie = lies

            def each(r, f, who):
                runs.append(r)
                now, k = runs[0] is r and len(runs) == round_ and me in who, r.key(me)
                peers = lambda: [l for l in r.who[me].runs.get(k, {}).get("tagkey", ()) if ((me, l) in r.tags) == handed] if now else []
                got = {n: f(r.who[n], r.key(n)) for n in who if not (n == me and peers())}
                if peers():      # in round 0 it draws its keys first
                    said.extend([r.found, any(x in f.__qualname__ for x in (".task.", ".after.", ".store."))])
                    got[me] = r.who[me].complain(k, min(peers()))
                return {n: got[n] for n in who}
            Run.each = each
            try:
                name, _, out = reshare(A, B, A.kid) if rows else setup(A)
                ends = bool(name) and out <= {me} and (true(B, name, net.key) if rows else shut(A))
                count += [1, ends, me in said[0] | runs[0].found, said[1], 0] if said else 0
            except (AttributeError, IndexError, TypeError):
                count += [1, 0, 0, 0, 1]
            Run.each = plain
            if sum(r is runs[0] for r in runs) < round_:
                break
    return list(count)


def leaves(name, late):
    """An honest place drops the set-up inside a padded load of the honest coordinator, just before or just after a step. Gives the set of outcomes: no key, or the true key at the others."""
    out, plain = set(), getattr(LD, name)
    for real, h in product((True, False), (1, 3, 4)):
        K = born(world(1, real=real), 4, 1, {2})

        def step(p, *a):
            K.p[h].drop(K.su) if p.j == h and not late else 0
            m = plain(p, *a)
            K.p[h].drop(K.su) if p.j == h and late else 0
            return m
        setattr(LD, name, step)
        kid = load_padded(K, K.kid, K.su, K.all)
        setattr(LD, name, plain)
        out.add("true" if kid and right(K, kid) and kid not in K.p[h].work else kid)
    return out


def beside(check):
    print("\n2. Cheaters beside an honest coordinator")
    n, fine, named, seed = 0, True, 0, 0
    for N, f, kind, cover in ((4, 1, "whole", None), (7, 2, "whole", None), (7, 2, "cover", FANO), (9, 2, "cover", LINES), (7, 2, "pairs", None)):
        for first in SEEDS:
            for _ in range(2):
                net = world(seed := seed + 1)
                K = Com(net, 0, N, f, {int(x) for x in net.rng.choice(range(1, N + 1), f, replace=False)}, cover=cover, large=kind == "pairs")
                for i, c in enumerate(sorted(K.C)):
                    K.p[c].lie = lie(net.rng, pick(net.rng, SEEDS) if i else first, [j for j in K.all if j != c])
                su, runs, out = setup(K, kind)
                fine &= bool(su) and runs <= f + 1 and out <= K.C and all(su in K.p[j].admitted for j in K.good) and shut(K)
                n, named = n + 1, named + bool(out)
    check("%d set-ups among 4, 7 and 9 with %d kinds of lie end in a record within f + 1 runs, only cheaters are out (in %d), and no key of honest places shows" % (n, len(SEEDS), named), fine)
    n, fine, most = 0, True, 0
    for real, (N, f), (M, g) in ((True, (4, 1), (7, 2)), (True, (7, 2), (4, 1)), (False, (7, 2), (7, 2)), (False, (4, 1), (4, 1))):
        for a, b in [(x, None) for x in OLD] + [(None, x) for x in NEW]:
            net = world(seed := seed + 1, real=real, size=2500)
            A = born(net, N, f, {int(x) for x in net.rng.choice(range(1, N + 1), f, replace=False)})
            B = Com(net, 1, M, g, {int(x) for x in net.rng.choice(range(1, M + 1), g, replace=False)})
            for K, first, kinds, off in ((A, a, OLD, 0), (B, b, NEW, 128)):
                for i, c in enumerate(sorted(K.C)):
                    kind = first if first and not i else pick(net.rng, kinds)
                    K.p[c].lie = lie(net.rng, kind, [j for j in A.all if j != c + off] + [128 + j for j in B.all] * (not off and kind.split(",")[0] in ("deal*", "ciphertext*", "dispute*", "false dispute*")) if "hash" not in kind else [j for j in B.all if j != c])
            R, runs, out = reshare(A, B, A.kid, to=[128 + j for j in B.all if j != B.good[0]])      # one honest place repairs
            turn(A, B)
            for c in B.C:
                B.p[c].lie = lie(net.rng, pick(net.rng, ("bare", "silent load", "silent 0")), [0])
            kid = load(B, R, setup(B)[0])
            fine &= bool(R) and runs <= f + g + 1 and out <= A.C | {128 + j for j in B.C} and true(B, R, net.key) and all(R in B.p[j].rows for j in B.good) and all(A.p[j].gone for j in A.good) and bool(kid) and right(B, kid) \
                and (real or not falls(A, B))
            n, most = n + 1, max(most, runs)
    check("%d moves beside cheaters on both sides, with %d kinds of lie, end in true points, erasure and a true working key, within %d runs; only cheaters are out" % (n, len(OLD) + len(NEW), most), fine)
    hurt = []
    for drop in ((), ("signature tests",)):
        for lies in ({"false root": True}, {"false dispute": {1}}):
            K = Com(world(3, drop), 0, 4, 1, {2})
            K.p[2].lie = lies
            hurt.append(not setup(K)[2] <= K.C)
    check("a false signature on a root or on a dispute puts no honest place out, and does so if the coordinator does not test it", hurt == [False, False, True, True])
    ends = []
    for drop in ((), ("signature tests",)):
        for what in ("false accept", "false name", "no admit"):
            K = Com(world(3, drop), 0, 4, 1, {1})
            K.p[1].lie = {what: True}
            su, _, out = setup(K)
            ends.append(bool(su) and out <= K.C and all(su in K.p[j].admitted for j in K.good))
    check("a false signature or name at Accept, or a cheater that does not admit, leaves a record at all honest places, and leaves none if the coordinator takes their word", ends == [True] * 3 + [False] * 3)
    a, b = complaints(()), complaints(("any round",))
    check("%d complaints in place of a message, in each round of six runs, leave a record or true points and nobody else out; %d identify the sender, all but those at Task, Confirm and Store, where no reply is judged; "
          "%d stop the coordinator if it reads them as messages in rounds 0 and 1 and at Confirm" % (a[0], a[2], b[4]), a[0] == a[1] == a[2] + a[3] and b[4] > 0)
    check("an honest place drops the set-up inside a padded load: before Verdict the load ends with no key, and after it the others take the true key",
          [leaves("join", True), leaves("verdict", False), leaves("verdict", True)] == [{None}, {None}, {"true"}])


def moved(net, N, f, C, C2, **k):
    A = born(net, N, f, C)
    B = Com(net, 1, N, f, C2)
    return A, B, reshare(A, B, A.kid, **k)[0]


def foreign(net, N, f, C):
    """New points under the mask of the old seeds, on machines that sit in both committees."""
    A, B, R = moved(net, N, f, C, set(sorted(set(range(1, N + 1)) - C)[:f]))
    for j in B.good:
        bare(B.p[j], R, A.su, A.p[j])
    return falls(A, B)


def late(net, N, f, C, how):
    """One honest machine is read after its old place is erased."""
    A, B, R = moved(net, N, f, C, C, absent={128 + min(set(range(1, N + 1)) - C)})
    turn(A, B)
    D = Com(net, 2, N, f, C)
    falls(A, B)
    reshare(B, D, R)
    turn(B, D)
    (A if how == "seeds" else B).p[B.good[0]].read()
    return net.fixes() > 0


def lost(net, N, f, C):
    K = born(net, N, f, C)
    for j in K.good:
        K.p[j].drop(K.su)
    return sum(K.kid in K.p[j].rows for j in K.good) <= f


def dropped(net, N, f, C):
    """An honest place drops the set-up inside a padded load, after Verdict or before the reply. Gives True if it still signs or answers."""
    for early in (False, True):
        K, S = born(net, N, f, C), net.S
        req, h = order(K, K.kid, K.su, K.all), K.p[K.good[0]]
        rid, terms = H("name", req), {j: join(K.p[j], req) for j in K.all}
        D = {y: sum(t[y] for t in terms.values()) % R.m for y, R in S.ring.items()}
        if early:
            h.drop(K.su)
            return verdict(h, rid, D) is not None
        said = {j: verdict(K.p[j], rid, D) for j in K.all}
        h.drop(K.su)
        if passes(h, rid, {c.name: sum(said[j][h.j][c.name] for j in K.all if j != h.j) % c.R.m for c in S.checks}):
            return True


def untrue(net, N, f, C, how):
    """A false point is stored, after a false row, cell, sheet or offset."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    h = B.good[0]
    for c in C:
        A.p[c].lie, B.p[c].lie = {"deal": {128 + h}} if how == "deal" else {"top bit": {128 + h}} if how == "top bit" else {"confirm": True} if how in ("offset", "again") else {}, {"sheet": True} if how == "sheet" else {"cell": True} if c == min(C) else {}
    r = Rows("rows", B, [j for j in B.all if j != h or how not in ("cell", "sheet")], A, A.all, A.kid, 0)
    r.skips = True
    R = r.ahead() and r.after([128 + j for j in B.all if j != h or how in ("deal", "top bit")])
    if R and how in ("cell", "sheet"):
        repair(B.p[h], sorted(C) + B.good[1:2])
    if R and how in ("offset", "again"):
        R2 = r.store([128 + h], bump(net.S, r.D), [(c, r.said[c]) for c in C] * (N if how == "again" else 1))
        return bool(R2)
    return bool(R) and R in B.p[h].rows and not true(B, R, net.key)


def early(net, N, f, C, how, runs=1):
    """The masks of a resharing open, and a share of the offset leaves."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    r = Rows("rows", B, B.all, A, A.all, A.kid, 0)
    if how == "after":
        r.ahead(), r.hear(7, "commit", r.sets[0]), r.each(offset, r.sets[0])
        [p.disclose(r.key(n)) for n, p in r.who.items()]
        return falls(A, B, whole=True)
    if how == "soon":
        left = r.greet()
        r.task((tuple(n for n in left if n < 128), tuple(n for n in left if n > 128)))
        r.deal(), r.bind(), r.each(offset, r.sets[0])
        [p.disclose(r.key(n)) for n, p in r.who.items()]
        return falls(A, B, whole=True)
    for i in A.good[:runs]:      # one honest place passes the commit point, and the others open the run
        r.ahead(to=[n for n, p in r.who.items() if n == i or p.corrupt])
        [p.disclose(r.key(n)) for n, p in r.who.items() if n != i and not p.corrupt]
        hear(A.p[i], r.key(i), 7, "commit", {i: None} if how == "one" else dict.fromkeys(r.who), {n: m[1].get(i) for n, m in r.last.items() if m}, None)
        offset(A.p[i], r.key(i))
        r = Rows("rows", B, B.all, A, A.all, A.kid, 0)
    return falls(A, B, whole=runs > 1)


def replaced(net, N, f, C, how):
    """The coordinator names a false own entry, or hands a list anew."""
    A, B = born(net, N, f, C), Com(net, 1, N, f, C)
    old = sorted(list(C) + A.good[:f + 1]) if how == "own" else A.all
    r = Rows("rows", B, B.all, A, old, A.kid, 0)
    S = r.S
    r.ahead()
    if how == "hashes":
        r.bound = {n: ({} if n > 128 else h) for n, h in r.bound.items()}
        R = r.after()
        return bool(R) and all(R in B.p[j].rows and B.p[j].rows[R]["sheet"]["hashes"] == {n: {} for n in r.sets[1]} for j in B.good)
    r.hear(7, "commit", old)
    got = r.echoed("offset", r.each(offset, old))
    if how == "offset":
        r.hear(8, "offset", old)
        lists = dict.fromkeys(old, {i: bump(S, m[0]) for i, m in got.items()})
    else:
        D, lists = bump(S, S.read({i: m[0] for i, m in got.items()}, 0)), {}
        for h in old:
            base = {0: D, **{l: got[l][0] for l in (A.good[:f] if h in C else [l for l in old if l != h and l not in C])}}
            lists[h] = {l: S.read(base, l) for l in old}
        tags = {h: {l: A.p[l].tag(A.p[l].runs[r.key(l)], h, "offset", lists[h][l]) if l in C else got[l][1].get(h) for l in old if l != h} for h in old}
        [hear(A.p[h], r.key(h), 8, "offset", lists[h], tags[h], lists[h][h]) for h in old]
    r.D, r.said = S.read(lists[old[0]], 0), {h: confirm(A.p[h], r.key(h), lists[h]) for h in old}
    R = r.store(r.sets[1])
    return bool(R) and all(R in B.p[j].rows for j in B.good) and not true(B, R, net.key)


def disputed(net, N, f, C):
    """A dispute before round 1, and then a task that holds the disputer."""
    K, c = Com(net, 0, N, f, C), min(C)
    r, h = Setup("whole", K, K.all), K.good[0]
    r.zero = {n: p.zero(r.inv, n) for n, p in r.who.items()}
    K.p[h].coins(r.key(h), c, K.p[c].signer(H("dispute", r.inv, r.zero[h]["nc"], r.zero[h]["leaves"][c], c)))
    r.each(lambda p, k: p.one(k, r.zero), r.zero)
    return r.task((K.all,))[h]


def seedless(net, N, f, C):
    """A padded load on a set-up of the kind pairs, in a large group."""
    K = born(net, N, f, C, large=True)
    load_padded(K, K.kid, setup(K, "pairs")[0], K.all)
    return falls(K)


def repeated(net, N, f, C):
    """Padded loads on the Fano plane whose lists of preparers name one honest place once and one cheater six times."""
    K = born(net, N, f, C, cover=FANO)
    su = setup(K, "cover", K.all)[0]
    [join(K.p[h], order(K, K.kid, su, (h,) + (min(C),) * 6)) for h in K.good]
    return falls(K)


def unlisted(net, N, f, C):
    """Padded loads on the lines of a plane among nine, in which an honest place that is no preparer has a salt in the request and sends a term."""
    K = born(net, N, f, C, cover=LINES)
    su = setup(K, "cover", K.all)[0]
    for h in K.good:
        req = order(K, K.kid, su, sorted(C) + [j for j in K.good if j != h][:5], K.all)
        sent = [join(p, req) for p in K.p.values()]
        assert not net.drop or all(t is not None for t in sent)
    return falls(K)


def labels(net, N, f, C):
    """Two sharings, three set-ups of which one opens, and all loads."""
    A, B, R = moved(net, N, f, C, C)
    R2 = reshare(A, B, A.kid, ticket=1)[0]
    r = upto(B)
    [B.p[j].disclose(r.key(j)) for j in B.all]
    for su in (setup(B)[0], setup(B)[0]):
        load(B, R, su), load(B, R2, su), load_padded(B, R, su, B.all)
    return falls(A, B) or not shut(B)


def bent(net, N, f, C, how):
    """The coordinator changes or cuts one part. Gives True if a record with unequal keys stands."""
    K = born(net, N, f, C)
    r = Setup("whole", K, K.all)
    r.task((tuple(r.greet()),)), r.send()
    g, x = next((g, x) for g in K.good for x in K.good if x in r.parts[g])
    b, t = r.parts[g][x]
    r.parts[g][x] = (b[:-32] if how == "cut" else bytes([b[0] ^ 1]) + b[1:], t)
    if not r.sift(r.roots()):
        return False
    sigs = accept(r, K.all)
    return any([r.admit(j, sigs) for j in K.good]) and not shut(K)


def small(net, N, f, C):
    """A whole set-up on f honest places and the cheaters. Gives True if a seed of an admitted set-up has no honest holder and no load ends."""
    K = born(net, N, f, C, tweak=lambda y, L: flat(y, L, range(1, N + 1)))
    L = tuple(sorted(K.good[:f] + list(C)))
    su = setup(K, "whole", L)[0]
    return bool(su) and any(all(j in U for j in K.good[:f]) for U in K.p[L[0]].sets[su]["y"]["fam"]) and not (load(K, K.kid, su) or load_padded(K, K.kid, su, L))


def controls(check, more, none):
    print("\n4. Moves that fail under all rules and work with one rule dropped, or with two or three together")
    sets = lambda N, f: [set(c) for c in combinations(range(1, N + 1), f)]
    pairs = lambda N, f, how, k=2: [lambda n, C=C, t=t: opened(n, N, f, C, t, how) for C in sets(N, f)[:2] for t in combinations(sorted(set(range(1, N + 1)) - C), k)]
    both = lambda g, *a: [lambda n, N=N, f=f, C=C: g(n, N, f, C, *a) for N, f in ((4, 1), (7, 2)) for C in sets(N, f)[1::9]]
    seven = lambda g, *a: [lambda n, C=C: g(n, 7, 2, C, *a) for C in sets(7, 2)[::4]]
    five = (1, 2, 3, 4, 5)
    table = (("lock, erase run", "no disclosure after Accept, the run is erased at Accept: the key shows", pairs(4, 1, "after") + pairs(7, 2, "after"), {}), ("stop after disclosure, erase at disclosure", "no Accept after a disclosure, the run is erased at the disclosure: the key shows", pairs(4, 1, "before") + pairs(7, 2, "before"), {}),
             ("all sign", "signatures of all members (2f + 1 in their place): the key shows", pairs(7, 2, "rest"), {}), ("form su", "a reader forms su from the task: the key shows", pairs(7, 2, "task"), {}),
             ("admit first", "no seed is read before Admit: the key shows", pairs(4, 1, "rest") + pairs(7, 2, "rest"), {}),
             ("own entries", "own entries stand: unequal seeds under a record", both(unequal, False), {}), ("one entry", "one entry for a pair: the same", both(unequal, True), {}),
             ("top", "a top orders the lines outside it: on a profile whose rule breaks this, the key shows", both(forest, "top"), {}), ("parent", "a parent contains its child: the same", both(forest, "parent"), {}),
             ("covers", "each set of f lies in a member: the same", both(forest, "covers"), {}), ("size", "the size of L: a seed has no honest holder, and no load ends", seven(small), {}),
             ("bare whole", "the bare load on whole set-ups only; on the Fano plane the key shows", seven(loaded, "cover", tuple(range(1, 8)), "bare"), {}),
             ("bare whole", "the same on eight of nine lines of a plane", [lambda n, C=C: loaded(n, 9, 2, C, "cover", tuple(range(1, 9)), "bare") for C in sets(9, 2)[::9]], {}),
             ("bare whole", "the same on all pairs of five among seven, once all seeds but one show", [lambda n, C=C: loaded(n, 7, 2, C, "own", five, "bare", True) for C in sets(7, 2) if max(C) > 5 and min(C) < 6], {}),
             ("pair pads", "pads from pair keys; with keys from seeds the key shows on the Fano plane", seven(loaded, "cover", tuple(range(1, 8)), "padded"), {}),
             ("own point", "the own point: a false shift is taken", both(shifted, "point"), dict(real=True)), ("bare signers", "2f + 1 signers: the same", both(shifted, "point"), dict(real=True)),
             ("verdict", "Verdict: the same", both(shifted, "verdict"), dict(real=True)), ("padded signers", "f + 1 signers: the same", both(shifted, "force"), dict(real=True)),
             ("preparers", "2d + 1 preparers: among 2d a false shift passes Verdict", seven(few), dict(real=True)),
             ("own committee", "sharing and set-up of one committee: the key shows", both(foreign), {}), ("erase seeds", "old seeds go: one late read gives the key", both(late, "seeds"), dict(size=2500)),
             ("erase keys", "old ML-KEM keys go: one late read opens a repair, and the key", both(late, "keys"), dict(size=2500)), ("drop keeps points", "a drop keeps the first points: the key is lost", both(lost), {}),
             ("drop ends loads", "a drop ends the loads on its set-up: a place signs for a key on a set-up that it has dropped", both(dropped), dict(real=True)),
             ("narrow", "a check ring of the own modulus: a false top bit is stored", both(untrue, "top bit"), dict(real=True)), ("row test", "the row test: a false point is stored", both(untrue, "deal"), dict(real=True)),
             ("cell test", "the test of a cell: the same", both(untrue, "cell"), dict(real=True)),
             ("sheet name", "a sheet hashes to its name: the same", both(untrue, "sheet"), dict(real=True)), ("confirmations", "2f + 1 confirmations (f in their place): a false offset is stored", both(untrue, "offset"), dict(real=True)),
             ("lock rows, erase halves", "no disclosure after the commit point, halves are erased there: the key shows", both(early, "after"), dict(vals=2)), ("auth commit", "all tags before the share is read: a sum on the key shows", both(early, "before"), dict(vals=2)),
             ("step offset", "no share of the offset before its round: the key shows", both(early, "soon"), dict(vals=2)),
             ("senders", "a list holds all senders of its round: a sum on the key shows", both(early, "one"), dict(vals=2)),
             ("own entry", "the own entry from memory: a false offset is stored", both(replaced, "own"), dict(real=True)),
             ("heard lists", "the offset from the list that passed: the same", both(replaced, "offset"), dict(real=True)),
             ("heard lists", "the cell hashes from the list that passed: false hashes are stored", both(replaced, "hashes"), dict(real=True)),
             ("shown coins", "no task with a place that saw the coins: it is taken", both(disputed), {}),
             ("load on seeds", "no padded load on the kind pairs: the key shows", both(seedless), {}),
             ("once in M", "a preparer stands once in its list: the key shows on the Fano plane", seven(repeated), {}))
    for rule, text, plays, k in table + more(both, seven):
        rules = rule.split(", ")
        won = lambda d: sum(bool(p(world(i, d, **k, **(dict(narrow=bool(d)) if rule == "narrow" else {})))) for i, p in enumerate(plays))
        with_, without, part = won(()), won(rules), sum(won(d) for d in combinations(rules, len(rules) - 1) if d)
        check("%s: %d of %d, and %d under the rule" % (text, without, len(plays), with_) + "s, %d with any one of the %d kept" % (part, len(rules)) * (len(rules) > 1), without > 0 and with_ == part == 0)
    for rule, text, plays, k in (("rid", "rid in the labels of a set-up", both(labels), dict(size=3500)), ("label R", "R in the label of the mask", both(labels), dict(size=3500)), ("label su", "su in this label", both(labels), dict(size=3500)),
                                 ("tags", "tags on parts", both(bent, "flip"), {}), ("length, tags", "the length of a part, with the tags", both(bent, "cut"), {}),
                                 ("itself, one salt", "the own place among the preparers, with one salt for each, on a plane among nine", [lambda n, C=C: unlisted(n, 9, 2, C) for C in sets(9, 2)[::7]], dict(size=2500)),
                                 ("bare whole", "the bare load on all pairs of five among seven, on the view of the cheaters", [lambda n, C=C: loaded(n, 7, 2, C, "own", five, "bare") for C in sets(7, 2)], {})) + none(both, seven):
        n = sum(bool(p(world(i, rule.split(", "), **k))) for i, p in enumerate(plays))
        check("no play found without %s: %d of %d" % (text, n, len(plays)), n == 0)
    wins = [{sum(bool(opened(world(1, ["admit first"]), N, f, C, t, "rest")) for t in combinations(sorted(set(range(1, N + 1)) - C), 2)) for C in sets(N, f)} for N, f in ((4, 1), (7, 2))]
    check("the coordinator picks the two places that open: with seeds read before Admit, %s of three pairs among four and %s of ten among seven give the key, for each set of cheaters" % tuple(map(min, wins)), wins == [{2}, {4}])
    one, two = ([bool(p(world(i))) for i, p in enumerate(pairs(4, 1, "copy", k) + pairs(7, 2, "copy", k))] for k in (1, 2))
    check("copies in a set-up, under all rules: one copy opens while its twin accepts, %d of %d give the key; two copies, %d of %d" % (sum(one), len(one), sum(two), len(two)), not any(one) and any(two))
    got = [cloned(world(i, size=2500), world(i, real=True), N, f, C) for i, (N, f) in enumerate(((4, 1), (7, 2))) for C in sets(N, f)[1::9]]
    check("one copy in loads, under all rules: it repeats its bytes in the bare load and in round 1 of the padded load in %d of %d plays, the key shows in %d, also where it joins another name on its salt, "
          "and after a false sum toward its twin it tests another sum in %d" % (sum(x[0] for x in got), len(got), sum(x[1] for x in got), sum(x[2] for x in got)), got == [(True, False, True)] * len(got))
    granted = [loaded(world(i), N, 2, C, kind, L, "padded", True) for i, (N, kind, L) in enumerate(((7, "cover", tuple(range(1, 8))), (9, "cover", tuple(range(1, 9))), (7, "own", five))) for C in sets(N, 2)[::3]]
    check("padded loads on own set-ups hide the key also when all seeds but one show: %d of %d give it" % (sum(granted), len(granted)), not any(granted))


def upto(K, kind="whole", L=None):
    """A set-up under a lying coordinator, up to the entries."""
    r = Setup(kind, K, L or K.all)
    ok = all(r.task((tuple(r.greet()),)).values()) and r.sift(r.send()) and r.sift(r.roots())
    return r if ok else None


def accept(r, who, lst=None):
    got = {j: r.who[j].accept(r.key(j), lst or r.listed()) for j in who}
    r.su = H("setup", r.rid, lst or r.listed())
    return {j: x[1] for j, x in got.items() if x}


def show(K, su, R=None):
    for j in K.all:
        bare(K.p[j], R or K.kid, su)


def twin(p):
    g = Place.__new__(Place)
    g.__dict__.update(p.__dict__, runs={k: dict(v) for k, v in p.runs.items()}, sets=dict(p.sets), admitted=dict(p.admitted))
    return g


def cloned(net, real, N, f, C):
    """One honest place is copied in a bare load, after its salt and after Verdict. Gives whether the copies repeat bytes, whether the key shows, and whether a copy makes one more test."""
    K = born(net, N, f, C)
    h = K.p[K.good[0]]
    same_ = same(bare(h, K.kid, K.su), bare(twin(h), K.kid, K.su))
    show(K, K.su)
    req = order(K, K.kid, K.su, K.all)
    a, b = twin(h), twin(h)
    terms = {j: join(p, req) for j, p in K.p.items()}
    same_ &= same(terms[h.j], join(a, req))
    other = dict(req, salts=order(K, K.kid, K.su, K.all, [j for j in K.all if j != h.j])["salts"] | {h.j: req["salts"][h.j]})
    assert all(join(b if p is h else p, other) is not None for p in K.p.values())
    shows, K, S = falls(K), born(real, N, f, C), real.S
    req, h = order(K, K.kid, K.su, K.all), K.p[K.good[0]]
    rid, terms = H("name", req), {j: join(p, req) for j, p in K.p.items()}
    said = {j: verdict(p, rid, {y: sum(t[y] for t in terms.values()) % R.m for y, R in S.ring.items()}) for j, p in K.p.items()}
    total, a = {c.name: sum(said[j][h.j][c.name] for j in K.all if j != h.j) % c.R.m for c in S.checks}, twin(h)
    return bool(same_), shows, not passes(h, rid, {x: (v + 1) % S.chk()[x].m for x, v in total.items()}) and bool(passes(a, rid, total))


def opened(net, N, f, C, two, how):
    """Two honest places open a run, in one of five orders."""
    K = born(net, N, f, C)
    r = upto(K)
    rest = [j for j in K.all if j not in two]
    if how == "after":
        sigs = accept(r, K.all)
        [r.admit(j, sigs) for j in K.all], [K.p[j].disclose(r.key(j)) for j in two]
    else:
        [(twin(K.p[j]) if how == "copy" else K.p[j]).disclose(r.key(j)) for j in two]
        sigs = accept(r, K.all if how in ("before", "copy") else rest)
        [r.admit(j, sigs, tuple(rest) if how == "task" else None) for j in K.all]
    show(K, r.su)
    return falls(K)


def unequal(net, N, f, C, two):
    """A giver hands one place a false key. The list takes the entries of the others, or both."""
    K = born(net, N, f, C)
    c = min(C)
    for x in K.good:
        K.p[c].lie = {"part": {x}}
        r = upto(K)
        lst = {(a, b): e for a in K.all for b, e in r.entries[a].items()} if two else {(a, b): r.entries[b if a == x else a][a if a == x else b] for a, b in combinations(K.all, 2)}
        sigs = accept(r, K.all, lst)
        [r.admit(j, sigs, lst=lst) for j in K.all]
    return not shut(K)


def flat(y, L, K): return dict(y, par={}, top={U: [j for j in K if j not in U] for U in y["fam"]})


def forest(net, N, f, C, how):
    """The rule of the profile gives a forest or a family that suits the cheaters."""
    U, every = tuple(sorted(C)), range(1, N + 1)

    def tweak(y, L):
        y = flat(dict(y, fam=[W for W in y["fam"] if W != U or how != "covers"]), L, every)
        if how == "top":
            y["top"][U] = [U[0]] + y["top"][U]
        if how == "parent":
            del y["top"][U]
            y["par"][U] = next(W for W in y["fam"] if not set(W) & C)
        return y
    K = born(net, N, f, C, tweak=tweak)
    su = setup(K, "own" if how == "covers" else "whole")[0]
    if su:
        load_padded(K, K.kid, su, K.all)
    return falls(K)


def loaded(net, N, f, C, kind, L, how, grant=False):
    """A load on an own set-up. grant: the seeds of all members but one show, as in cuts."""
    K = born(net, N, f, C, cover=FANO if N == 7 else LINES)
    su = setup(K, kind, L)[0]
    show(K, su) if how == "bare" else load_padded(K, K.kid, su, L)
    if grant:
        keys = {U: k for j in L for U, k in K.p[j].sets[su]["keys"].items()}
        over = [U for U in keys if C & set(L) <= set(U)]
        net.tell(*(k for U, k in keys.items() if U != over[-1]))
    return falls(K)


def shifted(net, N, f, C, how):
    """A false shift. Gives True if an honest place takes it."""
    K, S = born(net, N, f, C), net.S
    su = setup(K)[0]
    if how in ("verdict", "force"):
        return bool(load_padded(K, K.kid, su, K.all, change=True, force=how == "force"))
    O = {j: bare(K.p[j], K.kid, su) for j in K.all}
    pts = {0: bump(S, S.read(O, 0)), **{j: O[j] for j in K.good[:f]}}
    D, o = pts[0], O if how == "long" else {j: S.read(pts, j) for j in range(1, f + 1)}
    cert = [(j, t) for j in (C if how == "again" else K.all) for t in [vouch(K.p[j], K.kid, su, D, o)] if t] * (N if how == "again" else 1)
    return any(adopt(K.p[j], K.kid, su, D, o, cert) for j in K.good)


def few(net, N, f, C):
    """2f preparers: the cheaters know all of S less the mask, and pick the shift on which the hidden part of the verdict vanishes."""
    K, S = born(net, N, f, C), net.S
    su, U = setup(K)[0], tuple(sorted(C))
    for hs in combinations(K.good, f):
        M = tuple(sorted(hs + U))
        req = order(K, K.kid, su, M)
        rid, terms = H("name", req), {j: join(K.p[j], req) for j in M}
        if any(t is None for t in terms.values()):
            return False
        W = {0: {y: sum(t[y] for t in terms.values()) % R.m for y, R in S.ring.items()}, **{c: K.p[c].runs[rid]["W"] for c in U}}
        a = {y: {h: R.mul(R.weight(tuple(u for u in M if u != h), 0, h), R.weight(U, h, 0)) for h in hs} for y, R in S.ring.items()}
        tot = {y: tuple(sum(c) % R.m for c in zip(*a[y].values())) for y, R in S.ring.items()}
        if any(R.w > 1 and not any(c & 1 for c in tot[y]) for y, R in S.ring.items()):
            continue
        D = {y: R.times(sum(R.times(S.read(W, h)[y], a[y][h]) for h in hs) % R.m, R.inv(tot[y])) for y, R in S.ring.items()}
        said, v, cert = {j: verdict(K.p[j], rid, D) for j in M}, hs[0], {c: K.p[c].sign("loaded", H("keyname", "padded", H("chain", rid, D))) for c in U}
        keys, G = {T: k for c in U for T, k in K.p[c].sets[su]["keys"].items()}, S.powers({c.name: c.R.draw(c.e, H("chain", rid, D), c.name) for c in S.checks})
        total = {}
        for c in S.checks:      # the known part of the honest terms, and the pads toward cheaters
            R, t = c.R, sum(said[h][v][c.name] for h in hs if h != v)
            for h in hs:
                b = sum(R.times(R.draw(c.e, k, "blind", rid, v, c.name), R.weight(T, h, 0)) for T, k in keys.items() if h not in T) % R.m
                t = t - R.times(c.mul(b, S.comb(G, S.add(S.read(W, h), D, -1), False)[c.name]), R.weight(tuple(u for u in M if u != h), 0, h))
                t = t - sum((1 if h < l else -1) * R.draw(c.e, K.p[l].sets[su]["pair"][h], ("verdict", H("chain", rid, D), v), c.name) for l in U)
            total[c.name] = t % R.m
        cert[v] = passes(K.p[v], rid, total)
        return bool(cert[v] and not same(D, W[0]) and take(K.p[v], req, D, cert))
