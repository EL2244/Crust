"""What falls without each of rules 1 to 5 of a stateless MPC (security/randomness-stateless.md, "What a stateless MPC needs").

Run:  python3 randomness-stateless-dropped-rules.py   (about two minutes on four cores)

The parties of _stateless_rules.py run small circuits modulo q. There are three with one corrupt, which coordinates, unless a line names other numbers. Coins lie in a field of degree e, which is 1 unless a line names it.
An event drops the rules that its line names, or takes a form of the check that a rule bars. Honest runs and the search among coins keep all rules. A control is the move under the rule, or with the change that its line names.
Each line gives its count of keys, and the tests by which honest parties refused. Counts of views, proofs and requests are those of the move played, and need not be least.
"The key" means that a false value passed each check, so that the nonce met a second challenge, and that the two responses gave the true key.
"""
from multiprocessing import Pool
from statistics import mean, median

from _stateless_rules import *

RUNS, bad = 20, []


def line(kind, text, play, gain, runs=RUNS, **world):
    won, why = 0, set()
    for seed in range(runs):
        n = World(seed, **{"circuit": Bits()} | world)
        won += bool(play(n))
        why |= {r for j, _, r in n.refused if j in n.good}
    print("%-7s | %s | %s in %d of %d%s" % (kind, text, gain, won, runs, " (refused: %s)" % ", ".join(sorted(why)) if why else ""), flush=True)
    bad.extend([text] * (won != (runs if kind == "event" else 0)))


def both(text, play, gain, rule, **world):
    line("event", text[0], play, gain, drop=rule.split(", "), **world)
    line("control", text[1], play, gain, **world)


def wins(n, r, s): return key_from(r.end(), s.end()) == n.key()


# Rule 1.
def one_mask(n):
    """The product u v is asked on the true reply and on one with v + 5 in place of v. The difference is 5 u."""
    r, s = Run(n), Run(n)
    r.to(2), s.to(2, {1: {0: 5}})
    return (s.o(2)[0] - r.o(2)[0]) * inv(5) % K.p == n.true(0, [], lambda st, x: st["a"][2])


def one_mask_early(n):
    """The same on bits: a false square moves bit 0 by a multiple of its sign, and the product with the scale shows the scale up to this sign."""
    r = Run(n)
    r.to(2)
    s, g = r.fork(0), r.o(1)[0]
    s.to(2, {1: {0: g * inv(9) - g}})
    u = root(g, K.p) * inv(root(s.o(1)[0], K.p))
    seen, scale = 2 * (s.o(2)[0] - r.o(2)[0]) * inv(u - 1) % K.p, n.true(0, [], lambda st, x: st["a"][4])
    return seen in (scale, -scale % K.p)


def eq(coins, M):
    """The weight of each factor in the second end, before the last mix."""
    n = len(coins)
    out = []
    for s in range(M):
        w = K.of(1)
        for k, r in enumerate(coins):
            w = w * (r if s >> (n - 1 - k) & 1 else 1 - r)
        out.append(w)
    return out


def inputs_from(rows, M):
    """Each row gives the weights of M inputs, the weight of one unknown value of K, and their sum. The inputs, if the rows fix them."""
    A, y = [], []
    for w, b, v in rows:
        cols = list(w) + [b * K([int(i == k) for i in range(K.e)]) for k in range(K.e)]
        A, y = A + [[c[i] for c in cols] for i in range(K.e)], y + list(v)
    x, kernel = solve(A, y) if A else (None, None)
    return x[:M] if x and not any(any(v[:M]) for v in kernel) else None


def ends_seen(n, how, asks):
    """Proofs under several sets of coins, with the ends that an honest party and the cheater give on them. how says what moves the coins.
    Gives, for each set, the state of the cheater, the proofs, and a function for an end of a prover at a point."""
    c, (h, j), out = n.C[0], n.good, []
    for k in range(asks):
        r = Run(n)
        r.to(1, {1: {0: k if how == "view" else 0}})
        pr, x, st, to = r.proofs(), n.P[c], r.state(), h if how == "own" else j
        if how == "prover":
            proof = x.prove(st, None, k)
            pr[c] = dict(v=proof, tags=x.tags("prove", st["V"], (None, proof)))
        if how in ("tag", "own"):
            pr[h] = dict(pr[h], v=(pr[h]["v"][0], [v + k for v in pr[h]["v"][1]]))
        a, b = r.ends(to, pr), r.ends(c, pr)

        def end(who, e, z=0, st=st, pr=pr, a=a, b=b, to=to):
            """The blind of an honest prover comes from one seed, which the cheater holds, so it comes off."""
            blind = x.wide("blind", st["V"], None, who, *pr[who]["v"], e, van=who) * (inv(weights((0, who), c, K.p)[0]) * weights((0, who), z, K.p)[0]) if who != c else 0
            return at({to: a["v"][who - 1][e], c: b["v"][who - 1][e]}, z) - blind
        out += [(st, {i: o["v"] for i, o in pr.items()}, end)] * bool(a)
    return out


def mixed(n, st, who, proof, e):
    """The weights of the factors and of the last mask in end number e."""
    coins, g = n.P[n.C[0]].coins(st, None, who, *proof), n.P[n.C[0]].weight(st, None)
    return [w * coins[-1] * (1 if e else -g ** k) for k, w in enumerate(eq(coins[:-1], n.circuit.M), 1)], 1 - coins[-1]


def published(X, Y, a, b, coins):
    """The values that a prover masks and publishes, on given factors, last masks and coins."""
    out = []
    for k, r in enumerate(coins):
        X, Y = ([a, X[0]], [b, Y[0]]) if k == len(coins) - 1 else (X, Y)
        out += [dot(X[:len(X) // 2], Y[:len(Y) // 2]), dot(fold(X, 2), fold(Y, 2))]
        X, Y = fold(X, r), fold(Y, r)
    return out


def on_lines(n, seen, provers, z):
    """The first two ends at z leave each set of factors on a line. Gives the point of each line at a parameter, or None."""
    lines = []
    for e in (0, 1):
        rows = [([v[0] for v in w] + [b[0] * (i == who) for i in provers], end(who, e, z)[0]) for st, pr, end in seen for who in provers for w, b in [mixed(n, st, who, pr[who], e)]]
        lines.append(solve(*zip(*rows)))
    if all(x and len(kernel) == 1 for x, kernel in lines):
        return [lambda t, x=x, d=kernel[0]: [(a + t * b) % K.p for a, b in zip(x, d)] for x, kernel in lines]


def bilinear(f): return [(a, b - a, c - a, d - b - c + a) for a, b, c, d in zip(f(0, 0), f(1, 0), f(0, 1), f(1, 1))]
def inputs(n, *which): return [n.true(0, [], lambda st, x, s=s: st["a"][s]) for s in which]


def two_views(n):
    """The ends of both honest provers, and the values that one of them publishes under the same masks on both views."""
    seen, (h, j), c = ends_seen(n, "view", 2), n.good, n.C[0]
    x, st = n.P[c], seen[0][0]
    if not (lines := on_lines(n, seen, (h, j), 0)):
        return False
    mine, there = x.folded(st, None, h)[4], lambda v, own: K.of(at({0: v, c: own}, h))

    def gaps(t, u):
        X, Y = lines[0](t), lines[1](u)
        masks = [[v - w for v, w in zip(published([-x.weight(s, None) ** (k + 1) * there(X[k], st["a"][k]) for k in range(3)] + [K.of(0)], [there(Y[k], st["a"][3 + k]) for k in range(3)] + [K.of(0)],
                                                  there(X[3], mine[-2][0]), there(Y[3], mine[-1][0]), x.coins(s, None, h, *pr[h])), pr[h][1])] for s, pr, _ in seen]
        return [(a - b)[0] for a, b in zip(*masks)]
    rows = bilinear(gaps)
    s, kernel = solve([r[1:] for r in rows], [-r[0] for r in rows])
    return bool(s) and not kernel and lines[0](s[0])[:3] + lines[1](s[1])[:3] == inputs(n, *range(6))


def three_proofs(how):
    """The third end gives two more equations, which leave two candidates."""
    def play(n):
        seen, h, c = ends_seen(n, how, 3), n.good[0], n.C[0]
        if len(seen) < 3 or not (lines := on_lines(n, seen, (h,), h)):
            return False
        (st, first, _), x = seen[0], n.P[c]

        def gaps(t, u):
            X, Y = lines[0](t), lines[1](u)
            A, B = [-x.weight(st, None) ** (k + 1) * X[k] for k in range(3)] + [K.of(0)], [K.of(v) for v in Y[:3] + [0]]
            masks, out = [v - w for v, w in zip(published(A, B, K.of(X[3]), K.of(Y[3]), x.coins(st, None, h, *first[h])), first[h][1])], []
            for _, pr, end in seen[1:]:
                S, P = dot(A, B), pr[h][1]
                for k, r in enumerate(x.coins(st, None, h, *pr[h])):
                    S = quad(masks[2 * k] + P[2 * k], S if k == 2 else S - masks[2 * k] - P[2 * k], masks[2 * k + 1] + P[2 * k + 1], r)
                out.append((S - end(h, 2, h))[0])
            return out
        (a1, b1, c1, d1), (a2, b2, c2, d2) = bilinear(gaps)
        u2, u1, u0 = c2 * d1 - d2 * c1, a2 * d1 + c2 * b1 - b2 * c1 - d2 * a1, a2 * b1 - b2 * a1
        s = root((u1 * u1 - 4 * u2 * u0) % K.p, K.p)
        return bool(s) and inputs(n, 3, 4, 5) in [[at({h: v, c: st["a"][3 + k]}, 0) for k, v in enumerate(lines[1]((e * s - u1) * inv(2 * u2))[:3])] for e in (1, -1)]
    return play


def joint_seen(n, asks):
    """The second value that the joint check opens, after false last sums."""
    r, rows = Run(n), []
    r.to(1)
    sums = r.through(r.all("fold", who=n.good) and r.all("fold"))
    for k in range(asks if sums else 0):
        told = sums[:-1] + [sums[-1] + k]
        w = basis(range(n.circuit.M + 1), coin("last", r.state()["V"], told))
        rows.append((w[1:], w[0], at(column({j: o["v"] for j, o in r.all("last", told, who=n.all[-2:]).items()}, 1), 0)))
    return rows


def shown(how, asks):
    """The second factors, from the second end of one prover alone."""
    def play(n):
        who = n.C[0] if how == "prover" else n.good[0]
        rows = joint_seen(n, asks) if how == "joint" else [(*mixed(n, st, who, pr[who], 1), end(who, 1)) for st, pr, end in ends_seen(n, how, asks)]
        return inputs_from(rows, n.circuit.M) == inputs(n, *range(n.circuit.M, 2 * n.circuit.M))
    return play


def least(how, M, e, **world): return next(k for k in range(1, 40) if shown(how, k)(World(0, Products(M), e=e, **world)))


# Rule 2.
def sign(n):
    """A false square turns bit 0 into (1 + u e)/2 for its sign e. Only the character of the opened test is read."""
    r = Run(n)
    r.to(1)
    g, seen = r.o(1)[0], lambda u, e: {character((296 + (1 + u * e) * inv(2) + b) * 941781 % K.p) for b in (0, 1)}
    w = next(w for w in range(2, 999) for u in [root(g, K.p) * inv(root(g * inv(w * w) % K.p, K.p))] if len(seen(u, 1)) == len(seen(u, -1)) == 1 and seen(u, 1) != seen(u, -1))
    s = r.fork(0)
    if not s.to(4, {1: {0: g * inv(w * w) - g}}):
        return False
    u = root(g, K.p) * inv(root(s.o(1)[0], K.p))
    return (character(s.o(4)[0]) in seen(u, 1)) == n.true(0, r.back[1], lambda st, x: st["b"][0])


# Rule 3.
def cancelled(n, rewind=True):
    """Two false replies, at values 5 and 7 of check A, whose weighted sum is zero under the coin that the adversary has read."""
    r = Run(n)
    r.to(3 if n.shared and rewind else 2)
    g = n.P[r.c].weight(r.state(), None) if rewind else coin("a guess")      # the shared coin as it opened, or the hash on the true replies
    s = r.fork(1)
    return s.to(2, {2: {0: -(g * g)[0], 2: 1}}) and wins(n, r, s)


def relation(n, alone=False):
    """The product of two bits comes back with an error of 5, and the adversary reads the value at 0 of the points of check A. alone tests that this value is the weighed error."""
    r = Run(n)
    r.to(2, {2: {2: 5}})
    seen, g = at({j: o["v"][0] for j, o in r.proofs().items()}, 0), n.P[r.c].weight(r.state(), None)
    if alone:
        return seen == g ** 7 * 5
    fit = [b for b in (0, 1) if seen == g ** 7 * 5 - g ** 9 * ((b + 5) * (b + 4))]
    return fit == [n.true(0, r.back[1], lambda st, x: st[2][2] - 5)]


def follow(r, j, pts):
    """For party j: tagged points of other honest parties, and points of the cheaters on a polynomial through these, its own point and zero."""
    n, known = r.n, {0: K.of(0)} | dict(list({i: o["v"] for i, o in pts.items()}.items())[:2 * r.n.f])
    made = [(c, v, n.P[c].tag("point", c, j, r.state(c)["V"], ((), v))) for c in n.C for v in [at(known, c)]]
    return dict(points=[(i, o["v"], o["tags"][j]) for i, o in pts.items() if i != j] + made)


def old_points(n):
    """Tagged points of the true view, shown on a false one."""
    r = Run(n)
    r.to(2)
    s, got = r.fork(1), r.listed(r.all("point"))
    s.to(2, {2: {0: 5}})
    return s.put(lambda j: dict(points=got(j))) and wins(n, r, s)


def searched(job):
    """T = 4. Points of each honest party on many false views. For each of them the adversary needs points of the two others that lie on one polynomial with zero and its point on one fixed false view.
    Gives the number of requests for points, and whether the key fell."""
    seed, p, drop = job
    n = World(seed, Bits(), T=4, p=p, drop=drop)
    r, seen, found = Run(n), {j: {} for j in n.good}, {}
    r.to(2)
    view = lambda k: (lambda s: s.put([(v + k * (i == 0)) % p for i, v in enumerate(r.o(2))]) and s)(r.fork(1))
    s, n.calls = view(1), 0
    aim = {j: s.ask(j, "point") for j in n.good}
    for k in range(2, p):
        t = view(k)
        for j in n.good:
            o = seen[j][o_["v"]] = o_ if (o_ := t.ask(j, "point")) else None
            for i in set(n.good) - {j} - set(found):
                m = 6 - i - j
                if (v := at({0: K.of(0), i: aim[i]["v"], j: o["v"]}, m)) in seen[m]:
                    found[i] = {i: aim[i], j: o, m: seen[m][v]}
        if len(found) == 3:
            calls = n.calls
            return calls, bool(s.put(lambda j: follow(s, j, found[j]) if j in found else None) and wins(n, r, s))


def searched_seven(job):
    """T = 7. Four other honest parties give four lists, so about the fourth root of the prime in requests serves, at work near its root. The lists grow by a tenth until each party has its points."""
    seed, p, drop = job
    n = World(seed, Bits(), T=7, f=2, p=p, drop=drop)
    r, seen, found, size = Run(n), {j: [] for j in n.good}, {}, 8
    r.to(2)
    view = lambda k: (lambda s: s.put([(v + k * (i == 0)) % p for i, v in enumerate(r.o(2))]) and s)(r.fork(1))
    s, n.calls = view(1), 0
    aim = {j: s.ask(j, "point") for j in n.good}
    while len(found) < 5:
        size = size * 11 // 10 + 1
        for k in range(len(seen[1]), size):
            [seen[j].append(view(k + 2).ask(j, "point")) for j in n.good]
        for i in set(n.good) - set(found):
            m = [j for j in n.good if j != i]
            w = dict(zip([i] + m[:3], weights((0, i, *m[:3]), m[3], p)[1:]))      # the point of the last party, from zero and four points
            left = {(w[i] * aim[i]["v"][0] + w[m[0]] * a["v"][0] + w[m[1]] * b["v"][0]) % p: (a, b) for a in seen[m[0]] for b in seen[m[1]]}
            hit = next(((left[v], c, d) for c in seen[m[2]] for d in seen[m[3]] if (v := (d["v"][0] - w[m[2]] * c["v"][0]) % p) in left), None)
            found.update({i: {i: aim[i], m[0]: hit[0][0], m[1]: hit[0][1], m[2]: hit[1], m[3]: hit[2]}} if hit else {})
    calls = n.calls
    return calls, bool(s.put(lambda j: follow(s, j, found[j]) if j in found else None) and wins(n, r, s))


# Rule 4.
def few(count, how="count"):
    """Each honest party is shown count points, its own among them. Those of the cheaters follow the polynomial through zero and the honest ones."""
    def play(n):
        r = Run(n)
        r.to(1)
        s = r.fork(1)
        for k in (2, 4):
            if not s.to(k, {2: {0: 5}}):
                return False
            got = s.all("point", who=n.good)
            some = lambda j: {i: got[i] for i in ([j] + [i for i in got if i != j])[:count - n.f]}
            twice = lambda b: dict(points=b["points"] + b["points"][:1] * (how == "distinct"))
            s.put(lambda j: twice(follow(s, j, some(j))) if j in got else None)
        return wins(n, r, s)
    return play


def not_own(n):
    """Five parties. Each honest one is shown four tagged points of others, as they came on the false view, but for the cheater's."""
    r = Run(n)
    r.to(1)
    s = r.fork(1)
    s.to(2, {2: {0: 5}})
    got = s.all("point", who=n.good)
    return s.put(lambda j: follow(s, j, {i: o for i, o in got.items() if i != j}) if j in got else None) and wins(n, r, s)


# Rule 5.
def multiplier(n, rewind=True):
    """z comes back with an error of 5. The check opens -5 r, and a rewind to the round before puts this error into the other product."""
    r = Run(n)
    s = r.fork(0)
    s.to(2, {1: {0: 5}})
    seen = at({j: o["v"] for j, o in list(s.all("difference").items())[:2]}, 0) if rewind else element("a guess")
    t = s.fork(1)
    return t.to(2, {2: {0: -seen}}) and wins(n, r, t)


def no_multiplier(n):
    """The same error under the check of rule 4. The adversary reads what the check opens, rewinds and takes it out of the cheater's point."""
    r = Run(n)
    s = r.fork(0)
    s.to(1, {1: {0: 5}})
    pr, x, st = s.proofs(), n.P[s.c], s.state()
    proof = (pr[s.c]["v"][0] - at({j: o["v"][0] for j, o in pr.items()}, 0) * inv(weights(n.all, 0, K.p)[-1]), pr[s.c]["v"][1])
    s.proofs = lambda W, who: pr | {s.c: dict(v=proof, tags=x.tags("prove", st["V"], (None, proof)))}
    return wins(n, r, s)


# All rules, in a small field.
def ground(job):
    """The adversary hashes sets of four errors whose weighted sum vanishes at three coins, until the coin of the view is one of them. Gives the number of hashes, and whether the key fell."""
    seed, p = job
    n = World(seed, Bits(), p=p)
    r = Run(n)
    r.to(2)
    V, true = r.fork(1).state()["V"], r.o(2)
    for k in range(1, 99 * p):
        scale, a = 1 + k % (p - 1), 2 + 3 * (k // (p - 1))
        errors = [scale * v % p for v in (-a * (a + 1) * (a + 2), 3 * a * a + 6 * a + 2, -3 * a - 3, 1)]
        if a <= coin(G("view", V, [(v + d) % p for v, d in zip(true, errors)]), None)[0] <= a + 2:
            s = r.fork(1)
            return k, bool(s.to(2, {2: dict(enumerate(errors))}) and wins(n, r, s)), {why for j, _, why in n.refused}


if __name__ == "__main__":
    sizes = (16411, 262147, 4194319)
    with Pool(4) as pool:
        search = pool.map_async(searched, [(k, p, ["tag view"]) for p in sizes[::-1] for k in range(9)] + [(k, sizes[0], []) for k in range(9)], 1)
        seven = pool.map_async(searched_seven, [(k, p, ["tag view"]) for p in sizes[::-1] for k in range(9)] + [(k, sizes[0], []) for k in range(9)], 1)
        grind = pool.map_async(ground, [(k, p) for p in (16411, 65539) for k in range(200)], 10)
        for form, T, f in (("proofs", 3, 1), ("points", 4, 1), ("points", 7, 2), ("joint", 3, 1)):
            line("event", "an honest run, T = %d, form %s" % (T, form), lambda n: (lambda a: a and (a[1] - a[0] * n.key()) % K.p == n.true(0, [], lambda st, x: x.rand("nonce", 0)))(Run(n).end()), "y + c s opens", 3, T=T, f=f, form=form)
            line("control", "one false reply and no other move", lambda n: (lambda s: s.to(2, {2: {0: 5}}) and s.end())(Run(n)), "a response", 3, T=T, f=f, form=form)
        three = dict(circuit=Products(3))
        print("Rule 1")
        both(("masks omit the view, v + 5 in place of v", "masks read the view"), one_mask, "the factor u", "mask view", circuit=Chain())
        both(("masks omit the view, a false square", "masks read the view"), one_mask_early, "the scale up to its sign", "mask view")
        both(("pads of a proof omit the view, three products, four views", "pads read the view"), shown("view", 4), "the inputs", "proof mask view", **three)
        both(("pads omit the view, two views, read with all ends and published values", "pads read the view"), two_views, "the inputs", "proof mask view", **three)
        print("Rule 2")
        both(("the test of residuosity opens with no check", "it opens after check A"), sign, "the sign", "check first")
        print("Rule 3")
        both(("a shared coin omits the view, one rewind", "it reads the view"), cancelled, "the key", "coin view", shared=True)
        line("control", "it omits the view, no rewind", lambda n: cancelled(n, False), "the key", drop=["coin view"], shared=True)
        both(("a hashed coin omits the view, read before the reply leaves", "it reads the view"), cancelled, "the key", "coin view")
        line("control", "tags omit the view, T = 4, points of the true view", old_points, "the key", T=4, drop=["tag view"])
        line("control", "the same, T = 5", old_points, "the key", T=5, drop=["tag view"])
        line("event", "the same, T = 5, and the own point does not count", old_points, "the key", T=5, drop=["tag view", "own point"])
        line("control", "tags read the view, T = 5, and the own point does not count", old_points, "the key", T=5, drop=["own point"])
        both(("the check also weighs b(b - 1)", "it weighs returned values alone"), relation, "the bit", "no relation")
        line("event", "it weighs returned values alone", lambda n: relation(n, True), "the value that the error fixes")
        print("Rule 4")
        for f in (1, 2, 3):
            for count in range(2 * f + 1, 3 * f + 2):
                line("event" if count <= 3 * f else "control", "T = %d, no least number of points, %d shown" % (3 * f + 1, count), few(count), "the key", 5, T=3 * f + 1, f=f, drop=["count"])
            line("control", "T = %d, %d points needed, %d shown" % (3 * f + 1, 3 * f + 1, 3 * f), few(3 * f), "the key", 5, T=3 * f + 1, f=f)
        both(("T = 4, a point counts twice", "points are of distinct parties"), few(3, "distinct"), "the key", "distinct", T=4)
        line("control", "T = 5, the own point does not count, four points of others", not_own, "the key", T=5, drop=["own point"])
        for asks in (4, 3):
            line("event" if asks == 4 else "control", "a joint folded check, three products, %d runs of its last step" % asks, shown("joint", asks), "the inputs", form="joint", **three)
        line("control", "the same requests under the check of rule 4", shown("joint", 4), "the inputs", **three)
        for how, rule, text in (("tag", "proof tag", "no tag on a proof"), ("own", "own proof", "no test of the own proof"), ("prover", "blind", "no blind")):
            both(("%s, three products, four proofs" % text, "under the rule"), shown(how, 4), "the inputs", rule, **three)
            if how == "prover":
                line("control", "no blind, three proofs", shown(how, 3), "the inputs", drop=[rule], **three)
            else:
                line("event", "%s, three proofs, read with the third end" % text, three_proofs(how), "two candidates, one of them true,", drop=[rule], **three)
        for how, world in (("view", dict(drop=["proof mask view"])), ("joint", dict(form="joint")), ("tag", dict(drop=["proof tag"])), ("prover", dict(drop=["blind"]))):
            got = {(M, e): least(how, M, e, **world) for M, e in ((3, 1), (8, 1), (8, 2), (16, 4))}
            print("        | %s: requests for M products at degree e, if one value of each answer is read: %s" % (how, ", ".join("%d at M = %d, e = %d" % (v, *k) for k, v in got.items())))
            bad.extend(["scale " + how] * any(v != -(-M // e) + 1 for (M, e), v in got.items()))
        print("        | each count is M/e + 1, rounded up")
        print("Rule 5")
        line("event", "the check opens a value times a secret, one rewind", multiplier, "the key", circuit=Keyed("key"), form="key")
        line("control", "the same with no rewind", lambda n: multiplier(n, False), "the key", circuit=Keyed("key"), form="key")
        line("control", "the check of rule 4, one rewind", no_multiplier, "the key", circuit=Keyed("proofs"))
        found, tries = {4: search.get(), 7: seven.get()}, grind.get()
    for T, k, word, span in ((4, 2, "square", (2, 7)), (7, 4, "fourth", (5, 12))):
        print("Rule 3, tags omit the view, T = %d, coins of degree 1, a search among points of false views" % T)
        for i, p in enumerate(sizes[::-1]):
            part = found[T][9 * i:9 * i + 9]
            calls = median(x[0] for x in part)
            print("event   | a prime of %d bits | the key in %d of 9, after a median of %d requests, %.1f times the %s root of the prime" % (p.bit_length(), sum(x[1] for x in part), calls, calls / p ** (1 / k), word))
            bad.extend([p] * (not all(x[1] for x in part) or not span[0] < calls / p ** (1 / k) < span[1]))
        print("control | tags read the view, a prime of %d bits | the key in %d of 9" % (sizes[0].bit_length(), sum(x[1] for x in found[T][27:])))
        bad.extend(["search"] * any(x[1] for x in found[T][27:]))
    print("        | requests grow as the root of order 2f of the size of the field, and work as its square root")
    print("All rules, a search among hashed coins")
    for i, p in enumerate((16411, 65539)):
        part = tries[200 * i:200 * i + 200]
        print("event   | a prime of %d bits | the key in %d of 200, after a mean of %d hashes, %.2f times the prime, for 0.33 by formula%s" % (p.bit_length(), sum(x[1] for x in part), mean(x[0] for x in part), mean(x[0] for x in part) / p,
              "".join(" (one run refused: %s)" % ", ".join(sorted(x[2])) for x in part if not x[1])))
        bad.extend([p] * (sum(x[1] for x in part) < 196 or not 0.26 < mean(x[0] for x in part) / p < 0.41))
    sys.exit("unexpected results: %s" % bad if bad else 0)
