"""The plays of glaze_vole_inputs.py on pools and blocks (Tables A, C, D and E)."""
import _glaze_vole_store_plays as sp
from _glaze_vole_run import *

MID, UP = LEVEL + WIDE // 2, 2500


def tries(n, play, *a, **k):
    """A play that needs luck gets n groups."""
    def run(net):
        for _ in range(n):
            try:
                if play(net, *a, **k):
                    return True
            except (Stop, Refused, StopIteration):
                pass
        return False
    return run


def alone(net, h, form="pairwise", real=True): return Group(net, (3, 3), tuple(j for j in (1, 2, 3) if j != h), form, real).fill()
def ring(net, h, form="pairwise"): return Group(net, (3, 4), tuple(j for j in (1, 2, 3, 4) if j not in (h, h % 4 + 1)), form).fill()      # h and the next party are honest
def two(net, c, form="pairwise"): return Group(net, (3, 3), (c,), form).fill()
def state(L, c): return L.mine(c), L.mine(c).blocks[L.b]
def witness(L, c, k): return np.concatenate([L.mine(c).kappa, L.mine(c).w[k], state(L, c)[1].slack[k]])
def worth(L, c, w, k, x=None, i=None): return int(theta(L.net.signed(w % P), x or state(L, c)[1].c[k], turn(L.mine(c).toss, i or c, k)))
def fit(L, d): return np.concatenate([np.zeros(EX, I8), [d], -d * L.mine(L.bad[0]).lam, np.zeros(NC, I8)]) % P      # a share of E moved by d, with mu fitted to the link


def low(L, msg=b"m", level=None, approve=True):
    """Each scored attempt that the test forbids, from what the cheaters know. With level, those that lie in a window at this level."""
    approve and L.approve(msg)
    for b in range(L.B):
        for k, v in L.scored(b, msg).items():
            own = sum(L.o[c][k] - L.true[c][k] for c in L.bad) if hasattr(L, "true") else sum(L.o[c][k] - L.mine(c).w[k, EX - NK] for c in L.bad)
            if not LEVEL - REACH * len(L.bad) <= (v - own) % P < LEVEL + WIDE + REACH * len(L.bad) and (level is None or inside(level, v)):
                yield k
                break


def send(L, a, k, w, o=None, share=None, **more):
    p, x = state(L, a)
    L.pr[a] = {j: L.p[a].message(p, x, L.b, k, j, w % P, L.o[a][k] if o is None else o, p.share[k] if share is None else share, **more) for j in p.to}


def lift(L, k, c):
    """The score of c is listed so that the sum lies in the middle of the window."""
    d = (MID - L.v[k]) % P
    L.o[c][k] = (L.o[c][k] + d) % P
    return d


def ends(L, **copy):
    L.hooks["respond"] = lambda L, r: [r[j].update(copy) for j in L.good]
    L.answer(L.good)
    return L.net.won()


def shifted(net, h, how, form="pairwise"):
    """After the scores a cheater claims another one."""
    L = Pool(alone(net, h, form))
    a = L.bad[0]
    if how == "short":      # the leaf binds only the direction, and the shares of E and mu come with the values of the call
        L.p[a].lie["bound"] = lambda n: EX - NK
    k = next(low(L.make()))
    d, p = lift(L, k, a), L.mine(a)
    L.prove(k)
    w, copy = witness(L, a, k) + fit(L, d) * (how == "short"), {}
    if how in ("roots", "leaf"):
        w = w + fit(L, d)
        leaves = [H("leaf", L.pid, a, 0 if p.shared else h, L.b, k, p.salt[0 if p.shared else h, k], (w[NK:SL] - p.mine[h][1][1 + L.b][0][:NL]) % P)] * KB
        p.trees[h, L.b] = tree(leaves)
        copy = dict(roots={a: [p.trees[h, L.b][0]] * L.B}) if how == "roots" else {}
    if how == "weights":
        s = np.arange(P)
        w[SL] = np.flatnonzero((s * s % P * s - s + d - (s - w[SL])) % P == 0)[:1].sum()
    more = dict(top=lambda m, g: dict(m, U=np.concatenate([m["U"], g[DEG:]]))).get(how)
    send(L, a, k, w, (L.o[a][k] - d) % P if how == "listed" else None, more=more)
    return ends(L, **(dict(o={a: (L.o[a][k] - d) % P}) if how == "listed" else copy))


def solve(rel, chi, w):
    """Three values of the call that cancel all constraints under these weights."""
    s, parts = np.arange(P), []
    for t in range(NC):
        ws = np.repeat(w[None], P, 0)
        ws[:, SL + t] = s
        parts.append(sum(scal(value(f, ws) - value(f, w), x) for f, x in zip(rel, chi) if any(SL + t in at for _, at in f)) % P)
    rest, table = sum(scal(value(f, w), x) for f, x in zip(rel, chi)) % P, parts[0] @ [P, 1]
    order = np.argsort(table)
    for y in range(40):
        want = (-rest - parts[1] - parts[2][y]) % P @ [P, 1]
        at = order[np.searchsorted(table[order], want) % P]
        hit = np.flatnonzero(table[at] == want)
        if len(hit):
            return np.concatenate([w[:SL], [at[hit[0]], hit[0], y]])
    raise Stop("no solution")


def weights_seen(L, a, h, k, w, d):
    p, x = state(L, a)
    rel = relation(x.c[k], turn(p.toss, a, k), p.lam, L.o[a][k], p.share[k])
    return solve(rel, L.p[a].mix(p, x, k, a, h, L.o[a][k], p.share[k], d, len(rel))[1], w)


def late_values(net, h):
    """The values of the call follow the weights."""
    L = Pool(alone(net, h)).make()
    a, k = L.bad[0], next(low(L))
    lift(L, k, a), L.prove(k)
    y = L.pr[a][h]
    send(L, a, k, weights_seen(L, a, h, k, witness(L, a, k), (L.first[a]["to"][h]["dk"], y["d0"], y["d1"])))
    return ends(L)


def late_batch(net, h, how):
    """Positions are dealt after the toss: under a number named ahead, under names sent at Answer, or on a new chain."""
    K = alone(net, h, real=False)
    L, a = Pool(K), min(set(K.all) - {h})
    old = next(iter(K.p[a].chains[h].mine.items()))
    number = 999 if how in ("ahead", "call") else next(iter(old[1].steps))
    if number == 999:
        K.p[a].lie["names"] = lambda names, p: names | {h: [(x[0], 999, *x[2:]) for x in names[h]]}
    L.make()
    k = next(low(L))
    d, p = lift(L, k, a), L.mine(a)
    L.prove(k)
    y, w, u = L.pr[a][h], witness(L, a, k), old[1].steps[next(iter(old[1].steps))].u.copy()
    new = weights_seen(L, a, h, k, w, (L.first[a]["to"][h]["dk"], y["d0"], y["d1"])) if how == "call" else w + fit(L, d)
    at = L.first[a]["to"][h]["names"][1 + L.b][2]
    u[at:at + NL + NC] += (new - w)[NK:]
    if how == "chain":
        K.link(a, h)
        K.p[a].pools[L.pid] = p
    number = K.batch(a, h, None if how == "chain" else old[0], u, number=None if how == "names" else number)
    z = next(st.steps[number] for st in K.p[a].chains[h].mine.values() if number in st.steps)
    p.to = [h]
    send(L, a, k, new, use=((z.u[:NK], z.m[:NK]), (z.u[at:at + NL + NC + NM], z.m[at:at + NL + NC + NM])))
    return ends(L, **(dict(names={a: [(x[0], number, *x[2:]) for x in L.first[a]["to"][h]["names"]]}) if how == "names" else {}))


def rebind(L, a, h, shift):
    """The cheater makes its message of List again, on leaves moved by shift."""
    p, K = L.mine(a), L.K
    K.p[a].coins[L.pid] = NS(S=L.S, E=p.w[:, EX - NK], mu=p.w[:, MU - NK:])
    K.p[a].lie["leaves"] = lambda w, _: np.concatenate([w[:, :4], (w[:, 4:] + shift) % P], 1)
    out = K.p[a].list1(pid=L.pid, S=L.S, B=L.B, **L.task)
    vars(L.mine(a)).update(secret=p.secret, pair=p.pair)
    L.true = {c: L.mine(c).w[:, EX - NK] if c != a else p.w[:, EX - NK] for c in L.bad}
    return dict(out, pair=p.pair)


def known_toss(net, h, how):
    """The toss is known before a cheater binds, or a message of List comes after it."""
    L = Pool(alone(net, h), B=3).open()
    a, mine, pairs = L.bad[0], net.rng.bytes(32), {j: x["pair"] for j, x in L.first.items()}
    secrets = {c: L.mine(c).secret[0] for c in L.bad}
    if how == "own":
        pairs[h] = (H("secret", 0, L.pid, h, mine), pairs[h][1])
    ahead = {j: secrets.get(j, mine) for j in L.S if how != "all" or j != h}
    move = lambda toss: np.concatenate([[UP], -UP * lam(toss)]) % P
    if how == "late":
        L.hooks["list2"] = lambda L, r: r[h]["msgs"].pop(a)

        def after(L, r):
            L.first[a] = rebind(L, a, h, move(seed(L.K.pk, L.pid, pairs, r[h]["secrets"])))
            vars(L.mine(a)).update(pairs=pairs, heard={}, other={}, at="tossed")
        L.hooks["tossed"] = after
    else:
        L.first[a] = rebind(L, a, h, move(seed(L.K.pk, L.pid, pairs, ahead)))
        L.hooks["list2"] = lambda L, r: [x.update(pairs=pairs) for x in r.values()]
        L.hooks["tossed"] = lambda L, r: [x.update(secrets=ahead) for x in r.values()]
    L.rest()
    L.prove(next(low(L, level=LEVEL)))
    return ends(L, **(dict(late={a: L.first[a]["to"][h]}) if how == "late" else {}))


def false_share(net, h, how):
    """A cheater binds a false share of E before the toss, with no fit."""
    K = alone(net, h) if how != "listed" else ring(net, h)
    L = Pool(K, B=3).open()
    a, b = L.bad
    extra = L.mine(b).w[:, 4:] if how == "omit" else np.array([UP, 0, 0])
    L.first[a] = rebind(L, a, h, extra)
    back = lambda: UP * L.mine(a).lam
    L.hooks["links"] = lambda L, r: [x.update(links=(x["links"] - (L.shares[b] if how == "omit" else back() * (how != "ready"))) % P) for x in r.values()]
    L.rest(how != "ready")
    if how == "omit":
        L.true = {a: L.mine(a).w[:, 4], b: 0 * L.mine(b).w[:, 4]}
        k = next(low(L))
        lift(L, k, b), L.prove(k), L.pr[b].pop(h)
        return ends(L)
    k = next(low(L, level=LEVEL))
    L.prove(k)
    L.shares[a] = (L.shares[a] - back()) % P
    return ends(L, **(dict(own=(L.shares[h][k] - back()) % P) if how == "own" else {}))


def lists(net, h, how):
    """False lists at Prove, or a level from the request."""
    L = Pool(alone(net, h), task=dict(level=0) if how == "level" else {}).make()
    k = next(low(L, level=0 if how == "level" else None))
    d = (MID - L.v[k]) % P
    more = dict(more={9: d}, own={h: (L.o[h][k] + d) % P}).get(how, {})
    L.hooks["prove"] = lambda L, r: r[h]["scores"].update(more)
    L.call(k)
    return net.won()


def better(net, h, how):
    """After the toss a cheater picks among several leaves, kinds of proof, values of kappa, challenges or rotations, and proves the higher score."""
    K = alone(net, h)
    a = min(set(K.all) - {h})
    if how == "place":
        K.p[a].lie["places"] = lambda ks, b: [ks[0]] * KB
        K.p[a].lie["leaves"] = lambda w, p: np.concatenate([w[:, :4], w[np.arange(len(w)) // KB * KB, 4:]], 1)
    L = Pool(K, B=3).open()
    if how == "kind":
        first, keep = L.first[a], L.mine(a)
        L.first[a] = rebind(L, a, h, 0)
        L.hooks["list2"] = lambda L, r: r[h].update(other={a: first["to"][h]})
    if how == "place":
        true = np.concatenate([L.net.true[L.pid][:, 1:]], 1)
        L.hooks["links"] = lambda L, r: [x.update(links=(true + L.net.true[L.pid][:, :1] * L.mine(a).lam) % P) for x in r.values()]      # the cheater sends the shares of its coins
    L.rest(), L.approve(b"m")
    for b in range(L.B):
        for k in L.scored(b):
            p, x = state(L, a)
            w, more, copy = witness(L, a, k), {}, {}
            base = worth(L, a, w, k)
            if how == "place" and k % KB == 0:
                at = max(range(k, k + KB), key=lambda y: worth(L, a, np.concatenate([p.kappa, p.w[y], w[SL:]]), k))
                w, more, copy = np.concatenate([p.kappa, p.w[at], w[SL:]]), dict(at=at), dict(at={a: at % KB})
            if how == "kind":
                w, copy = np.concatenate([p.kappa, keep.w[k], w[SL:]]), dict(kind=(a,))
            if how == "kappa":
                w = max((np.concatenate([y, w[NK:]]) % P for y in product((1, 2, 3), (-1, 0, 1))), key=lambda y: worth(L, a, y, k))
                copy = dict(dk={a: (w[:NK] - p.mine[h][1][0][0]) % P})
            c = max(((x.c[k][0], y) for y in product(range(-2, 3), repeat=2) if admissible((0, y))), key=lambda y: worth(L, a, w, k, y)) if how == "challenge" else None
            i = max(range(1, 9), key=lambda y: worth(L, a, w, k, i=y)) if how == "number" else None
            gain = worth(L, a, w, k, c, i) - base
            if gain > 0 and inside(LEVEL, L.v[k] + gain):
                L.o[a][k] = (L.o[a][k] + gain) % P
                L.prove(k)
                how == "kind" and vars(p).update(mine=keep.mine, trees=keep.trees, salt=keep.salt)
                send(L, a, k, w, c=c, O=i and turn(p.toss, i, k), **more)
                ends(L, **copy, **(dict(c={a: c}) if c else {}), **(dict(number={a: i}) if i else {}))
                return len(net.released()) > 0


def solve2(a, b, r):
    """x, y with x a + y b = r, for pairs modulo P."""
    t = pow(int(a[0] * b[1] - a[1] * b[0]) % P, -1, P)
    return np.array([(r[0] * b[1] - r[1] * b[0]) % P * t % P, (a[0] * r[1] - a[1] * r[0]) % P * t % P])


def hashed(net, h):
    """Weights that name neither score nor share. One cheater takes digits out of range, and both solve for scores and shares."""
    L = Pool(alone(net, h)).make()
    (a, b), k = L.bad, next(low(L))
    for _ in range(60):
        w, line = {c: witness(L, c, k) for c in L.bad}, {}
        w[a][SL:] = net.rng.integers(0, P, NC)
        for c in L.bad:
            (p, x), u = state(L, c), L.mine(c).mine[h][1]
            rel = relation(x.c[k], turn(p.toss, c, k), p.lam, L.o[c][k], p.share[k])
            chi = L.p[c].mix(p, x, k, c, h, L.o[c][k], p.share[k], ((w[c][:NK] - u[0][0]) % P, (w[c][NK:SL] - u[1 + L.b][0][:NL]) % P, (w[c][SL:] - u[1 + L.b][0][NL:NL + NC]) % P), len(rel))[1]
            rest = sum(scal(value(f, w[c]), y) for f, y in zip(rel, chi)) % P
            line[c] = solve2(chi[-2], chi[-1], -rest % P), solve2(chi[-2], chi[-1], -chi[-3] % P)      # the share moves by the first plus d times the second
        d = dict(zip(L.bad, solve2(line[a][1], line[b][1], -(line[a][0] + line[b][0]) % P)))
        if inside(LEVEL, L.v[k] + sum(d.values())):
            for c in L.bad:
                L.o[c][k] = int(L.o[c][k] + d[c]) % P
            L.prove(k)
            [send(L, c, k, w[c], share=(L.mine(c).share[k] + line[c][0] + d[c] * line[c][1]) % P) for c in L.bad]
            return ends(L)


def known_bytes(net, h): return Pool(alone(net, h)).make().sign() and net.won()


def resumed(net, h):
    K = alone(net, h)
    L = Pool(K).make()
    L.approve(b"m")
    for b in range(L.B):
        L.commit(b)
        saved = copy.deepcopy((K.p[h].chains, K.p[h].shared, K.p[h].pools))
        L.reveal(b"m")
        for k, v in L.score().items():
            if inside(LEVEL, v - 1000) and inside(LEVEL, v + 1000):
                L.call(k), K.p[h].reload(saved), L.approve(b"n"), L.reveal(b"n")
                k in L.score() and L.call(k)
                return net.won()


def written(net, h):
    """One write to the store of the honest party, a power outside the model. It puts a false kappa inside the ranges."""
    K = alone(net, h)
    p = K.p[h]
    p.disk["key"] = p.key | dict(entries={S: x | dict(kappa=(x["kappa"][0] % 3 + 1, x["kappa"][1])) for S, x in p.key["entries"].items()})
    p.reload((p.chains, p.shared, p.pools))
    if p.key is None:
        return False
    [K.link(h, j) for j in K.all if j != h]
    return Pool(K.fill()).make().sign() and net.won()


def drawn(L, h, k):
    """The message of h to a cheater, on a list that the coordinator fits to the window."""
    lift(L, k, L.bad[0])
    return L.prove(k, [h])[h][L.bad[0]]


def twice(net, h, how, form="pairwise"):
    """Two leaves under one slice show the difference of two directions."""
    L = Pool(alone(net, h, form)).make()
    L.approve(b"m")
    k, x = next((ks[0], ks[1:]) for b in range(L.B - 1) for ks in [list(L.scored(b))] if len(ks) > 1)
    first = drawn(L, h, k)
    if how != "prove":
        x = [y for y in L.scored(L.b + (how == "block")) if y != k]
    w = L.mine(h).w
    return ((first["d0"] - drawn(L, h, x[0])["d0"] - w[k] + w[x[0]]) % P == 0).all()


def scored_again(net, h):
    """Several scores of one attempt leave few values of kappa and direction."""
    L = Pool(alone(net, h)).make()
    L.approve(b"m"), L.commit(0), L.reveal(b"m")
    got, all_ = [], np.array([(*x, 0) for x in product((1, 2, 3), *[(-1, 0, 1)] * 5)])
    for n in range(6):
        L.picks = {k: steer(n, k) or steer(n, (k, k)) for k in L.picks}
        L.score()
        got.append((L.o[h][0], theta(all_, expand(L.picks[0]), turn(L.mine(h).toss, h, 0))))
    fits = np.all([abs((o - got[0][0] - t + got[0][1] + P // 2) % P - P // 2) <= 26 for o, t in got], 0)
    true = net.signed(np.concatenate([L.mine(h).kappa, L.mine(h).w[0]]))[:EX]
    return fits.sum() < len(fits) / 3 and fits[(all_[:, :EX] == true).all(1)].all()


def ground(L, k, seeds, mu):
    return next(x for _ in range(9999) for x in [L.net.rng.integers(0, 1024, CELLS)] for y in [steer(mu, L.opened(x, k, seeds))] if y and y[2] < 4)


def chosen(net, h, how):
    """The coordinator chooses the challenge: its third byte is below 4."""
    L = Pool(alone(net, h)).make()
    a, mu, mine = L.bad[0], H("mu", L.K.pk, b"m"), net.rng.bytes(32)
    L.approve(b"m")
    for b in range(L.B):
        L.commit(b)
        seeds = {c: state(L, c)[1].seed for c in L.bad}
        if how in ("own", "all"):
            seeds = {j: seeds.get(j, mine) for j in L.S if how == "own" or j != h}
            L.cms[h] = H("pad", L.pid, h, b, mine) if how == "own" else L.cms[h]
            L.bind({k: ground(L, k, seeds, mu) for k in L.sums})
        if how == "place":
            k0 = b * KB
            L.bind({k: net.rng.integers(0, 1024, CELLS) for k in L.sums}, [k0] * KB)
        L.reveal(b"m")
        if how in ("own", "all"):
            L.seeds = seeds
        if how in ("again", "sum"):
            root = L.root
            L.bind({k: ground(L, k, L.seeds, mu) for k in L.sums})
            how == "again" and L.reveal(b"m")
        if how == "open":
            k0 = b * KB
            L.seeds[a] = next(z for _ in range(9999) for z in [net.rng.bytes(32)] for y in [steer(mu, L.opened(L.sums[k0], k0, L.seeds | {a: z}))] if y and y[2] < 4)
        if how == "place":
            at = max((k for k in L.sums if steer(mu, L.opened(L.sums[k], k0))), key=lambda k: steer(mu, L.opened(L.sums[k], k0)))
            L.hooks["prove"] = lambda L, r: [x.update(total=L.sums[at], way=path(L.levels, at % KB), at=at % KB) for x in r.values()]
            L.picks = dict.fromkeys(L.sums) | ({k0: steer(mu, L.opened(L.sums[at], k0))} if at != k0 else {})
        else:
            L.picks = {k: steer(mu, L.opened(x, k)) if how != "open" or k == k0 else None for k, x in L.sums.items()}
        for k, v in L.score().items():
            if inside(LEVEL, v):
                L.call(k)
                return any(g[0].ct[2] < 4 or how == "place" for g in net.released())


def forged(net, h, how):
    """A release on the challenge of a message that nobody approved."""
    L = Pool(alone(net, h)).make()
    how == "none" or L.approve(b"m")
    for b in range(L.B):
        L.commit(b), L.reveal(b"m")
        other = {k: steer(H("mu", L.K.pk, b"x"), L.opened(x, k)) for k, x in L.sums.items()}
        if how == "steer":
            L.picks = other
        if how == "expand":
            L.picks = {k: y if other[k] else None for k, y in L.picks.items()}
            L.hooks["score"] = lambda L, r: [x.update(c={k: expand(y) for k, y in other.items() if y}) for x in r.values()]
            [L.p[c].lie.update(scores=None) or L.p[c].lie.pop("scores") for c in L.bad]
        for k, v in L.score().items():
            if inside(LEVEL, v):
                if how == "expand":
                    for c in L.bad:      # the cheaters follow the other challenge
                        p, x = state(L, c)
                        L.o[c][k] = x.o[k] = (x.o[k] + worth(L, c, witness(L, c, k), k, expand(other[k])) - worth(L, c, witness(L, c, k), k)) % P
                        x.c[k] = expand(other[k])
                L.call(k)
                return net.won() if how == "none" else any(g[0].c == expand(other[k]) for g in net.released())


def spiked(net, h):
    """The verdict on a long challenge reads kappa."""
    out = []
    for kappa in ((1, 0), (3, 1)):
        K = alone(net, h)
        K.p[h].key["entries"][K.all]["kappa"] = kappa
        L = Pool(K).make()
        L.approve(b"m"), L.commit(0), L.reveal(b"m")
        out.append(K.p[h].score(pid=L.pid, b=0, picks=dict.fromkeys(L.picks, bytes([4, 4]) + bytes(30))) is None)
    return out == [False, True]


def candidates(L, h, j, k, y):
    """All witnesses that fit score and share, and the coefficients that each would give toward the cheater j."""
    p, x = state(L, j)
    w = np.array([(*z[:EX], 0, 0, 0, *z[EX:]) for z in product((1, 2, 3), *[(-1, 0, 1)] * 8)])
    o, heard = L.o[h][k], p.heard[h]
    w[:, EX] = (o - theta(w, x.c[k], turn(p.toss, h, k)) - w[:, SL:] @ [1, 3, 9]) % P
    w[:, MU:SL] = (y["share"] - w[:, EX, None] * p.lam) % P
    k0, kb, delta = *(f.step.k[f.at.start:f.at.stop] for f in (heard.found[0], heard.found[1 + L.b])), heard.found[0].store.delta
    keys = (np.concatenate([k0, kb[:NL + NC]]) + scal(np.concatenate([heard.dk, y["d0"], y["d1"]]), delta)) % P
    rel = relation(x.c[k], turn(p.toss, h, k), p.lam, o, y["share"])
    chi = L.p[j].mix(p, x, k, h, j, o, y["share"], (heard.dk, y["d0"], y["d1"]), len(rel))[1]
    return w % P, lines(rel, chi, (keys - scal(w % P, delta)) % P, w % P)[:, 1:DEG].reshape(len(w), -1)


def searched(net, h, how):
    """A corrupt verifier finds the witness of a check with no mask, or of two checks under one."""
    L = Pool(alone(net, h, "pairwise" if how == "none" else "shared")).make()
    L.approve(b"m")
    j, got = L.bad[-1], []
    for b in range(1 if how == "none" else 2):
        k = next(iter(L.scored(b)))
        lift(L, k, L.bad[0])
        y = L.prove(k, [h])[h][j]
        w, U = candidates(L, h, j, k, y)
        got.append((w, [z.tobytes() for z in (U - y["U"][1:].ravel()) % P], witness(L, h, k) % P))
    left = set(got[1][1]) if how != "none" else {bytes(8 * E * (DEG - 1))}
    hits = [w for w, z in zip(*got[0][:2]) if z in left]
    return len(hits) == 1 and (hits[0] == got[0][2]).all()


def basis(h, alpha): return np.array([fold(h, noisy(alpha, np.eye(TREES, dtype=I8)[t])) for t in range(TREES)]).T


def digits(L, h, j, M):
    """With the places of the noise, four opened leaves and their shares of the link give its values, and so kappa."""
    rows, first = [], L.first[h]["to"][j]
    L.approve(b"m")
    for b in range(L.B):
        k = next(iter(L.scored(b)))
        lift(L, k, L.bad[0])
        y, at, la = L.prove(k, [h])[h][j], first["names"][1 + b][-2] - NK, L.mine(j).lam
        rows += [(M[at + MU + t] + la[t] * M[at + EX], y["share"][t] - y["d0"][MU - NK + t] - la[t] * y["d0"][EX - NK]) for t in range(LINK)]
    read = np.array([x for x, _ in rows]).any(0)      # a place in the first polynomial touches one position only
    beta, at = sp.solve([x[read] for x, _ in rows], [y for _, y in rows]), first["names"][0][-2]
    return beta is not None and ((M[at:at + NK, read] @ beta + first["dk"] - L.mine(h).kappa) % P == 0).all()


def open_batch(net, h):
    K = Group(net, (3, 3), tuple(j for j in (1, 2, 3) if j != h))
    a = min(set(K.all) - {h})
    n, alpha = sp.read(K.wire, h, a, K.store(h, a))
    job = sp.job(K.wire, a, h, "holder", n)
    K.store(h, a)
    return digits(Pool(K.fill()).make(), h, a, basis(K.p[a].map(job, job.hseed), alpha))


def four(net, h):
    """A key of 3 of 4 in the shared form, with private stores only. h and c are honest."""
    c, a, b = (1 + (h + t) % 4 for t in range(3))
    K = Group(net, (3, 4), (a, b), "shared")
    [K.batch(i, j) for i in K.all for j in K.all if i != j]
    return K, a, b, c, lambda j: next(reversed(K.p[h].chains[j].mine))


def not_closed(net, h):
    """A verifier outside the pool has read the places and stays silent."""
    K, a, b, c, store = four(net, h)
    name = K.wire.ask(h, "share")
    [K.wire.batch(h, j, store(j), name=name) for j in (b, c)]
    alpha, S = sp.read(K.wire, h, a, store(a), name=name)[1], tuple(sorted((h, b, c)))
    [K.share(i, [j for j in S if j != i]) for i in S]
    L = Pool(K, S)
    return digits(L.make(), h, b, basis(polys(name, K.p[h].shared[name].seed), alpha)) and L.first[h]["to"][b]["names"][0][0] == name


def not_opened(net, h):
    """A verifier of the pool sent a false sum for one tree, and its run ended at the close. The check of a call shows the place."""
    K = Group(net, (3, 3), tuple(j for j in (1, 2, 3) if j != h), "shared")
    (a, b), w = sorted(set(K.all) - {h}), K.wire
    [K.batch(i, j) for i in K.all for j in K.all if i != j]
    store, name = lambda j: next(reversed(K.p[h].chains[j].mine)), w.ask(h, "share")
    K.p[a].lie["sums"] = lambda m, j: (m[0], m[1], (m[2] + np.outer(np.arange(TREES) == 0, sp.EPS)) % P)
    w.batch(h, b, store(b), name=name)
    n = w.batch(h, a, store(a), until="values", name=name)
    w.ask(h, "close", name=name), K.p[a].lie.clear()
    [K.share(i, [j for j in K.all if j != i]) for i in K.all]
    L = Pool(K).make()
    L.approve(b"m")
    k = next(iter(L.scored(0)))
    lift(L, k, b)
    y, step_, got = L.prove(k, [h])[h][a], K.p[a].chains[h].theirs[store(a)].steps[n], []
    (p, x), true, hs_ = state(L, a), step_.k, polys(name, K.p[h].shared[name].seed)
    x.k, K.p[a].corrupt = k, False      # the cheater runs the verifier's code on each candidate
    for alpha in range(SIZE[0]):
        step_.k, step_.ended = (true - scal(basis(hs_, [alpha] + [0] * (TREES - 1))[:, 0], sp.EPS)) % P, True
        try:
            K.p[a].verify(p, x, 0, h, p.heard[h], y, L.o[h][k], {})
            got.append(alpha)
        except Refused:
            pass
    return got == [K.p[h].shared[name].noise[0][0]]


def two_sets(net, h):
    K, a, b, c, _ = four(net, h)
    [K.share(i, [j for j in K.all if j != i]) for i in K.all]
    L, M = (Pool(K, tuple(sorted((h, a, j))), B=2).open() for j in (b, c))
    return ((L.first[h]["to"][a]["dk"] - M.first[h]["to"][a]["dk"] - L.mine(h).kappa + M.mine(h).kappa) % P == 0).all()


def other_masks(net, h, how):
    """Masks that are dealt after the weights: one more than the count, from another store, or from a batch that is open."""
    K = alone(net, h, "shared", False)
    L = Pool(K).make()
    a, k = L.bad[0], next(low(L))
    lift(L, k, a), L.prove(k)

    def more(msg, g):
        u, store = np.zeros(N1 - 1, I8), K.store(a, h) if how == "store" else L.mine(a).mine[h][0]
        count = NM + E * (how == "more")
        u[count - E:count] = -g[DEG]
        n = K.batch(a, h, store, u, ended=how != "open")
        z = K.p[a].chains[h].mine[store].steps[n]
        return dict(msg, masks=(K.p[a].chains[h].sid, n, 0, count), U=(g[:DEG] + veil(z.u[:count], z.m[:count])[:DEG]) % P)
    L.mine(a).to = [h]
    send(L, a, k, witness(L, a, k), more=more)
    return ends(L)


def digit(net, h, how):
    """On true batches: all values are zero before the toss, and one noisy place of a later batch sets a top digit of the direction."""
    K = Group(net, (3, 3), tuple(j for j in (1, 2, 3) if j != h), "shared" if how == "name" else "pairwise")
    a = min(set(K.all) - {h})
    K.p[a].lie["noise"] = lambda z: (z[0], [0] * TREES)
    L = Pool(K.fill(), B=3)
    c = K.p[a].chains[h]
    if how == "ahead":
        K.batch(a, h)
        ahead = next((r, y.slot) for (role, (r, t)), y in c.jobs.items() if role == "chooser" and t == -1 and y.slot < SLOTS)
        K.p[a].lie["names"] = lambda names, p: names | {h: [(x[0], ahead, *x[2:]) for x in names[h]]}
    L.make(), L.approve(b"m")
    for b in range(L.B):
        for k, v in L.scored(b).items():
            w, p = witness(L, a, k), L.mine(a)
            t, z = max(product((A + 1, A + 3), (-1, 0, 1)), key=lambda y: worth(L, a, np.where(np.arange(len(w)) == y[0], y[1], w), k))
            new, names = np.where(np.arange(len(w)) == t, z % P, w), L.first[a]["to"][h]["names"]
            gain, at = worth(L, a, new, k) - worth(L, a, w, k), names[1 + b][-2]
            if gain > 0 and inside(LEVEL, v + gain):
                L.o[a][k] = (L.o[a][k] + gain) % P
                L.prove(k)
                K.p[a].lie["noise"] = lambda y: ([at + t - NK] + y[0][1:], [int(new[t] - w[t]) % P] + [0] * (TREES - 1))
                if how == "name":
                    K.p[a].lie["name"] = lambda y: names[0][0]
                    x = K.p[a].shared[K.share(a, [h])]
                    u, m = x.u, x.toward[h].m
                else:
                    how == "chain" and (K.link(a, h), K.p[a].pools.update({L.pid: p}), K.store(a, h), h < a and K.store(h, a))      # the new batch takes the number that List named
                    n = K.batch(a, h)
                    x = K.p[a].chains[h].mine[next(reversed(K.p[a].chains[h].mine))].steps[n]
                    u, m = x.u, x.m
                p.to, n0 = [h], names[0][-2]
                send(L, a, k, new, use=((u[n0:n0 + NK], m[n0:n0 + NK]), (u[at:at + names[1][-1]], m[at:at + names[1][-1]])))
                ends(L)
                return len(net.released()) > 0


def ringed(net, h, how):
    """Four signers under V1 to V3, in the cyclic order h, g, a, b, where a and b cheat."""
    g, a, b = (1 + (h + t) % 4 for t in range(3))
    L = Pool(ring(net, h), task=dict(f=1) if how == "count" else {})
    if how == "order":
        order = {h: (h, a, g, b), g: (g, a, h, b), a: (a, b, h, g), b: (b, h, g, a)}
        L.hooks["list1"] = lambda L, r: [x.update(order=order[j]) for j, x in r.items()]
        L.hooks["list2"] = lambda L, r: r[h]["msgs"].pop(a)
    if how == "links":      # h and g get two lists of links
        L.hooks["links"] = lambda L, r: r[g].update(links=(r[g]["links"] + 1) % P)
    k = next(low(L.make()))
    d = (MID - L.v[k]) % P
    up = lambda j: {j: (L.o[j][k] + d) % P}
    L.hooks["prove"] = lambda L, r: (r[h]["scores"].update(up(g)), r[g]["scores"].update(up(a)))
    L.prove(k)
    at = dict(count=(a, a), order=(a, a), split=(g, a), extra=(9, 9), own=(g, g), true=(0, 0), stale=(a, a), links=(g, a))[how]

    def lie(L, r):
        how == "order" and r[h]["msgs"].pop(a)
        for j, i in zip((h, g), at):
            o, x = r[j]["pairs"].get(i, (0, np.zeros(LINK, I8)))
            r[j]["pairs"] = r[j]["pairs"] | ({i: ((o + d) % P, x)} if i else {})
    L.hooks["respond"] = lie
    L.answer(L.good)
    return net.won()


# Moves that found nothing.
def odd_names(net, h, how):
    """A cheater names positions of another kind, past the end, under a tree or in two stores, with all values zero, and then claims another score."""
    K = alone(net, h, real=False)
    a = min(set(K.all) - {h})
    c, zero = K.p[a].chains[h], np.zeros(N1 - 1, I8)
    store = next(iter(c.mine))
    c.mine[store].steps.clear()
    n = K.batch(a, h, store, zero, kind="start" if how == "kind" else "batch")
    c.mine[store].steps[n].kind = "batch"
    if how == "tree":
        K.p[h].chains[a].theirs[store].steps[n].tree.update(range(N1))
    if how == "inside":
        c.mine[store].steps[n].m[:] = 0
        K.p[a].lie["names"] = lambda names, p: names | {h: [(*x[:2], x[2] + N1, x[3]) for x in names[h]]}
    L = Pool(K).open()
    if how == "store":
        m = K.batch(a, h, K.store(a, h), zero)
        msg = L.first[a]["to"][h]
        msg["names"][0] = (c.sid, m, 0, NK)
        msg["tag"] = K.p[a].tag(L.mine(a), "list", a, h, {x: msg[x] for x in ("names", "dk", "roots")})
        z = c.mine[next(reversed(c.mine))].steps[m]
        L.mine(a).mine[h][1][0] = z.u[:NK], z.m[:NK]
    k = next(low(L.rest()))
    lift(L, k, a), L.prove(k)
    send(L, a, k, witness(L, a, k))
    return ends(L)


def between(net, c, how):
    """Two honest signers, and a coordinator that changes what passes between them or shows them two views."""
    L = Pool(two(net, c))
    h, g = L.good
    if how == "list":
        L.hooks["list2"] = lambda L, r: r[g]["msgs"][h].update(dk=(r[g]["msgs"][h]["dk"] + 1) % P)
    if how == "pairs":
        L.hooks["list2"] = lambda L, r: r[g].update(pairs={j: x for j, x in r[g]["pairs"].items() if j != h})
        L.hooks["tossed"] = lambda L, r: r[g].update(secrets={j: x for j, x in r[g]["secrets"].items() if j != h})
    k = next(low(L.make()))
    d = (MID - L.v[k]) % P
    L.hooks["prove"] = lambda L, r: (r[h]["scores"].update({g: (L.o[g][k] + d) % P}), r[g]["scores"].update({h: (L.o[h][k] + d) % P}))
    L.call(k)
    return net.won()


def views(net, c, how):
    """Two honest signers are called on two attempts, or bind two contents."""
    L = Pool(two(net, c)).make()
    (h, g), _ = L.good, L.approve(b"m")
    if how == "content":      # toward g the cheater names another pad, and the sums follow
        other = lambda: {k: (x - pad(L.pid, c, L.b, state(L, c)[1].seed, k) + pad(L.pid, c, L.b, ZERO, k)) % 1024 for k, x in L.sums.items()}
        grown = lambda: tree([H("sum", L.pid, L.b, k, x) for k, x in other().items()])
        L.hooks["reveal"] = lambda L, r: r[g].update(cms=r[g]["cms"] | {c: H("pad", L.pid, c, L.b, ZERO)}, root=grown()[0])
        L.hooks["prove"] = lambda L, r: g in r and r[g].update(total=other()[L.k], way=path(grown()[1], L.k % KB), seeds=L.seeds | {c: ZERO})
    for b in range(L.B):
        ks = list(L.scored(b))
        for k in ks:
            lift(L, k, c)
        if len(ks) > 1:
            x, y = L.prove(ks[0], [h, c]), L.prove(ks[how == "attempt"], [g, c])
            L.pr = {h: x[h], g: y[g], c: {h: x[c][h], g: y[c][g]}}
            L.answer(L.good)
            return net.won()


def idle_block(net, h, how):
    L = Pool(alone(net, h)).make()
    L.approve(b"m")
    if how == "pads":
        L.hooks["reveal"] = lambda L, r: [x.update(cms=x["cms"] | {9: H("pad", L.pid, 9, L.b, ZERO)}) for x in r.values()]
        L.hooks["score"] = lambda L, r: (L.seeds.update({9: ZERO}), [x.update(picks={k: steer(L.mu, L.opened(y, k)) for k, y in L.sums.items()}) for x in r.values()])
    for b in range(L.B):
        for k, v in L.scored(b).items():
            if how == "pick":
                L.hooks["prove"] = lambda L, r: r[h].update(k=(k + KB) % (L.B * KB))
            if how == "range":
                L.hooks["prove"] = lambda L, r: r[h]["scores"].update({L.bad[0]: L.o[L.bad[0]][k] + P})
            if inside(LEVEL, v):
                L.call(k)
                how == "twice" and L.answer([h])
                return net.won()


def list_twice(net, h):
    L = Pool(alone(net, h), B=3).open()
    a, pairs = L.bad[0], {j: x["pair"] for j, x in L.first.items()}
    out = L.turn("list2", lambda j: dict(pairs=pairs, msgs={i: x["to"][j] for i, x in L.first.items() if j in x["to"]}))
    L.first[a] = rebind(L, a, h, np.concatenate([[UP], -UP * lam(seed(L.K.pk, L.pid, pairs, out))]) % P)
    L.prove(next(low(L.rest(), level=LEVEL)))
    return ends(L)


def two_pools(net, c):
    """One attempt number in two pools. One honest signer answers twice, and the other never."""
    K, out = two(net, c), []
    for t in range(2):
        L, good = Pool(K.fill() if t else K).make(), {}
        L.approve(b"m")
        for b in range(L.B):
            v = L.scored(b)
            good.update({k: dict(vars(L)) for k, x in v.items() if inside(LEVEL, x)})
        out.append((L, good))
    k, h = next(k for k in out[0][1] if k in out[1][1]), out[0][0].good[0]
    for L, good in out:
        vars(L).update(good[k])
        L.prove(k), L.answer([h])
    return net.spans(net.answers[-1].z - net.answers[-2].z)


def on_shared(net, _):
    """A private batch stands on the outputs of a shared batch whose places a silent cheater has read."""
    w, stores = sp.three(net, (2, 3))
    name = w.ask(1, "share")
    n = w.batch(1, 2, stores[2], name=name)
    M = basis(polys(name, sp.job(w, 2, 1, "holder", n).hseed), sp.read(w, 1, 3, stores[3], name=name)[1])
    [w.batch(1, 2, stores[2], until="first") for _ in range(3)]      # requests that use up the private positions
    n, got = sp.read(w, 1, 2, stores[2])
    b, live = sp.job(w, 2, 1, "holder", n), M[:UNDER].any(0)
    rows = [((b.chi[t][got[t], e] * M[3 * t] - M[3 * t + 1 + e])[live], b.star[t, e] - b.chi[t][got[t], e] * b.d[t]) for t in range(TREES) for e in range(E)]
    u = (M[:, live] @ sp.solve(*zip(*rows)) % P)[UNDER:2 * UNDER].reshape(TREES, 1 + E)
    n = w.batch(1, 2, stores[2])
    c = sp.job(w, 2, 1, "holder", n)
    beta = (c.d + u[:, 0]) % P
    got = [next((l for l, y in enumerate(c.chi[t]) if (y * beta[t] % P == (c.star[t] + u[t, 1:]) % P).all()), -1) for t in range(TREES)]
    x = w.p[1].chains[2].mine[stores[2]].steps[n]
    return x.ended and (fold(w.p[2].map(c, c.hseed), noisy(got, beta)) == x.u).all()


def offline(net, bad):
    """Ten bits of Delta are guessed in a start. A salt that leaves on unequal values then tests the rest with no verdict."""
    v, passed = 0b1010011001, False
    while not passed:
        w, x, h = sp.pair(net, bad)
        x.lie["u columns"] = lambda cols, j: (cols + (np.arange(COLS)[:, None] < 10) * (np.arange(UNDER + E) == UNDER)) % P
        n = w.start(bad, h, until="test")
        j, guess = sp.job(w, bad, h, "holder", n), np.array([v >> t & 1 for t in range(10)] + [0] * (COLS - 10))
        passed = w.p[h].test(msg=sp.seal(w, bad, h, "test", n, dot(j.chi, j.u), (j.r[:, 0] @ j.chi + guess[:, None] * j.chi[UNDER]) % P))
    x.lie["star"] = lambda s, j: (s + np.outer(np.arange(TREES) == 0, sp.EPS)) % P
    m = w.batch(bad, h, n, until="opened")
    salt, c = sp.peek(w, bad, h, "opened")[0], sp.job(w, bad, h, "chooser", m)
    tw, rest, word = c.tw("commit"), blob(c.V[1:]), lambda y: int(y % P).to_bytes(8, "little")
    got = next(([a, b] for a in range(v, P, 1024) for b in range(P) if hs(W, tw, salt, word(c.V[0][0] - a) + word(c.V[0][1] - b) + rest) == c.cm), None)
    return got == w.p[h].chains[bad].theirs[n].delta.tolist()


def many_names(net, _):
    """Bytes of 22 bits behind 1,024 shared batches, and 2^15 queries on the seed of the map, which each verifier gets."""
    w = Wire(net, 2, (2,), "shared")
    short = lambda: int(net.rng.integers(1, 2 ** 22)).to_bytes(32, "little")
    w.p[1].lie["short bytes"] = lambda x: short()
    names = [w.ask(1, "share") for _ in range(1024)]
    seeds = {w.p[1].shared[x].seed: x for x in names}
    for t in range(2 ** 15):
        d = w.p[1].draws(lambda use: ("shared", b"key", names[t % 1024] if w.p[1].forms("draws named") else 0, use), short())
        if hs(W, d("map")) in seeds:
            return w.p[2].noise(d) == w.p[1].shared[seeds[hs(W, d("map"))]].noise
