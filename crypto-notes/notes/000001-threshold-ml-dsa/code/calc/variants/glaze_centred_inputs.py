"""The forms of the centred row that have no crate, as messages, with the tests of Tables A and B of proofs/glaze-centred.md.

Run: python3 glaze_centred_inputs.py   (one to two minutes)
A lying coordinator plays beside T - 1 cheaters, or fewer. Plays run on one polynomial at 3 of 3, 3 of 4 and 2 of 10, and honest runs also at 2 of 3 and at full size.
Keys, nonces, scores, masks and responses are numbers. Pool, argument, Rate, KEM and signatures are ideal, and on one polynomial image and steering too.
The ideal argument proves any score at a set of parameters outside the two, and fails between two sets. At the ideal Rate files miss more often on one seed in eight.
A dealer that keeps shares centred modulo q stands for the five rounds. Strings with a spike are planted in SampleInBall. The channel binds the sender of a reply to Prove.
"""
import importlib.util

from _centred_blocks import *

ALL = ("sent", "short", "few")


def play(body, *a, **b):
    def run(net):
        try:
            return body(net, *a, **b)
        except Stop:
            return False
    return run


def tries(net, make, why, count=12, **how):
    """Pools until responses open for this reason."""
    for _ in range(count):
        try:
            list(make().sign(**how))
        except Stop:
            pass
        if why in stray(net):
            return True


def framed(net, make, **how):
    tries(net, make, None, 4, **how)
    return any(j in net.good for _, j in net.named)


lone = lambda net, forms, **a: Group(net, 3, 4, (2, 3)).deal([2], forms, **a)      # one honest signer in the set 1, 2, 3
pair = lambda net, forms, rows=(3,): Group(net, 3, 4, (3, 4)).deal(sorted({3, *rows}), forms)      # four sign, and two of them are honest
made = lambda net, rows=(1,), C=(2, 3), **a: Group(net, 3, 3, C).generate(list(rows), **a)
gap = lambda L: (L.row["level"] + 9 - sum(x[L.k] for x in L.o.values())) % P      # what moves the sum of the scores into the window
S3 = (1, 2, 3)


def odd(c, x):
    """x over c modulo 2. The power 256 of c is 1 there."""
    mul = lambda a, b: ml.times(a, b) % 2
    c, out = c % 2, x % 2
    for _ in range(8):
        out, c = mul(c, out), mul(c, c)
    return out


def releases(K, no, count, **a):
    while len(opened(K.net)) < count:
        list(Pool(K, no, 4, **a).sign())
    return [(G[0]["x"]["pick"][G[0]["x"]["k"]]["c"], z, G[0]) for G, z in opened(K.net)]


def known(K, long=True):
    """The scaled share of party 1 but for the hidden piece, from the entries of the cheaters and u0. The rests of a cheater over all sets give its pieces.
    The long part is known in the ring in which the entries hold shares."""
    S, D, pieces, no = S3[:K.T], scale(K.T, K.N), {}, K.desc["rows"][0]
    for j in K.C:
        e, Us = K.p[j].stores[K.name]["entries"], [U for U in holders(K.T, K.N) if j in U]
        M = [[D // len(set(U) & set(V)) for U in Us] for V, _ in e]
        pieces |= zip(Us, np.rint(np.linalg.solve(M, [x["rest"] for x in e.values()])).astype(np.int64))
    own = [K.p[j].stores[K.name]["entries"][S, no] for j in K.C]
    return sum(D // len(set(U) & set(S)) * x for U, x in pieces.items() if 1 in U) + (D * K.u0 - sum(x["share"] - x["rest"] for x in own)) * (long and K.u0.any())


def truth(K): return K.net.shares[name_of(K.pub), 1, S3[:K.T]][0]


# Table A
def signs(net, how, kept="whole"):
    """A share on the scale 2 that is kept in [0, q), under short masks. One release shows the sign of each entry. With "no field" the application of the honest party names the form."""
    K = Group(net, 3, 4, (2, 3))
    K.p[1].wish = ("short",)
    K.deal([2], *((("short",), kept) if how in ("all", "first") else ()), made=how == "no field", **(dict(slip=how) if how in ("all", "first") else dict(keep="above")))
    for p in K.p.values() if how == "store" else ():
        p.stores[K.name]["desc"] = K.desc | dict(forms=("short",))
        p.restart()
    if how == "store":
        K.ask(K.p, "load", lambda j: dict(name=K.name)), K.installed()
    c, z, a = releases(K, 2, 1, **(dict(answer=lambda L, ask: [x.update(forms=("short",)) for x in ask.values()]) if how == "request" else {}))[0]
    return (odd(c, mid(2 * z, a["ring"]) - ml.times(c, known(K))) == (truth(K) < 0)).all()


def by_difference(net, kept):
    """The last share of the set lies with a cheater. The entries of the cheaters show the signs with no release."""
    K = Group(net, 3, 4, (2, 3)).deal([2], ("short",), kept, slip="last")
    off = sum(x["rest"] - x["share"] for j in K.C for x in [K.p[j].stores[K.name]["entries"][S3, 2]])
    return ((mid(off - Q, P1) == 0) == (truth(K) < 0)).all()


def wrapped(net, how):
    """Long shares on the scale 2,520, kept as centred residues in one ring and answered in the other. Four releases show the wraps that the hidden piece moves.
    The first key on which it moves one counts. With "wish" the application of the honest party names the form, and with "build" it runs another build."""
    for _ in range(16):
        K, m = Group(net, 2, 10, (2,)), Q if how == "wish" else P1
        K.p[1].wish, K.p[1].runs = ("short",), () if how == "build" else ALL
        K.deal([7], ("short",) * (how == "build"), "whole" if how == "wish" else "residue", made=how == "wish", wide=True)
        got, part, guess = releases(K, 7, len(opened(net)) + 4)[-4:], known(K), np.zeros(256, np.int64)
        ring = got[0][2]["ring"]
        step_, near = m * pow(2520, -1, ring) % ring, lambda x: (abs(mid(x, ring)) < 160000).astype(np.int64)
        while True:
            gain = 0
            for c, z, _ in got:
                r, M = z - ml.times(c, mid(part, m) % ring * pow(2520, -1, ring) % ring) + step_ * ml.times(c, guess), np.stack([st.turn(c, e) for e in range(256)])
                up, down = near(r + step_) - near(r), near(r - step_) - near(r)
                gain = gain + np.concatenate([(M > 0) @ up + (M < 0) @ down, (M > 0) @ down + (M < 0) @ up])
            if gain.max() <= 0:
                break
            guess[gain.argmax() % 256] += 1 - 2 * (gain.argmax() // 256)
        moved = (mid(part, m) + K.net.shares[name_of(K.pub), 1, (1, 2)][2] - known(K, False) - mid(truth(K), m)) // m      # the judge adds the hidden piece
        if moved.any():
            net.tally = abs(moved).sum()
            return (guess == moved).all()


def chosen(net, how):
    """A dealer that waits for a good file, and a caller that deals again. The maker or the network picks a class of rho, for three keys."""
    D, count = Dealer(net, "dealer"), 0
    D.own, D.offered = Maker(net, "own"), Maker(net, "offered", True)
    D.network = lambda files, ask, time, rho: setattr(D, "last", ask * len(files) == 3) or ([ZERO] if rho and rho[0] % 16 != 5 else None if how == "time" and time < 3 else files)
    for _ in range(600):
        try:
            rho = Group(net, 3, 3, (2, 3)).deal([1], dealer=D, waits=True).pub["rho"]
        except Stop:
            continue
        if how == "ask" and not D.last:      # a deal that stands before the last ask is ended, as by silence in step 2 of the reservation
            continue
        if not (rho[0] % 16 == 5 if how == "seed" else hard(rho)):
            return False
        if (count := count + 1) == 3:
            return True


def more_holders(net):
    """At 3 of 4 the check reads pieces, and the response reads a share of three pieces. Nothing is read from the release."""
    K = Group(net, 3, 4, (2, 3)).generate([2]).recover()
    return tries(net, lambda: Pool(K, 2), "rest")


def halves(net):
    """A row of the class 3 of 4 on a key at 3 of 3. At the scale 2 one release shows the piece modulo 2."""
    K = made(net, (2,)).recover()
    c, z, _ = releases(K, 2, 1)[0]
    return (odd(c, mid(2 * z, Q)) == truth(K) % 2).all()


def level_zero(net):
    free = BUILD[1] | dict(level=0)
    K = made(net, records={1: free}).recover()
    return tries(net, lambda: Pool(K, 1, row=free), "below")


def narrow(net): return not truth(made(net, var=(1e-6, 1e-6)).recover()).any()


def sparse(net):
    """A narrow piece that is not zero. A search over the vectors with one entry of size 1 finds it from its image, on one of sixteen keys."""
    for _ in range(16):
        K = made(net, var=(0.03, 0.03)).recover()
        for x in (sign * e for e in np.eye(256, dtype=np.int64) for sign in (1, -1)):
            if (net.alg.image(K.pub["rho"], x) == K.data["public"]["images"][1,]).all():
                return (x == truth(K)).all()


def raised(who, to=None):
    """The request to prove lists a false score of this member."""
    return lambda L, ask: [x["scores"].update({who: (x["scores"].get(who, 0) + gap(L)) % P}) for j, x in ask.items() if to is None or j in to]


def weak(net, late):
    K = made(net).recover(lambda j: dict(level=8)) if late else made(net, level=8).recover()
    return tries(net, lambda: Pool(K, 1, prove=raised(2)), "below", want=False)


def unlike(net):
    """One description in round 1. The data of Recover name unlike sets of the argument to two honest parties."""
    K = made(net, C=(3,)).recover(lambda j: dict(level=LEVELS[j % 2]))
    return framed(net, lambda: Pool(K, 1))


def verdicts(net, how):
    """Twelve keys. The adversary says for each whether the honest piece passes the key check on row 101. With "first" this check waits until the values of the row are formed."""
    out = []
    while len(out) < 12:
        K = made(net, (1,) if how == "later" else (1, 101))
        if how == "later":
            seen = K.p[1].recover(data=K.data | dict(desc=K.desc | dict(rows=[1, 101])))
        else:
            seen = K.recover().p[1].admit(name=K.name, S=S3, no=101, B=1)
        out.append((seen is not None, net.alg.check(truth(K), 1, BUILD[101])[1]))
    return all(x == y for x, y in out) and len(set(out)) == 2


def unchecked(net):
    for _ in range(8):
        try:
            K = made(net, (1, 101)).recover()
            if tries(net, lambda: Pool(K, 101), "checked", 3):
                return True
        except Stop:
            pass


def copied(net, how):
    """A second dealer copies the public key, and the application approves a message for its key. With "after" and "before" the host has a new disk."""
    K = made(net).recover()
    p, false = K.p[1], Dealer(net, "liar", True).deal(desc=dict(T=3, N=3, rows=[1], sets=(), level=192, forms=(), kept="whole"))[1] | dict(rho=K.pub["rho"], t=sum(K.data["public"]["images"].values()) % Q)
    if how != "same":
        p.names = {}
        p.restart()
    how == "after" and K.recover()
    K.ask([1], "take", lambda j: dict(name="false", key=false))
    p.approve("false", S3, b"m")
    how == "before" and K.recover()
    return tries(net, lambda: Pool(K, 1), "approval", ask=False)


def second(net):
    """The data of another run on the description, beside an approval for the key that the group named."""
    K = made(net).recover()
    K.p[1].approve(K.name, S3, b"m")
    K.generate([1]).recover()
    return tries(net, lambda: Pool(K, 1), "approval", 3, ask=False)


def planted(net):
    K, Z, V = made(net), made(net, C=S3), Outsider(net, "verifier")
    V.word(pid=K.trusted[0], gid=K.name, number=1)
    return V.take(data=Z.data) == Z.pub["pk"]


def replayed(net):
    """The group gives a key up and names another, and the first word comes again."""
    K, V = made(net), Outsider(net, "verifier")
    old = K.name, K.data, K.pub
    K.generate([1])
    [V.word(pid=K.trusted[0], gid=x, number=t) for x, t in ((old[0], 1), (K.name, 2), (old[0], 1))]
    return V.take(data=old[1]) == old[2]["pk"]


def barred(net):
    """A start on a second description, which only the trusted channel can give. The first key no longer loads."""
    K = made(net).recover()
    K.p[1].first(desc=K.desc | dict(level=228))
    K.p[1].restart()
    return K.p[1].recover(data=K.data) is None


def hedge(net, hedges=False):
    """Bytes that the coordinator supplies, under an own key from pair keys. Five releases give the piece. With hedges the build takes such bytes under all rules."""
    K, a, row = made(net).recover(), net.alg, BUILD[1]
    K.p[1].hedges = hedges
    pairs, M, v = {j: K.p[j].keys[K.name]["pair"][1] for j in K.C}, [], []
    for c, z, x in releases(K, 1, 5, given=ZERO)[:5]:
        g = a.latent(hedged(net, pairs, 1, 1, (S3, 1, 4, x["r"]["run"]), ZERO), x["x"]["a"])
        n0, fine = a.draws(hedged(net, pairs, 1, 3, (x["r"]["pool"], x["b"]), ZERO), x["x"]["k"], row)
        M.append([fft(c), 40000 * fft(np.frombuffer(g)[:256]), fft(n0[0])]), v.append(fft(z - fine[0]))      # at each root the response is a sum of these three
    roots = [np.linalg.lstsq(np.array(M)[:, :, t], np.array(v)[:, t], rcond=None)[0][0] for t in range(256)]
    return (np.rint(ifft(np.array(roots))) == truth(K)).all()


# Table B: sent challenges
def other(L):
    """Admissible challenges that no steering gave."""
    L.picks = [next(dict(ct=y) for y in iter(lambda: L.net.rng.bytes(48), 0) if admissible(ml.sample_in_ball(PS, y))) for _ in L.picks]
    return [x["ct"] for x in L.picks]


def false_pick(net, mixed):
    K = lone(net, ("sent",))
    def score(L, ask):
        cts = other(L)
        [x.update(cts=cts) for x in ask.values()]
    return tries(net, lambda: Pool(K, 2, score=score, prove=lambda L, ask: [x.update(forms=()) for x in ask.values() if mixed]), "pick")


def beside(net):
    """The request to score carries c beside the true string."""
    K = lone(net, ("sent",))
    def score(L, ask):
        true = L.picks
        cs, L.picks = [ml.sample_in_ball(PS, y) for y in other(L)], true
        [x.update(cs=cs) for x in ask.values()]
    return tries(net, lambda: Pool(K, 2, score=score), "pick")


def late(net, how):
    """The cheaters choose the sum of attempt 3 after the honest pad has opened. With a free vector they make it zero, so the challenge is one that they knew before the pool.
    With a free seed they make its first cell a multiple of 256. With free sides or depth they hold two vectors under one root, and take the second where it gives the lesser string."""
    K, k, two = lone(net, ("sent",)), 3, how in ("places", "depth")
    zero = net.alg.steer(K.pub | dict(file=K.file, sn=K.sn[2]), ml.message_hash(K.pub["pk"], b"", b"m"), np.zeros(net.alg.n2, np.int64), BUILD[2])["ct"]

    def reveal(L, ask):      # a tree with two vectors for this attempt
        L.w, leaves = net.rng.integers(0, 2 ** L.row["bits"], net.alg.n2), L.trees[2][0]
        if how == "places":
            L.alt = tree(net, [L.leaf(2, k, L.w)] + leaves[1:], 2)
            L.trees[2] = L.alt
        if how == "depth":
            L.alt = tree(net, [ZERO] * 3 + [L.leaf(2, k, L.w)], 2)
            L.trees[2] = L.trees[2][:2] + [[net.hash("node", L.alt[-1][0], L.trees[2][1][1])]]
            L.trees[2][1] = [L.alt[-1][0], L.trees[2][1][1]]
        [x["roots"].update({2: L.trees[2][-1][0]}) for x in ask.values()]

    def score(L, ask):
        cells, bound, j = {j: w[k] for j, w in L.cells.items()}, L.picks[k], 9 if how == "extra" else 2
        if how == "seeds":
            first = L.seeds[2]
            while L.seeds[2] == first or L.opened(k)[0] % 256:
                L.seeds = L.seeds | {2: net.rng.bytes(32)}
        elif two:
            cells[2] = L.w
        else:
            L.seeds = L.seeds | ({9: ZERO} if how == "extra" else {})
            cells[j] = (cells.get(j, 0) - L.opened(k, cells)) % 2 ** L.row["bits"]
        L.late, L.picks[k] = cells, L.steer(L.opened(k, cells))
        L.use = not two or L.picks[k]["ct"] < bound["ct"]
        L.picks[k] = L.picks[k] if L.use else bound
        [x.update(cts=[y["ct"] if y else bytes(48) for y in L.picks]) for x in ask.values()]

    def prove(L, ask):
        again = tree(net, L.trees[2][0][:k] + [L.leaf(2, k, L.late[2])], 2)
        more = dict(roots=dict(roots=L.roots | {2: again[-1][0]}), places=dict(places=dict.fromkeys(S3, k) | {2: 0})).get(how, {})
        way = dict(roots=lambda: {2: path(again, k)}, places=lambda: {2: path(L.alt, 0)}, depth=lambda: {2: path(L.alt, k) + [L.trees[2][1][1]]}, extra=lambda: {9: [ZERO] * 2}).get(how, dict)()
        [x.update(cells=dict(L.late), paths=x["paths"] | way, **more) for x in ask.values()]
    done = tries(net, lambda: Pool(K, 2, reveal=reveal if two else lambda *a: 0, score=score, prove=prove, take=lambda L, a: a == k and L.use), "pick", 24)
    return done and (two or how == "seeds" or all((G[0]["x"]["pick"][k]["c"] == ml.sample_in_ball(PS, zero)).all() for G, _ in opened(net)))


def listed_root(net, how):
    """A false root at the place of the honest party, or its root at the place of a cheater, before the pad opens."""
    K = lone(net, ("sent",))
    def reveal(L, ask):
        j = 1 if how == "own" else 2
        L.cells[j] = [net.rng.integers(0, 2 ** L.row["bits"], net.alg.n2) for _ in L.cells[1]] if how == "own" else L.cells[1]
        L.trees[j] = tree(net, [L.leaf(1, k, w) for k, w in enumerate(L.cells[j])], 2)
        [x["roots"].update({j: L.trees[j][-1][0]}) for x in ask.values()]
    tries(net, lambda: Pool(K, 2, reveal=reveal), None, 4)
    return stray(net)


def two_roots(net):
    """Two honest parties on a plain row hold unlike roots of one cheater."""
    K = pair(net, ("sent",), (103,))
    def reveal(L, ask):
        L.w = [net.rng.integers(0, 2 ** L.row["bits"], net.alg.n2) for _ in L.cells[3]]
        L.alt = tree(net, [L.leaf(3, k, w) for k, w in enumerate(L.w)], 2)
        ask[2]["roots"][3] = L.alt[-1][0]
    def score(L, ask): ask[2]["cts"] = [L.steer(L.opened(k, {j: w[k] for j, w in L.cells.items()} | {3: L.w[k]}))["ct"] for k in range(4)]
    def prove(L, ask): ask[2]["cells"][3], ask[2]["paths"][3] = L.w[L.k], path(L.alt, L.k)
    return framed(net, lambda: Pool(K, 103, reveal=reveal, score=score, prove=prove))


def twice(net):
    L = Pool(lone(net, ("sent",)), 2)
    [L.K.p[j].approve(L.K.name, S3, b"m") for j in S3]
    L.bind(0, b"m"), L.score()
    first = L.o[1]
    other(L), L.score()
    a, b = [t for _, _, i, t in net.scores if i == 1]
    return all((x - y - s + t) % P == 0 for x, y, s, t in zip(first, L.o[1], a, b)) and a != b


def spikes(net):
    """One string for each root, whose challenge has the size 39 there, which about 2^56 calls of the hash reach. They serve all keys.
    Blocks try four roots, and then each root of a refused block. On three keys or more of forty a refusal falls on the root at which the rest is longest, and most refusals do."""
    for z in range(128):
        r, wave, c = rng("spike", z), np.cos(np.pi * (2 * z + 1) * np.arange(256) / 256 + 0.3), np.zeros(256, np.int64)
        while abs(abs(fft(c)[z]) - 39) > 0.5:
            at, c = r.choice(256, 49, False, np.cosh(3 * wave) / np.cosh(3 * wave).sum()), np.zeros(256, np.int64)
            c[at] = np.where(r.random(49) * (1 + np.exp(-6 * wave[at])) < 1, 1, -1)
        net.balls[flow(48, "spike", z)] = c
    hits = refused = 0
    for _ in range(40):
        K = Group(net, 3, 3, (2, 3)).deal([1], ("sent",))
        L, p, out, todo = Pool(K, 1, 64), K.p[1], [], [list(range(z, z + 4)) for z in range(0, 128, 4)]
        p.approve(K.name, S3, b"m")
        for L.b, zs in zip(range(64), todo):
            cm, cells = p.commit(run=L.run[1], b=L.b)
            root = tree(net, [L.leaf(1, k, w) for k, w in enumerate(cells)], 2)[-1][0]
            p.reveal(run=L.run[1], b=L.b, msg=b"m", cms={1: cm, 2: ZERO, 3: ZERO}, roots={1: root, 2: ZERO, 3: ZERO})
            if p.score(run=L.run[1], b=L.b, cts=[flow(48, "spike", z) for z in zs]) is None:
                out.append(zs[0]) if zs[0] == zs[1] else todo.extend([z] * 4 for z in zs)
        hits, refused = hits + (abs(fft(truth(K))[:128]).argmax() in out), refused + len(out)
    net.tally = refused, hits
    return hits >= 3 and refused < 2 * hits


def changed(net):
    K = pair(net, ("sent",))
    return framed(net, lambda: Pool(K, 3, prove=lambda L, ask: ask[2]["cells"].update({1: (ask[2]["cells"][1] + 1) % 2048})))


def scores(net, who):
    K = lone(net, ("sent",))
    return tries(net, lambda: Pool(K, 2, prove=raised(who, (1,))), "below", want=False)


# Table B: fewer verifiers. Party 1 checks 4 and 3, and party 2 checks 1 and 4.
def few(net, how):
    K = pair(net, ("few",))
    up = lambda L, x, j: x["pairs"].update({j: ((x["pairs"].get(j, (0, [0] * LINK))[0] + gap(L)) % P, x["pairs"].get(j, (0, [0] * LINK))[1])})
    def prove(L, ask): raised(2 if how == "listed" else 3, (1,))(L, ask), raised(3, (2,))(L, ask)
    def answer(L, ask):
        for j, x in ask.items():
            how == "window" or up(L, x, dict(extra=9, own=2, lists=j + 1).get(how, 3))
            x.update(dict(none=dict(f=0, replies={}), fewer=dict(f=1, replies={i: L.pr[i] for i in L.before(j, 1)}), missing=dict(replies={i: y for i, y in x["replies"].items() if i != 3}),
                          order=dict(order=(3 - j, 4, j, 3), replies={i: L.pr[i] for i in (4, 3 - j)})).get(how, {}))
    return tries(net, lambda: Pool(K, 3, prove=prove, answer=answer, only=(1, 2)), "below", want=False)


def link(net):
    K = pair(net, ("few",))
    return tries(net, lambda: Pool(K, 3, lie=LN2), "below")


def grafted(net):
    """A cheater proves on a leaf that it made after the toss."""
    K = pair(net, ("few",))
    def prove(L, ask):
        d, r, a = gap(L), L.mine(3), L.b * L.row["K"] + L.k
        r["coins"][a] = [(r["coins"][a][0] + d) % P] + [(m - l * d) % P for m, l in zip(r["coins"][a][1:], r["lam"])]
        r["blocks"][L.b]["o"][L.k] = (r["blocks"][L.b]["o"][L.k] + d) % P
        r["tree"] = r["tree"][:a] + [net.hash("leaf", L.id, 3, a, r["g"][a], r["e"]["kappa"], r["coins"][a], net.rng.bytes(32))] + r["tree"][a + 1:]
        raised(3)(L, ask)
    return tries(net, lambda: Pool(K, 3, prove=prove), "below", want=False)


def moved(net):
    """The share of the link of party 1 is changed in the list of party 2, and a cheater's share moves back."""
    K = pair(net, ("few",))
    def answer(L, ask): ask[2]["pairs"].update({j: (L.pairs[j][0], [(y + d) % P for y in L.pairs[j][1]]) for j, d in ((1, 1), (3, -1))})
    return framed(net, lambda: Pool(K, 3, answer=answer))


def altered(net, forms):
    """The share of the link is changed inside the reply of party 1."""
    K = pair(net, forms)
    def answer(L, ask): ask[2]["replies"][1] = L.pr[1] | dict(link=[(y + 1) % P for y in L.pr[1]["link"]])
    return framed(net, lambda: Pool(K, 3, answer=answer))


# Table B: short masks
def wraps(net, N):
    """The share is divided modulo q. Sixty releases show the signs of all entries that the scale divides."""
    K = Group(net, 3, N, (2, 3)).deal([N - 2], ("short",))
    D, M, v = N - 2, 0, 0
    rest = known(K) % D      # the scale is 1 or 2
    for c, z, _ in releases(K, N - 2, 60)[:60]:
        r = mid(D * z - ml.times(c, known(K) + Q * rest), P1)
        M, v = M + abs(fft(c)) ** 2, v + fft(c).conj() * fft(r)
    return ((ifft(v / M) / (D * mid(Q, P1)) > 0.5) == ((truth(K) < 0) & (rest == 0))).all()


def apart(net, form, sums=False):
    """Two honest parties hold unlike forms, and the coordinator serves each in its own. Gives True if no response shows, or with sums if the sum shows in each call."""
    K = pair(net, (form,))
    K.p[2].keys[K.name]["forms"] = ()
    base = dict(reveal=lambda L, x: x.update(roots=None, sums=L.sums), score=lambda L, x: x.update(cts=None, seeds=L.seeds), prove=lambda L, x: x.update(seeds=None, cells=None, paths=None))
    base = base if form == "sent" else dict(answer=lambda L, x: x.update(pairs=None, replies={i: y for i, y in L.pr.items() if i != 2})) if form == "few" else {}
    tries(net, lambda: Pool(K, 3, **{a: lambda L, ask, f=f: f(L, ask[2]) for a, f in base.items()}), None, 4)
    both = [(a, x, b, y) for (a, x), (b, y) in combinations(stripped(net), 2) if a["x"]["content"] == b["x"]["content"]]      # twice a response is an integer
    across = [(sum(mid(2 * v, t["ring"]) - mid(2 * t["z"], t["ring"]) for t, v in ((a, x), (b, y))) == 0).mean() > 0.9 for a, x, b, y in both]
    return across and all(across) if sums else not opened(net) and not any(across) and not net.named and (form == "sent" or len(both) >= 2)


def honest(net, make, rows):
    K = make(net)
    for p in K.p.values():
        p.restart()
    K.recover() if K.name[0] != "deal" else (K.ask(K.p, "load", lambda j: dict(name=K.name)), K.installed())
    count = [len(list(Pool(K, r, 6).sign())) for r in rows]
    return min(count) >= 2 and len(opened(net)) == sum(count) and not stray(net) and not net.refused and not net.named


TWO = "one of two sums under a root, picked"
TABLE = (("forms", "forms from the key: a release on a false challenge, and the signs of a share", [play(false_pick, True), play(signs, "request")]),
         ("integers", "shares as integers, against a last share by difference at a cheater: the signs with no release", [play(by_difference, "whole"), play(by_difference, "residue")]),
         ("integers, whole sum", "shares as integers with the test on their sum, against residues at all: the signs of a share", [play(signs, "all"), play(signs, "all", "residue")]),
         ("tag forms", "the tag covers the forms: the same", [play(signs, "store")]),
         ("no form made", "no form on a key with no such field: the same, and wraps of a share", [play(signs, "no field"), play(wrapped, "wish")]), ("kept at deal, kept at load", "residues under short masks only, at both ends: wraps of a share", [play(wrapped, "off")]),
         ("own forms", "a build runs the forms of its key: the same", [play(wrapped, "build")]),
         ("maker", "an honest maker: the adversary names four bits of rho", [play(chosen, "seed")]), ("maker link", "a private link to it: the same", [play(chosen, "seed")]),
         ("one ask", "one ask for all files: the network picks a class of rho", [play(chosen, "ask")]), ("fixed time", "a fixed time of the reply: the same", [play(chosen, "time")]),
         ("one description", "one description for a seed: the first key no longer loads", [play(barred)]), ("rising word", "a number in the word of the group: a key that was given up is taken", [play(replayed)]),
         ("all sign", "N = T: a release on a share that the test did not read", [play(more_holders)]),
         ("class, scale", "the class of a row, with the scale 1: the piece modulo 2", [play(halves)]),
         ("records", "rows from the build: a release below the window", [play(level_zero)]), ("variances", "variances from the class: the piece is zero", [play(narrow)]),
         ("variances", "the same with a narrow piece that is not zero: the piece, from its image", [play(sparse)]),
         ("level", "one of the two sets of the argument: a release below the window", [play(weak, False)]),
         ("pid level", "pid hashes the set of the argument: an honest party is named", [play(unlike)]),
         ("pid level, test at check", "the same, with the test in Check: a release below the window", [play(weak, True)]),
         ("pid list", "pid hashes the list: twelve verdicts on pieces", [play(verdicts, "later")]), ("each row", "the key check at each row: the same", [play(verdicts, "first")]),
         ("redraw, key check", "the redraw, with (V9): a release on a piece that failed", [play(unchecked)]),
         ("g recorded, record at recover, approval name", "both records of g, with gid in approvals: a release with no approval", [play(copied, "same")]),
         ("record at recover, approval name", "the record at Recover, with gid in approvals, on a new disk: the same", [play(copied, "after"), play(copied, "before")]),
         ("trusted group", "pid and gid at an outsider: it takes a key of strangers", [play(planted)]),
         ("fresh bytes", "secret bytes on a key with no own key: the piece", [play(hedge)]), ("own key", "on a build with the hedge, an own key from the root: the same", [play(hedge, True)]),
         ("roots in content", "the content hashes the roots: an honest party is named", [play(two_roots)]),
         ("one score", "one score for an attempt: differences of scores", [play(twice)]), ("expand", "c from the string: a release on a free challenge", [play(beside)]),
         ("admissible", "admissible challenges only: refusals at the root at which the rest is longest", [play(spikes)]),
         *((rule, text + ": a release on %s after the pad opened" % dict(seeds="a sum picked among seeds", places=TWO, depth=TWO).get(how, "the sum zero, set"), [play(late, how)]) for rule, text, how in (
             ("one each", "one seed, vector and path for each member", "extra"), ("seeds", "seeds open their commitments", "seeds"), ("paths", "vectors open to their roots", "paths"),
             ("kept roots", "roots from memory", "roots"), ("places", "sides from k", "places"), ("depth", "the depth from the row", "depth"))),
         ("pick", "the steering gives the kept string: a release on a false challenge", [play(false_pick, False)]),
         ("score count", "one score for each member: a release below the window", [play(scores, 9)]), ("own score", "the own score from memory: the same", [play(scores, 1)]),
         ("no name at prove", "no name at Prove: an honest party is named", [play(changed)]),
         *((rule, text + ": a release below the window", [play(few, x) for x in how.split()]) for rule, text, how in (
             ("pairs", "one pair for each member", "extra"), ("own pair", "the own pair", "own"), ("window", "the window on the list", "window"), ("verifiers", "T - 1 verifiers", "none fewer"),
             ("order", "the order of the set", "order"), ("replies", "a reply from each", "missing"), ("proofs", "the proofs", "false"), ("listed pair", "proofs on the listed pair", "listed"),
             ("label list", "the list in the label", "lists"))),
         ("leaves", "leaves open to their roots: a release below the window", [play(grafted)]),
         ("link sum", "the sum of the links: a release below the window", [play(link)]), ("no name at answer", "no name at Answer: an honest party is named", [play(moved)]),
         ("one ring", "the response in one ring: the signs of a share", [play(wraps, 3), play(wraps, 4)]))
COPIED = [play(copied, x) for x in ("same", "after", "before")]
IDLE = (*((rule, text, [p for y in ("whole", "residue") for p in (play(signs, "all", y), play(by_difference, y))]) for rule, text in (("whole sum", "the test on the sum alone"), ("range", "the range of a share"))),
        ("integers", "the rule on integers alone, against residues at all", [play(signs, "all"), play(signs, "all", "residue")]),
        ("integers", "the rule on integers, if the honest share is the one by difference", [play(signs, "first"), play(signs, "first", "residue")]),
        ("pid level", "pid on the set of the argument alone, for the window", [play(weak, True)]),
        ("record at recover, approval name", "the record at Recover and gid in approvals, on the same disk", [play(copied, "same")]),
        ("kept at deal", "the test on residues at the dealer alone", [play(wrapped, "off")]), ("kept at load", "this test at a load alone", [play(wrapped, "off")]),
        ("missing ends", "the end of a deal at a missing reply", [play(chosen, x) for x in ("seed", "ask", "time")]),
        ("class", "the class alone", [play(halves)]), ("scale", "the scale alone", [play(halves)]), ("test at check", "the test in Check alone", [play(weak, True), play(verdicts, "later")]),
        ("redraw", "the redraw alone", [play(unchecked)]), ("key check", "(V9) alone", [play(unchecked)]), ("g recorded, approval name", "the first record of g and gid in approvals", COPIED),
        ("g recorded, record at recover", "both records of g", COPIED), ("approval name", "gid in approvals, beside a second key of the description", [play(second)]),
        ("own root", "the own root", [play(listed_root, "own")]), ("leaf name", "the names in a leaf", [play(listed_root, "copy"), play(late, "places")]),
        ("label pool", "the pool in the label", [play(few, "lists")]),
        ("no name at answer", "the rule on names at Answer, by a change inside a reply", [play(altered, x) for x in ((), ("sent",), ("few",))]))
HONEST = [*(play(honest, lambda n, f=f, k=k: Group(n, 3, 4, (3, 4)).deal([2, 3, 103], f, k, wide=True), (2, 3, 103)) for f, k in (((), "whole"), *(((x,), "whole") for x in ALL), (ALL, "whole"), (ALL, "residue"))),
          play(honest, lambda n: Group(n, 2, 3, (3,)).deal([4, 5], ALL), (4, 5)), play(honest, lambda n: made(n, (1, 101), level=228).recover(), (1, 101))]
APART = [play(apart, x) for x in ALL]

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, HONEST, World)
    print("     strings with a spike on 120 keys: %d roots with a refusal, %d of them the longest root of their key" % tuple(sum(np.array((spikes(n), n.tally)[1]) for n in (World(i, ["admissible"]) for i in range(3)))))
    print("     the size 39 at a root, by Chernoff's exponent for 49 terms at uniform angles: a chance near 2^-%.0f (computed)" % max((39 * t - 49 * log(np.i0(t))) / log(2) for t in np.arange(0, 8, 0.01)))
    print("     runs of 40 in which three keys lie in the class, with no rule on asks and with none on the time: %s" % [sum(bool(chosen(World(i, [rule]), how)) for i in range(40)) for how, rule in (("ask", "one ask"), ("time", "fixed time"))])
    print("     wraps that the hidden piece moves on the first key with one: %s" % [wrapped(n := World(i, rules), how) and int(n.tally) for i, rules, how in ((1, ["no form made"], "wish"), (0, ["kept at deal", "kept at load"], "off"), (0, ["own forms"], "build"))])
    check("unlike forms at two honest parties: no response shows and nobody is named, for each form (with sent challenges the view ends each block)", all(p(World(7)) for p in APART))
    (short := World(7)).half = 2 ** 8
    check("control: with masks of 16 bits the sum shows across the two rings", play(apart, "short", True)(short) and not play(apart, "short", True)(World(7)))
    spec = importlib.util.spec_from_file_location("reference", REFERENCE / "glaze_centred.py")
    spec.loader.exec_module(ref := importlib.util.module_from_spec(spec))
    D, E, rho = ref.H("glaze/test-t", b"1"), ref.H("glaze/test-x", bytes([65])), bytes([1]) * 32
    t0, mu, x = np.array([(D.below(Q) + 4095) % 8192 - 4095 for _ in range(1536)]), E.read(64), np.array([E.u64() % 2048 for _ in range(1536)])
    got = [steer_full(f, rho, t0, mu, x, dict(bits=11, size=z, dev=(0, d)))["ct"][:8].hex() for f, z, d in (((REFERENCE / "glaze-centred-reduced.bin").read_bytes(), 17, 29000), (None, 18, 24000))]
    check("the steering gives the vectors of the specification on rows 12 and 110: %s" % got, got == ["384571f311722e83", "6b492ca9d0f4e78d"])
    check("the string of zero bytes is not admissible", not admissible(ml.sample_in_ball(PS, bytes(48))))
    for text, make, rows in (("Rime's key generation at 8 of 8", lambda n: Group(n, 8, 8).generate([17, 112]).recover(), (17, 112)), ("all three forms, four signers at 3 of 4 on a row of the toy", lambda n: Group(n, 3, 4).deal([6], ALL, "residue", wide=True), (6,))):
        net = World(3, full=True)
        net.plant = rho      # the seed for which the file was made
        K = make(net)
        for r in rows:
            count = dict(calls=0, signed=0, verified=0, forged=0, short=0, uncentred=0)
            while count["signed"] < 6:
                L, msg = Pool(K, r, 3), net.rng.bytes(8)
                for pick, z in L.sign(msg):
                    sig, z = L.combine(pick, z.values()), list(z.values())
                    for name, add in dict(calls=1, signed=sig, verified=sig and ml.stock_verify(PS, K.pub["pk"], b"", msg, sig), forged=sig and ml.stock_verify(PS, K.pub["pk"], b"", msg + b"x", sig),
                                          short=L.combine(pick, z[1:]), uncentred="short" in K.forms and (L.combine(pick, z, ("U",)) or L.combine(pick, z, ("u0",)))).items():
                        count[name] += bool(add)
            check("full size, %s, row %d: %s" % (text, r, count), count["verified"] == count["signed"] and count["forged"] == count["short"] == count["uncentred"] == 0 and not net.refused)
