"""Moves of a corrupt member with the coordinator against the verifier, for the toy of the batch proof. Most plays give True if an honest member called the pool ready on values that the extractor did not name, that break the relation or that differ from the inputs.
In copied, moved, pick with late and the play on sums in the statement it is enough that the proof passed, and the four sums may then end the pool. longer and big_sum ask for a ready pool on a second string for true values.
steered, relisted and own(1) ask for a ready pool in which eight values of the cheater have one sign, and own(2) and own(3) only that the honest member goes on at Prove. foreign asks that the proof passes and the four sums end the pool.
With take=0, pick is a control: it gives True if the pool is ready, nothing is lost and the extractor lists two code words."""
from _pooled_batch_parties import *

EVEN = np.arange(1 << LEN + RATE) % 2 == 0
S = Setup()


def play(passed=None, **how):
    def go(net):
        c = Cheat(net)
        return (c.run(**how) or bool(passed) and net.refused[-1][2] == passed) and c.lost()
    return go


def far(two): two[U][0] += 3                                  # breaks (R4) alone
def wide(two): two[R1][0], two[R2][0] = two[R1][0] + 32, two[R2][0] - 1      # a limb past its range
def site(name, change=far, **more): return play(two=change, site=name, **more)


def side(part, i, by, *more):
    """Adds to value i of a part of the side column."""
    def change(one):
        for q, j, d in ((part, i, by),) + more:
            one[1][PLACE[S.at(q, j) + np.arange(len(S.ranges[q]))]] = split(S.ranges[q], S.value(one[1], S.ranges[q], S.at(q, j)) + d)
    return change


def sign_two(net):
    """(R1): b is 2 or 3 on a filler, with an index past 2^12."""
    def one(a): a[0][PLACE[100]] += 2**INDEX
    def two(b): b[B][PLACE[100]] += 2
    return play(one=one, two=two)(net)


def small(net, **how):
    """All values in the shell next to zero."""
    c = Cheat(net)
    return c.run(index=lambda a: np.full(ROWS, 2 ** (INDEX - 1) - 1), **how) and c.lost()


def spread_key(net):
    """(R6): a key whose spectrum passes the cap on its deviation, with a slack of zero."""
    c, z = Cheat(net), np.exp(1j * np.pi * np.outer(2 * np.arange(N) + 1, np.arange(N)) / N)
    real = (z.conj().T @ np.sqrt((z @ whole([256, 80, 0, 0])).real * 2**SC + 0j)).real / N
    c.key = [256, 80, 0, 0], real, [round(x) for x in real[:4]]
    return c.run(one=lambda a: a[1].__setitem__(PLACE[S.at(3, 0) + np.arange(3)], 0)) and c.lost()


def cell(column):
    """A size two cells off its shell, with a negative limb."""
    def two(b):
        x = next(x for x in S.block(0) if 2 <= b[A][x] <= 12)
        at, a = b[LO][x] + b[D1][x] + (b[D2][x] << LIMB), b[A][x] + (2 if column > D2 else -2)
        gaps = at - S.lo[a], S.hi[a] - at
        move = ring(whole(c.key[2]), (np.arange(N) == x) * (a - b[A][x]) * (1 - 2 * b[B][x])) + (b[U][:N] << STEP) + (b[R2][:N] << LIMB) + b[R1][:N]
        low = (move - 400) % 2**STEP + 400
        b[U][:N], b[R2][:N], b[R1][:N] = move - low >> STEP, low >> LIMB, low % 2**LIMB
        b[A][x], b[LO][x], b[D1:U, x] = a, S.lo[a], [y for g in gaps for y in (g % 32, g >> 5)]
        if column in (D1, D3):
            b[column][x], b[column + 1][x] = min(gaps), 0
    def go(net):
        nonlocal c
        c = Cheat(net)
        return c.run(two=two) and c.lost()
    c = None
    return go


def high_limb(two): two[U][0], two[R2][0] = two[U][0] - 2, two[R2][0] + 64
def low_input(one): one[1][PLACE[S.lows[0]]] += 100


def shell_off(two):
    """A size that is not that of the index, on a filler."""
    two[A][PLACE[100]] += 5


def big_latent(net):
    """A dither whose remainder passes its range through u'."""
    def two(b): b[U][S.dither(0)] += 64
    return play(two=two)(net)


def among_latents(net):
    """A limb past its range, which the cheater counts at the row of latents with its value, whether tags are kept or not."""
    c = Cheat(net)
    def counts(b): b[DATA:].reshape(-1)[PLACE[c.s.rows.index((int(b[R1][0]), 0, 0, 2))]] += 1
    return c.run(two=wide, counts=counts) and c.lost()


def false_triple(name):
    """With an error on the product W (W + 2^12), an index has two shells where its shift is 2^11 or more and one elsewhere, and the cheater sets each sign to plus."""
    k = 2 ** (INDEX - 2)
    def go(net):
        c = Cheat(net)
        def one(a): a[0][:] = k
        return c.run(one=one, index=lambda a: c.shifts % 2 ** (INDEX - 1), false=(c.s.products - 2, k * (2**INDEX - k)), site=name) and c.lost()
    return go


def two_words(c, i, a, b, extra=(), fit=False):
    """A tree that holds a on even points and b on odd ones, with the value of a."""
    if fit:
        z = c.net.o.stream("outside", c.ctx[i], b"").e()
        b[0][USED:USED + 4] = (b[0][USED:USED + 4] + solve(powers(z, USED + 4)[USED:].T, (joined(a, z) - joined(b, z)).v)[0][:, 0]) % p
    ta, tb = (encode(LEN, RATE, short(x) + [v[:, k] for v in extra for k in range(4)]) for x in (a, b))
    return Commit(c.net, c.ctx[i], a, extra, np.where(EVEN[:, None], ta, tb))


def pick(i, fit=False, take=1, late=False, budget=1 << 22):
    """Two code words under one root. The maker proves on word take, in tree 1 (i = 0) or in tree 2 (i = 1), and searches for positions among the points of this word.
    It sends the inputs of this word at Input, before the weights. With late it sends those of the other word there, and turns to word take after the weights."""
    def go(net):
        c = Cheat(net)
        ones = [c.one(), c.one()]
        c.list(two_words(c, 0, *ones, fit=fit) if i == 0 else Commit(net, c.ctx[0], ones[take]))
        c.trees[0].long = ones[take]
        twos, extra = [c.two(ones[take]), c.two(ones[take])], masks(c.s, c.d)
        c.input(two_words(c, 1, *twos, extra, fit) if i else Commit(net, c.ctx[1], twos[take], extra), c.s.held_inputs(ones[take], twos[take ^ late]))
        c.trees[1].long, c.st.sums = twos[take], c.s.sums(c.weights, c.s.held_inputs(ones[take], twos[take]))
        ready = c.check(prove(net, c.st, c.trees, want=EVEN ^ bool(take), budget=budget)[0]) or late and net.refused[-1][2] == "four sums"
        return ready and (c.lost() if take else not c.lost() and c.sizes[i] == 2)
    return go


def thin(net):
    """A first tree that holds a witness on 700 of 2,048 points, under the extractor's 724, and a search of 2^18 calls for positions. With the work it wins once in 130 runs."""
    c = Cheat(net)
    a = c.one()
    word = encode(LEN, RATE, short(a))
    word[700:] = c.d.fs(len(word) - 700, 2 * PARTS)
    c.list(Commit(net, c.ctx[0], a, word=word))
    c.input(Commit(net, c.ctx[1], c.two(a), masks(c.s, c.d)))
    return c.check(prove(net, c.st, c.trees, want=np.arange(len(word)) < 700, budget=1 << 18)[0]) and c.lost()


def late_first(send=False):
    """The first tree is made after the toss, with indices that give small values."""
    def go(net):
        c = Cheat(net)
        c.list(listed=lambda theirs: bytes(48))
        a = c.one(lambda a: a.__setitem__(0, (2 ** (INDEX - 1) - 1 - c.shifts) % 2**INDEX))
        c.trees[0] = Commit(net, c.ctx[0], a)
        c.input(Commit(net, c.ctx[1], c.two(a), masks(c.s, c.d)))
        more = dict(lists=[c.entries[:-1] + [c.trees[0].listed], c.digests]) if send else {}
        return c.check(prove(net, c.st, c.trees)[0], **more) and c.lost()
    return go


def nearest(basis, target):
    """Lattice reduction in small dimension, then rounding."""
    b, k = basis.astype(object), 1
    while k < len(b):
        for j in reversed(range(k)):
            r = np.linalg.qr(b[:k + 1].astype(float).T)[1] if j == k - 1 or t else r
            t = round(r[j, k] / r[j, j])
            b[k] -= t * b[j]
        r = np.linalg.qr(b[:k + 1].astype(float).T)[1]
        if r[k, k] ** 2 + r[k - 1, k] ** 2 < 0.75 * r[k - 1, k - 1] ** 2:
            b[[k - 1, k]], k = b[[k, k - 1]], max(k - 1, 1)
        else:
            k += 1
    q, r = np.linalg.qr(b.astype(float).T)
    for j in reversed(range(len(b))):
        target = target - round(target.astype(float) @ q[:, j] / r[j, j]) * b[j]
    return target


def fit_dithers(s, a, b, weights, sums):
    """Moves 20 dithers inside their room until the four sums of (R8) take these values."""
    rows = [s.dither(n) for n in range(20)]
    b[R1][rows], b[U][rows] = 0, 32
    one, kernel = solve(weights[2][:, :20] * 2**LIMB % p, np.array(sums) - s.sums(weights, s.held_inputs(a, b)))
    move = nearest(np.concatenate([np.eye(20, dtype=np.int64)[:4] * p, kernel.T]), one[:, 0].astype(object)).astype(np.int64) + 1024
    b[R1][rows], b[U][rows] = move % 32, move >> 5


def late_second(net):
    """A false latent enters the shares. The second tree is made after the weights, with dithers that meet the four sums."""
    c = Cheat(net, nonces=20)
    s, a = c.s, c.one()
    c.list(Commit(net, c.ctx[0], a))
    b = c.two(a)
    x = s.held_inputs(a, b)
    x[0] += 100
    c.input(inputs=x, listed=bytes(48))
    fit_dithers(s, a, b, c.weights, c.st.sums)
    count(s, a, b, looks(net))
    c.trees[1] = Commit(net, c.ctx[1], b, masks(s, c.d))
    return c.check(prove(net, c.st, c.trees)[0]) and (s.held_inputs(a, b) != x % p).any()


def early_alpha(net):
    """Counts that are fitted to alpha and beta cover a limb past its range."""
    c = Cheat(net)
    d = net.o.stream("challenge", net.o("transcript", Statement(c.s, c.pool, c.me, b"", 0, 0, [], 0).start(net), b""))
    alpha, beta = d.es(2)
    inv = lambda v: (alpha - v - beta**3).inv()
    def counts(b):
        at = PLACE[LAST + 1:LAST + 5]
        b[DATA:].reshape(-1)[at] = (b[DATA:].reshape(-1)[at] + solve(arr([inv(v) for v in range(4)]).T, inv(int(b[R1][0])).v)[0][:, 0]) % p
    return c.run(two=wide, counts=counts) and c.lost()


def raw_leaves(net):
    """The first short column of indices is zero with its random block, and each leaf of the first tree holds p in place of this zero."""
    c = Cheat(net)
    a = c.one()
    a[0][:1 << LEN] = 0
    word = encode(LEN, RATE, short(a))
    word[:, 0] += p
    c.list(Commit(net, c.ctx[0], a, word=word))
    c.input(Commit(net, c.ctx[1], c.two(a), masks(c.s, c.d)))
    return c.check(prove(net, c.st, c.trees)[0]) and c.lost()


def longer(net): return Cheat(net).run(sent=lambda proof: proof + b"\0")


def given(field):
    """A request names shifts, weights or numbers."""
    def go(net):
        c = Cheat(net)
        a = c.one()
        c.list(Commit(net, c.ctx[0], a))
        true, zero = c.shifts, tuple(0 * w for w in link(net, c.s, b""))
        if field == "shifts":
            c.shifts = (2 ** (INDEX - 1) - 1 - a[0]) % 2**INDEX
        b = c.two(a, far if field == "shape" else None)
        x = c.s.held_inputs(a, b)
        x[0] += 100 * (field == "weights")
        c.input(Commit(net, c.ctx[1], b, masks(c.s, c.d)), x, weights=zero if field == "weights" else None)
        more = dict(shifts=c.shifts)
        if field == "shape":
            c.st.s, more = Setup(positions=0), dict(shape=(256, 0))
        ready = c.check(prove(net, c.st, c.trees, "first values" if field == "shape" else None)[0], **more)
        c.shifts = true
        return ready and c.lost()
    return go


def copied(net):
    """The cheater lists the digests of an honest member, and hands back its sums and proof."""
    c = Cheat(net, simulated=True)
    c.list(listed=lambda theirs: theirs[0][:48])
    c.input(inputs=np.zeros(c.s.inputs, np.int64), listed=c.second[0][0])
    c.st.sums = c.proved[0][0]
    return (c.check(c.proved[0][1]) or net.refused[-1][2] == "four sums") and c.lost()


def moved(net):
    """An honest proof of one pool is shown in another, at the place of its maker. The coordinator lists the digests of the first pool there at Toss and at Prove, and names its shifts and weights."""
    a = Cheat(net)
    a.run()
    x, pool = net.rng.bytes(32), net.session(a.s, [0, 2])
    h = Member(net, pool, a.s, 2, [0, 2])
    mine = h.list()
    secret = h.toss(entries=[a.entries[0][:48] + pledge(net, pool, 0, x), mine])
    digest, opened = h.input(secrets=[x, secret])
    sums, proof = h.prove(digests=[a.digests[0], digest], opened=opened, weights=a.weights)
    return h.check(sums=[a.proved[0][0], sums], proofs=[a.proved[0][1], proof], shifts=shifts(net, a.tossed, 0)) == "ready" or net.refused[-1][2] == "four sums"


def restated(honest):
    """The sums of honest 0 move, and a false input passes at the last honest member, which alone is asked. With two honest members this is a second statement on the digests of honest 0."""
    def go(net):
        c = Cheat(net, honest=honest)
        a = c.one()
        c.list(Commit(net, c.ctx[0], a))
        b = c.two(a)
        x = c.s.held_inputs(a, b)
        c.input(Commit(net, c.ctx[1], b, masks(c.s, c.d)), x + 100 * (np.arange(len(x)) == 0))
        error, c.st.sums = np.array(c.st.sums) - c.s.sums(c.weights, x), c.s.sums(c.weights, x)
        proof, theirs = prove(net, c.st, c.trees)[0], [([int(t) for t in (c.proved[0][0] + error) % p], c.proved[0][1])] + c.proved[1:]
        return c.check(proof, to=honest - 1, theirs=theirs) and error.any() and c.lost()
    return go


def forged(net):
    """A new proof for moved sums under the roots of an honest member, by the steps of the simulator with no leaf set."""
    c = Cheat(net, honest=2, simulated=True)
    a = c.one()
    c.list(Commit(net, c.ctx[0], a))
    b = c.two(a)
    x = c.s.held_inputs(a, b)
    c.input(Commit(net, c.ctx[1], b, masks(c.s, c.d)), x + 100 * (np.arange(len(x)) == 0))
    error, c.st.sums, old = np.array(c.st.sums) - c.s.sums(c.weights, x), c.s.sums(c.weights, x), c.proved[0][1]
    st = Statement(c.s, c.pool, 0, c.view, shifts(net, c.tossed, 0), c.weights, [int(t) for t in (c.proved[0][0] + error) % p], [c.entries[0][:48], c.digests[0]])
    trees = [Blank(net, b"", c.d) for _ in range(2)]
    for i, t in enumerate(trees):
        t.sets, t.tree.root, t.value = False, old[64 * i:64 * i + 48], E(np.frombuffer(old[64 * i + 48:64 * i + 64], "<u4"))
    return c.check(prove(net, c.st, c.trees)[0], to=1, theirs=[(st.sums, simulate(net, st, trees, c.d)), c.proved[1]]) and error.any() and c.lost()


def larger_mean(net):
    """The request names a larger mean of Gamma."""
    c = Cheat(net)
    true, c.s = c.s, Setup(mean=300)
    c.key = c.s.key(net.rng)
    ready, c.s = c.run(shape=(300, POSITIONS)), true
    return ready and c.lost()


def steer(c, a, view):
    """A secret x for which the toss on view(x) gives the eight values of the first latent one sign."""
    signs = lambda x: ((a[0] + shifts(c.net, view(x), c.me))[:N] >> INDEX - 1) % 2
    return next(x for x in (i.to_bytes(32, "little") for i in range(1 << 12)) if not signs(x).any())


def one_sign(c, a):
    """Input, Prove and Check on true values. True if the pool is ready and the eight values that the extractor named have one sign, which a fair toss gives once in 256."""
    if not c.input(Commit(c.net, c.ctx[1], c.two(a), masks(c.s, c.d))):
        return False
    return c.check(prove(c.net, c.st, c.trees)[0]) and not c.lost() and not c.held[1][B][:N].any()


def steered(net):
    """The cheater opens another secret than the one that it pledged."""
    c = Cheat(net)
    a = c.one()
    return c.list(Commit(net, c.ctx[0], a), secret=lambda c: steer(c, a, lambda x: after(net, c.view, *c.secrets, x))) and one_sign(c, a)


def own(turn):
    """At the place of an honest member the coordinator puts a pledge and a secret of its own (1), another first digest beside the true pledge (2) or another second digest (3)."""
    def go(net):
        c = Cheat(net)
        h, x = c.hs[0], bytes(32)
        mine, theirs = h.list(), bytes(48) + pledge(net, c.pool, 1, x)
        if turn == 1:
            a = c.one()
            c.trees[0] = Commit(net, c.ctx[0], a)
            entries = lambda x: [mine[:48] + pledge(net, c.pool, 0, x), c.trees[0].listed + pledge(net, c.pool, 1, x)]
            view = lambda x: after(net, net.o("start", c.pool), *entries(x))
            x = steer(c, a, lambda x: after(net, view(x), x, x))
            c.entries, c.view = entries(x), view(x)
            c.read(0, c.trees[0].listed)
            return h.toss(entries=c.entries) is not None and c.toss([x, x]) and one_sign(c, a)
        secret = h.toss(entries=[mine if turn == 3 else bytes(48) + mine[48:], theirs])
        if secret is None:
            return False
        listed, d = h.input(secrets=[secret, x])
        return h.prove(digests=[bytes(48) if turn == 3 else listed, bytes(48)], opened=d) is not None
    return go


def false_input(**how): return play(inputs=lambda x: x + 100 * (np.arange(len(x)) == 0), **how)


def relisted(net):
    """A second list after the honest secret has shown, with a pledge on another secret."""
    c = Cheat(net)
    h, a = c.hs[0], c.one()
    c.trees[0], mine = Commit(net, c.ctx[0], a), h.list()
    entries = lambda x: [mine, c.trees[0].listed + pledge(net, c.pool, 1, x)]
    secret, view = h.toss(entries=entries(c.secret)), after(net, net.o("start", c.pool), *entries(c.secret))
    c.read(0, c.trees[0].listed)
    x = steer(c, a, lambda x: after(net, after(net, view, *entries(x)), secret, x))
    c.entries, c.view = entries(x), after(net, view, *entries(x))
    return h.toss(entries=c.entries) is not None and c.toss([secret, x]) and one_sign(c, a)


def big_sum(net):
    """A second string for one sum: t + p. Here it fits the 4 bytes for each t. In the 9 bytes of the specification it fits for 45 in 524,243 values of t."""
    c = Cheat(net)
    a = c.one()
    c.list(Commit(net, c.ctx[0], a))
    c.input(Commit(net, c.ctx[1], c.two(a), masks(c.s, c.d)))
    c.st.sums = [c.st.sums[0] + p] + c.st.sums[1:]
    return c.check(prove(net, c.st, c.trees)[0])


def foreign(simulated):
    """Toward honest 0 the coordinator puts trees of its own at the place of honest 1. True if the proof there passes and only the four sums end the pool."""
    def run(net):
        c = Cheat(net, honest=2, simulated=simulated)
        h, s, ones, trees, xs, secrets = c.hs[0], c.s, {}, {}, {}, {1: b"c" * 32, 2: b"d" * 32}
        keys = {i: s.key(net.rng) for i in (1, 2)}
        for i in (1, 2):
            ones[i] = first(s, keys[i], c.d)
            blind(ones[i], c.d)
            trees[i] = [Commit(net, context(net, c.pool, i, 1), ones[i])]
        entries = [h.list()] + [trees[i][0].listed + pledge(net, c.pool, i, secrets[i]) for i in (1, 2)]
        opened = [h.toss(entries=entries), secrets[1], secrets[2]]
        view = after(net, after(net, net.o("start", c.pool), *entries), *opened)
        own, masked = h.input(secrets=opened)
        for i in (1, 2):
            two = second(s, keys[i], ones[i], shifts(net, view, i), c.d)
            count(s, ones[i], two, looks(net))
            blind(two, c.d)
            trees[i].append(Commit(net, context(net, c.pool, i, 2), two, masks(s, c.d)))
            xs[i] = s.held_inputs(ones[i], two)
        digests, total = [own, trees[1][1].listed, trees[2][1].listed], (masked + xs[1] + xs[2] - net.masks[c.pool][2]) % p
        t, proof = h.prove(digests=digests, opened=total)
        later = after(net, view, *digests, pack(total))
        w = link(net, s, later)
        st = {i: Statement(s, c.pool, i, later, shifts(net, view, i), w, s.sums(w, xs[i]), [entries[i][:48], digests[i]]) for i in (1, 2)}
        out = h.check(sums=[t, st[1].sums, st[2].sums], proofs=[proof] + [prove(net, st[i], trees[i])[0] for i in (1, 2)])
        return out is None and net.refused[-1][2] == "four sums"
    return run
