"""The forms of joined Glaze with no code as messages, with the tests of Tables A to C of proofs/glaze-joined.md.

Run: python3 glaze_joined_inputs.py   (from code/calc/variants; needs numpy, numba and cryptography; about two minutes)
A lying coordinator beside T - 1 cheaters, at 3 of 5, 3 of 3 and 5 of 5, on classes and rows that only the toy admits. All values have ML-DSA-87's full size,
and a stock verifier judges each forgery. Some plays also take another build, a new disk, a lost record, a copy, a sampler that fails often, or a changed store, which lies outside the model.
Each move must fail under all rules and work with the rules of its row dropped (_glaze_made.py says what is ideal).
"""
from _glaze_made_eight import *

BUILD |= {"3/5u": klass(3, 5, 3.703, {1: 11.53, 2: 6.393}, 0, {3: (95000, 18000, 0.040, 0.7, 3, 1.65), 5: (95000, 18500, 0.0213, 0.7, 3, 0.40)}),
          "3/3t": klass(3, 3, 1, {}, 0, {3: (95000, 18000, 0.0293, 0.7, 3, 1.0)})}      # rows on which many rests fail
BUILD["3/5w"] = BUILD["3/5"] | dict(wide=40009)
LOW, HIGH, Q = (1, 2), (4, 5), rime("_mldsa").Q
both = lambda body, *a, **b: [play(body, C, *a, **b) for C in (LOW, HIGH)]
classes = lambda body, *a, **b: [play(body, *a, cls=x, **b) for x in ("3/5", "3/5c")]


def crowd(net, C, cls="3/5", how="eight", build=(), hosts=(), **d):
    kind = type("Built", (Rime if how == "rime" else Eight,), dict(build))
    return Made(net, kind, describe(cls, "rime" if how == "rime" else "eight", further=kind.further, **d), C, hosts)


def made(net, C, cls="3/5", how="eight", hooks=(), **a): return getattr(crowd(net, C, cls, how, **a), how)(**dict(hooks))
def lone(K): return K.near(min(K.net.good))
def run(K, S, count=2, **a): return list(K.releases(S, b"m", count, **a))
def late(net): return any(not (x[3] and x[5]) for x in net.verdicts)
def until(net, C, body, tries=40): return any(play(body)(net) for _ in range(tries))


def state(K, j): return K.p[j].gen["key"] if K.p[j].gen else K.p[j].keys[K.name]
def seeds(K): return {U: x for c in K.C for U, x in state(K, c)["seeds"].items()}
def pieces(K, held): return sum(K.p[K.C[0]].draw(state(K, K.C[0]) | dict(seeds={U: x}), "piece", U, K.desc["var"]["alpha"])[0] for U, x in held.items()) + np.zeros(N1 + N2, np.int64)
def hidden(K): return (lambda U: K.p[U[0]].draw(state(K, U[0]), "piece", U, K.desc["var"]["alpha"]))(tuple(sorted(K.net.good)))      # for the judge only


# The description.
def narrow(net, C, how):
    """Noises near zero, beside pieces that are wider, so that rests keep their length. Or pieces of variance zero, where the noises give rests their length."""
    v = BUILD["3/5"]["var"]
    K = made(net, C, var=v | (dict(alpha=3.3 * v["alpha"], noise={1: 1e-4, 2: 1e-4}) if how == "noise" else dict(alpha=0.0)))
    if how == "pieces":
        return K.forged(np.zeros(N1, np.int64))
    net.wide = K.width(hidden(K)[1]) if run(K, lone(K)) else 1
    return net.wide < 0.95


def numbers(net, C, how="eight", cls="3/5"):
    K = made(net, C, cls, how, rows={3: BUILD[cls]["rows"][3] | dict(level=-1.0)})
    return bool(run(K, lone(K))) and "row" in stray(net)


def weighed(net, C, one, two):
    """Weights times these factors, by the size of the group. Each cut is a sum of estimates, so the budget bounds the width for all weights."""
    K = made(net, C, beta={3: {k: int(x * (one, two)[k[0] - 1]) for k, x in BUILD["3/5"]["beta"][3].items()}})
    [run(K, K.near(j), 1) for j in net.good]
    return K.width(hidden(K)[1]) < 0.95 or stray(net)


def worded(net, C):
    K = crowd(net, C)
    K.desc["form"] = "another"
    return bool(run(K.eight(), lone(K))) and (K.width(hidden(K)[1]) < 0.95 or stray(net))


def flipped(net, C, when):
    """One build reads the sign of a draw the other way. One release of the three honest signers shows c times the hidden piece modulo 3."""
    K = crowd(net, C)
    S = tuple(sorted(net.good))
    if when == "start":
        K.p[S[-1]].other = "sign"
    K.eight()
    if when == "load":
        K.again([S[-1]], other="sign")
    (c, z, *_), = run(K, S, 1)
    known = sum(sum(-1 if j == S[-1] else 1 for j in U if j in S) * (6 // len(set(U) & set(S))) * pieces(K, {U: x}) for U, x in seeds(K).items())
    left = sum(z.values()) - net.alg.ml.times(c[3], known[:N1] % PP * pow(6, -1, PP) % PP)
    guess = np.argmin([abs(mid(left - r * pow(3, -1, PP), PP)) for r in range(3)], 0)
    return (guess == net.alg.ml.times(c[3], K.p[S[0]].draw(state(K, S[0]), "piece", S, K.desc["var"]["alpha"])[0][:N1]) % 3).mean() > 0.85


def asked(K): return [play(lambda net: K.ask(K.net.good & set(S), "tested", lambda j: dict(name=K.name, S=S)))(K.net) for S in K.plan.sets]


def newer(net, C, how, cls):
    """A later build has one more test on a rest, and runs it under the live key."""
    for _ in range(6):
        K = made(net, C, cls, how)
        try:
            asked(K.again(net.good, further="sign"))
        except Stop:      # in Rime's recovery the test picks another piece, and the share is lost if the first build loads it no more
            return not play(lambda net: K.again(net.good, further=""))(net)
        if late(net):
            return True


def deferred(net, C, how):
    """All builds name one further test, and it waits for the first use of a set."""
    sets, done = [tuple(sorted((*C, j))) for j in range(1, 6) if j not in C], []
    until(net, C, lambda net: done.append(asked(made(net, C, "3/5", how, build=dict(further="sign"), sets=sets))) or len(done) > 2 or late(net), 60)
    return late(net)


def failing(net, C, cls, want, how="eight", move=False):
    """Runs go on until a key with a failed rest stands. With move the stores of honest parties come to new disks before any pool."""
    def body(net):
        K = crowd(net, C, cls, how, sizes=list(BUILD[cls]["rows"]))
        try:
            getattr(K, how)()
        except Stop:
            held = [x for j in net.good for x in K.p[j].keys.values()]      # parties that did not wait for the certificate
            if not held:
                raise
            K.key, K.name = {x: held[0][x] for x in ("A", "u0", "t", "salt")}, held[0]["name"]
        for j in net.good if move else ():
            K.p[j].names = {}
            K.p[j].restart(), K.p[j].load(name=K.name, i=j)
        if K.key["salt"] in net.failed:
            [play(lambda net: run(K, S, 1))(net) for S in K.plan.sets if len(set(S) & net.good) in (1, 3)]
        return late(net) if want == "late" else want in stray(net)
    return until(net, C, body, 12)


def dry(net, C):
    """The sampler fails on one stream in eight, a rate that only the toy has. Runs go on until the hidden piece fails, and the known pieces give the key."""
    net.alg.rate = 1 / 8
    return until(net, C, lambda net: (lambda K: K.forged(pieces(K, seeds(K))[:N1]))(made(net, C)), 60)


# The lasting key and the bytes of a call.
def counted(net, C, cls, how, guess, **build):
    """The caller passes its count as bytes. The cheaters form the lasting key, know the coins of each nonce, and read the key from 26 releases by regression."""
    K = made(net, C, cls, how, build=build)
    a, S, X, Y = net.alg, lone(K), [], []
    i, row = min(net.good), K.desc["rows"][K.plan.T]
    for c, z, cms, label in K.releases(S, b"m", 26):
        pair, e = {j: K.p[j].keys[K.name]["pair"][i] for j in C}, [K.p[j].values[K.name, S] for j in C]
        own = seeds(K)[K.plan.mine(i)[0]] if guess == "seed" else K.p[C[0]].own(dict(pair=pair, name=K.name, i=i))
        key = K.p[C[0]].keys[K.name]
        g, n0, fine = a.coins(hedge(own, key["g"], i, S, K.p[C[0]].starts[key["g"], C[0]], None), label[1], row)
        rest = sum(x["share"][:N1] for x in e) % PP * pow(K.plan.D, -1, PP) % PP - mid(K.key["u0"][:N1], Q)
        v = mid(z[i] - masks(net, i, pair, S, *label) + a.ml.times(c[3], rest), PP)
        X.append(np.vstack([a.fft(c[3]), a.fft(g[:256]), a.fft(n0) / 4096])), Y.append(a.fft(v.reshape(7, 256) - n0[:7] - fine[:7]))
    X, Y = np.array(X), np.array(Y)
    s1 = np.array([np.linalg.lstsq(X[:, :, r], Y[:, :, r], rcond=None)[0][0] for r in range(256)]).T
    return K.forged(np.rint(a.ifft(s1)).astype(np.int64).ravel())


# The share and the store.
def signs(net, C, cls, whole):
    """A share in [0, q) is false modulo p' at each negative value. Regression on 40 releases reads the signs."""
    K = made(net, C, cls, "deal", build=dict(whole=whole))
    a, S, i, top, low = net.alg, tuple(K.p), min(net.good), 0, 0
    for c, z, cms, label in K.releases(S, b"m", 40):
        v = mid(z[i] - masks(net, i, {j: K.p[j].keys[K.name]["pair"][i] for j in C}, S, *label), PP)
        top, low = top + a.fft(c[3]).conj() * a.fft(v.reshape(7, 256)), low + abs(a.fft(c[3])) ** 2
    return ((a.ifft(top / low).ravel() < (Q % PP - PP) / 2) == (K.p[i].values[K.name, S]["rest"][:N1] < 0)).mean() > 0.95


def unsigned(net, C, cls="3/5", how="eight", **a):
    """The key stands, eight blocks release, and no signature forms."""
    K = made(net, C, cls, how, **a)
    return not K.signs(K.plan.sets[0]) and len(net.released) == 8 * len(net.good & set(K.plan.sets[0]))


def changed(net, C, part, how="eight"):
    """The store of an honest party changes and keeps its old tag. This lies outside the model."""
    K = made(net, C, "3/5", how, sets=[tuple(sorted((*C, 3)))])
    x = K.p[3].stores[K.name, 3]
    share, rest = x["body"][K.near(3)]
    x["body"] = {K.near(3): (share + 1, rest) if part == "share" else (share, rest * 9 // 10) if part == "rest" else (share, rest * 2)}
    return bool(run(K.again([3]), K.near(3), 1)) and "values" in stray(net)


def replaced(net, C):
    K = made(net, C)
    L = Made(net, None, K.desc, C, K.p.items()).eight()
    return not play(lambda net: K.again(net.good))(net) and L.name != K.name


def moved(net, C, how, first):
    """Store and key of the tag come to a new disk, where a false deal may come first. True if the key does not load there."""
    K = made(net, C, *(("3/3", "rime") if how == "rime" else ()))
    h = K.p[3]
    kept, h.stores, h.names = h.stores, {}, {}
    h.restart()
    first and Made(net, None, describe(K.desc["cls"], h.form), C, K.p.items()).deal("E", K.key, [3])
    h.stores |= kept
    return not play(lambda net: K.again([3]))(net)


def ordered(net, C):
    K = made(net, C)
    [K.p[j].told(name=K.name) for j in net.good]
    return not any(K.p[j].restart() or K.p[j].load(name=K.name, i=j) for j in net.good)


def withheld(net, how):
    """The coordinator alone shows the certificate to the group and to no party."""
    K = crowd(net, (), "3/3", "rime").rime(False) if how == "rime" else crowd(net, ()).eight(8)
    [p.restart() for p in K.p.values()]
    return K.named() and not any(p.stores for p in K.p.values())


def split_(net):
    """Two runs. The first is delivered to two parties, and the second to the other three."""
    K = crowd(net, ()).eight(8)
    [K.p[j].go(entries=list(K.out.values())) for j in (1, 2)]
    L = Made(net, None, K.desc, (), K.p.items()).eight(8)
    [L.p[j].go(entries=list(L.out.values())) for j in (3, 4, 5)]
    return K.named(K.name, L.name) and sum((K.name, j) in p.stores for j, p in K.p.items()) < K.plan.T


def later(net):
    """All acknowledge, and the coordinator hands out the data no more."""
    K = made(net, (), "3/3", "rime")
    return K.named() and not all(p.restart() or p.resume(name=K.name) for p in K.p.values())


def tables(net, C):
    K = made(net, C)
    K.ask(K.p, "install", lambda j: dict(name=K.name, t0=np.zeros(N2, np.int64)))
    return bool(run(K, lone(K), 1)) and "tables" in stray(net)


# Names.
def false(K, j, dealer="E"):
    L = Made(K.net, None, describe(K.desc["cls"], "eight"), K.C, K.p.items())
    return L.deal(dealer, K.key, [j])


def spent(net, C, when):
    """A false dealer copies the public key. The application approves a message for its deal, and the live key signs it."""
    K, j = crowd(net, C), 3
    S, h = K.near(j), K.p[j]
    ask = lambda: h.approve(("deal", "E"), S, b"x")
    come = lambda *a: (play(lambda net: false(K, j))(net), when == "midway" or ask())

    def early(K, out):      # the public key shows with the openings
        twin = K.p[C[0]]
        keep, got = copy.deepcopy(twin.gen), twin.go(entries=list(out.values()))
        K.key, twin.gen, twin.stores, twin.names = {x: twin.gen["key"][x] for x in ("A", "u0", "t")}, keep, {}, {}
        come()
        if when in ("open", "late"):
            play(lambda net: h.drop(("deal", "E"), when == "late"))(net) if h.stores else 0
        if when == "lost":      # the host loses name and entry
            h.names.pop(h.stores.pop((("deal", "E"), j))["g"])
        if when == "midway":      # the only approval comes inside the drop, which then ends
            h.drop(("deal", "E"), during=ask)
    K.eight(**(dict(r7=early) if when in ("before", "open", "late", "lost", "midway") else dict(r8=come) if when == "between" else {}))
    if when == "after":
        come()
    if when == "taken":      # the host loses the name of the live key, which stays loaded, and takes the deal
        h.names.pop(h.keys[K.name]["g"], 0), come()
        K.name in h.keys or K.ask([j], "load", lambda j: dict(name=K.name, i=j))
    if when == "late":
        h.approve(("deal", "E"), S, b"x", dict(g=h.keys[K.name]["g"], i=j))
    if when == "kept":
        old = dict(h.stores)
        h.drop(K.name), come()
    if when in ("disk", "entry"):      # the deal comes first on a new disk, and when the store arrives its drop is open, or its entry is lost and its name stays
        old, h.stores, h.names = h.stores, {}, {}
        h.restart(), come()
        h.drop(("deal", "E"), False) if when == "disk" else h.stores.pop((("deal", "E"), j))
    if when in ("kept", "disk", "entry"):
        h.stores |= old
        K.ask([j], "load", lambda j: dict(name=K.name, i=j))
    return K.signs(S, b"x", ask=False) and "approval" in stray(net)


def barred(net, C, deal=True):
    K = crowd(net, C).eight(8)
    deal and play(lambda net: false(K, 3))(net)
    return K.p[3].go(entries=list(K.out.values())) is None


def outside(net, C, how, cls="3/5c"):
    K = made(net, C, cls)
    x = K.key | (dict(u0=(K.key["u0"] + 1) % Q) if how == "u0" else dict(t=np.zeros(N2, np.int64)))
    if how == "planted":
        kid = identify(K.p[C[0]], H("eight", K.desc), *(x[y] for y in ("view", "salt", "A", "u0", "t")))
        x["cert"] = [net.sign(K.p[j].sk, kid, 8, j, b"") if j in C else ZERO for j in K.p]
    if how == "other":      # a second run is certified, and no party gets its certificate
        x = Made(net, None, K.desc, C, K.p.items()).eight(8).key
    return Outsider(net, 0).accept(desc=K.desc, named=K.name[1], **x) is not None


# The eight steps.
def read(net, C, how):
    K = made(net, C, "3/5" if how in ("seed", "kem") else "3/5c")
    c = K.p[C[0]]
    if how == "kem":      # an opened coin gives the keys of step 1
        U = tuple(sorted(net.good))
        x = state(K, U[0])["seeds"][U]
        return x in net.close() and K.forged(pieces(K, seeds(K) | {U: x})[:N1])
    if how == "seed":      # the dealer of the hidden piece deals others
        return K.forged(pieces(K, seeds(K) | {(1, 2, 3): seeds(K)[1, 2, 4]})[:N1])
    v, key = K.desc["var"]["centre"], c.keys[K.name]
    if how == "one":
        return K.forged(-c.draw(key, "centre", (1,), v, net.F(K.run, "noise"))[0][:N1])
    return K.forged(-sum(c.draw(key, "centre", (j,), v / 3, x[0])[0] for j, x in K.seen.items())[:N1])


def watched(body):
    def run_(net, C, *a, **b):
        go = Made.rounds

        def rounds(K, out, first, last=9, **hooks):
            K.run, out = K.p[1].gen["run"] if 1 in K.C else ZERO, go(K, out, first, 4)
            K.seen = out
            return go(K, out, 5, last, **hooks)
        Made.rounds = rounds
        try:
            return body(net, C, *a, **b)
        finally:
            Made.rounds = go
    return run_


def parts(net, C, how):
    """What the opening of the dealer of the hidden piece shows, once known masks and pieces are taken off. True if the budget passes 1."""
    K = crowd(net, C, "3/5c").eight(7)
    a, g, i = net.alg, {j: p.gen for j, p in K.p.items()}, min(net.good)
    key, (image, first) = g[i]["key"], K.out[i][0][0]
    K.key, s = key, hidden(K)
    sums = [s[1], add((1, s[1]), *((1, g[j]["psi"][1]) for j in net.good))]
    [K.p[j].split(g[j]["key"], []) for j in net.good]
    if how == "width":
        net.wide = K.width(*sums, every=True)
        return net.wide < 0.995
    off = lambda k: sum((1 if i < c else -1) * K.p[c].mask(g[c]["step1"][i], key["salt"], k) for c in C)
    known = pieces(K, {U: x for U, x in seeds(K).items() if U[0] == i})
    got = first - off(1) - known
    if how == "apart":      # the images sum to the hidden image and known ones
        star = sum(x[0][0][0] for x in K.out.values()) - a.image(key["A"], pieces(K, seeds(K)))
        got[:N2] -= image - off(0) - star - a.image(key["A"], known)
    net.wide = K.width(*sums, add((1, s[1]), (1, g[i]["psi"][1])), every=True)
    return (mid(got, Q) == s[0] + g[i]["psi"][0]).sum() >= 1000 and net.wide < 0.995


def aim(K, c, total, part):
    """The cheater c moves its opening, so that these sums give the image of a short vector."""
    a, g = K.net.alg, K.p[c].gen
    k = K.net.rng.integers(-2, 3, N1 + N2)
    t = (total[0] - (a.image(g["key"]["A"], total[1]) if len(total) > 1 else 0) - a.image(g["key"]["A"], k)) % Q
    g["parts"] = [(g["parts"][0] - t) % Q, *g["parts"][1:]] if part == "image" else [g["parts"][0], (g["parts"][1] + np.concatenate([np.zeros(N1, np.int64), t])) % Q]
    return k[:N1]


def summed(out): return [sum(x) for x in zip(*(e[0][0] for e in out.values()))]


def planted(net, C, part, cls="3/5c"):
    got = []

    def last(K, out):
        got.append(aim(K, C[0], summed(out), part))
        K.say(out, C[0], (K.p[C[0]].gen["parts"], K.p[C[0]].gen["sd"]))
    K = made(net, C, cls, hooks=dict(r7=last))
    return K.forged(got[0])


def above(net, C):
    def first(K, out):
        g = K.p[C[0]].gen
        g["parts"] = [x + Q for x in g["parts"]]
        K.say(out, C[0], K.p[C[0]].bound(g, C[0], g["parts"], g["sd"]))
    K = made(net, C, "3/5c", hooks=dict(r5=first))
    return not K.signs(K.plan.sets[0])


def equal(net, C):
    """The cheaters deal one seed for all their pieces. True if honest parties then refuse the certified key."""
    K = crowd(net, C)
    for c in C:
        K.p[c].lie = dict(seeds={U: ZERO for U in K.plan.mine(c) if U[0] == c})
    K.eight(8)
    return None in [K.p[j].go(entries=list(K.out.values())) for j in net.good]


def replay(net, C, good, cls="3/5", lend=False):
    """All honest runs but those in good are copied after their commitments. The originals open on a first list, and the cheaters commit again.
    With lend the good party echoes the first list."""
    K = crowd(net, C, cls).eight(5)
    twins = {j: K.twin(j) for j in net.good - set(good)} | {c: K.twin(c) for c in C}
    side = {j: K.p[j].go(entries=list(K.out.values())) for j in twins}
    if "echo" not in net.drop:
        more = {j: K.p[j].go(entries=list(K.out.values())) if lend else K.out[j] for j in good}
        side = {j: K.p[j].go(entries=[(side | more)[l] for l in K.p]) for j in twins}
    if None in side.values():
        return False
    a, key, out = net.alg, twins[C[0]].gen["key"], dict(K.out)
    K.p |= twins
    total = summed(side)
    if good:      # a good party deals known pieces only
        total[0] = total[0] + sum(a.image(key["A"], pieces(K, {U: x})) for U, x in seeds(K).items() if U[0] in good)
        total[0] = total[0] + sum((1 if j < c else -1) * K.p[c].mask(K.p[c].gen["step1"][j], key["salt"], 0) for j in good for c in C)
    k, g = aim(K, C[0], total, "image"), K.p[C[0]].gen
    K.say(out, C[0], K.p[C[0]].bound(g, C[0], g["parts"], g["sd"]))
    K.rounds(out, 6)
    return K.forged(k)


def reseeded(net, C):
    """A copy of one party from round 2 takes another seed for the piece that it shares with the cheaters only, beside the recorded entries of the others."""
    K, j, tape = crowd(net, C).eight(2), 3, {}
    x, U = K.twin(j), (*C, j)
    tape[2] = out = K.out
    for r in range(3, 10):
        if r != 7 or "echo" not in net.drop:
            tape[r] = out = K.rounds(out, r, r)
    before, new, c = dict(net.checked), net.rng.bytes(32), K.p[C[0]]
    sign = lambda l, r, body: (body, net.sign(K.p[l].sk, x.signed(x.gen), r, l, body))
    for r in range(2, 8):
        got = {l: sign(l, r, e[0]) if l in C else e for l, e in tape[r].items()} | {j: (x.gen["sent"], net.sign(x.sk, x.signed(x.gen), r, j, x.gen["sent"]))}
        if r == 2:
            got[C[0]] = sign(C[0], 2, got[C[0]][0] | {(j, U): xor(xor(got[C[0]][0][j, U], seeds(K)[U]), new)})
        if r == 3:
            got |= {l: sign(l, 3, got[l][0] | {U: H("digest", K.key["view"], U, new)}) for l in C}
        if x.go(entries=[got[l] for l in K.p]) is None:
            break
    return net.checked != before or K.key["salt"] in net.failed


def free(net, C, how):
    """The width of the hidden piece, given u_0 and all estimates, after cheaters deal one seed or commit to other vectors. It is 0 if a step refuses.
    The width reads the draws alone. The second value tells whether the key signs."""
    K = crowd(net, C, "3/5c")
    for c in C if how == "seeds" else ():
        K.p[c].lie = dict(seeds={U: ZERO for U in K.plan.mine(c) if U[0] == c})

    def other(K, out):
        g = K.p[C[0]].gen
        g["parts"] = [net.rng.integers(0, Q, len(x)) for x in g["parts"]]
        K.say(out, C[0], K.p[C[0]].bound(g, C[0], g["parts"], g["sd"]))
    K.eight(8, **(dict(r5=other) if how == "openings" else {}))
    psi = [K.p[j].gen["psi"][1] for j in net.good]
    K.rounds(K.out, 9)
    [run(K, K.near(j), 1) for j in net.good]
    signed = K.signs(K.plan.sets[0])
    return K.width(hidden(K)[1], add((1, hidden(K)[1]), *((1, x) for x in psi)), every=True) * (not net.refused and not stray(net)), signed


def wide(drop, body, *a):
    net = Land(0, drop)
    body(net, LOW, *a)
    return net.wide


def honest(net, C, cls, how, sets=(), mixed=(), **build):
    K = crowd(net, C, cls, how, build=build, sizes=list(BUILD[cls]["rows"]), sets=sets)
    [K.p[j].__dict__.update(whole=True, drawn=True) for j in mixed]
    getattr(K, how)().ask(K.p, "install", lambda j: dict(name=K.name))
    ok = (how == "deal" or K.named()) and K.signs(K.plan.sets[0]) and K.again().signs(K.plan.sets[-1], b"later") and not stray(net) and not late(net) and not net.refused
    if how == "eight":
        ok = ok and Outsider(net, 0).accept(desc=K.desc, named=K.name[1], **K.key) == K.name[1]
    return ok


COPY, NAME = "never copied", "pick by name"
TABLE = (
    ("variances", "variances from the build, against noises near zero: a narrow key", both(narrow, "noise")),
    ("variances", "the same, against pieces of variance zero: a forgery", both(narrow, "pieces")),
    ("records", "records from the build, against a low level: a release on numbers of no row", both(numbers) + [play(numbers, LOW, "rime", "3/3")]),
    ("programs", "the name of the programs, against a build with the other sign: c times the hidden piece modulo 3", both(flipped, "start") + both(flipped, "load")),
    ("test at load", "the test at a load, against the same build: the same", both(flipped, "load")),
    ("test at load", "the same, against a build with one more test on a rest: a verdict under a live key", [play(newer, LOW, *x) for x in (("eight", "3/5"), ("deal", "3/5"), ("deal", "3/3"))]),
    ("test at load", "the same, in a recovery: the share is lost", [play(newer, LOW, "rime", "3/3")]),
    ("further first", "further tests before the key stands: a verdict under a live key", both(deferred, "eight") + both(deferred, "deal")),
    ("key check", "the key check before the key stands: the same", both(failing, "3/5t", "late") + [play(failing, LOW, "3/3t", "late", "rime")]),
    ("check all", "its part for all N: the same", both(failing, "3/5u", "late")),
    ("key check", "the key check before the key stands: a release on a key that failed", both(failing, "3/5t", "failed")),
    ("certified", "N signatures before the store is written and a pool starts: the same", both(failing, "3/5t", "failed")),
    ("certified, load certificate", "these, and the certificate at a load on a new disk: the same", both(failing, "3/5t", "failed", move=True)),
    ("key check, check again", "the key check, and its run on tested values: a release on a rest that failed", both(failing, "3/5t", "values")),
    ("draws", "no failed draw, against zero in its place: a forgery", both(dry)),
    ("fresh bytes", "unseen bytes, on a derived key at N = T: a forgery", [play(counted, LOW, "3/3", "rime", "pair"), play(counted, (1, 2, 3, 4), "5/5", "rime", "pair")]),
    ("fresh bytes, all pair keys", "unseen bytes, and all N - 1 keys in a derived key: the same", classes(counted, LOW, how="eight", guess="pair")),
    ("fresh bytes, own draw", "unseen bytes, and a drawn key that serves nothing else: the same", classes(counted, LOW, how="eight", guess="seed", drawn=True)),
    ("no q", "no share modulo q, at N > T: no signature forms", [play(unsigned, LOW, "3/5", x, build=dict(whole=True), sets=[(1, 2, 3)]) for x in ("eight", "deal")]),
    ("no q, share is rest", "the same, and the share is the rest, on integers: the signs of a share", [play(signs, LOW, "3/3", True), play(signs, (1, 2, 3, 4), "5/5", True)]),
    ("no q, range, share is rest", "these and the range, on residues: the same", [play(signs, LOW, "3/3", False)]),
    ("tag", "the tag of the store, on a changed store: a release on values that no check read", both(changed, "share") + both(changed, "rest") + both(changed, "share", "deal")),
    ("tag, check again", "the tag, and the check on tested values, against a long rest: the same", both(changed, "long")),
    ("one store", "one store for each name: a live key is lost", both(replaced)),
    (NAME + ", one key", "the name in the pick of an approval, and one key under g: a forgery on the approval of a false deal", both(spent, "after")),
    (NAME + ", g free, none left", "the same, g free in round 8, and the refusal of a load beside what a lost name or entry left: the same", both(spent, "before")),
    (NAME + ", g recorded, load drops, name at load", "the name in the pick, g recorded there, and the rule on g at a load: the same", both(spent, "between")),
    (NAME + ", no drop, drop at load, write ends, none left", "the same, the two tests on an open drop, the end at a write of what was left, and this refusal: the same", both(spent, "open")),
    (NAME + ", drop at load, write ends, none left", "the same, the test at a load, this end and this refusal, on a new disk: the same", both(spent, "disk")),
    (NAME + ", drop at approval, write ends, none left", "the same, the test at an approval, this end and this refusal, on an approval inside the drop: the same", both(spent, "midway")),
    (NAME + ", write ends, none left", "the same, this end and this refusal, after a lost name and entry: the same", both(spent, "lost")),
    (NAME + ", write ends, none left", "the same, after a lost entry on a new disk: the same", both(spent, "entry")),
    (NAME + ", write ends", "the name in the pick and this end, at the taking of the deal after the name of the live key was lost: the same", both(spent, "taken")),
    (NAME + ", approval held", "the name in the pick, and an approval names a held key: the same, on a late approval", both(spent, "late")),
    (NAME + ", record stays, load drops, name at load", "the same, the record at a drop and the rule on g at a load: the same, on a kept copy of a store", both(spent, "kept")),
    ("load records", "the record of a free g at a load or Recover on a new disk: the key does not load", [play(moved, LOW, x, False) for x in ("eight", "rime")]),
    ("load drops", "the drop of another key there: a false deal bars the certified key", [play(moved, LOW, x, True) for x in ("eight", "rime")]),
    ("g recorded, load drops", "g recorded in round 8, and this drop: the same", both(barred)),
    ("drop caller", "no drop on the word of the coordinator: a live key is lost", both(ordered)),
    ("reports", "N reports before the group names a key: a key is named that nobody holds", [play(withheld, "eight")]),
    ("one name", "N reports on one name: a key is named that two parties hold", [play(split_)]),
    ("acks", "N acknowledgements: a key is named that nobody holds", [play(withheld, "rime")]),
    ("data stored", "the data are stored before an acknowledgement: a named key is lost", [play(later)]),
    ("t0 formed", "t0 from the record: a release on the tables of another one", both(tables)),
    ("all sign, trusted name", "N signatures and the trusted name at an outsider: it takes a planted key", both(outside, "planted")),
    ("kid u0", "u_0 in the identifier: it takes a false u_0", both(outside, "u0")),
    ("trusted name", "the trusted name: it takes a key that the group has not named", both(outside, "other")),
    ("centre", "u_0 centred modulo q: no signature forms", both(unsigned, "3/5c")),
    ("seed place", "a name for the seed of each piece: a forgery", [play(read, HIGH, "seed")]),
    ("kem name", "a name for the coins of ciphertexts, against the coin: a forgery", both(read, "kem")),
    ("noise key", "the secret of the run under the noise, against the coin: a forgery", both(watched(read), "coin")),
    ("noise each", "a noise from each party: a forgery", [play(watched(read), LOW, "one")]),
    ("noise width", "the variance over m, against over N: the budget passes 1", both(parts, "width")),
    ("mask first", "masks on the first contribution: the hidden piece under one noise", both(parts, "bare")),
    ("mask count", "masks on all values, against the counts of ML-DSA-65: the same", both(parts, "bare")),
    ("mask apart", "masks apart for each contribution: the same", both(parts, "apart")),
    ("pair named", "pair and places in a pair key: honest parties refuse the certified key", [play(equal, LOW)]),
    ("bound image", "the image in the commitment: a forgery", classes(planted, LOW, "image")),
    ("bound first", "the first contribution in it: the same", both(planted, "first")),
    ("opens", "openings meet it: the same", both(planted, "image") + both(planted, "first")),
    ("no scale", "the piece with no scale: no key forms", [play(lambda net: not play(made, (), "3/3", "rime")(net))]),
    (COPY, "no copy, against copies of all honest runs: a forgery", classes(replay, HIGH, ())),
    (COPY + ", echo, mask image", "no copy, the echo and masks on images, beside one good party: the same", [play(replay, HIGH, (j,)) for j in (2, 3)]),
    (COPY + ", view signed, bound view", "no copy, and the view in signatures and commitments: a verdict on another seed beside the hidden piece of a certified key", [play(reseeded, LOW)]))
NAMES = [(x.split(", ", 1)[1], y) for x, _, y in TABLE if x.startswith(NAME)]
LEFT = both(spent, "before") + both(spent, "lost") + both(spent, "entry")
IDLE = (
    ("form", "the word for the form", both(worded)), ("weights", "weights from the build", both(weighed, 0.9, 0.9) + both(weighed, 1.1, 0.95) + both(weighed, 0, 0)),
    ("fresh bytes", "unseen bytes at N > T, or on a drawn key", [play(counted, LOW, "3/5", "eight", "pair"), play(counted, LOW, "3/5", "eight", "seed", drawn=True), play(counted, LOW, "3/3", "rime", "pair", drawn=True)]),
    ("all pair keys, own draw", "the two rules on the lasting key", [play(counted, LOW, "3/5", "eight", "pair"), play(counted, LOW, "3/5", "eight", "seed", drawn=True)]),
    ("range, share is rest", "the tests on a share alone", [play(signs, LOW, "3/3", False)]), ("check again", "the check on tested values alone", both(changed, "long") + both(failing, "3/5t", "values")),
    ("key check", "the key check alone, for a release on a rest that failed", both(failing, "3/5t", "values")),
    (NAME, "the pick by the name alone", sum((y for _, y in NAMES), [])), (", ".join(["load records", *(x for x, _ in NAMES)]), "the other rules on g", sum((y for _, y in NAMES), [])),
    (NAME + ", no drop, write ends, none left", "the test on an open drop in round 8, beside the test at a load", both(spent, "open")),
    (NAME + ", none left", "the refusal of a load, beside g free and the end at a write", LEFT), (NAME + ", g free, write ends", "g free and the end at a write, beside this refusal, where the key of the run has yet to load", LEFT),
    (NAME + ", g recorded", "the record in round 8, beside the rule at a load", both(spent, "between")), ("below q", "ranges of openings", both(above)),
    ("g recorded, load drops", "the record in round 8 and the drop at a load, with no deal", both(barred, False) + [play(moved, LOW, x, False) for x in ("eight", "rime")]),
    ("load certificate", "the certificate at a load alone", both(failing, "3/5t", "failed", move=True)), ("all sign", "N signatures at an outsider alone", both(outside, "planted")),
    (COPY + ", echo", "the echo, beside one good party", [play(replay, HIGH, (3,))]), (COPY + ", mask image", "masks on images, beside one good party", [play(replay, HIGH, (3,), lend=x) for x in (False, True)]),
    (COPY + ", echo, mask image", "the echo and masks on images, where the good party deals the hidden piece", [play(replay, HIGH, (1,))]),
    (COPY + ", view signed", "the view in signatures alone", [play(reseeded, LOW)]), (COPY + ", bound view", "the view in commitments alone", [play(reseeded, LOW)]))
HONEST = [play(honest, LOW, "3/5", "eight"), play(honest, HIGH, "3/5c", "eight", [(1, 2, 4), (1, 4, 5)], whole=True, drawn=True), play(honest, (), "7/10", "eight", whole=True),
          play(honest, LOW, "3/3", "rime"), play(honest, (), "5/5", "rime", drawn=True), play(honest, LOW, "3/5", "deal", whole=True), play(honest, (), "5/5", "deal", whole=True),
          play(honest, (), "5/5", "deal"), play(honest, (), "3/5w", "eight", [(1, 2, 3), (3, 4, 5)], (2, 4)), play(honest, LOW, "3/5w", "deal"), play(honest, LOW, "3/5w", "deal", whole=True)]

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, HONEST, Land)
    for how in ("seeds", "openings"):
        got = [free(Land(7), C, how) for C in (LOW, (2, 3) if how == "seeds" else HIGH)]      # parties 4 and 5 deal no piece
        check("free fields of cheaters are changed, all steps pass, and the key keeps its width: %s, %.2f and %.2f; it signs in %d of 2" % (how, got[0][0], got[1][0], sum(x[1] for x in got)),
              min(x[0] for x in got) > 1 and all(x[1] == (how == "seeds") for x in got))
    got = wide((), parts, "width"), wide(["noise width"], parts, "width"), wide(["mask first"], parts, "bare"), wide(["variances"], narrow, "noise")
    check("widths in units of rho^2: %.4f under all rules, %.3f with the variance over N, %.3f beside the hidden piece under one noise, %.3f with noises near zero" % got, got[0] > 1 > max(got[1:]))
