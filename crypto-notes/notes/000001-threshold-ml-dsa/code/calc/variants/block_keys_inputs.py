"""Glaze on a key of two blocks as messages, with the tests of Tables A to C of proofs/glaze-block-keys.md.

Run: python3 block_keys_inputs.py   (about five minutes)
A lying coordinator beside T - 1 cheaters, at 5 of 7 (blocks of 3 and 4) and 7 of 10 (5 and 5), two sizes that only the toy admits.
Moves that end in a forgery or in coefficients run at full size, with a stock ML-DSA-87 verifier. The others run on forms (_block_keys_inputs.py).
"""
from _block_keys_inputs import *

# The tests of blocks have their plays in glaze_ramp_inputs.py.
BASE = set("one content, one proof, one answer, first window, pairs, own pair, link sum, window, replies, verifiers, order, roots, places, proof, label pool, label content, label attempt, label list, listed pair, own bytes".split(", "))
A5, A7 = (5, 7), (7, 10)
FIRST, LAST = {A5: (1, 2, 3, 4), A7: (1, 2, 6, 7, 8, 9)}, {A5: (4, 5, 6, 7), A7: (5, 6, 7, 8, 9, 10)}
LOW = {A5: (1, 2, 3, 4), A7: (1, 2, 3, 4, 5, 6)}
MID, ONE, TWO = {A5: (3, 5, 6, 7), A7: (4, 5, 7, 8, 9, 10)}, {A5: (1, 2, 4, 5), A7: (1, 2, 3, 4, 6, 7)}, {A5: (1, 4, 5, 6), A7: (1, 2, 3, 6, 7, 8)}


def play(body, C, *a, full=False, sizes=(A5, A7), **b):
    def run(net, size):
        net.alg = Full(net) if full else net.alg
        try:
            return body(net, size, C[size], *a, **b)
        except Stop:
            return False
        finally:
            net.met -= BASE
    return [lambda net, x=x: run(net, x) for x in sizes]


def made(net, size, C, how="generate", desc=None, **a): return getattr(Crowd(net, desc or describe(size), C), how)(**a)
def shown(net, *names): return bool(judge(net)[0] & set(names)) if names else bool(judge(net)[0])
def near(K, *honest): return tuple(sorted(set(honest) | set(K.C[:K.plan.T - len(honest)])))
def alone(K): return near(K, min(K.net.good))


def families(size, f): return tuple(f(k, x) for k, x in enumerate(BUILD[size]["fam"]))
def long_(d, all_=False): return d | dict(beta={k: -2 ** 30 if not all_ or sum(k[0]) > d["const"]["T"] else x for k, x in d["beta"].items()})


CHANGE = dict(
    flat=lambda z: describe(z, r=0), narrow=lambda z: describe(z, rho=(0.0, 0.0)), plain=describe,
    exact=lambda z: describe(z, fam=families(z, lambda k, x: (*x[:4], {g: 1e-6 for g in x[4]}))),
    empty=lambda z: describe(z, fam=families(z, lambda k, x: (*x[:3], (0,) * len(x[3]), x[4]) if x[:2] == (0, BUILD[z]["n"][0] - 1) else x)),
    low=lambda z: describe(z, rows={c: x | dict(level=0) for c, x in BUILD[z]["rows"].items()}),
    short=lambda z: (lambda T, n: describe(z, pairs={(n - 1, T - n + 1): (n, T - n)}, rows={c: x | dict(cap=9) for c, x in BUILD[z]["rows"].items()}))(z[0], BUILD[z]["n"][0]),
    swapped=lambda z: describe(z, ((1, 2, 3, 4), (5, 6, 7)) if z == A5 else ((1, 2, 3, 4), (5, 6, 7, 8, 9, 10)), False),
    stranger=lambda z: describe(z, ((1, 2, 3), (5, 6, 7, 8)) if z == A5 else ((1, 2, 3, 4, 5), (7, 8, 9, 10, 11))),
    twice=lambda z: describe(z, ((1, 2, 3), (1, 5, 6, 7)) if z == A5 else ((1, 2, 3, 4, 5), (1, 7, 8, 9, 10))),
    falling=lambda z: describe(z, tuple(x[::-1] for x in describe(z)["blocks"])),
    place=lambda z: describe(z, more=[(BUILD[z]["n"][0] - 1 - BUILD[z]["fam"][0][1], 1)]),
    large=lambda z: (lambda d: d | dict(beta={k: 3 * 2 ** 30 for k in d["beta"]}))(describe(z)),
    form=lambda z: describe(z) | dict(form="another"), long=lambda z: long_(describe(z, every=False)), all=lambda z: long_(describe(z), True), some=lambda z: describe(z, every=False),
    half=lambda z: (lambda d: d | dict(beta={k: x * 9 // 10 for k, x in d["beta"].items()}))(describe(z)), cut=lambda z: describe(z, (tuple(range(1, z[1] + 1))[1::2], tuple(range(1, z[1] + 1))[::2])))


def known(K):
    """What the pieces with a known seed count at each level, and the levels at which no other piece counts."""
    seen, p = K.net.close(), K.plan
    seeds = {m: x for q in K.p.values() for m, x in q.keys[K.kid]["seeds"].items()}
    mine = {m: x for m, x in seeds.items() if x in seen}
    block = lambda m: p.c["fam"][p.pieces[m][0]]
    return K.p[K.C[0]].values(p, mine, K.key["salt"])[0], [all(m in mine or block(m)[1] >= L[block(m)[0]] or not p.weight(p.pieces[m][0], L[block(m)[0]]) and block(m)[1] + 1 < L[block(m)[0]] for m in seeds) for L in p.levels]


def forged(K, s1, ctx=b""):
    """True if this first part gives a short second part and a signature that a stock verifier accepts."""
    a, key = K.net.alg, K.key
    s1, pub = a.ml.centred(s1), a.public(key)
    if abs(a.ml.centred(key["t"] - a.image(key["A"], np.concatenate([s1, np.zeros(2048, np.int64)])))).max() > 500:
        return False
    for _ in range(300):
        y = K.net.rng.integers(-2 ** 18, 2 ** 18, 1792)
        w1 = a.ml.decompose(a.ps, a.ml.mat_vec(a.matrix(key["A"]), y, a.ml.ZETAS))[0]
        ct = hashlib.shake_256(a.mu(pub["pk"], ctx, b"forged") + a.ml.w1_encode(a.ps, w1)).digest(64)
        c = a.ml.sample_in_ball(a.ps, ct)
        sig = a.st.combine(a.ps, a.matrix(key["A"]), pub["t1"], w1, ct, c, y + a.ml.times(c, s1))
        if sig:
            return a.ml.stock_verify(a.ps, pub["pk"], ctx, b"forged", sig)


def read(net, size, C, change="plain", how="generate"):
    """The cheaters sum the pieces whose seeds they know at a level where no other piece counts, and sign."""
    K = made(net, size, C, how, CHANGE[change](size))
    a, (v, whole) = net.alg, known(K)
    d = [0] + list(K.key["diff"])
    return any(forged(K, a.over(x[:1792] - K.key["phi"][:1792], 2 ** 18) - y) for x, y, z in zip(v, d, whole) if z)


def narrow(net, size, C):
    K = made(net, size, C, desc=CHANGE["narrow"](size))
    return forged(K, -(K.key["phi"][:1792] >> 17))


def grids(net, size, C, change, test):
    """The share of coefficients of the first part that fraction and differences give. Each guess of the integer part fixes the hidden values of all levels."""
    K = made(net, size, C, desc=CHANGE[change](size))
    a, p, v = net.alg, K.plan, [x[:1792] for x in known(K)[0]]
    guess = np.arange(-9, 10)[:, None] * 2 ** 18 + (K.key["phi"][:1792] - v[0]) % 2 ** 18
    hid = [guess + a.ml.centred(d * 2 ** 18 - (x - v[0])) for d, x in zip([0] + list(K.key["diff"]), v)]
    alive = np.ones(guess.shape, bool)
    for b in (0, 1):
        total, low = {}, len(set(C) & set(p.B[b]))
        for f, x in enumerate(p.c["fam"]):
            if x[0] == b and x[1] >= low:
                left = hid[[L[b] for L in p.levels].index(x[1] + 1)] - sum(p.weight(e, x[1] + 1) * y for e, y in total.items())
                total[f] = left // 256
                if test == "grid":      # with no level noise each hidden total lies on the grid of the pieces
                    alive &= left % 256 == 0
                elif x[1] == low:       # one piece and its noise come from one normal value
                    ratio = 2560 / np.ceil(x[2] * 2 ** 20) ** 0.5
                    piece = np.rint(left / (256 + ratio))
                    alive &= abs(left - 256 * piece - ratio * piece) <= 0.5 + ratio / 2
    pick = np.where(alive, abs(guess), 2 ** 40).argmin(0)
    return ((guess[pick, np.arange(1792)] == net.truth[K.kid][0][:1792] - v[0]) & alive.any(0)).mean()


def planted(net, size, C, how):
    """A cheater opens after all others."""
    def late(K, out):
        a, c, A = net.alg, C[0], K.gen[C[0]]["A"]
        parts, sd = out[c][0]
        total = [a.fold(sum(x[0][0][k] for x in out.values()), k) for k in (0, 1)]
        if how == "image":      # t becomes zero
            parts = [parts[0], (parts[1] - a.vector(total, A)) % a.q] + parts[2:]
        if how == "fraction":   # zero on the first part, and all but the top bits of the image on the second
            parts = [(parts[0] - total[0] + np.concatenate([np.zeros(1792, np.int64), total[1] * 2 ** 18 % a.q % 2 ** 18])) % 2 ** 18] + parts[1:]
        if how == "differences":
            parts = parts[:2] + [x + 1 for x in parts[2:]]
        K.say(out, c, (parts, sd))
    K = made(net, size, C, r7=late)
    return forged(K, np.zeros(1792, np.int64)) if how != "differences" else shown(K.survey().net)


def above(net, size, C):
    """A cheater commits to a value with q added."""
    def early(K, out):
        g = K.gen[C[0]]
        g["parts"][1] = g["parts"][1] + net.alg.q
        K.say(out, C[0], K.p[C[0]].bound(g["view4"], C[0], g["parts"], g["sd"]))
    K = made(net, size, C, r5=early)
    return len({net.alg.public(p.keys[K.kid])["pk"] for p in K.p.values()}) > 1 or forged(K, np.zeros(1792, np.int64))


def copied(net, size, C):
    h = min(set(range(1, size[1] + 1)) - set(C))
    K = made(net, size, C, r5=lambda K, out: K.say(out, C[0], out[h][0]), r7=lambda K, out: K.say(out, C[0], out[h][0]))
    return shown(K.survey().net)


def bare(net, size, C, how):
    """What one honest opening shows of the values behind it, once the masks with cheaters are taken off. Two honest parties must have dealt hidden values, or the sums fix them."""
    K = made(net, size, C)
    a, p = net.alg, K.plan
    own = {j: a.parts(K.p[j].values(p, {m: x for m, x in K.gen[j]["seeds"].items() if m < len(p.pieces) and net.good >= set(p.holders[m])}, K.key["salt"])[0], K.key["A"])[:3] for j in net.good}
    hide = [j for j in sorted(own) if all(x.any() for x in own[j])]
    if len(hide) < 2:
        return False
    h = hide[0]
    g = K.gen[h]
    left = [a.fold(g["parts"][k] - g["plain"][k] - sum((1 if h < c else -1) * a.hide(K.gen[c]["step1"][h], (g["salt"], k, k * (k > 1)), k, 24 if "mask width" not in net.drop else 16, "mask count" in net.drop) for c in C), k) for k in range(3)]
    return abs(np.exp(2j * np.pi * left[0] / 2 ** 18).mean()) > 0.1 if how == "width" else all(((x == 0) & (y != 0)).sum() > 500 for x, y in zip(left, own[h]))


def again(net, size, C):
    """Two deals. With the same seeds under two matrices, the difference of the images is linear in the first part."""
    K, a = made(net, size, C, "deal"), net.alg
    old = K.key
    K.deal(K.dealer, again=K.dealer.last)
    M = np.concatenate([(a.matrix(K.key["A"]) - a.matrix(old["A"]))[:7], np.stack([a.ml.ntt(x, a.ml.ZETAS) for x in ((K.key["t"] - old["t"]) % a.q).reshape(8, 256)])[:7, None]], 1) % a.q
    for c in range(7):
        M[c] = M[c] * np.array([pow(int(x), -1, a.q) if x else 0 for x in M[c, c]]) % a.q
        for r in set(range(7)) - {c}:
            M[r] = (M[r] - M[r, c] * M[c]) % a.q
    return forged(K, np.concatenate([a.ml.intt(x, a.ml.ZETAS) for x in M[:, 7]]))


def stray(net, size, C, how):
    """One honest signer approves one message. The request to reveal carries another digest or a context."""
    K = made(net, size, C)
    a, ctx = net.alg, b"rime-wider/keygen"
    pk = a.public(K.key)["pk"]
    copy = dict(mu=a.mu(pk, b"", b"other")) if how == "mu" else dict(ctx=ctx)
    sig = signature(K, alone(K), b"m", reveal=lambda L, reply: [x.update(copy) for x in reply.values()])
    return a.ml.stock_verify(a.ps, pk, *((b"", b"other") if how == "mu" else (ctx, b"m")), sig)


def looks(net, size, C, change="plain", how="generate", want="key", **a): return shown(made(net, size, C, how, CHANGE[change](size), **a).survey().net, *want.split())


def signs(net, size, C, change="plain", how="generate", honest=1, every=False, task=(), want="release", **hooks):
    K = made(net, size, C, how, CHANGE[change](size))
    S = tuple(K.p) if every else near(K, *(sorted(net.good)[:honest] if isinstance(honest, int) else honest[size]))
    signing(K, S, task=task(K) if task else (), **hooks)
    return shown(net, *want.split())


def split(net, size, C):
    """Two cuts that differ in the places of two cheaters. Two honest parties get one description and two the other."""
    one, two = describe(size, ((1, 2, 3, 4, 9), (5, 6, 7, 8, 10))), describe(size, ((1, 2, 3, 4, 10), (5, 6, 7, 8, 9)))

    def echo(K, out):
        said = {m: x for j in net.good for m, x in zip(K.gen[j]["p"].mine[j], out[j][0])}
        for c in (9, 10):
            K.say(out, c, [said.get(m, ZERO) for m in K.plan.mine[9] if m < len(K.plan.pieces)] + [said.get(m, ZERO) for m in K.plan.mine[c] if m >= len(K.plan.pieces)])
    return shown(made(net, size, C, desc=one, descs={3: two, 4: two}, r3=echo).survey([(1, 2, 3, 5, 6, 7, 8)]).net, "sum")


def seeds(net, size, C, how):
    """Cheaters deal unequal seeds for a piece or a pair, or one seed for all their entries."""
    K, same = Crowd(net, describe(size), C), net.rng.bytes(32)
    for c in C:
        pick = [(j, m) for j, m in K.plan.sends(c) if how == "equal" or (m < len(K.plan.pieces)) == (how == "pieces")]
        K.p[c].lie["seeds"] = {x: same if how == "equal" else K.p[c].fresh() for x in pick}
    net.tell(same)
    fit = lambda K, out: [K.say(out, c, [H("digest", K.gen[c]["view1"], m, same) for m in K.plan.mine[c]]) for c in C]      # with the lowest numbers they deal all that they hold
    K.generate(**(dict(r3=fit) if how == "equal" else {})).survey()
    return K


def twice(net, size, C):
    K = made(net, size, C).survey()
    K.desc = describe(size, tuple(tuple(sorted(size[1] + 1 - j for j in b)) for b in K.desc["blocks"]))
    K.plan = plan(K.desc)
    return shown(K.generate().survey().net)


def dry(net, size, C):
    """The sampler fails on one stream in eight, a rate that only the toy has. Runs go on until a narrow key stands. Each run has a world of its own, so the judge reads no key that was refused."""
    for _ in range(12):
        n = Land(int(net.rng.integers(2 ** 32)), net.drop)
        n.met, n.refused, n.alg.rate = net.met, net.refused, 1 / 8
        try:
            if shown(made(n, size, C).survey().net, "key") and n.pools:
                return True
        except Stop:
            pass
    return False


def early(net, size, C):
    """The weights make the rests of the second block long, so its honest parties refuse. The honest party of the first block passes, and is asked to sign before the last delivery."""
    d = describe(size, every=False)
    K = Crowd(net, d | dict(beta={k: -2 ** 30 if d["const"]["fam"][k[1]][0] else x for k, x in d["beta"].items()}), C)
    signing(K.generate(False), alone(K))
    return shown(net, "release")


def false(K, h, now=True):
    """A deal under the public key of the group, by a dealer of the cheaters. The application of h approves a message for it."""
    n, a = K.net, K.net.alg
    out = Dealer(n, -1, True).deal(desc=K.desc)[h] | dict(A=K.A, t=K.t)
    out["tag"] = sealed(K.p[K.C[0]], out)
    del n.level[out["kid"]]
    n.gs[out["kid"]] = K.p[h].take(**out)
    if n.gs[out["kid"]] and now:
        K.p[h].approve(out["kid"], alone(K), b"m")
    return out["kid"]


def unasked(K):
    L = Ideal(K, alone(K), 6).make()
    L.approve = lambda msg: [L.p[c].approve(K.kid, L.S, msg) for c in L.bad()]
    list(L.sign(b"m"))
    return shown(K.net, "release")


def host(net, size, C, when):
    h, a = min(set(range(1, size[1] + 1)) - set(C)), net.alg

    def now(K, out):
        K.A, K.t = K.gen[C[0]]["A"], a.vector([sum(g["parts"][k] for g in K.gen.values()) for k in (0, 1)], 0)      # the openings are public
        when == "record" and K.p[h].names.clear()      # the host loses the record of round 8
        kid = false(K, h)
        when in ("whole", "begun") and K.p[h].drop(kid, when == "whole")
        if when == "lost":      # the host loses name and entry, and a process keeps the approval
            del K.p[h].names[K.p[h].keys.pop(kid)["g"]]
    if when != "drop":
        K = made(net, size, C, **({dict(whole="r7", begun="r7", lost="r7", record="r8").get(when, when): now} if when else {}))
        when or now(K, 0)
        return unasked(K)
    K = Crowd(net, describe(size), C)
    out = Dealer(net, 0).deal(desc=K.desc)
    K.key, K.kid, K.A, K.t = out[1], out[1]["kid"], out[1]["A"], out[1]["t"]
    K.p[h].drop(false(K, h))
    net.gs[K.kid] = K.ask(K.p, "take", lambda j: out[j])[1]
    return unasked(K)


def other(net, size, C):
    """Two deals of one honest dealer on one description. The application approves a message for the first key."""
    K = made(net, size, C, "deal")
    K.p[min(net.good)].approve(K.kid, alone(K), b"m")
    K.deal(K.dealer)
    sig = signature(K, alone(K), b"m", ask=False)
    return net.alg.ml.stock_verify(net.alg.ps, net.alg.public(K.key)["pk"], b"", b"m", sig)


def passed(net, size, C):
    """A false dealer passes on the seeds of the true deal, which it cannot read, beside values of its own. It runs all other places itself."""
    K = made(net, size, C, "deal")
    h = K.p[min(net.good)]
    out = Dealer(net, -1, True).deal(desc=K.desc)[h.name] | dict(salt=K.key["salt"], seeds={})
    tag = sealed(K.p[C[0]], out)      # a tag on all that it knows
    net.level[out["kid"]] = net.level[K.kid]
    if h.take(**out | dict(seeds=h.keys[K.kid]["seeds"], tag=tag)):
        run = h.admit(kind="pool", kid=out["kid"], S=tuple(range(1, size[0] + 1)), B=1)
        net.pools.append((out["kid"], [h.runs[run]["entry"]]))
    return shown(net, "sum")


def late(net, size, C, how):
    """The false deal is dropped before the true key stands, and its approval comes afterwards."""
    h, a, box = min(set(range(1, size[1] + 1)) - set(C)), net.alg, []

    def now(K, out):
        K.A, K.t = (K.gen[C[0]]["A"], a.vector([sum(g["parts"][k] for g in K.gen.values()) for k in (0, 1)], 0)) if how == "generate" else (out[1]["A"], out[1]["t"])
        box.append(false(K, h, False))
        K.p[h].drop(box[0])
    if how == "generate":
        K = made(net, size, C, r7=now)
    else:
        K = Crowd(net, describe(size), C)
        out = Dealer(net, 0).deal(desc=K.desc)
        K.key, K.kid = out[1], out[1]["kid"]
        now(K, out)
        net.gs[K.kid] = K.ask(K.p, "take", lambda j: out[j])[1]
    K.p[h].approve(box[0], alone(K), b"m")
    return unasked(K)


def kept(net, size, C, how):
    """The true key is dropped, a false deal is taken and approved, and a copy of the old store loads."""
    K = made(net, size, C, how)
    h, K.A, K.t = K.p[min(net.good)], K.key["A"], K.key["t"]
    store = wire(h.save())
    h.drop(K.kid)
    false(K, h.name)
    h.load(store)
    return unasked(K)


def program(net, size, C, kind, when):
    """One honest party runs a build that labels one kind of draw in another way."""
    K = Crowd(net, describe(size), C)
    h = K.p[min(net.good)]
    h.other = kind * (when == "start")
    K.generate()
    if when == "load":
        store = wire(h.save())
        h.restart()
        h.other = kind
        h.load(store)
    return shown(K.survey().net, "key" if kind == "group" else "sum")


def stored(net, size, C, how):
    K = made(net, size, C)
    h = K.p[min(net.good)]
    if how == "pool":      # the store is written after Commit, and the block is then bound twice
        for _ in range(12):
            L = Ideal(K, alone(K), 1).make()
            out = L.turn("commit", lambda j: dict(b=0))
            L.cms, L.sums = {j: x[0] for j, x in out.items()}, {k: sum(x[1][k] for x in out.values()) % 2048 for k in out[h.name][1]}
            stores, hits = {j: L.p[j].save() for j in L.S}, {}
            for msg in range(40):
                L.approve(b"%d" % msg)
                for k, v in L.rescored(0, b"%d" % msg).items():
                    if inside(K.row, v):
                        L.call(0, k)
                        break
                [(L.p[j].restart(), L.p[j].load(dict(x, runs={r: dict(y, blocks={b: dict(z) for b, z in y["blocks"].items()}) for r, y in x["runs"].items()}))) for j, x in stores.items()]
                if shown(net, "shows"):
                    return True
    first = K.kid
    if how == "later":
        K.generate()
    store = wire(h.save())
    key = store["keys"][K.kid]
    if how in ("kappa", "seeds"):
        key[how] = dict.fromkeys(key[how], H("planted"))
    if how == "weights":
        key["desc"]["beta"] = dict.fromkeys(key["desc"]["beta"], 0)
    if how == "build":      # a later build holds other weights for the levels
        h.build = {size: BUILD[size] | dict(fam=families(size, lambda k, x: (*x[:3], (256, *(w + 1 for w in x[3][1:])), x[4])))}
    h.restart(), h.load(store)
    if how == "later":
        return first not in h.keys
    top = K.plan.c["n"][0]
    return shown(signing(K, tuple(range(1, top + 1)) + tuple(c for c in C if c > top)[:size[0] - top]).net, "release")


def outside(net, size, C, how):
    """False differences under the public key that serves."""
    K = made(net, size, C)
    msg = {x: K.key[x] for x in ("view", "salt", "A", "phi", "t", "diff")} | dict(desc=K.desc, keys=K.keys, pk=net.alg.public(K.key)["pk"], cert=K.cert)
    msg["diff"] = [x + 1 for x in msg["diff"]]
    if how == "signed":      # the cheaters sign the new identifier, and their own signatures fill the other places
        kid = net.hash("kid", H("description", K.desc, K.keys), *(msg[x] for x in ("view", "salt", "A", "phi", "t", "diff")))
        msg["cert"] = [net.sign(K.p[j if j in C else C[0]].sk, kid, 8, j, b"") for j in K.p]
    return Outsider(net, 0).take(**msg) is not None


def asked(net, size, C, sets, change="plain", want="sum key", **task): return shown(made(net, size, C, desc=CHANGE[change](size)).survey([sets[size]], **{k: v[size] for k, v in task.items()}).net, *want.split())


def falling(net, size, C):
    """Two honest signers, one in each block, sign on a lawful set in falling order. It holds no whole block, whose two values of kappa have a row of their own."""
    signing(made(net, size, C), {A5: (7, 6, 4, 2, 1), A7: (10, 9, 6, 4, 3, 2, 1)}[size])
    return shown(net) or not net.answers


def equal(net, size, C):
    K = seeds(net, size, C, "equal")
    return K.p[max(net.good)].admit(kind="pool", kid=K.kid, S=near(K, max(net.good)), B=1) is None


def junk(net, size, C):
    def early(K, out):
        for c in C:
            g = K.gen[c]
            g["parts"] = [x + int(net.rng.integers(P)) for x in g["parts"]]
            K.say(out, c, K.p[c].bound(g["view4"], c, g["parts"], g["sd"]))
    K = made(net, size, C, r5=early).survey()
    return shown(signing(K, alone(K)).net)


def honest(net, size, C, how):
    K = made(net, size, C, how).survey()
    for S in (alone(K), near(K, *net.good), tuple(K.p)):
        for p in K.p.values():
            store = p.save()
            p.restart(), p.load(store)
        signing(K, S)
    return not judge(net)[0] and judge(net)[1] >= 1 and len(net.answers) >= 3 and not net.refused


full, more = dict(full=True), lambda x, *a, **b: (lambda net, size, C: x(net, size, C, *a, **b) > 0.9)
ACROSS, SAME = {A5: (1, 4), A7: (1, 6)}, {A5: (1, 2), A7: (1, 3)}
GAP, BARE = {A5: (2, 3, 6, 7), A7: (2, 3, 4, 5, 9, 10)}, {A5: FIRST[A5], A7: ONE[A7]}
ask = lambda *sets: sum((play(asked, TWO, {A5: x, A7: y}) for x, y in sets), [])
SETS = (("rises", "a rising set", ask(((1, 1, 2, 4, 5), (1, 1, 2, 3, 4, 6, 7)), ((1, 2, 2, 4, 5), (1, 2, 3, 4, 4, 6, 7)), ((1, 2, 2, 2, 4, 5, 6), (1, 2, 3, 4, 4, 4, 4, 6, 7, 8))) + play(falling, GAP)),
        ("inside", "a set inside the key", ask(((1, 2, 4, 5, 8), (1, 2, 3, 4, 6, 7, 11)), ((1, 2, 4, 5, 6, 8, 9), (1, 2, 3, 4, 6, 7, 8, 11, 12, 13)))),
        ("size", "the size", ask(((1, 2, 4, 5, 6, 7), (1, 2, 3, 4, 6, 7, 8, 9)), ((1, 2, 4, 5), (1, 2, 3, 4, 6, 7)))),
        ("every", "the bit", play(asked, TWO, {A5: tuple(range(1, 8)), A7: tuple(range(1, 11))}, "some")))
NAMES = (("one key", "one key under g", play(host, LAST, None)), ("g free", "g is free in round 8", play(host, LAST, "r7")), ("g recorded", "g is recorded there", play(host, LAST, "r8")),
         ("write ends", "a write of g ends what a lost name has left, after a loss of name and entry", play(host, LAST, "lost")),
         ("no drop, record last, write ends", "no drop is under way in round 8, the record of a deal goes last, and this end", play(host, LAST, "begun")),
         ("drop all, write ends", "approvals drop with the key, and this end", play(host, LAST, "whole") + play(host, LAST, "drop")),
         ("approval names", "an approval names a held key", play(late, LAST, "generate") + play(late, LAST, "deal")), ("name at load", "the record of g at a load", play(kept, LAST, "deal")),
         ("name at load, record stays", "this record, and that of round 8 at a drop", play(kept, LAST, "generate")))
TABLE = (
    ("constants", "constants: no level noise; the grids give the first part", play(more(grids, "flat", "grid"), FIRST, **full)),
    ("constants", "constants: widths of zero; a forgery", play(narrow, FIRST, **full)),
    ("constants", "constants: estimates with no noise; a level with no hidden piece; a narrow key", play(looks, FIRST, "exact") + play(looks, ONE, "empty")),
    ("constants", "constants: a row with a low level; a release", play(signs, FIRST, "low")),
    ("constants", "constants: a pair one short of its level; a new sum", play(looks, TWO, "short", want="sum")),
    ("programs", "the name of the programs, for pieces and level noises: a new sum", sum((play(program, LAST, x, y) for x in ("piece", "level") for y in ("start", "load")), [])),
    ("programs", "the same, for noises of groups: a narrow key", play(program, FIRST, "group", "start") + play(program, FIRST, "group", "load")),
    ("sizes, key check", "sizes of the blocks in order, and the key check: a narrow key", play(looks, {A5: (1, 2, 3, 4), A7: (5, 6, 7, 8, 9, 10)}, "swapped")),
    ("cover", "the blocks cover all parties, against a number outside: a forgery", play(read, {A5: (1, 5, 6, 7), A7: (1, 2, 7, 8, 9, 10)}, "stranger", **full)),
    ("cover, disjoint", "cover and disjoint blocks, against a cheater in both: a forgery", play(read, {A5: (1, 5, 6, 7), A7: (1, 2, 7, 8, 9, 10)}, "twice", **full)),
    ("weight places", "weights at places with a variance only: a narrow key", play(looks, ONE, "place") + play(looks, ONE, "place", "deal")),
    ("digest whole", "the blocks in the digest of the description: a new sum", play(split, LAST, sizes=(A7,))),
    ("seed bytes", "bytes of its own for each seed of a deal: a forgery", play(read, FIRST, how="deal", **full)),
    ("new bytes", "new bytes for a new deal: a forgery", play(again, FIRST, **full)),
    ("dealer check", "the dealer's check: a release on a key that failed", play(signs, FIRST, "long", "deal")),
    ("pair keys", "a key for each pair, dealt and generated: single responses across the blocks", play(signs, GAP, how="deal", honest=ACROSS) + play(signs, GAP, honest=ACROSS)),
    ("pick by g", "g in the pick: a forgery on the approval for another deal of the same dealer", play(other, LAST, **full)),
    ("tag of the link", "the tag of the link on the seeds in the clear: a new sum", play(passed, LAST)),
    *(("pick by name, " + x, "the pick by the name of the key, and %s: a release on the approval of a false deal" % t, y) for x, t, y in NAMES),
    ("pick by name", "the pick by the name alone, after a loss of the record of round 8: the same", play(host, LAST, "record")),
    ("tag", "the tag of the store: a release on planted values", sum((play(stored, LAST, x) for x in ("kappa", "seeds", "weights")), [])),
    ("test again", "the test of the description at a load: a release on rests that no check read", play(stored, LAST, "build")),
    ("stored weights", "weights from the store: the same", play(stored, LAST, "same", sizes=(A7,)) + play(stored, MID, "same")),
    ("memory only", "no pool in the store: a share, by two responses on one nonce", play(stored, LAST, "pool")),
    ("one store each", "one store for each key: a live key was lost", play(stored, LAST, "later")),
    ("all sign", "N signatures at an outsider: it took false differences that the cheaters signed", play(outside, FIRST, "signed")),
    ("kid differences", "the differences in the identifier: it took false ones under the true certificate", play(outside, FIRST, "true")),
    ("seed place", "the place in the draw of a seed: a forgery", play(read, LAST, **full)),
    ("pad place", "the place in a pad: a forgery", play(read, MID, **full)),
    ("commit name", "a name for the bytes of the commitment: a forgery", play(read, ONE, **full)),
    ("one list", "one list of places for pieces and pairs: single responses", play(signs, MID, honest=SAME)),
    ("compare pieces", "digests of pieces are compared: a narrow key", play(lambda *a: shown(seeds(*a, "pieces").net, "key"), FIRST)),
    ("seed order", "one order of seeds in a noise key: the same", play(looks, FIRST)),
    ("kind label", "the kind in the label of a draw: the first part shows", play(more(grids, "plain", "kind"), FIRST, **full)),
    ("pair named", "the pair in its key: equal keys at an honest party, which refuses a lawful set", play(equal, LOW)),
    *((x, "%s: sums of one party show" % t, play(lambda *a: shown(made(*a).net, "shows"), ONE)) for x, t in (("mask fraction", "masks on the fraction"), ("mask image", "on the image"), ("mask differences", "on the differences"), ("mask level", "the level in their label"))),
    ("mask width", "masks of 24 bits: under 16 bits, part of an honest fraction", play(bare, BARE, "width", **full)),
    ("mask count", "masks on all values: under the counts of ML-DSA-65, part of an honest fraction, image and difference", play(bare, BARE, "count", **full)),
    ("bound fraction", "the fraction in the commitment: a forgery", play(planted, FIRST, "fraction", **full)),
    ("bound image", "the image in the commitment: a forgery", play(planted, FIRST, "image", **full)),
    ("opens", "openings meet their commitments: a forgery", play(planted, FIRST, "image", **full)),
    ("key check", "the key check: a release on a key that failed", play(signs, FIRST, "long")),
    ("check all", "the check on the rests for all N: the same", play(signs, FIRST, "all", every=True)),
    ("check row", "each rest at the row of its pair: a release on the kappa of another row", play(signs, FIRST, every=True)),
    ("draws", "no failed draw, against zero in its place: a narrow key", play(dry, FIRST)),
    ("certified, approval names", "N signatures before a pool, and an approval names a held key: a release on a key that failed at another honest party", play(early, ONE)),
    ("level", "the level is formed: a new sum", play(signs, MID, honest=SAME, want="sum", task=lambda K: {1: dict(level=K.plan.levels[1])})),
    ("row", "the row is formed: a release on a row with a low level", play(signs, FIRST, task=lambda K: dict(row=K.plan.c["rows"][K.plan.T] | dict(level=0)))),
    ("rest by pair", "the rest of its pair, at a whole block: a narrow key", play(asked, ONE, {A5: (1, 2, 3, 4, 5), A7: (1, 2, 3, 4, 5, 6, 7)}, want="key", pair={A5: (3, 4), A7: (5, 5)})),
    ("kappa by pair", "kappa of its pair, at a whole block: a release on another kappa", play(signs, ONE, honest={A5: (3,), A7: (5,)})),
    ("scale", "the scale is formed: a new sum", play(signs, FIRST, want="sum", task=lambda K: dict(scale=K.plan.L))),
    ("matrix", "the matrix from the store: a release under another one", play(signs, FIRST, commit=lambda L, r: [x.update(A=ZERO) for x in r.values()])),
    ("low bits", "t0 from the store: a release on another pick", play(signs, FIRST, commit=lambda L, r: [x.update(t0=ZERO) for x in r.values()])),
    ("mu", "mu is formed: a forgery", play(stray, FIRST, "mu", **full)),
    ("empty context", "the empty context: a signature in the context of key generation", play(stray, FIRST, "context", **full)))
IDLE = (
    ("form", "the word for the form", play(looks, FIRST, "form", want="")), ("rising", "rising blocks", play(looks, FIRST, "falling", want="")),
    ("disjoint", "disjoint blocks alone", play(read, {A5: (1, 5, 6, 7), A7: (1, 2, 7, 8, 9, 10)}, "twice", **full)), ("bounded", "the range of weights", play(looks, FIRST, "large", want="")),
    ("sizes", "sizes of the blocks alone", play(looks, {A5: (1, 2, 3, 4), A7: (5, 6, 7, 8, 9, 10)}, "swapped")),
    ("pick by name", "the pick by the name alone, while the record of round 8 stays", sum((y for *_, y in NAMES), [])), (", ".join(x for x, *_ in NAMES), "all rules on g, beside the pick by the name", sum((y for *_, y in NAMES), [])),
    ("first", "one description", play(twice, FIRST)), ("compare pairs", "digests of pairs", play(lambda net, size, C: (lambda K: shown(signing(K, near(K, *ACROSS[size])).net))(seeds(net, size, C, "pairs")), GAP)),
    ("set label", "family and set in the label of a draw", play(lambda *a: shown(seeds(*a, "equal").net), LOW)), ("group name", "family and group in a noise", play(lambda *a: shown(seeds(*a, "equal").net), LOW)),
    ("pair salt", "the salt in a pair key", play(signs, GAP, honest=ACROSS, want="")), ("bound differences", "the differences in the commitment", play(planted, FIRST, "differences")),
    ("bound place, bound view", "place and view in the commitment", play(copied, FIRST)), ("ranges", "ranges of openings", play(above, FIRST, **full)),
    *(("pick by name, " + x, "the pick by the name and two of three rules on a drop under way, beside %s" % t, play(host, LAST, "begun"))
      for x, t in (("record last, write ends", "the test in round 8"), ("no drop, write ends", "the record of a deal last"), ("no drop, record last", "the end at a write"))),
    *(("pick by name, " + x, "the pick by the name and one of two rules on a whole drop, beside %s" % t, play(host, LAST, "whole") + play(host, LAST, "drop"))
      for x, t in (("write ends", "the drop of approvals"), ("drop all", "the end at a write"))),
    ("certified", "N signatures before a pool, alone", play(early, ONE)), ("approval names", "the test that an approval names a held key, alone", play(early, ONE)),
    ("mask kind", "the contribution in the label of a mask", play(lambda *a: shown(made(*a).net), ONE)),
    *((x, t + " alone", y) for x, t, y in SETS),
    (", ".join(x for x, *_ in SETS) + ", kappa by pair", "all four tests on the set, and kappa by its pair", sum((y for *_, y in SETS), [])))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, sum((play(honest, C, how) for C in (FIRST, LAST, MID) for how in ("generate", "deal")), []), Land)
    for text, plays in (("weights", play(looks, FIRST, "half", want="")), ("the cut", play(looks, FIRST, "cut", want="")), ("seeds of cheaters", play(lambda *a: shown(seeds(*a, "equal").net), LOW)), ("openings of cheaters", play(junk, FIRST))):
        nets = [Land(7) for _ in plays]
        check("a free or picked field is changed, all steps pass and nothing shows: " + text, not any(x(n) or n.refused or not n.pools for x, n in zip(plays, nets)))
    for test in ("grid", "kind"):
        got = [x(Land(9)) for x in play(grids, FIRST, "plain", test, **full)]
        check("control: the test on the %s gives these shares of a lawful key: %.2f, %.2f" % (test, *got), max(got) < 0.2)
