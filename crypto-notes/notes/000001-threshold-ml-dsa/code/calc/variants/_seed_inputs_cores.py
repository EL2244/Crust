"""Plays on the ring form, on step 8 by blinds and on smaller set-ups for seed_engine_inputs.py. A play gives True if its move worked."""
from _seed_inputs_plays import *

FIVE, SET = (1, 2, 3, 4, 5), (1, 3, 4, 6, 7)
inv = lambda x: powq(np.asarray(x) % Q, Q - 2)
body = lambda S, K_=2, d=3: dict(K=K_, S=S, dealers=S[:d])


def start(net, C=(4, 5), K_=2, move=None, **more):
    w = World(net, profile(5, 2, "ring", 24 // K_, **more), C)
    got = w.ok and w.batch(body(FIVE, K_), move=move)
    return w, got[1] if got and w.passed(got) else None


def off(w):
    """Lifts outside the range of Lemma 3 on cores."""
    o, f = w.at[w.honest()[0]].cur.out, w.pr["f"]
    x, top_ = (w.true(P, lambda o: o.xi) + 16 * CELL * (o.J << o.grid)) % Q, w.true(Z, lambda o: o.W)[:, 0] + (o.J >> o.mid)
    t = (crt(x, w.true(P, lambda o: o.U), 16) - Q * top_ + Q) % (16 * Q) - Q
    return int(((t < -f - 17) | (t >= Q + (f + 1) * 2**5 - (Q >> 18))).sum())


def false_top(move=None, least=4, **more): return lambda net: (lambda w, g: bool(g) and off(w) >= least)(*start(net, move=move, **more))
def bit_of(w, i): return value(B, {j: w.e(j).log["bits"][i] for j in (1, 2, 3)}, (1, 2, 3))
def pieces(w, name, mod): return sum(w.e(4 if 4 not in V else 5).piece(V, Z, "src", name, 24, mod).astype(np.int64) for V in w.e(4).keys.sets if V != (4, 5))


def shared(net):
    w, g = start(net, ())
    return (w.said("carry in") ^ w.said(("ring", 0)) == w.true(B, lambda o: o.bit) ^ bit_of(w, 0)).all()


def parity(net):
    """The bit under the square modulo 4, from a reply that was sent modulo 16."""
    w, g = start(net)
    seen, known_ = w.said(("lift", 2)), pieces(w, ("lift", 2), 4)
    mod = 16 if seen.max() > 3 else 4
    fit = np.array([((known_ + h)**2 + known_ + h - seen) % mod == 0 for h in range(4)])
    sure = [len({(k + h) % 2 for h in np.flatnonzero(c)}) == 1 for k, c in zip(known_, fit.T)]
    return sum(sure) >= 10 and ((known_ + fit.argmax(0)) % 2 ^ w.said(("ring", 2)) == bit_of(w, 2))[sure].all()


def one_group(net):
    w, g = start(net, (), groups=((0, 1, 2),))
    return bool(g) and not w.attempt(g, FIVE, 0) and {r for _, _, r in net.refused} == {"B19 the sum on the top"}


def dither(net):
    w, g = start(net, K_=1)
    w.attempt(g, FIVE, stop=1)
    one, pooled = sum(w.e(5).piece(V, Z, "src", "U", 24).astype(np.int64) for V in w.e(5).keys.sets if 5 not in V), pieces(w, "U", None)
    return any(((sum(w.m[1].values()) - mine) % 16 == (w.true(Z, lambda o: o.T)[:, 0] + w.true(B, lambda o: o.bit)) % 16).all() for mine in (one, pooled))


def old_dither(net):
    w, g = start(net, (), 1)
    w.attempt(g, FIVE, stop=1)
    a, x = sum(w.m[1].values()), w.true(B, lambda o: o.bit).astype(int)
    got = w.batch(body(FIVE, 1), carried=((g, 0),))
    w.attempt(got[1], FIVE, stop=1)
    y = w.true(B, lambda o: o.bit).astype(int)
    return (x != y).sum() > 3 and ((sum(w.m[1].values()) - a) % 16 == (y - x) % 16).all()


def wrong(w, g, k, good):
    """True if an honest signer took true on a false top or low part."""
    m, S = w.pr["size"], w.honest()[:3]
    W, low_ = w.true(Z, lambda o: o.W)[k * m:k * m + m, 0], lambda v: (w.true(P, lambda o: o.xi)[k * m:k * m + m] - 8 * w.at[v].cur.at[k].c * w.s2[:m]) % Q
    return any((w.W[v] != W).any() or (w.psi[v] != low_(v)).any() for v in good)


def eight(lie, first=False, **more):
    def play(net):
        w, g = start(net)
        if first:
            w.attempt(g, FIVE, 0)
            w.first = w.m[3]
        return wrong(w, g, 1, w.attempt(g, FIVE, 1, lie=lie(w, g), **more))
    return play


by8 = lambda st, v, x: x ^ 8 * (np.arange(len(x)) == 0).astype(np.uint8) if st == "top" else x
by1 = lambda st, v, x: (x + (np.arange(len(x)) == 0)) % Q if st == "low" else x
then = lambda a, b: lambda st, v, x: b(st, v, a(st, v, x))


def null(w, g):
    """A shift of the low part on which the weights of the digest before it vanish."""
    def lie(st, v, x):
        if st != "low":
            return x
        M = w.p[5].weights8(w.p[5].cur.at[1].d, 12)[1].T.astype(object)
        for i in range(11):
            M[i] = M[i] * pow(int(M[i, i]), -1, Q) % Q
            for t in range(11):
                M[t] = M[t] if t == i else (M[t] - M[t, i] * M[i]) % Q
        return (x + np.append(-M[:, 11] % Q, 1).astype(np.int64)) % Q
    return lie


def own_test(w, g):
    """The total toward a cheater is taken off each reply."""
    total = lambda n: RING[n].add(RING[n].total(np.concatenate([w.m[3][j][5][n] for j in (1, 2, 3, 4)])), w.p[5].cur.at[1].own[RING[n]])
    return then(by1, lambda st, v, x: {n: RING[n].sub(y, total(n)) for n, y in x.items()} if st == "sums" else x)


def own_term(w, g): return then(by1, lambda st, v, x: {n: RING[n].sub(RING[n].zero(1), w.m[3][v][v][n]) for n in x} if st == "sums" and v in w.m[3][v] else x)


def two_attempts(w, g):
    """Messages of two attempts under one pad give the hidden pieces of both blinds."""
    def lie(st, v, x):
        if st != "sums" or v in w.C:
            return by1(st, v, x)
        at = lambda j, zero, f: (F.sc(weight(2, j, 0, (0, 4, 5)), zero) + F.sc(weight(2, j, 4, (0, 4, 5)), f(4)) + F.sc(weight(2, j, 5, (0, 4, 5)), f(5))) % Q
        gap = [F.zero(1), -w.p[5].weights8(w.p[5].cur.at[1].d, 12)[1][:1] % Q]
        D = lambda j, k: at(j, gap[k], lambda c: w.p[c].cur.at[k].wires[F][0])
        part = lambda k: sum(w.e(4 if 4 not in V else 5).piece(V, F, "step 8", (k, v), 1) for V in w.e(4).keys.sets if V != (4, 5)) % Q
        b = lambda j, k: at(j, part(k), lambda c: w.p[c].cur.at[k].blind(F, v, 0))
        L, phi = lambda j, y: F.sc(weight(2, 0, j, FIVE), y), lambda j, y: F.sc(weight(2, j, 0, (0, 4, 5)), y)
        i, j = [l for l in (1, 2, 3) if l != v]
        y = {l: (w.m[3][l][v]["F"] - w.first[l][v]["F"] - L(l, F.mul(b(l, 1), D(l, 1))) + L(l, F.mul(b(l, 0), D(l, 0)))) % Q for l in (i, j)}
        c = lambda l, k: L(l, phi(l, D(l, k)))
        h = div(F, F.sub(F.mul(y[i], c(j, 0)), F.mul(y[j], c(i, 0))), F.sub(F.mul(c(i, 1), c(j, 0)), F.mul(c(j, 1), c(i, 0))))
        return dict(x, F=F.sub(x["F"], F.mul(F.add(part(1), h), gap[1])))
    return lie


def seven(net, C=(6, 7), prog="ring", sets=(SET,), **more): return World(net, profile(7, 2, prog, 12, sets=sets), C, **more)


def reads(w, su, S=SET, dealt_={}, made=None, **more):
    """A batch and one attempt on this set-up. True if the seeds that the adversary holds give s2. made names the batch that made a carried block."""
    got = w.batch(body(S, 1), prep=S, su=su, **more)
    if not w.passed(got):
        return False
    good = w.honest()
    w.attempt(got[good[0]], S, stop=2)
    if 2 not in w.m or any(x is None for x in w.m[2].values()):
        return False
    bad_ = [j for j in S if j not in good]
    at = made or Box(su=su, rid=w.rid, sets=w.e(bad_[0]).keys.sets)
    seeds = dict.fromkeys(at.sets, bytes(32)) | {V: k for x in list(w.p.values()) + list(w.x.values()) if x.corrupt for V, k in x.store["setup"].get(at.su, dict(seeds={}))["seeds"].items() if any(k)} | dealt_
    point = lambda j: (lambda s: sum(s.draw(P, "src", ("block", i), 12, p) for i, p in enumerate(S[:3])) % Q)(with_rid(Party(Box(f=2, sets=at.sets, seeds={j: seeds}, mem={j: {}}), j, dict(prep=S, outs=())), at.rid))
    L, c, (a, b) = lambda j: weight(2, 0, j, S), w.at[bad_[0]].cur.at[0].c, w.C
    rest = sum(w.m[2].values()) - sum(L(j) * w.at[j].low_point(w.at[j].cur, w.at[j].cur.at[0], slice(0, 12)) % Q for j in bad_)
    share = (sum(L(j) * point(j) % Q for j in good) - rest) % Q * inv(8 * c) % Q      # the weighted points of s2 at honest signers
    mine = lambda x: w.p[x].store["key"][w.kid].s2[:12]
    share -= sum(L(j) * ((weight(2, j, a, (0, a, b)) * mine(a) + weight(2, j, b, (0, a, b)) * mine(b)) % Q) % Q for j in good)
    return (share % Q * inv(sum(L(j) * weight(2, j, 0, (0, a, b)) % Q for j in good)) % Q == w.s2[:12] % Q).all()


def with_rid(s, rid):
    s.rid = rid
    return s


def stranger(how):
    """A stranger sits at number 3 in a run for pair keys."""
    def play(net):
        w = seven(net)
        w.x[3] = w.stranger(3)
        by = b"dealer" if how == "dealt" else "run"
        su = w.setup(SET, run=w.pairs({j: w.p[j] for j in SET} | w.x, by), names={j: w.p[j].ek for j in SET} if how in ("list", "dealt") else None)
        return bool(su) and (how == "none" or w.admit(w.kid, su, ("run", by))) and reads(w, su)
    return play


def twin(net):
    """The dealer of the key has dealt seeds for another list, with a stranger at number 3, on an own run of the true holders."""
    six = (1, 2, 3, 4, 6, 7)
    w = seven(net, sets=(six,))
    w.x[3] = x = w.stranger(3)
    x.store["run"][w.run] = w.p[6].store["run"][w.run]
    su = w.dealt(b"dealer", six, w.p | w.x, run=w.run).name
    return w.admit(w.kid, su, (b"dealer", "run")) and reads(w, su, (1, 2, 4, 6, 7))


def later(net):
    w = seven(net)
    mine = w.dealt(b"other", SET)
    return w.admit(w.kid, mine.name, (b"other", b"other")) and reads(w, mine.name, dealt_=mine.seeds)


def mixed(net):
    """An own set-up on a dealt run, and a dealt set-up on an own run."""
    w = seven(net)
    for su, by in ((w.setup(SET, run=w.pairs(w.p, b"dealer")), ("run", b"dealer")), (w.dealt(b"dealer", SET, run=w.run).name, (b"dealer", "run"))):
        got = w.admit(w.kid, su, by) and w.batch(body(SET), su=su)
        if not (got and w.passed(got) and w.attempt(got[1], SET, 0) == [1, 3, 4]):
            return False
    return True


def other(who=SET, f=None, sets=(SET,), **more):
    def play(net):
        w = seven(net, sets=sets, **more)
        su = w.ok and w.setup(who, f, w.pairs({j: w.p[j] for j in who} | w.x))
        return bool(su) and w.admit(w.kid, su) and reads(w, su, who)
    return play


def lone(net):
    """Two strangers of the run prepare in place of two holders. The one honest term shows the hidden bits under squares."""
    phi = weight(0, 3, 0, (0, 6, 7))
    more = next(x for x in combinations(range(8, 16), 2) if B.mul(weight(0, 0, 3, (3, 6, 7) + x), B.mul(phi, phi ^ 1))[0] & 1)
    w = seven(net, prog="squares", more=more)
    su, prep = w.setup(SET), (3, 6, 7) + more
    w.admit(w.kid, su)
    w.batch({}, prep=prep, su=su)
    if 1 not in w.seen:
        return False
    term, e, part = w.seen[1][0][3]["r"], w.e(6), Z.zero(12)
    for c in prep[1:]:
        term = plus(Z, term, values(Z, 12, 16, w.e(c).keys.pairs[3, c], (3, c), "pad", 1, e.rid, "r"), 16, -1)
    for V in e.keys.sets:
        if 3 not in V and V != (6, 7):
            part = Z.add(part, Z.sc(weight(1, 3, 0, (0,) + V), Z.const(w.e(7 if 6 in V else 6).piece(V, Z, "src", "r", 12, 16))))
    point = [Z.add(part, Z.sc(weight(1, 3, 0, (0, 6, 7)), Z.const(np.full(12, h, np.uint8)))) for h in range(16)]
    fit = np.array([Z.pr(Z.sc(weight(1, 0, 3, prep), Z.add(x, Z.mul(x, x))), 16) == term for x in point])
    true_ = w.e(3).piece((6, 7), Z, "src", "r", 12, 16)
    return all({h % 2 for h in np.flatnonzero(c)} == {t % 2} for c, t in zip(fit.T, true_))


def ranks(net):
    w = seven(net, ())
    su = w.setup(SET)
    w.admit(w.kid, su)
    got = w.batch(body(SET), su=su)
    return w.passed(got) and not w.attempt(got[1], SET, 0) and {r for _, _, r in net.refused} == {"B19 the sum on the low part"}


def other_key(w):
    """The holders also take a key that the adversary deals, with a set-up of its own. Gives kid, the set-up and its seeds."""
    rng, prof = w.net.rng, [x.take_profile(p=dict(w.pr, dealer=b"other")) for x in w.p.values()][0]
    s2, co, salt = rng.integers(-4, 5, 24), rng.integers(0, Q, (2, 24)), rng.bytes(32)
    k, seeds = {x: rng.bytes(32) for x in combinations(w.all, 2)}, {V: rng.bytes(32) for V in combinations(w.all, 2)}
    kid = [w.p[j].take_key(dealer=b"other", prof=prof, salt=salt, t=b"u", points=dict(s2=(s2 + co[0] * j + co[1] * j * j) % Q),
                           pairs={l: k[min(j, l), max(j, l)] for l in w.all if l != j}, seeds={V: x for V, x in seeds.items() if j not in V}) for j in w.all][0]
    su = w.p[1].store["key"][kid].setup
    w.seats[su] = w.p
    return kid, su, seeds


def finer(net):
    """Two keys share a set-up of five, and no holder is corrupt. The profile of the other key keeps five middle digits, and this one three."""
    w = World(net, profile(7, 2, "ring", 12, sets=(SET,), groups=((0, 1, 2),)))
    five, keep = w.setup(SET), w.pr
    w.admit(w.kid, five)
    w.pr = dict(keep, groups=((0, 1, 2), (3, 4)))
    kid = other_key(w)[0]
    w.pr = keep
    w.admit(kid, five)
    g = w.batch(body(SET), prep=SET, su=five, kid=kid)[1]
    return w.passed(w.batch(body(SET), prep=SET, su=five, carried=((g, 0),))) and off(w) >= 3


def moved(how, handed=False):
    """A block is carried into a batch of the key. It comes from a batch of this key on another admitted set-up (out of five holders or into five),
    or of a key that the adversary dealt, on the set-up that came with it (dealt).
    If handed, the adversary also gets all seeds of the set-up that made the block, which lies outside the model."""
    def play(net):
        w = seven(net)
        five = w.setup(SET)
        w.admit(w.kid, five)
        kid, su, seeds = other_key(w) if how == "dealt" else (w.kid, None, {})
        su, to, seeds = dict(out=(five, w.su, {}), into=(w.su, five, {}), dealt=(su, w.su, seeds))[how]
        g = w.batch(body(SET, 1), prep=SET, su=su, kid=kid)[1]
        made = Box(su=su, rid=w.rid, sets=w.e(6).keys.sets)
        seeds = seeds | {V: k for j in SET if handed for V, k in w.p[j].store["setup"][su]["seeds"].items()}
        return reads(w, to, dealt_=seeds, made=made, carried=((g, 0),))
    return play


def named(net):
    """The steps after the message name a set-up that the adversary has dealt for another key, and signers get two messages."""
    w = seven(net)
    su, mine = w.setup(SET), w.dealt(b"other", SET)
    w.admit(w.kid, su)
    g = w.batch(body(SET, 1), su=su)[1]
    msg = {1: b"a", 3: b"b", 4: b"a", 6: b"a", 7: b"a"}
    w.attempt(g, SET, msg=msg, stop=2, setup=mine.name)
    r = {}
    for j in (1, 3):
        a = Box(d=name_of(name_of(g, 0, msg[j]), w.W[j]))      # the digest and the challenge of this signer, from what it was told
        a.c = challenge_of(a.d)
        pad = sum((1 if j < l else -1) * values(P, 12, Q, flow(32, "layer", mine.pairs[x], w.kid, mine.name, x), x, "low", a.d) for l in SET if l != j for x in [(min(j, l), max(j, l))])
        y = (w.m[2][j] - pad) % Q * inv(weight(2, 0, j, SET)) % Q
        y -= sum(weight(2, j, c, (0, 6, 7)) * ((w.p[c].cur.out.xi - 8 * a.c * w.p[c].store["key"][w.kid].s2[:12]) % Q) % Q for c in (6, 7))
        r[j] = y % Q * inv(weight(2, j, 0, (0, 6, 7))) % Q, a.c
    return r[1][1] != r[3][1] and ((r[1][0] - r[3][0]) % Q * inv(8 * (r[3][1] - r[1][1])) % Q == w.s2[:12] % Q).all()


def two_kids(net):
    """The first split reaches holder 1 only, and the second all others."""
    w = World(net, profile(5, 2, "ring", 12), (5,), key="none")
    w.s2 = net.rng.integers(-4, 5, 24)
    kid = w.deal((1,)) | w.deal((2, 3, 4, 5))
    return bool(w.publish(kid, w.p)) and not any(w.passed(w.batch(body(FIVE), prep=FIVE, kid=kid[j], su=w.p[j].store["key"][kid[j]].setup)) for j in (1, 2))


def stores(net, more):
    """Under all rules. The adversary also gets the seeds in the stores of the holders named in more, after the attempt."""
    w = seven(net)
    su = w.setup(SET)
    return w.admit(w.kid, su) and reads(w, su, dealt_={V: k for j in more for V, k in w.p[j].store["setup"][su]["seeds"].items()})


def blinds(net, more):
    """Under all rules. All 40 products are flipped, and each sum of Verdict loses the error times the blind that the seeds of the cheaters and of the holders named in more give."""
    def make(w):
        def move(stage, sent, reply):
            if stage == "verdict":
                seeds = {V: k for j in w.C + more for V, k in w.p[j].store["setup"][w.su]["seeds"].items()}
                for v in w.good:
                    reply[v]["K"] ^= kmul(np.bitwise_xor.reduce([values(K, 1, None, k, V, "blind", w.rid, (v, 1)) for V, k in seeds.items()]), error(w.e(5)))
        return both(shift("z"), move)
    return products(40, make, 40, coins="hashed")(net)


def apart(net):
    """Among 3f + 2 holders, two batches with no honest party in common carry one block, and each opens its low part."""
    w, seen = World(net, profile(5, 1, "ring", 12, T=3), (5,)), []
    g = w.batch(body((1, 2, 5), 1, 2))[1]
    kept = dict(w.p[5].items)
    for S in ((1, 2, 5), (3, 4, 5)):
        w.p[5].items.update(kept)
        got = w.batch(body(S, 1, 2), prep=S, carried=((g, 0),))
        if not w.passed(got):
            return False
        w.attempt(got[5], S, msg=b"%d" % S[0], stop=2)
        seen.append((sum(w.m[2].values()), w.p[5].cur.at[0].c))
    (a, c), (z, d) = seen
    return c != d and ((a - z) % Q * inv(8 * (d - c)) % Q == w.s2[:12] % Q).all()


def spoils(net):
    """Under all rules. One cheater flips its term at a kept place of a batch that carries a block, and sends false MACs in a set-up."""
    w, g = start(net, (5,), 1)
    kept = dict(w.p[5].items)
    got = w.batch(body(FIVE, 1), carried=((g, 0),), move=shift("carry in", 1, 0))
    failed = not any(got[j] for j in w.good)
    w.p[5].items.update(kept)
    gone = not w.passed(w.batch(body(FIVE, 1), carried=((g, 0),)))
    held = len(w.p[1].store["setup"])
    return failed and gone and w.setup(FIVE, spoil=5) is None and all(len(w.p[j].store["setup"]) == held for j in w.good) and {r for _, _, r in net.refused} == {"engine: Verdict", "base: carried", "base: echo"}


def course(p, C, S, key):
    """Keys, a report, a batch with two attempts, a carried block and a restart."""
    def run_(net):
        w = World(net, p, C, (8, 9), key)
        ok = bool(w.publish(dict.fromkeys(w.all, w.kid), w.p))
        su = w.su if S == w.all else w.setup(S)
        got = w.admit(w.kid, su) and w.batch(body(S, 2, p["f"] + 1), prep=S, su=su)
        good = w.honest()
        ok = ok and w.passed(got) and off(w) == 0 and w.attempt(got[1], S, 0) == w.attempt(got[1], S, 1) == good
        g = w.batch(body(S, 2, p["f"] + 1), prep=S, su=su)[1]
        w.attempt(g, S, 0, stop=1)
        got = w.batch(body(S, 2, p["f"] + 1), prep=S, su=su, carried=((g, 0),))
        ok = ok and w.passed(got) and off(w) == 0 and w.attempt(got[1], S, 1) == good and not w.attempt(g, S, 1)
        w.p[1].restart()
        return ok and not w.attempt(got[1], S, 0)
    return run_


same = lambda lie: lambda w, g: lie
C9, NAME = "C9 wires stay in their set-up, A9 on cores the set-up", "Name wires stay with their key, A9 on cores the key"
honest = [mixed, course(profile(5, 2, "ring", 12), (5,), FIVE, "run"), course(profile(5, 2, "ring", 12, groups=((0, 1, 2),)), (), FIVE, "deal"),
          course(profile(7, 2, "ring", 12, sets=(SET,)), (6, 7), SET, "run"), course(profile(7, 2, "ring", 12, sets=(SET,)), (2, 7), SET, "deal"), course(profile(5, 1, "ring", 12, T=4, fold=False, sets=((1, 2, 4, 5),)), (5,), (1, 2, 4, 5), "deal")]
table = [
    ("B7 moduli", "B7, the moduli 16, 8 and 4: false lifts pass, with no lie", [false_top()]),
    ("B7 a lifted bit for each place", "B7, a lifted bit for each place: sums of hidden bits show", [shared]),
    ("B8 terms modulo 2^n", "B8, terms modulo 2^n: bits of the top show", [parity]),
    ("B9 the row of a square", "B9, the row of a square: false lifts pass", [false_top(shift("carry", lambda e: e + 2 & 15))]),
    ("B9 whole weights", "B9, whole weights: a square that is off by 8 passes if its weight is even", [false_top(shift("carry", 8, 0), 1)] * 16),
    ("B11 a kept place for one group", "B11, a kept place for one group: an honest attempt fails", [one_group]),
    ("B12 the dither over all sets", "B12, the dither over all sets: the top of the core shows", [dither]),
    ("B12 the same pieces in both rings", "B12, the same pieces in both rings: false lifts pass, with no lie", [false_top()]),
    ("B12 a new dither", "B12, a new dither: differences of carries show", [old_dither]),
    ("B16 weights after the last reply", "B16, weights after the last reply: true on a false low part", [eight(null)]),
    ("B16 whole weights", "B16, whole weights: true on a top that is off by 8", [eight(same(by8))] * 6),
    ("B17 whole blinds", "B17, whole blinds: the same", [eight(same(by8))] * 3),
    ("B17 a blind for each signer", "B17, a blind for each signer: true on a false low part", [eight(own_test)]),
    ("B18 the last digest in pads", "B18, the last digest in pads: the same", [eight(two_attempts, True)]),
    ("B18 no term toward itself", "B18, no term toward itself: the same", [eight(own_term, targets=True)]),
    ("B19 the sum on the top", "B19, the sum on the top: true on a false top", [eight(same(by8))]),
    ("B19 the sum on the low part", "B19, the sum on the low part: true on a false low part", [eight(same(by1))]),
    ("C2 the run lists the holders, C5 the list of the run", "C2 with C5, the list of an own run: s2, beside one stranger", [stranger("list")]),
    ("C3 seeds among the holders of the set-up", "C3, seeds among the holders of the set-up: s2, beside one stranger", [other(more=(8,))]),
    ("C5 the list of the run", "C5, the list of a dealt run: the same", [stranger("dealt")]),
    ("C5 the list of the set-up", "C5, the list of a dealt set-up on an own run: the same", [twin]),
    ("C5 the list of the set-up, C5 the list of the run", "C5, both lists, of own runs: the same", [stranger("admit")]),
    ("C5 a dealer of the record", "C5, a dealer of the record: s2, to a later dealer", [later]),
    ("C6 an admitted set-up", "C6, an admitted set-up: s2, beside one stranger", [stranger("none")]),
    ("C6 the f of the key", "C6, the f of the key: s2", [other(f=1)]),
    ("C7 targets in the set-up", "C7, targets in the set-up: bits under squares show, beside two strangers", [lone]),
    ("C8 numbers and not ranks", "C8, numbers and not ranks: an honest attempt fails", [ranks]),
    (C9 + ", " + NAME, "C9 with the test of Name on the key of a wire, and row A9 on cores: s2, from a block of a key that the adversary dealt", [moved("dealt")] * 2),
    (NAME, "the test of Name on the key of a wire, and its copy on cores: false lifts pass with no corrupt holder, from a block of a key that keeps more middle digits", [finer] * 3),
    ("C10 keys of the batch", "C10, keys of the batch: s2, on two messages", [named] * 2),
    ("C15 one kid", "C15, one kid: a key is published on which no batch runs", [two_kids]),
    ("I2 the same signers and preparers", "section 4, an item stays with its signers and preparers: two batches among 3f + 2 holders take one block, and s2 shows", [apart] * 2),
]
idle = [
    ("A1 one list on the rounding only", "A1, one list on the rounding only", [false_top(shift("carry", lambda e: e + 2 & 15), link="list")]),
    ("B9 even", "B9, the test on an odd reply (the row refuses it)", [false_top(shift("carry", 1), 1)]),
    ("B17 the attempt in blinds", "B17, the attempt in blinds", [eight(own_test, True), eight(two_attempts, True)]),
    ("C1 sets of 2f + 1 holders", "C1, sets of 2f + 1 holders (the set-up refuses)", [other((1, 3, 6, 7), sets=((1, 3, 6, 7),))]),
    ("C2 the run lists the holders", "C2 alone (C5 refuses)", [stranger("list")]),
    ("C6 a set of the profile", "C6, a set of the profile", [other((1, 2, 3, 6, 7))]),
    (C9, "C9 and its copy on cores", [moved("out"), moved("into"), moved("dealt")]),
    ("C9 wires stay in their set-up, Name wires stay with their key", "C9 and the test of Name (row A9 on cores refuses)", [moved("dealt"), finer]),
]
