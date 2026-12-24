"""Plays on Table A and on further signer rules for silent_norms_inputs.py. A play gives True if the move worked."""
import copy
from fractions import Fraction

from _silent_norms_drive import *


def start(net, N=3, T=2, C=(3,), S=(1, 3), ready=True, **more):
    ps, kid = born(net, N, T, C)
    r = Session(net, ps, kid, S, **more)
    r.approve()
    if ready:
        r.ready()
    return r


def three(net, **kw): return start(net, 5, 3, (3, 5), (1, 3, 5), **kw)
def big(net): return net.rng.integers(0, Q, 2816)
def false(r, tries=40, **kw): return bool(r.until(r.false, tries, **kw))
def holds(net, w, value): return bool((w % Q).any()) and dot(w, net.recs[1]["share"].ravel()) == value % Q      # a true sum on the share of party 1
def chi(r, name): return weights(r.ps[3].coin(r.ps[3].ctxs[name], "chi"), 1, 2816)


def fraction(r, C, lam):
    """Party 1 released under the weight lam. Beside the shares of C, the release shows c s1 modulo a small number."""
    out = r.until(lambda o: o.released, 60)
    if not out:
        return False
    net, ses, (b, i), chat = r.net, r.view(), out.att, r.state(out.att)["chat"]
    at = lambda j: reduce(lambda acc, x: acc * Fraction(1 - x, j - x), [x for x in (0,) + C if x != j], Fraction(1))
    mod = lambda f: f.numerator * inv(f.denominator) % Q
    known, f = sum(mod(at(j)) * net.recs[j]["share"][:L] % Q for j in C) % Q, lam * at(0)
    v = (out.rounds[4][1] - out.rounds[6][1]) * inv(8) + sum(net.ideal[b, ses["lk"][j]]["Y"][i] for j in r.S if j != 1) - 2 * G * r.g[b][i] - ses["P"].c0 - mod(lam) * times(chat, known)
    arc = (2 * (v % Q) * f.denominator + Q) // (2 * Q)
    return f.denominator > 1 and ((f.numerator * centre(times(chat, net.key.s[:L])) + Q * arc) % f.denominator == 0).all()


def s2_from(r, delta, c1, c2=0, rest=0):
    """Party 1 sent rest - 16 (c1 - c2) L s2. The share of party 3 then gives s2."""
    lam, d = r.view()["lam"], (-16 * (c1 - c2)) % Q
    got = intt(ntt(delta - rest) * np.array([inv(x) for x in d]) % Q) + lam[3] * r.net.recs[3]["share"][L:]
    return bool((centre(got) == r.net.key.s[L:]).all())


def within(r, one, two):
    """One released on a mask, and two read it again. Then psi of two shows within 8 at all places, though the test on true values refuses it."""
    if not (one and one.released and two.read and r.refused(two.att, False)):
        return False
    ses, a, net = r.view(), r.state(two.att), r.net
    psi = sum(net.ideal[two.att[0], ses["lk"][j]]["xi"][two.att[1]] for j in r.S) + 8 * times(a["chat"], net.key.s[:L])
    mine = sum(net.ideal[two.att[0], ses["lk"][3]]["xi"][two.att[1]] + 8 * ses["lam"][3] % Q * times(a["chat"], net.recs[3]["share"][:L]) for _ in "x")
    return bool(((psi - (two.rounds[4][1] - one.rounds[6][1] + mine)) % Q < 8).all())


def liar(net, how):
    """A second dealer deals a record under the same public key, or, for "kid", under another key. For "kid", "named" and "same key", signer 1 approves for the kid that this deal gives, if it gives one. For "macs" both signers approve for the kid of the true deal, and the plays with "first" approve nothing."""
    ps, kid = born(net, 3, 2, (3,))
    fake = records(net, stock_key(net.rng) if how == "kid" else net.key, net.lks, 2, None if how == "kid" else net.rng.integers(0, Q, (L + K, 256)))
    if how != "kid":
        fake[1]["images"] = fake[2]["images"] = net.recs[1]["images"]
        fake[3]["delta"], fake[1]["macs"][3] = 0, fake[3]["keys"][1]
    lie = lambda j, **more: deal(ps[j], b"liar", b"salt", fake[j], **(dict(dealer=b"dealer") if "named" in how else more))
    if "first" in how:
        ps[2].store.clear()
        r = Session(net, ps, {1: kid, 2: lie(2)}, (1, 2))
        return r.ready() is not None
    other = lie(1, kid=kid)
    r = Session(net, ps, kid, (1, 3))
    if how == "macs":
        ps[3].lie["share"] = (fake[3]["share"] - net.recs[3]["share"]).ravel() % Q
        ps[3].store[0].update(macs=fake[3]["macs"], pad=fake[3]["pad"], keys=fake[3]["keys"], delta=fake[3]["delta"])
        r.approve()
        return r.ready() is not None and false(r)
    [p.approve(k, r.S, b"", b"m") for p, k in ((ps[1], other), (ps[3], kid)) if k]
    return forged(r)


def forged(r, msg=b"m", ctx=b"", asked=None, **kw):
    if r.run is None and r.ready() is None:
        return False
    out = r.until(lambda o: o.released, 60, **(dict(msg=msg, ctx=ctx) | (asked or {})), **kw)
    if not out:
        return False
    a, key = r.state(out.att), r.net.key
    sig = assemble(key.A, power2round(key.t)[0], a["ct"], a["w1"], sum(out.rounds[4].values()) % Q, r.g[out.att[0]][out.att[1]], r.view()["P"].c0, sum(out.rounds[6].values()) % Q)
    return verifies(key.pk, sig, ctx, msg)


def dealers(net, who):
    net.corrupt, ps = {3}, {j: Full(net, j, j == 3) for j in (1, 2, 3)}
    return ps[1].keygen(lks=tuple(p.lk for p in ps.values()), T=2, dealers=who) is not None and net.leak is not None


def redeal(net):
    """One dealer deals a key of 2 of 3 and a key of 3 of 3 on one list. Two cheaters hold the first key."""
    ps, _ = born(net, 3, 2, (2, 3))
    key = stock_key(net.rng)
    new = records(net, key, net.lks, 3)
    [deal(p, b"dealer", b"second", new[j]) for j, p in ps.items()]
    one = net.ideal["wire", 1, b"second"] - net.ideal["wire", 1, b"salt"] + 2 * net.recs[2]["share"] - net.recs[3]["share"]
    return bool((centre(3 * one - 3 * new[2]["share"] + new[3]["share"]) == key.s).all())


def twice(net, how):
    """One attempt under two challenges."""
    r = start(net)
    p = r.ps[1]
    p.disk = copy.deepcopy((p.ses, p.ctxs))
    other = copy.deepcopy((r.ps[3].ses, r.ps[3].ctxs))
    one = r.attempt(until=2)
    c1 = r.state(one.att)["chat"]
    if how == "restart":
        p.restart()
    r.ps[3].ses, r.ps[3].ctxs = other
    r.approve(b"n")
    two = r.attempt(b"n", att=one.att, mask=r.masks[1], until=2)
    return two.open and s2_from(r, one.rounds[2][1] - two.rounds[2][1], c1, r.state(one.att)["chat"])


def sets(net, how):
    if how == "points":
        return fraction(start(net, points={1: 1, 3: 2}), (3,), Fraction(2))
    S, lam = ((1, 3), Fraction(3, 2)) if how == "short" else ((1, 3, 3), Fraction(9, 4))
    return fraction(start(net, 5, 3, (3, 5), S), (3, 5), lam)


def impostor(net):
    """A cheater stands in for the honest party 2 under a key of links that the request brings."""
    ps, kid = born(net, 3, 2, (3,))
    x, rec = Full(net, 2, True), records(net, net.key, net.lks, 2, net.rng.integers(0, Q, (L + K, 256)))[2]
    x.store.append(rec | dict(pk=net.key.pk, me=2, A=net.key.A, kid=kid))
    r = Session(net, {1: ps[1], 2: x}, kid, (1, 2), lks={2: x.lk})
    r.approve()
    return r.ready() is not None and fraction(r, (3,), Fraction(2))


def wide(net, how):
    if how == "narrow":
        return false(start(net, row=ROWS[2] | dict(w=1)))
    r = start(net, row=ROWS[2] | dict(w=Q) | (dict(cap=9999) if how == "row" else {}))
    return bool(r.until(lambda o: o.at == 6 and not o.released and len(o.rounds[5][1]) == 1280, 40))


def hinted(net, how):
    net.rng = np.random.default_rng(HINT_SEED)
    r = start(net, **(dict(t0=np.zeros((K, 256), np.int64)) if how == "t0" else {}))
    return false(r, HINT_TRIES, batch=dict(na=16, nm=6))


def renamed(net):
    r = start(net)
    again = Session(net, r.ps, r.kid, r.S, fresh=r.fresh)
    return again.ready() is not None and false(again)


def spoiled(net, how):
    r = start(net)
    b = r.batch(stop=True)
    v = net.spoil(b, r.ps[1].lk)
    if how == "run":
        got = r.ps[1].run_join(ses=r.name, batch=b)
        return got is not None and ((got[0] + v["spare"][:2816]) % Q == net.recs[1]["share"].ravel()).all()
    out = r.attempt(att=(b, 0), until=2)
    return out.open and s2_from(r, out.rounds[2][1], r.state(out.att)["chat"], 0, v["xi2"][0] + v["eta2"][0])


def reruns(net, how):
    """Two runs of the key test that stall after their openings."""
    r, seen = (three if how == "pad" else start)(net, ready=False), []
    b = r.batch(1, 1)
    more = dict(named=np.array([1, 0])) if how == "named" else {}
    r.keytest(b, 0, "test", seen=seen, **more), r.keytest(b if how == "batch" else r.batch(1, 1), int(how == "batch"), "test", seen=seen, **more)
    if len(seen) < 2 or None in (seen[0][2][1], seen[1][2][1]):
        return False
    (n1, _, o1), (n2, _, o2) = seen
    if how == "batch":
        w = [weights(r.ps[3].coin(r.ps[3].ctxs[n], "combos"), 1, (COMBOS, 2816))[0] for n in (n1, n2)]
        return holds(net, w[0] - w[1], o1[1]["combos"][0] - o2[1]["combos"][0])
    got = lambda n, j: r.ps[j].heard(r.ps[j].ses[r.name], 1, ("corr", n))

    def nu(n):
        if how != "pad":
            return got(n, 3)[1] * (how == "named")
        (a, x), (b_, y) = ((pair(n, 1, j, got(n, j)[0]), got(n, j)[1]) for j in (3, 5))
        return (x * int(b_[1]) - y * int(a[1])) * inv(int(a[0]) * int(b_[1]) - int(b_[0]) * int(a[1]))
    return holds(net, chi(r, n1) - chi(r, n2), o1[1]["y"] - o2[1]["y"] - nu(n1) + nu(n2))


def false_difference(net):
    """The verifier adds 1 to its difference in two runs that stall. A search through all tags under the second hash then gives nu."""
    r, seen, nu = start(net, ready=False), [], []
    p, x = r.ps[1], r.ps[3]
    x.lie["diff"] = 1
    for _ in "ab":
        n = r.keytest(r.batch(1, 1), 0, "test", seen=seen)
        c = x.ctxs[n]
        x.run_test(name=n, opens={1: seen[-1][2][1]})
        if p.run_answer(name=n) is None:
            return False
        got, head = x.heard(c["ses"], 1, ("second", n)), hashlib.shake_256(repr(["H", "key tag", 2, n, 3, 1, 0])[:-2].encode())

        def fits(tag):
            h = head.copy()
            h.update(b"%d]" % tag)
            return h.digest(32) == got
        nu.append(next(filter(fits, range(Q))) - c["E"][1])
    (n1, _, o1), (n2, _, o2) = seen
    return holds(net, chi(r, n1) - chi(r, n2), o1[1]["y"] - o2[1]["y"] - nu[0] + nu[1])


def kept_bits(net):
    """Stalled runs on the same bits give the lasting key of the verifier."""
    r, rows = start(net, ready=False), []
    for i in range(BITS + 1):
        n = r.keytest(r.batch(1, 1), 0, "test")
        seed, diff = r.ps[3].heard(r.ps[3].ses[r.name], 1, ("seed", n))
        rows.append([int(-x % Q) for x in weights(seed, 0, BITS)] + [1, diff])
    for i in range(BITS + 1):
        f = inv(rows[i][i])
        rows[i] = [x * f % Q for x in rows[i]]
        for k in range(i + 1, BITS + 1):
            rows[k] = [(x - rows[k][i] * y) % Q for x, y in zip(rows[k], rows[i])]
    D = r.ps[3].lie["share"] = big(net)
    r.ps[3].store[0]["macs"][1] = (r.ps[3].store[0]["macs"][1] + rows[-1][-1] * np.append(D, 0)) % Q
    return r.ready() is not None and false(r)


def share(net, how):
    """Party 3 puts a false share under its tags."""
    r, more = start(net, ready=how == "rerun"), {}
    p, D = r.ps[3], big(net)
    true = dict(share=net.recs[3]["share"].ravel())
    p.lie |= {"early": {}, "late": {}, "matrix": dict(matrix=D), "tags": dict(matrix=D, combos=true), "y": dict(y=D), "echo": dict(echo=True), "corr": dict(corr=np.array([7, 0]) * (np.arange(BITS) < 9)[:, None])}.get(how, {})
    if how == "late":
        def late(coin, binds, name):
            w = weights(coin, 3, (COMBOS, 2816))
            (a, b), (c, d), (x, y) = w[0][:2].tolist(), w[1][:2].tolist(), (dot(v[2:], D[2:]) for v in w)
            D[:2] = (b * y - d * x) * inv(a * d - b * c) % Q, (c * x - a * y) * inv(a * d - b * c) % Q      # D lies in the kernel of the weights
            binds[3], p.lie["share"] = ((binds[3][0] + D) % Q, binds[3][1]), D
        more = dict(late=late)
    else:
        p.lie["share"] = D
    if how == "early":
        more = dict(early=lambda coin: p.lie.update(nu=dot(weights(coin, 3, 2816), D)))
    name = r.keytest(r.batch(), 0, "send" if how == "rerun" else None, **more)
    r.run = name
    return name is not None and false(r)


def untested(net):
    """Party 3 binds a false share and takes nu = 0. Party 1 refuses openings that lack it, and party 3 sends the second hash on the value of the product."""
    r = start(net, ready=False)
    p, x = r.ps[1], r.ps[3]
    x.lie["share"] = big(net)
    n = r.keytest(r.batch(), 0, "send")
    c = x.ctxs[n]
    c["nu"] = 0
    r.each(lambda j, s: s.run_send(name=n)), r.each(lambda j, s: s.run_product(name=n)), toss(r.ps, n, "chi"), toss(r.ps, n, "combos")
    opens = r.each(lambda j, s: s.run_open(name=n))
    p.run_test(name=n, opens={}), x.run_test(name=n, opens={1: opens[1]}), p.run_answer(name=n)
    g = weights(x.heard(c["ses"], 1, ("seed", n))[0], 0, BITS)
    x.send(c["ses"], 1, ("second", n), x.label(c, 2, 1, 3, dot(g, x.pads(c, 3, 1)[0, :, 0])))
    r.run = n
    return p.run_pass(name=n) is not None and false(r)


def approval(net, how):
    ps, kid = born(net, 3, 2, (3,))
    r = Session(net, ps, kid, (1, 3))
    ps[3].approve(kid, r.S, b"", b"m")
    if how == "kid":
        other = records(net, stock_key(net.rng), net.lks, 2)
        ps[1].approve(deal(ps[1], b"other", b"s", other[1]), r.S, b"", b"m")
    if how in ("set", "context"):
        ps[1].approve(kid, (1, 2) if how == "set" else r.S, b"" if how == "set" else b"x", b"m")
    if how in ("mu", "c"):
        r.approve(b"fine")
        mu = mu_of(net.key.pk, b"", b"m")
        return forged(r, asked=dict(msg=b"fine"), **(dict(mu=mu) if how == "mu" else dict(hook=lambda rnd, j, last: dict(c=challenge(mu, r.state(r.att, 3)["hat"] ^ nibbles(last[1] ^ last[3]))) if rnd == 2 else {})))
    return forged(r)


def reread(net, how):
    """A response mask is read by a released attempt and by another one."""
    r = far = start(net)
    if how == "session":
        r.ps[3].lie["zero mask"] = True
        far = Session(net, r.ps, r.kid, r.S)
        far.ready()
    for _ in range(60 if how in ("other", "closed") else 5):
        if len(r.atts) < 3 or len(r.masks) < 2:
            r.batch()
        if how in ("other", "closed"):
            one = r.attempt(until=3)
            name = r.attempt(mask=r.masks.pop(), until=1).att if how == "other" else one.att
            [p.close(ses=r.name, att=name, mask=one.mask) for p in r.ps.values()]
            two = r.attempt(mask=one.mask, until=3)
            one = r.attempt(cont=one)
            if within(r, one, r.attempt(cont=two)):
                return True
            continue
        one = far.until(lambda o: o.released, 60)
        r.ps[3].ses[r.name]["mask"].update(r.ps[3].ses[far.name]["mask"])
        for _ in range(12):
            if not r.atts:
                r.batch()
            two = r.attempt(mask=one.mask)
            if within(r, one, two):
                return True
            if two.read:
                break
    return False


def reply(net, how):
    """False replies on a message."""
    r = (three if how == "partners" else start)(net)
    if how in ("tags", "late"):
        fixer(r, 3)
        return false(r)
    if how == "skip":
        return false(r, skip=(3, 5))
    if how == "repeat":      # step 2 again, on another share of zeta with a hash from the cheater
        one = r.attempt(until=2)
        c1, a, other = r.state(one.att)["chat"], r.state(one.att, 3), one.rounds[1][3] ^ 1
        r.ps[3].emit(r.ps[3].ses[r.name], a, 1, other, dict(a["zeta"][1]))
        two = r.ps[1].go(ses=r.name, att=one.att, rnd=2, shares={3: other})
        return two is not None and s2_from(r, one.rounds[2][1] - two, c1, r.state(one.att)["chat"])
    if how == "partners":
        return false(r, gone=(5,))

    def hook(rnd, j, last):
        if rnd not in (4, 6):
            return {}
        a = r.state(r.att)
        want = ((a["d2"][a["J"]] if rnd == 4 else a["d"][a["I"]]) - Q // 2) % Q
        if how == "sum":
            return dict(sum=want)
        own = (want - last[3]) % Q
        return dict(own=own) if j == 1 else dict(shares={1: own if "own share" in net.drop else last[1]})
    return false(r, hook=hook)


def split(net, how):
    """Two honest signers get different requests."""
    r = start(net, C=(), S=(1, 2))
    r.approve(b"n")
    for _ in range(12):
        if len(r.masks) < 2 or not r.atts:
            r.batch()
        out = r.attempt(ask=lambda j: dict(msg=b"mn"[j - 1:j]) if how == "mu" else dict(mask=r.masks[j - 1]))
        if out.released or how == "mu" and out.at == 3 and out.open or r.view()["dead"]:
            return out.released or out.open and out.at >= 3 and how == "mu"
    return False


def digits(net):
    """False calls of the VOLE test digits of the key of tags."""
    r, call, found = start(net), 0, 0
    for i in range(3):
        for g in range(256):
            call += 1
            u, v, _ = net.trees(r.name, r.ps[3].lk, r.ps[1].lk, call)
            e = np.arange(3) == i
            if r.ps[1].vole_check(ses=r.name, frm=3, call=call, corr=(u - 5 - e) % Q, value=5, sums=(v - g * e) % Q):
                found += g << 8 * i
                break
    fixer(r, 3, found)
    return false(r)


def batch(net, how):
    """False values in a batch."""
    r = (three if how == "top" else start)(net, **(dict(leaves={1: 2, 3: 1}) if how == "tree" else {}))
    r.atts, r.masks = [], []
    r.ps[3].lie |= dict(index=dict(index=40), u=dict(u=5600), u2=dict(u2=4800)).get(how, {})
    return false(r, 60, batch={"top": dict(move=8), "sums": dict(sums=16)}.get(how, {}))


def unechoed(net):
    """Of two honest signers one never checks the batch."""
    r = start(net, 5, 3, (5,), (1, 3, 5))
    b = r.batch(stop=True)
    [r.ps[j].batch_check(name=b) and r.ps[j].batch_pass(name=b) for j in (5, 1)]
    return r.attempt(att=(b, 0), mask=(b, 0)).at > 2


def output(net, how):
    """Party 3 moves one place of its last share. The play counts a signature that has an encoding and fails the verifier."""
    r = start(net)
    out = r.until(lambda o: o.released, 60)
    out.rounds[6][3][0, 0] = (out.rounds[6][3][0, 0] + how) % Q
    sig = r.signature(out, b"", b"m")
    return sig is not None and not verifies(net.key.pk, sig, b"", b"m")


HINT_SEED, HINT_TRIES = 0, 150
