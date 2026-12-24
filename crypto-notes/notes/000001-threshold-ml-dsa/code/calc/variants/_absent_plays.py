"""Plays for tables_absent_inputs.py on Tables A to C: a lying coordinator beside f cheaters. A play puts hidden values into a message only through peek and use, which fail if the view does not give them, but oracle forms both of its guesses from the point of an honest place. truth and refused read hidden values to judge a list and to pick one."""
from itertools import combinations, product

from _absent_lead import *

FIVE, C, S5, TWO = profile(7, 2, 5), (1, 2), [0, 1, 2, 3, 4], lambda K: H("turns", K.kid, 2)
plus = lambda x, by=1: x + np.array([Lin(by)] * len(x), object)


def play(f, *a, **k):
    def run(net):
        try: return f(net, *a, **k)
        except (Stop, Blind): return False
    return run


def sure(net, b=1):
    """Kits whose verdict is a pass at each number."""
    kit = net.S.kit
    net.S.kit = lambda seed, i: dict(kit(seed, i), b=np.array([Lin({net.new(b): 1}) for _ in range(8)], object))


def listed(K, S, a, set_, msg=b"A", **x): return List(K, S, msg, [(a, kits(K, K.all, use=("kid", x.get("kid") or K.kid))[0])], set_, **x).number().release()


def truth(K, x, i=0):
    """The true response of a position, from the memory of the honest signers."""
    pts = {j: K.S.response(x.picks[i].c, K.p[j].mem["items"][x.pos[i][0].name]["mu"], x.sets[j]) for j in x.S}
    return np.array(list(K.S.K.line(pts, slots(len(x.sets[x.S[0]]))).values())).T.ravel()


def refused(K, n=1, at=0):
    """A list after Number whose true verdict at this position, and before it, is a refusal."""
    while True:
        a = attempts(K, K.all, 2, 2, 2) + attempts(K, K.all, 2, 2, 2)
        x = List(K, S5, b"A", list(zip(a[:n], kits(K, K.all, n))), TWO(K), a[n].coin if n > 1 else None).number()
        x.sets = {j: x.st(j)["turns"] for j in S5}
        if not any(K.net.num(K.net.ideal.kits[k]["b"][K.S.cell(P[0])]) for (_, k), P in list(zip(x.pos, x.P))[:at + 1]): return x


def false_number(net, how):
    K = born(net, profile(7, 2, 5, chain=2 if how == "second" else 1), C, turns=(2,))
    at = int(how == "second")
    x, F = refused(K, 1 + at, at), K.S.K
    bend = lambda zeros, n=3: [plus(y, P // 2 * w[0]) for y, w in zip(list(F.line(dict(zip([-1] + S5, x.P[at])), [-1] + S5[:n - 1]).values()), F.w([-1] + zeros, [-1] + S5[:n - 1]))]
    x.lie = dict(P=lambda v, j, _: v[:at] + [bend([j, (j + 1) % 5]) if how == "bent" else bend([0, 3, 4], 4) if how == "long" else bend([1, 2])])
    x.release(1 + at)
    return net.knows(truth(K, x, at))


def oracle(net):
    """Holders 5 and 6 were absent and hold the items as free. One is given a true guess of the number, and one a false guess."""
    K = born(net, FIVE, C, turns=(2,))
    a, kit, out = attempts(K, K.all, 2, 2)[0], kits(K, K.all)[0], []
    List(K, S5, b"A", [(a, kit)], TWO(K)).number().release()
    S = [1, 2, 3, 5, 6]
    x = List(K, S, b"A2", [(a, kit)], TWO(K), who=[1, 2, 5, 6]).number()
    for j, gap in ((5, 0), (6, 1)):
        guess = K.S.K.line({l: K.S.const(x.st(l)["pts"][0]) for l in (1, 2, j)}, [-1, 1, 2])
        out.append(K.p[j].release(name=x.name, xi=K.S.K.zero(1), P=[[plus(guess[-1], gap), guess[1], guess[2]]], count=1) is not None)
    return out == [True, False]


def false_coin(net):
    sure(net)
    K = born(net, FIVE, C, turns=(2,))
    return bool(listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K), lie=dict(coin=lambda v, j, _: plus(v))).z)


def twice(net, how):
    """One attempt is answered twice."""
    sure(net)
    K = born(net, profile(8, 2, 5) if how == "sets" else FIVE, C, turns=(2,))
    if how == "salt":
        req, who = ask(K, "attempts", K.all, 2, kz=2, load=None, count=1)
        a, b = (committed(Batch(K, req, who).deal().check().end(), 1)[0] for _ in range(2))
    else:
        a = b = attempts(K, K.all, 2, 2)[0]
    listed(K, S5, a, TWO(K)), listed(K, [1, 2, 5, 6, 7] if how == "sets" else S5, b, TWO(K), b"A2")
    return net.fixes()


def unasked(net):
    sure(net)
    K = born(net, FIVE, C, turns=(2,))
    return bool(listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K), approve=False).sig)


def unasked_full(net):
    """The same at full size, on true kits, until the stock verifier accepts."""
    big = Forms(int(net.rng.integers(99)), net.drop, True)
    big.met, big.refused = net.met, net.refused
    K = born(big, FIVE, C, turns=(2,))
    for _ in range(30):
        x = listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K), approve=False)
        if x.sig: return K.S.verify(K.key.t, b"A", x.sig)


def two_keys(net, how):
    """Two keys among the same holders. A load, an attempt or a set of turns of one serves the other."""
    sure(net)
    K = born(net, FIVE, C, turns=(2,))
    a, other = attempts(K, K.all, 2, 2)[0], TWO(K)
    K.deal(turns=(2,))
    if how == "load": return attempts(K, K.all, 2, 2, load=a.load) and "false u" in net.bad
    return bool(listed(K, S5, a if how == "item" else attempts(K, K.all, 2, 2)[0], other if how == "turns" else TWO(K)).z)


def slots_differ(net, how):
    sure(net)
    K = born(net, profile(7, 2, 5, chain=2 if how == "chain" else 1), C, turns=(2,))
    if how == "load": return attempts(K, K.all, 2, 2, 2, load=attempts(K, K.all, 1, 1)[0].load) and "false u" in net.bad
    if how == "holders": return attempts(K, K.all, 1, 1, load=attempts(K, S5, 1, 1)[0].load) and net.fixes()
    if how == "degree":      # no set can break this bound alone, since kz <= k, M > 2f' and 2T - N > f give it
        K = born(net, profile(9, 1, 6, {1: (1,)}), (0,))
        listed(K, K.all[:6], attempts(K, K.all, 1, 1)[0], turns(K, K.all, 4, 4))
    if how == "low": listed(K, S5, attempts(K, K.all, 2, 1)[0], turns(K, K.all, 2, 1))
    if how == "list": listed(K, S5, attempts(K, K.all, 2, 1)[0], TWO(K))
    if how == "chain":
        a, first = attempts(K, K.all, 2, 2, 2) + attempts(K, K.all, 2, 1), net.S.kit
        sure(net, 0)
        k0 = kits(K, K.all)
        net.S.kit = first
        List(K, S5, b"A", list(zip(a[1:], k0 + kits(K, K.all))), TWO(K), a[0].coin).number().release(2)
    return net.fixes()


def short(net, how):
    """A panel of Commit holds one honest holder. Four short values nearly fix its point of the mask, and twenty releases then leave one short key."""
    sure(net)
    K = born(net, profile(9, 1, 6, {1: (1,) if how == "kz" else (1, 4)}, **dict(panel=2) if how == "degree" else {}), (0,), turns=(4,))
    F, name, left = K.S.K, H("turns", K.kid, 4), np.array(list(product(range(-4, 5), repeat=4)))
    w, m, line = np.array([r[1] for r in F.w([0, 1], slots(4))]), np.arange(P), F.w(slots(4) + [0], [1])[0]
    for _ in range(20):
        a = attempts(K, K.all[:6], 1, 4, say=dict(panel=[0, 1]))[0]
        t = np.array(net.raw(a.sent[1][0, 0] + a.sent[0][0, 0] + K.S.bar([0, 1], 0, K.p[0].mem["items"][a.name]["mu"], 4)))      # both terms, with the part of the cheater on the mask taken off
        fit = m[(abs((t[None] + m[:, None] * w + P // 2) % P - P // 2) <= 80).all(1)]
        x = listed(K, K.all[:6], a, name)
        point = lambda s: sum(c * (K.S.turn(s.copy(), e) @ line[:4] + line[4] * net.num(K.p[0].disk["turns"][name]["pts"][e][0])) for e, c in enumerate(x.picks[0].c))
        left = np.array([s for s in left if (net.num(x.Z[1][0]) - point(s)) % P in fit])
    return len(left) == 1 and (left[0] == K.S.centre(K.key.parts[0])).all()


def unlisted(net):
    """Masks on one slot, which the profile does not list for two slots. Their degree lies under T and the panels."""
    sure(net)
    K = born(net, profile(7, 2, 5, {1: (1,), 2: (2,)}), C)
    name = turns(K, K.all, 2, 1)
    [listed(K, S5, a, name) for _ in range(3) for a in attempts(K, K.all, 2, 1, 2)]
    return net.fixes()


def false_rows(net, how):
    """Among 2f + 1 on wires of degree f + 1 a false sum passes the ideal check, since the honest points do not fix these wires."""
    K = born(net, FIVE, C)
    lie = dict(place=lambda v, B: [plus(x) for x in v])
    if how == "load": return attempts(K, S5, 2, 1, lie=lie) and "false u" in net.bad
    name = turns(K, S5, 1, 2, lie=lie)
    held = K.S.K.line({j: K.p[j].disk["turns"][name]["pts"][0] for j in S5}, slots(2))
    return not K.S.K.same(np.array(list(held.values())).T.ravel(), K.key.parts[2])


def ghosts(K, h, kid=None, key=None):
    """Cheaters under keys of their own, at all numbers but h."""
    out = {j: Machine(K.net, ("ghost", j), True).draw(j, K.order, caps=K.caps) for j in K.all if j != h}
    for p in out.values():
        p.disk.update(desc=K.desc, dsc=K.dsc, keys=dict(K.p[h].disk["keys"]), store={kid or K.kid: dict(rho=(key or K.key).rho, t=(key or K.key).t, pts=[K.S.K.zero(n) for n in K.S.size], own=ZERO)})
    return out


def known_keys(net, how):
    K = born(net, FIVE, C[:1 + (how != "rank")])
    if how == "strangers":
        who = ghosts(K, 0) | {0: K.p[0]}
        K.run(admit=[K.kid], who=who, say=dict(keys={j: (1, p.ek) for j, p in who.items()}))
        Batch(K, *ask(K, "turns", S5, 1, who={j: who[j] for j in S5}, kz=1)).deal()
    if how in ("dealt", "kind"):      # the holders make a key, and trust the dealer with another key only
        keys = {(j, l): net.show(H("known", j, l)) for j in K.all for l in K.all}
        name = K.every(K.all, lambda p: p.dealt_run(dealer=b"dealer", salt=ZERO, keys={l: keys[pair(l, p.num)] for l in K.all if l != p.num}, ranks=dict.fromkeys(K.all, 1)))[0]
        K.every(K.all, lambda p: p.admit(name=name, use="deal"))
        if how == "kind": K.runs = [name]
        else: K.run(admit=["gen"])
        make(K, K.all)(K.all)
        turns(K, S5, 1, 1, runs=[name], loose=True)
        return net.fixes(K.key)
    if how == "none": turns(K, S5, 1, 1, runs=[], loose=True)
    if how == "repeat": Batch(K, *ask(K, "turns", [0, 1, 1, 2, 2], 1, kz=1), dict(join=lambda v, j, B: ZERO), loose=True).deal()
    if how == "split": turns(K, S5, 1, 1, lie=dict(notes=lambda v, j, B: v if j < 4 else v[:1] + [ZERO] + v[2:]), loose=True)
    if how == "rank":
        old = K.p[6]
        K.reseat(6), back(K, S5, [6]), old.read()
        turns(K, [0, 1, 3, 4, 6], 1, 1, runs=K.runs[::-1], loose=True)
    return net.fixes()


def counted(net, how):
    """More attempts than twice the cap of a holder, or more than this cap at one holder."""
    K = born(net, profile(9, 1, 6, {1: (1,)}, cap=2), (0,))
    for L in [[0, j, j + 1] for j in (1, 3, 5, 7)] if how == "few" else [K.all, K.all]:
        [attempts(K, L, 1, 1) for _ in range(2)]
        [m.restart() for m in K.m.values() if how == "restart"]
    return net.bad.count("commit") > 2 * (1 + (how == "few"))


def ciphertexts(net, how):
    K = born(net, FIVE, order=1, caps=(1, 1))
    if how == "seat": K.reseat(6)
    if how == "restart": K.m[6].restart()
    salt = K.p[6].run0(members=K.all, star=[6])
    K.p[6].run1(salts=[salt] * 7)
    return net.made[K.p[0].ek] > 6


def ranks(net):
    """Two seats on one number reach holders 0 and 2 in falling order. Gives True if no five givers repair the higher one. A new offer of the higher seat would end the stall."""
    K = born(net, FIVE, order=1)
    K.reseat(6, 2, admit=[1])
    low = K.p[6]
    K.reseat(6, 3)
    [K.p[j].seat(label=low.disk["label"], ek=low.ek) for j in (0, 2)]
    def works(O):
        try: return K.run(O + [6], [6], [K.kid, ("repair", K.kid)]) and repair(K, O, [6])[6]
        except Stop: return False
    return not any(works(list(O)) for O in combinations(K.all[:6], 5))


def generate(net, how):
    K = Com(net, profile(9, 1, 6), (0,))
    K.run(admit=["gen"]), K.run(admit=["gen"])
    go = lambda kind, L, k, runs: Batch(K, *ask(K, kind, L, k, ("gen", 0), runs)).deal().check().end()
    one = go("gen1", K.all, 2, K.runs).b(0)
    for L in ([0, 1, 2, 3, 4], [0, 5, 6, 7, 8]) if how == "L" else [K.all]:
        K.p[0].mem["gen"] = one
        B = go("gen2", L, 3 if how == "k" else 2, K.runs[::-1] if how == "runs" else K.runs)
    if how != "whole": return net.fixes()
    K.kid = B.go(lambda j, p: p.generated(rid=B.rid[j], **B.reply(B.out, j, K.all, [(2, 2)], "list")))[1]
    K.key = net.pubs[K.p[1].disk["store"][K.kid]["t"]]
    return K.true() and sign(K, K.all, K.all[3:], 2, 2, turns(K, K.all, 2, 2), b"A") and not net.fixes()


def planted_turns(net):
    """A repaired seat takes a later set of turns, zeros from another dealer."""
    sure(net)
    K = born(net, FIVE, C, turns=(2,))
    K.reseat(3), back(K, [0, 1, 2, 4, 5], [3])
    K.p[3].late_turns(dealer=b"other", kid=K.kid, pts=[K.S.K.zero(2)] * 2)
    listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K))
    return net.fixes()


def own_turns(net):
    """The holders make a key, and trust the dealer with another key only. It sends turns of zero, and a response opens on the bare nonce."""
    sure(net)
    K = Com(net, FIVE, C)
    K.run(admit=["gen"]), make(K, K.all)(K.all)
    K.every(K.all, lambda p: p.late_turns(dealer=b"dealer", kid=K.kid, pts=[K.S.K.zero(2)] * 2))
    return bool(listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K)).z)


def names_in_d1(net, how):
    """One signer is shown another set of turns, or another list of runs with the same first run."""
    sure(net)
    K = born(net, FIVE, C, turns=(2,))
    other = turns(K, K.all, 2, 2)
    lie = dict(turns=lambda v, j, _: other if j == 4 else v) if how == "turns" else dict(runs=lambda v, j, _: v + [ZERO] * (j == 4))
    listed(K, S5, attempts(K, K.all, 2, 2)[0], TWO(K), lie=lie)
    return net.fixes()


def published(net, how):
    K = Com(net, FIVE, C)
    K.run(admit=["deal"])
    own = net.S.key(True)
    key = (K.dsc, b"kid", own.rho, own.t, "dealt", tuple(K.all))
    if how == "few":
        K.deal(to=[0, 1, 2])
        key = K.p[0].tell_key(kid=K.kid)
    net.links |= {(K.p[j].vk, key) for j in C if net.use(K.p[j].tk)}
    return key and Outsider(net, K.desc, "dealt", 7).publish(key=key, by=dict(few=[0, 1, 2], again=[1, 2, 2], f=[1, 2])[how], msg=b"", sig=b"")


def frozen(net):
    """Five of seven hold the key. Two of them cheat and stop once it is published, and the five honest holders can neither sign nor repair."""
    K = born(net, FIVE, C, L=S5)
    marks(K, S5)
    if not Outsider(net, K.desc, "dealt", 7).publish(key=K.every([0, 3, 4], lambda p: p.tell_key(kid=K.kid))[0], by=[0, 3, 4], msg=b"", sig=b""): return False
    K.every([5, 6], lambda p: p.admit(name=K.runs[0], use=("repair", K.kid)))
    def works(f, *a):
        try: return bool(f(*a))
        except Stop: return False
    return not works(lambda: repair(K, [0, 3, 4], [5, 6])[5]) and not works(turns, K, K.good(), 1, 1) and not works(attempts, K, K.good(), 1, 1)


def no_slots(net):
    """The profile lists masks on two slots only. Five holders with no set of turns can prepare on one slot, and no list fits."""
    K = born(net, profile(7, 2, 5, {1: (2,), 2: (2,)}))
    def works(kz, z):
        try: return bool(sign(K, S5, S5, 1, kz, turns(K, S5, 1, z), b"A"))
        except Stop: return False
    return not any(works(kz, z) for kz in (1, 2) for z in (1, 2))


def other_dealer(net):
    """The dealer reaches three holders. A second dealer copies rho and t, and reaches the others first."""
    K = Com(net, FIVE, C)
    K.run(admit=["deal"])
    key, false = net.S.key(), net.S.key(True)
    false.rho, false.t = key.rho, key.t
    K.deal(key, to=[0, 1, 2])
    return K.deal(false, dealer=b"other", to=[3, 4, 5, 6]) and not K.true(key=key)
