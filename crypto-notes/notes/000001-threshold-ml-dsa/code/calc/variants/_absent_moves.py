"""Plays for tables_absent_inputs.py on Table D, on moves of the key, and on rows of Table A that need two committees: repairs, moves, marks, triggers and erasure. Early reads show old places, and late reads whole machines."""
from _absent_plays import *

GIVE = [0, 1, 2, 4, 5]
bump = lambda x, i=0, by=1: [plus(y, by) if n == i else y for n, y in enumerate(x)]
sums = lambda net, K, b, label, to, who, pts: xors([forge(net, K, b, label, l, to, pts(l)) for l in who if l != to])


def forge(net, place, b, label, a, z, *body):
    """A MAC from a toward z, on keys that the view gives."""
    [net.use(x[a][1]) for x in (b["keys"], b.get("other", b["keys"]))[:1 + (b["kind"] == "old" and label != "join" and "both macs" not in net.drop)]]
    return place.mac(b, label, a, z, *body)


def bent(B, j, name, who, through, own, real):
    """A list through the points of some honest senders and a point at j. The MACs of the others are forged."""
    F, p, b = B.S.K, B.who[j], B.b(j)
    line = [F.line({**{l: real[l]["pts"][i] for l in through}, j: own[i]}, who) for i in range(len(own))]
    total = xors([real[l]["macs"][j] if l in through else forge(B.net, p, b, name, l, j, [x[l] for x in line]) for l in set(who) if l != j and who.count(l) % 2])
    return dict(pts=[[B.S.const(x[l]) for l in who[:d + 1]] for x, (_, d) in zip(line, B.x["test"])], total=total)


def around(B, j, name, who, real, value=None):
    """A list through the points of all honest senders but j, and through a value if one is given. The MACs of the cheaters are forged."""
    F, good = B.S.K, [l for l in who if l != j and l not in C]
    line = [F.line({**{l: B.net.peek(real[l]["pts"][i]) for l in good}, **({-1: value[i]} if value else {})}, who) for i in range(3)]
    total = xors([real[l]["macs"][j] for l in good] + [forge(B.net, B.who[j], B.b(j), name, l, j, [x[l] for x in line]) for l in C])
    return dict(pts=[[x[l] for l in who[:3]] for x in line], total=total)


def taker(net, how):
    """A seat on number 3 is repaired. Gives True if it stores a false point or a false key."""
    K = born(net, FIVE, C, order=1)
    K.reseat(3), K.run(K.all, [3], [K.kid, ("repair", K.kid)])
    O, lie, x = GIVE, {}, {}
    false = lambda v, B: {3: bump(v[3])}
    own = lambda B: K.p[3].weigh(B.b(3)["g"], B.V[3])
    if how in ("few", "repeat", "both"):
        O = dict(few=[0, 1, 2, 4], repeat=[0, 1, 4, 2, 2], both=[0, 1, 2, 3, 4])[how]
        lie = dict(V=false, W=lambda v, j, sent, B: bent(B, j, "W", O, [0, 4], own(B), sent) if j == 3 else v)
    if how == "profile":
        O, x = [1], dict(prof=dict(FIVE, f=0))
        K.p[1].disk["store"][K.kid]["pts"] = bump(K.p[1].disk["store"][K.kid]["pts"])
    if how == "key": x = dict(key=net.S.key(True))
    if how == "V": lie = dict(V=false)
    if how == "macs": lie = dict(V=false, W=lambda v, j, sent, B: dict(v, pts=[[y] * 3 for y in own(B)]))
    def kernel(v, al): return v + np.array([Lin(al[1]), Lin(-al[0]), Lin(), Lin()], object)
    if how == "early": lie = dict(V=lambda v, B: {3: [kernel(v[3][0], net.S.K.alpha(4, "weigh", H("repair", B.b(3)["g"], 0), 0))] + v[3][1:]})
    if how == "hash":
        def hashes(v, B):
            B.V = {3: [kernel(B.V[3][0], net.S.K.alpha(4, "weigh", H("repair", B.b(3)["g"], v), 0))] + B.V[3][1:]}
            return v
        lie = dict(hashes=hashes)
    if how in ("old hash", "new hash"):      # a second V, in the kernel of the weights on which the givers have listed
        def late(_, B):
            V = [kernel(B.V[3][0], net.S.K.alpha(4, "weigh", B.b(3)["g"], 0))] + B.V[3][1:]
            K.p[3].given(rid=B.rid[3], V=V, hashes=[H("taken", B.g0, net.raw(B.V[3] if how == "old hash" else V))])
        lie = dict(V=lambda v, B: setattr(B, "g0", B.b(3)["g"]) or v, late=late)
    if how in ("slice", "bent", "lines"): lie = dict(slices=lambda v, B: {**v, 3: dict(v[3], m0=plus(v[3]["m0"]))})
    if how in ("slice", "held"): lie["hold"] = how == "slice" or [3]
    if how == "bent": lie["form"] = lambda v, j, sent, B: dict(v, pts=[[y] * 3 for y in net.S.const(sent[j]["pts"])])
    if how == "lines": lie["form"] = lambda v, j, sent, B: v if j in C else around(B, j, "form", B.L, sent)
    if how == "notes": lie = dict(slices=lambda v, B: {**v, 3: dict(v[3], m0=kernel(v[3]["m0"], net.S.K.alpha(4, "form", H("chain", B.rid[3], [ZERO] * 6), 0)))}, notes=lambda v, j, B: [ZERO] * 6)
    return repair(K, O, [3], lie=lie, loose=True, **x).get(3) and not K.true()


def stalls(K, O, R):
    try: return not all(back(K, O, R).values())
    except Stop: return True


def false_note(net):
    """A request names rho and t of the cheaters, and no honest giver joins. Gives True if a later true repair of the seat stalls."""
    K = born(net, FIVE, C, order=1)
    K.reseat(3), K.run(K.all, [3], [K.kid, ("repair", K.kid)])
    try: repair(K, GIVE, [3], key=net.S.key(True), loose=True)
    except Stop: pass
    return stalls(K, GIVE, [3])


def planted(K, j, kid, key=None):
    """A reader of place j plays all its peers in a repair, and plants points of zero."""
    net, p = K.net, K.p[j]
    p.read()
    who = {l: g for l, g in ghosts(K, j, kid, key).items() if l in [l for l in K.all if l != j][:5]}
    for l, g in who.items():
        g.disk.update(runs={r: dict(x, pair=defaultdict(lambda: ZERO, {j: net.use(x["pair"][l])})) for r, x in p.disk["runs"].items()})
    p.admit(name=K.runs[0], use=("repair", kid))
    return repair(K, sorted(who), [j], kid, key=key, who=who | {j: p})[j]


def replaced(net):
    K = born(net, FIVE, order=1)
    return planted(K, 0, K.kid) and not K.true()


def first(net, C=(), order=1):
    A = born(net, FIVE, C, order)
    marks(A, A.all)
    return A


def news(K, msg, sig, to=None, **x): return [m.trigger(msg=msg, sig=sig, **x) for m in to or K.m.values()]
def lost(*coms): return not any(p.disk["store"] for K in coms for p in K.p.values() if not p.corrupt)


def reads(net, how):
    """Old places 0 and 1 are read early. After the move and its trigger, machines 2 and 3 are read."""
    A = first(net, order=2 if how == "order" else 1)
    A.p[0].read(), A.p[1].read()
    other = net.S.key() if how == "key" else None
    B = heir(A, order=1 if how == "order" else 2, key=other, prof=profile(7, 1, 5) if how == "profile" else None)
    O = S5[:4] if how == "few" else [0, 1, 2, 2, 3] if how == "repeat" else S5
    if how in ("failed", "few", "repeat"): Move(A, B, O, A.all).shift()
    if how == "blind":      # false slices move the point of the blind at bridge 2, and the run fails
        lie = dict(hold=True, slices=lambda v, Q: {**v, 2: dict(v[2], m0=v[2]["m0"] + np.array([Lin(i == 4) for i in range(6)], object))})
        Move(A, B, S5, S5, dict(new=lie)).shift().blind().last()
    x = Move(A, B, S5, A.all, runs=A.runs if how == "swap" else None)
    x.all()
    if how == "swap": B.runs = A.runs
    if how != "key":
        marks(B, B.all)
        msg, sig = trigger(B, B.all)
        news(A, msg, sig, say=dict(crash=how == "crash"))
        [m.restart() for m in A.m.values() if how == "crash"]
    if how == "key":      # a third committee takes the key, and its trigger leaves the places under the other key alive
        A.m[0].read()
        D = heir(A, order=3)
        Move(A, D, S5, A.all).all(), marks(D, D.all), news(A, *trigger(D, D.all))
    A.m[2].read(), A.m[3].read()
    return net.fixes()


def moved_false(net, how):
    """Places pass (four of seven in split), and the new points hold another key."""
    lie, F, O, plant = {}, net.S.K, S5, how in ("F0", "sums", "macs", "ends")
    A = born(net, FIVE, order=1, L=list(range(plant, 7)))
    if plant:      # a reader of old place 0 moves its point in a repair, and newcomers 5 and 6 cheat
        A.p[0].read(), A.p[0].admit(name=A.runs[0], use=("repair", A.kid))
        give = [1, 2, 3, 4, 5]
        repair(A, give, [0], lie=dict(V=lambda v, Q: {0: bump(v[0])}, W=lambda v, j, sent, Q: bent(Q, 0, "W", give, [], A.p[0].weigh(Q.b(0)["g"], Q.V[0]), sent)))
        B = heir(A, (5, 6), stay=S5)
        if how == "macs": lie = dict(old=dict(form=lambda v, j, sent, Q: bent(Q, j, "form", O, [1, 2] if j == 0 else [l for l in (1, 2, 3, 4) if l != j], sent[j]["pts"], sent) if j == 0 else
                                              dict(pts=[[net.S.const(y) for y in F.line({l: sent[l]["pts"][i] for l in (1, 2, 3)}, O[:3]).values()] for i in range(3)],
                                                   total=xors([sent[l]["macs"][j] for l in (1, 2, 3, 4) if l != j] + [forge(net, Q.who[j], Q.b(j), "form", 0, j, [F.line({l: sent[l]["pts"][i] for l in (1, 2, 3)}, [0])[0] for i in range(3)])]))))
        if how == "ends": lie = dict(old=dict(form=lambda v, j, sent, Q: dict(pts=[[y] * 3 for y in net.S.const(sent[j]["pts"])], total=xors(sent[j]["macs"].values()))))
        if how == "F0": lie = dict(old=dict(hold=True))
        x = Move(A, B, O, A.all, lie).shift()
        w0, (v, *c) = F.w(O, [-1])[0][0], F.w([-1, 5, 6], [0])[0]
        delta = bump(x.delta, 0, w0 * v - w0)      # the false point then moves the value by what the blind hides, and the rest is known
        x.blind(delta)
        b, al = x.new.b(5), F.alpha(4, "weigh", x.new.b(5)["g"], 0)
        known = sum(x.new.b(j)["beta"][0][0] * t for j, t in zip((5, 6), c))
        return x.last([x.e[0] - net.peek(np.array([known * (w0 * sum(al))]))] + x.e[1:]).store() and not B.true()
    B = heir(A, C)
    if how == "slice": lie = dict(new=dict(hold=True, slices=lambda v, Q: {**v, 6: dict(v[6], m1=v[6]["m1"] + np.array([Lin(1), Lin(), Lin()], object))}))
    req = {}
    if how == "salt":      # a first run on a false shift shows the blind, and its request runs again
        x = Move(A, B, O, A.all).shift()
        x.blind(bump(x.delta)).last()
        req = dict(req=lambda v, _: x.req)
    x = Move(A, B, O, A.all, lie | req, loose=True).shift()
    if how == "slice": return x.blind().last().store() and not B.true()
    gap = lambda: sum(F.alpha(4, "weigh", x.new.b(0)["g"], 0))
    if how == "twice":
        one, g1 = x.blind(bump(x.delta, 0, 2)).e, gap()
    x.blind(bump(x.delta))
    b = F.line({j: x.new.b(j)["beta"][0] for j in S5[:3]}, [-1])[-1]
    if how == "split":      # three places list under the true sum, and the others under one that fits the list
        go = lambda L, e: B.every(L, lambda p: p.blinded(rid=x.new.rid[p.num], e=e))
        x.mu = go([0, 1, 2], x.e)
        x.mu |= go([3, 4, 5, 6], [-net.peek(F.line({j: m["pts"][i] for j, m in x.mu.items()}, [-1])[-1]) for i in range(3)])
        return x.store() and not B.true()
    e = x.e if how in ("zero", "again", "bent") else [x.e[0] + (np.array([Lin(gap())], object) if how == "bare" else net.peek(b) * gap())] + x.e[1:]
    x.last(e)
    mu = [-net.peek(F.line({j: x.mu[j]["pts"][i] for j in S5[:3]}, [-1])[-1]) for i in range(3)]
    if how == "again": x.last(mu)
    if how == "bent":
        flat = lambda j: [F.line({-1: -e[i], j: x.mu[j]["pts"][i], (j + 1) % 7: x.mu[(j + 1) % 7]["pts"][i]}, [0, 1, 2]) for i in range(3)]
        x.new.lie = dict(last=lambda v, j, sent, Q: dict(v, pts=[[net.S.const(y) for y in z.values()] for z in flat(j)]))
    return x.store() and not B.true()


def sliced(net):
    """No point is planted. Form is held back on the new keys, and a false slice moves the mask at bridge 0, beside corrupt newcomers 5 and 6."""
    A, F = born(net, FIVE, order=1), net.S.K
    B = heir(A, (5, 6), stay=S5)
    lie = dict(hold=True, slices=lambda v, Q: {**v, 0: dict(v[0], m0=v[0]["m0"] - np.array([Lin(i < 4) for i in range(6)], object))})
    x = Move(A, B, S5, A.all, dict(new=lie)).shift()
    w0, (v, *c) = F.w(S5, [-1])[0][0], F.w([-1, 5, 6], [0])[0]
    x.blind(bump(x.delta, 0, w0 * v - w0))
    known = sum(x.new.b(j)["beta"][0][0] * t for j, t in zip((5, 6), c)) * (w0 * sum(F.alpha(4, "weigh", x.new.b(5)["g"], 0)))
    return x.last([x.e[0] - net.peek(np.array([known]))] + x.e[1:]).store() and not B.true()


def exposed(net):
    """A reader of old place 0 plants a point, and no newcomer cheats. After the third step of the move the trigger of another move erases old places 3 and 4. Their machines are then read, and the reader ends the last step of the move in their name."""
    A, F, give, rest = born(net, FIVE, order=1, L=list(range(1, 7))), net.S.K, [1, 2, 3, 4, 5], [0, 1, 2, 5, 6]
    A.p[0].read(), A.p[0].admit(name=A.runs[0], use=("repair", A.kid))
    repair(A, give, [0], lie=dict(V=lambda v, Q: {0: bump(v[0])}, W=lambda v, j, sent, Q: bent(Q, 0, "W", give, [], A.p[0].weigh(Q.b(0)["g"], Q.V[0]), sent)))
    D, B = heir(A, order=2), heir(A, order=3)
    x = Move(A, B, S5, A.all).shift()
    w0, (v, *c) = F.w(S5, [-1])[0][0], F.w([-1, 3, 4], [0])[0]
    x.blind(bump(x.delta, 0, w0 * v - w0))
    held = {j: dict(x.new.b(j)) for j in (3, 4)}      # forms for peek, which the keys of these places must fix
    Move(A, D, give, A.all).all(), marks(D, D.all), news(A, *trigger(D, D.all), [A.m[3], A.m[4]])
    if not (A.p[3].gone and A.p[4].gone): return False
    A.m[3].read(), A.m[4].read()
    known = sum(held[j]["beta"][0][0] * t for j, t in zip((3, 4), c)) * (w0 * sum(F.alpha(4, "weigh", held[3]["g"], 0)))
    mu = B.every(rest, lambda p: p.blinded(rid=x.new.rid[p.num], e=[x.e[0] - net.peek(np.array([known]))] + x.e[1:]))
    total = lambda j: xors([mu[l]["macs"][j] for l in rest if l != j] + [forge(net, B.p[j], x.new.b(j), "last", l, j, [net.peek(y) for y in held[l]["mu"]]) for l in (3, 4)])
    out = B.every(rest, lambda p: p.last(rid=x.new.rid[p.num], pts=[[net.S.const(mu[l]["pts"][i]) for l in (0, 1, 2)] for i in range(3)], total=total(p.num)))
    return not B.true(out[0])


def last_point(net):
    """Among 2f + 1 with two cheaters, each honest place gets a last list through its two honest peers and the value that passes the test for zero."""
    A = born(net, FIVE, C, order=1)
    B = heir(A, C)
    x = Move(A, B, S5, S5).shift()
    x.blind(bump(x.delta)).last()
    x.new.lie = dict(last=lambda v, j, sent, Q: v if j in C else around(Q, j, "last", S5, sent, [-y for y in x.e]))
    return x.store() and not B.true()


def abandoned(net):
    """After the second step of the move a caller abandons new place 0. Its machine is then read, beside corrupt newcomers 5 and 6."""
    A = first(net)
    B = heir(A, (5, 6), stay=S5)
    Move(A, B, S5, A.all).shift()
    B.p[0].abandon(), A.m[0].read()
    return B.p[0].gone and net.fixes()


def born_late(net):
    """The new place on number 4 is read before a seat on its machine takes the old key. False slices move its point of the blind, and a failed run shows a sum on its old points."""
    A = first(net)
    A.p[0].read(), A.p[1].read()
    B = heir(A, stay=[0, 1, 2, 3, 5, 6])
    B.p[4].read()
    A.reseat(4, machine=B.m[4]), back(A, [0, 1, 2, 3, 5], [4])
    def form(v, j, sent, Q):
        if j == 4: return bent(Q, 4, "form", A.all, [], sent[4]["pts"], sent)
        F = net.S.K
        true = [F.line({l: sent[l]["pts"][i] for l in (0, 1, 2)}, [4])[4] for i in range(3)]
        return dict(v, total=xors([sent[l]["macs"][j] for l in A.all if l not in (4, j)] + [forge(net, Q.who[j], Q.b(j), "form", 4, j, true)]))
    lie = dict(slices=lambda v, Q: {**v, 4: dict(v[4], m0=v[4]["m0"] + np.array([Lin(i == 4) for i in range(6)], object))})
    Move(A, B, S5, A.all, dict(new=lie | dict(form=form)), loose=True).shift().blind().last()
    return net.fixes()


def source(net):
    """Readers plant the name of the key at a place of another committee, whose machine then acts as a bridge beside two read places and two cheaters."""
    A = first(net)
    Z, F = heir(A, stay=[]), net.S.K
    planted(Z, 0, A.kid, A.key), A.p[1].read(), A.p[2].read()
    olds, ra, rz = {0: Z.p[0], 1: A.p[1], 2: A.p[2]}, A.runs[0], Z.runs[0]
    if A.kid not in Z.p[0].disk["store"]: return False
    seen = [F.line({j: net.peek(p.disk["store"][A.kid]["pts"][i]) for j, p in olds.items()}, [3, 4]) for i in range(3)]
    key = lambda j, l: net.use(olds[j].disk["runs"][ra if j else rz]["pair"][l])
    for j in (3, 4):
        g = olds[j] = Machine(net, ("cheat", j), True).draw(j, 1)
        g.disk.update(desc=A.desc, dsc=A.dsc, keys=dict(A.p[1].disk["keys"]), store={A.kid: dict(A.p[1].disk["store"][A.kid], pts=[x[j] for x in seen])},
                      runs={r: dict(pair=x, rank=dict.fromkeys(A.all, 1)) for r, x in ((ra, {1: key(1, j), 2: key(2, j), 7 - j: ZERO}), (rz, {0: key(0, j)}))})
    B = Com(net, FIVE, (), 3, {j: p.machine for j, p in olds.items()}, A.key)
    B.run()
    def fix(label, j, Q, body=lambda l: ()):
        b = Q.b(j)
        return xors([H(key(a, z), label, b["g"], (l, j), b["req"]["use"] if label != "join" else 0, net.raw(body(l))) for l in ((1, 2) if j == 0 else (0,) * (j < 3)) for a, z in ((j, l), (l, j))])
    def form(v, j, sent, Q):
        if j > 2: return v
        line = [F.line({l: sent[l]["pts"][i] for l in (0, 1, 2)}, [3, 4]) for i in range(3)]
        rest = [sent[l]["macs"][j] for l in (0, 1, 2) if l != j] + [forge(net, Q.who[j], Q.b(j), "form", l, j, [y[l] for y in line]) for l in (3, 4)]
        return dict(v, total=xors(rest + [fix("form", j, Q, lambda l: [sent[l]["pts"]])]))
    lie = dict(join=lambda v, j, Q: xor(v, fix("join", j, Q)), echo=lambda v, j, e, Q: xor(v, fix("echo", j, Q)), form=form)
    x = Move(A, B, S5, A.all, dict(old=lie), old=[ra, rz], olds=olds)
    def off(v, what):
        b = x.new.b(3)
        return [net.S.const(y - sum(F.draw(key(0, l), len(y), "pad", (0, l), what, b["req"]["use"], b["g"], i) - F.draw(key(l, 0), len(y), "pad", (0, l), what, b["req"]["use"], b["g"], i) for l in (1, 2))) for i, y in enumerate(v)]
    x.shift().blind(off(x.delta, "shift"))
    return x.last(off(x.e, "blind")).store() and not B.true()


def erased(net, how):
    """Gives True if the key is lost, or fewer than T sound places store it beside a trigger (fewer than T - f in the play small)."""
    A = first(net, C)
    B, own = heir(A, C), net.S.key(True)
    if how == "key":
        msg = report(b"x", 9, b"k", A.key.rho, A.key.t)
        news(A, msg, net.sign(own.sk, msg), say=dict(key=own.t))
    if how in ("domain", "app"):
        msg = (b"A" if how == "domain" else b"R") + report(b"x", 9, b"k", A.key.rho, A.key.t)[1:]
        news(A, msg, sign(A, A.all, S5, 1, 1, turns(A, A.all, 1, 1), msg))
    if how == "order": news(A, *trigger(A, A.all), say=dict(order=9))
    if how == "other":      # a second key on the same machines moves on
        D = Com(net, FIVE, C, 1, A.m)
        D.run(admit=["deal"]), D.deal(), marks(D, D.all)
        E = heir(D, C)
        Move(D, E, S5, D.all).all(), marks(E, E.all), news(A, *trigger(E, E.all))
    if how in ("key", "domain", "app", "order", "other"): return lost(A)
    L = S5 if how == "small" else A.all
    if how == "small":
        A = born(net, profile(9, 2, 6), (7, 8), order=1)
        B = heir(A, (7, 8))
    x = Move(A, B, S5, L).shift().blind().last()
    x.store(S5 if how in ("unmarked", "L", "macs") else None)      # in these plays holders 5 and 6 never get the last list
    if how == "write":
        echo = B.every(L, lambda p: p.echo(kid=B.kid))
        [B.m[j].restart() for j in (5, 6)]
        [B.p[j].disk["store"].update(B.p[j].mem.pop("later", {})) for j in S5]
        B.every(S5, lambda p: p.mark(kid=B.kid, total=xors([m[p.num] for l, m in echo.items() if l != p.num])))
    elif how in ("L", "macs"):
        echo = B.every(S5, lambda p: p.echo(kid=B.kid))
        B.every(S5, lambda p: p.mark(kid=B.kid, total=xors([m[p.num] for l, m in echo.items() if l != p.num]), say=dict(L=S5)))
    elif how != "unmarked": marks(B, L)
    if how == "small": back(B, S5, [7, 8])
    news(A, *trigger(B, S5 + [7, 8] * (how == "small"), [0, 1, 2, 3, 7, 8] if how == "small" else S5))
    if how == "abandon": [p.abandon() for p in B.p.values()]
    if how == "replay": [p.last(rid=x.new.rid[j], pts=[], total=ZERO) for j, p in B.p.items()]
    if how == "seat":
        B.reseat(6), back(B, S5, [6]), B.p[6].abandon()
    if how in ("abandon", "replay"): return lost(A, B)
    sound = sum(B.kid in B.p[j].disk["store"] for j in B.good())
    return lost(A) and sound < (4 if how == "small" else 5)


def late(net, how):
    """A machine that holds a trigger takes a place below it. Two places of that committee are read early, and this machine after all others have erased."""
    A = first(net)
    if how != "new":
        A.p[1].read(), A.p[2].read()
        B = heir(A, stay=[0, 3, 4, 5, 6])
        Move(A, B, [0, 3, 4, 5, 6], A.all).all(), marks(B, B.all)
        t = trigger(B, B.all)
        def stop(*_): raise Stop
        A.p[0].erase() if how == "open" else news(A, *t, [A.m[0]])
        A.reseat(0, machine=A.m[0])
        if how == "give":      # the seat answers the request and gets nothing more, so it notes no key, and the givers open after Deal
            O = [1, 2, 3, 4, 5]
            A.run(A.all, [0], [A.kid, ("repair", A.kid)])
            Q = Batch(A, *ask(A, "repair", [0] + O, 1, ("repair", A.kid), O=O, R=[0], rho=A.key.rho, t=A.key.t, profile=A.prof))
            del Q.who[0]
            Q.deal(), [net.show(A.p[j].give(rid=Q.rid[j])) for j in O], A.m[0].restart()
        else:
            try: back(A, [1, 2, 3, 4, 5], [0], lie=dict(late=stop))
            except Stop: pass
        if how == "open": news(A, *t, [A.m[0]])
    else:
        D = heir(A, order=3, stay=[1, 2, 3, 4, 5])
        Move(A, D, [1, 2, 3, 4, 5], A.all).all(), marks(D, D.all)
        t = trigger(D, D.all)
        news(A, *t, [D.m[0]])
        B = Com(net, FIVE, (6,), 2, {0: D.m[0], **{j: A.m[j] for j in (1, 2, 3, 4, 5)}}, A.key)
        B.run(), Move(A, B, [1, 2, 3, 4, 5], A.all).all()
        B.m[1].read()
        A.m[0] = D.m[0]
    news(A, *t, [A.m[j] for j in A.all[1:]])
    A.m[0].read()
    return net.fixes()


def stuck(net, how):
    """Among nine with f = 1, place 8 never gets the last list of a key generation, or its part of a deal. It then takes another key for good.
    The first key moves on, callers abandon all that they may, and machine 8 is read beside an early read of place 0."""
    A = Com(net, profile(9, 1, 6), (), 1)
    A.run(admit=["gen", "deal"])
    way, then = how.split()
    if way == "made": (give := make(A, [0, 1, 2, 3, 8]))([0, 1, 2, 3])
    else: A.deal(L=[0, 1, 2, 3, 8], to=[0, 1, 2, 3])
    one = A.kid, A.key
    try:
        if then == "made": make(A, [4, 5, 6, 7, 8])([8])
        if then == "dealt": A.deal(L=[4, 5, 6, 7, 8], to=[8])
        if then == "restart": A.m[8].restart()
        if then in ("repair", "restart"): A.deal(L=[4, 5, 6, 7]), back(A, [4, 5, 6], [8])
        A.p[8].echo(kid=A.kid)
    except Stop: pass
    A.kid, A.key = one
    A.p[0].read()
    B = heir(A)
    Move(A, B, [0, 1, 2], A.all).all(), marks(B, B.all), news(A, *trigger(B, B.all))
    if then == "late":      # the message comes after the trigger
        try: (give if way == "made" else A.late)([8]), A.p[8].echo(kid=A.kid)
        except Stop: pass
    A.p[8].abandon(), A.m[8].read()
    return net.fixes(A.key)


def both_keys(net):
    """Among nine with f = 1 two keys lie at different places. Place 8 is repaired under both, and the trigger of the second erases its points of the first."""
    A = Com(net, profile(9, 1, 6), (), 1)
    A.run(admit=["deal"])
    A.deal(L=[0, 1, 2, 3]), back(A, [0, 1, 2], [8])
    A.deal(L=[4, 5, 6, 7]), back(A, [4, 5, 6], [8])
    B = heir(A)
    Move(A, B, [4, 5, 6], A.all).all(), marks(B, B.all), news(A, *trigger(B, B.all))
    return A.p[8].gone


def late_reports(net):
    """Two early reads and a late one give three links for reports. They report a key of the cheaters under the first description, with a trigger that this key signs."""
    A = first(net)
    A.m[0].read(), A.m[1].read()
    B, own = heir(A), net.S.key(True)
    Move(A, B, S5, A.all).all(), marks(B, B.all), news(A, *trigger(B, B.all))
    A.m[2].read()
    key, msg = (A.dsc, b"kid", own.rho, own.t, "dealt", tuple(A.all)), report(A.dsc, 1, b"kid", own.rho, own.t)
    net.links |= {(A.desc["tell"][j], key) for j in (0, 1, 2) if net.use(net.sks[A.desc["tell"][j]])}
    return Outsider(net, A.desc, "dealt", 7).publish(key=key, by=[0, 1, 2], msg=msg, sig=net.sign(own.sk, msg))


def later_deal(net):
    """A second dealer copies rho and t at the next committee."""
    A = first(net, C)
    B, false, key = heir(A, C), net.S.key(True), A.key
    false.rho, false.t = key.rho, key.t
    B.every(B.all, lambda p: p.admit(name=B.runs[0], use="deal"))
    return B.deal(false, dealer=b"other") and not B.true(key=key)


def deal_on_made(net):
    """The holders make a key. The dealer of the profile copies its rho and t at the next committee."""
    A = Com(net, FIVE, C, 1)
    A.run(admit=["gen"]), make(A, A.all)(A.all), marks(A, A.all)
    B, false, key = heir(A, C), net.S.key(True), A.key
    false.rho, false.t = key.rho, key.t
    B.every(B.all, lambda p: p.admit(name=B.runs[0], use="deal"))
    return B.deal(false) and not B.true(key=key)


def crossed(net):
    """Old places 0 and 1 are read, and a seat on number 6 of the next committee. Its key is then offered as a seat of the old committee, and the reader takes the repair under it."""
    A = first(net)
    A.p[0].read(), A.p[1].read()
    B = heir(A)
    B.reseat(6)
    seat, g = B.p[6], Machine(net, "cheat", True).draw(6, A.order, 2)
    seat.read()
    g.dk, g.ek = net.use(seat.dk), seat.ek
    g.take(desc=A.desc), A.every(A.all[:6], lambda p: p.seat(label=seat.disk["label"], ek=seat.ek))
    A.p[6] = g
    back(A, S5, [6])
    return net.fixes()


def shut(net):
    """Seats on three numbers of the next committee, none of them read, are offered in the old one. Gives True if no five places there can run a batch, on old runs or on a new one."""
    A = born(net, FIVE, order=1, caps=(99, 3))
    B = heir(A)
    for j in (4, 5, 6):
        B.reseat(j)
        [A.p[l].seat(label=B.p[j].disk["label"], ek=B.p[j].ek) for l in A.all if l != j]
    def works(S):
        try: A.run(S, admit=[A.kid])
        except Stop: pass
        try: return bool(turns(A, S, 1, 1))
        except Stop: return False
    return not any(works(list(S)) for S in combinations(A.all, 5))


def later_gen(net):
    """A key generation at the next committee notes a fresh rho. Gives True if the repair of the places outside the move stalls."""
    A = first(net, C)
    B = heir(A, C)
    B.every(B.all, lambda p: p.admit(name=B.runs[0], use="gen"))
    try: make(B, B.all)
    except Stop: pass
    return Move(A, B, S5, S5).all() and stalls(B, S5, [5, 6])


def beyond(net):
    A = born(net, profile(7, 2, 5, nc=1), C, order=1)
    return Move(A, heir(A, C), S5, A.all).all()
