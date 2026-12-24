"""Plays for certificates_keys_inputs.py. A shape is (N, f, k, corrupt numbers)."""
from itertools import combinations

from _cert_keys_run import *

WIDE, FLAT = (5, 1, 2, (2,)), (5, 2, 1, (2, 4))
new, old = (lambda i: ("new", i)), (lambda j: ("old", j))
def rec(r): return dict(com=r.t["com"], leads=r.t["leads"], file=r.old)
def name(r): return fid(r.net, r.files[0][1])
def key(r): return r.net.runs[r.p[r.lead].id]["s"]
def noise(net, n): return net.rng.integers(1, P, n)
def body(r, step_, p, g): return r.out[step_][p][g]["body"]
def framed(r, who): return any(not r.p[p].corrupt for p in who if p)


def make(net, shape, honest=False, **more):
    K = Com(net, "a", *shape)
    return K, start(K, leads(net, honest), **more)


def move(net, shape, to=None, honest=False, **more):
    A, Ls = born(net, *shape, honest=honest)
    B = to if isinstance(to, Com) else Com(net, "b", *(to or shape))
    return A, B, start(B, Ls, A, A.name, **more)


def made(K, r): return r.to("go") and r.sums() and any(name(r) in K.b[i].store for i in K.good)
def moved(B, r): return r.to("go") and r.load() and any(name(r) in B.b[i].store for i in B.good)
def made_false(K, r): return made(K, r) and false(K, name(r), key(r))
def made_off(K, r): return made(K, r) and holds(K, name(r)) is None      # all stored, and the rows fit no one value
def moved_false(A, B, r): return moved(B, r) and false(B, name(r), A.key)
def made_shown(K, r, need=NV): return made(K, r) and shows(K, need=need)
def taken(r, K, origin): return user(r.net, dict(com=K.com, old=origin, first=origin and first(r.net, r.old), epoch=r.old["epoch"] + 1 if origin else 0), r.files[0][1], [(i, x) for i, _, x in r.files])
def other(pk, F): return pk is not None and (pk[0] != F["rho"] or not same(pk[1], F["t"]))


def knows(net, x):
    z = net.secret(NV)
    net.forms.append(x - z[0])
    return net.fixes(z[:1]) > 0


def knows_t(K, r): return shows(K) is not None and all(knows(r.net, x) for x in mul(matrix(r.p[r.lead].pub), key(r)[:NV]) + key(r)[NV:])


def strangers(net, shape):
    A, Ls = born(net, *shape)
    B, Z = Com(net, "b", *shape), Com(net, "z", *shape[:3], range(1, 6))
    r = start(B, Ls, A, A.name, told=dict(com=Z.com), boxes={new(i): b for i, b in Z.b.items()})
    return r.to("go") and r.load() and shows(A, Z)


def bytes_(net, shape):
    (A, Ls), (Z, _), B = born(net, *shape), born(net, *shape[:3], range(1, 6)), Com(net, "b", *shape)
    r = start(B, Ls, Z, A.name, old=Z.run.files[0][1] | dict(first=A.name), S=tuple(range(1, A.f + 2)))
    return moved(B, r) and other(taken(r, B, A.name), A.run.files[0][1])


def twice(net, shape):
    x = Box(net, "x", True)
    K = Com(net, "a", *shape, boxes={shape[3][0]: x, 5: x})
    return made_shown(K, start(K, leads(net)))


def unlike(net, c, e=None):
    """Signer c deals another mask to the new committee."""
    e = noise(net, 9) if e is None else e
    return {old(c): {"deal values": lambda s, told: {q: v | (dict(rho=v["rho"] + (e(s) if callable(e) else e)[:len(v["rho"])]) if q[0] == "new" else {}) for q, v in told.items()}}}


def patched(net, shape, to, side):
    """Unequal masks, and a cheater moves its point of the tie until the sides agree."""
    c = shape[3][0]
    A, B, r = move(net, shape, to, lies=unlike(net, c))
    if side and r.to("pieces"):
        a, b = (x[c] for x in sides(net, r.t, r.old, r.vals()))
        if side == "new":
            d, x = deg(B.com) + B.k - 1, B.C[0]
            w = sum(lag(range(1, d + 2), s)[x] for s in slots(B.k)) % P
            body(r, "pieces", new(x), "new")["tie"][c] += (a - b) * pow(w, -1, P)
        else:
            body(r, "pieces", old(c), "H")["tie"][c] += (b - a) * pow(lag(range(1, deg(A.com) + 2), 0)[c], -1, P)
    return moved_false(A, B, r)


def sets(net, shape, what, how):
    C = shape[3]
    pick = tuple(C) if how == "short" else tuple(C) + C[:1]
    if what == "S":
        return moved_false(*move(net, shape, S=pick))
    K, r = make(net, shape, **{what: pick})
    if what == "dealers":
        return made_shown(K, r)
    return r.to("opened") and knows_t(K, r)


def values(x): return "rows values" if x == "R" else "deal values"      # the dealing that carries x
def more(net, x, who, d, count): return {values(x): lambda s, told: (pts := net.poly(s.fresh(), x, {}, d, count, range(1, 6))) and told | {q: told.get(q, {}) | {x: pts[q[1]]} for q in s.grp[who]}}
def less(x): return {values(x): lambda s, told: {q: w for q, v in told.items() if (w := {y: z for y, z in v.items() if y != x})}}


def rows_from(net, shape, how):
    """A named dealer deals no row, or a place that is no dealer deals one. It then fits its entries to those of the others."""
    c, (N, f, k, C) = new(shape[3][0]), shape
    K, r = make(net, shape, lies={c: less("row")}) if how == "missing" else make(net, shape, dealers=(1, 3), lies={c: more(net, "row", "new", f + k - 1, blocks(NV, k))})
    if not r.to("rows"):
        return False
    r.out["rows"][c]["body"].update({new(q): (x := r.out["rows"][new(q)]["body"][c])[:1] + x[:0:-1] for q in K.good})
    if not r.to("pieces"):
        return False
    body(r, "pieces", c, "base")["shift"] = at({i: body(r, "pieces", new(i), "base")["shift"] for i in r.t["base"] if i not in C}, c[1])
    return made_shown(K, r) if how == "missing" else made_off(K, r)


def masks_from(net, shape):
    """A place that is no opener deals a mask, beside an honest coordinator."""
    K, r = make(net, shape, True, openers=(1, 3, 5)[:shape[1] + 1], lies={new(2): more(net, "R", "base", shape[1], NT)})
    return r.to("go") and not r.sums() and blamed(r)


def unseen(net, f):
    """The coordinator hands on the key of the honest opener and leaves out its mask. This opener is no dealer and lies outside the base, and the other non-dealers are cheaters."""
    N = 2 * f + 2
    K, r = make(net, (N, f, 1, tuple(range(f + 2, N))), openers=tuple(range(f + 2, N + 1)))
    z, low = new(N), [new(i) for i in K.C]

    def rows(p, m):
        if p != z:
            m["reply"][z] = {q: x for q, x in m["reply"][z].items() if q in low}
            m["told"][z].pop("R") if p in low else (m["told"].pop(z, None), m["parts"].pop(z, None))
    r.edit = dict(rows=rows)
    return r.to("opened") and knows_t(K, r) and not r.to("lock")


def short_keys(net):
    """A certificate leaves out the run key of two honest signers outside H."""
    A, Ls = born(net, 5, 1, 1, (2,))
    r = start(Com(net, "b", 5, 1, 1, (2,)), Ls, A, A.name, S=(1, 5), H=(2, 3, 4))
    r.to("opened")
    o = r.ask()
    del o[old(1)]["runkeys"][old(5)], o[old(5)]["runkeys"][old(1)]
    return judge(net, rec(r), r.replay(o, r.out["nonces"][old(1)])) == old(1)


def point(net, shape, what, honest=False, **task):
    """A cheater moves its point in an opened list."""
    c = shape[3][0]
    if what == "gamma":
        A, B, r = move(net, shape)
        return r.to("pieces") and body(r, "pieces", new(c), "new").update(gamma=body(r, "pieces", new(c), "new")["gamma"] + 1) is None and moved_false(A, B, r)
    K, r = make(net, shape, honest, **task)
    if not r.to("pieces"):
        return False
    body(r, "pieces", new(c), "base")[what] += 1
    if what == "shift":
        return made_false(K, r)
    return r.to("go") and not r.sums() and blamed(r)


def blamed(r):
    D = r.p[r.lead].D
    return any(m and "kappa" in m and judge(r.net, rec(r), r.head("key", D=D, **m)) == r.lead for m in r.out.get("end", {}).values())


def small_base(net, shape):
    good = [i for i in range(1, 6) if i not in shape[3]]
    return point(net, shape, "shift", base=tuple(sorted(good[:shape[1]] + list(shape[3]))))


def bend(net, A, c, zeros):
    """Signer c shifts its delta, and its row by a polynomial that has the matching slots and vanishes at zeros."""
    e, van = noise(net, blocks(NV, A.k)), lambda x: int(np.prod([x - h for h in zeros], dtype=object)) % P
    return {old(c): dict(delta=lambda s, b: b + np.outer(e, [van(x) for x in slots(A.k)]).reshape(-1) % P, row=lambda s, b: b | dict(row={h: v + b["chi"] @ e % P * van(h) % P for h, v in b["row"].items()}))}


def cert(A, B, Ls, c, real=True, file=None, box=None):
    """Two values of delta that holder c signed in one made-up run."""
    net = A.net
    t = dict(kind="move", com=B.com, leads=tuple(x.vk for x in Ls), old=A.name, lead=0, dealers=tuple(range(1, B.f + 2)), base=(), openers=(),
             S=tuple(sorted([c] + [i for i in A.b if i != c][:A.f])), H=tuple(A.b), certs=(), nonce=net.rng.bytes(32))
    sign = lambda v: (m := dict(step="delta", by=old(c), to=None, dig=bytes(32), body=const([v] * A.k * blocks(NV, A.k)))) | dict(sig=net.sign((box or A.b[A.C[0] if c not in A.C else c]).sk, *text(net, H("id", t, {}, {}), m)))
    return dict(kind="two", task=t, old=file or A.run.files[0][1], hashes={}, nonces={}, accused=sign(1), other=sign(1 + real))


def few(net, shape, how):
    """Too few watchers: d honest ones, beside cheaters."""
    A, Ls = born(net, *shape)
    B, c, good = Com(net, "b", *shape), A.C[-1], A.good[:deg(A.com)]
    certs = dict(count=(), false=(cert(A, B, Ls, A.good[-1]),), inside=(cert(A, B, Ls, c),), alias=(cert(A, B, Ls, c - A.N, box=A.b[c]),), again=(cert(A, B, Ls, A.C[0]),) * 2)[how]
    Hs = good + (A.C if how != "again" else [c])
    return moved_false(A, B, start(B, Ls, A, A.name, H=tuple(sorted(Hs)), certs=certs, lies=bend(net, A, c, good)))


def stalls(net, shape):
    """Nobody lies, the run fails, and the replay names nobody."""
    r = move(net, shape, honest=True)[2]
    return not r.to("go") and r.blame(rec(r)) == set()


def swapped(net, shape, what):
    """The coordinator changes a ciphertext, a dealer signs a value that misses its hash, or the network changes a told value among honest places and then hands on the true one."""
    if what == "ct":
        K, r = make(net, shape, edit=dict(cts=lambda p, m: m | dict(ct={new(3): bytes(32)}) if p == new(1) else m))
    elif what == "told":
        K, r = make(net, shape, lies={new(2): dict(deal=lambda s, b: b["told"][new(3)]["row"].__iadd__(1) is None or b)})
    else:
        K, r = make(net, shape[:3] + ((),), True, edit=dict(deal=lambda p, m: m["told"][new(1)]["row"].__iadd__(1) is None if p == new(3) else m))
        assert r.to("cts") and not r.go("deal", [new(3)])
        r.edit = {}
        return not r.to("go") and r.p[new(3)].at == "gone" and r.blame(rec(r)) == set()
    r.to("opened")
    return framed(r, r.blame(rec(r)))


def ghost(net, shape, how):
    """The network alone sends one place the approved task with another nonce, or an older task again."""
    K, Ls = Com(net, "a", *shape[:3]), leads(net, True)
    r = start(K, Ls)
    t = r.t | dict(nonce=net.rng.bytes(32))
    if how == "old":
        r.to("hashes"), [b.restart() for b in list(K.b.values()) + Ls]
        t, r = r.t, start(K, Ls)
    Place(K.b[3], new(3)).join(task=t, old=None)
    return not r.to("go")


def rival(net, shape):
    """A second coordinator of the approval starts a task of its own at one place. No holder is corrupt."""
    K, Ls = Com(net, "a", *shape[:3]), [Box(net, "lead0"), Box(net, "lead1", True)]
    r = start(K, Ls)
    r2 = start(K, Ls, approve=False, told=dict(lead=1))
    r2.go("join", [new(3)])
    return not r.to("go")


def hidden(net, where):
    """All but place 5 get a false hash of its piece, in the list that holds these hashes or in the lists on pairs, and fix rho. Place 5 falls later and signs the lock."""
    K, r = make(net, (5, 1, 2, ()))
    z, x = new(5), net.rng.bytes(32)
    lie = lambda: dict(rho=r.p[z].mark(z, "rho", x))
    r.edit = dict(keys=lambda p, m: p != z and where == "found" and m["reply"][z]["pieces"] and m["reply"][z].update(pieces=lie()),
                  pairs=lambda p, m: p != z and (where == "pairs" or ("pieces", 0) in m["reply"][z]) and m["reply"][z].update({("pieces", 0): lie()}), pieces=lambda p, m: dict(reply=m["reply"] | {z: x}))
    if not r.to("degree"):
        return False
    r.skip = {z}
    r.to("pieces")
    K.read([5])
    K.good, r.p[z].dl, r.skip = [1, 2, 3, 4], r.p[new(1)].dl, set()
    r.go("pieces", [z])
    return made(K, r)


def reroll(net, shape):
    """Two keys on one approval."""
    K, Ls = born(net, *shape)
    r = start(K, Ls, approve=False, nonce=K.run.t["nonce"])
    return made(K, r) and name(r) != K.name


def run_key(net, shape, at_):
    """A certificate holds a false run key of an honest place, with its list of these keys or with its dealing."""
    A, B, r = move(net, shape)
    r.to("opened")
    o = r.ask()
    o[old(1)]["runkeys"][old(3)] = bytes(32)
    return judge(net, rec(r), r.replay(o, r.out[at_][old(1)])) == old(1)


def reply(net, shape):
    """A run fails on a lie, the seeds open, and the cheater shows the replies of the honest coordinator."""
    r = make(net, shape, True, lies={new(2): dict(opened=lambda s, b: b | dict(shift=b["shift"] + 1))})[1]
    return not r.to("go") and r.lead in r.blame(rec(r))


def wedge(net, shape):
    """With nobody corrupt, the network first hands one place a message that lacks the part of a dealer, and then the whole message."""
    K, r = make(net, shape[:3] + ((),), True, edit=dict(deal=lambda p, m: p == new(3) and m["told"].pop(new(1)) and m))
    assert r.to("cts") and not r.go("deal", [new(3)])
    r.edit = {}
    return not r.to("go") and r.blame(rec(r)) == set()


def other_use(net, shape, who):
    """A certificate names another use for a true piece."""
    A, B, r = move(net, shape, honest=True)
    r.to("wait")
    m, chain = (r.out["wait"][old(1)], [("degree", r.bodies("dealt", g="H"))]) if who == "helper" else (r.sign(r.lead, "pieces", r.bodies("wait"), r.p[r.lead].dl), [])
    return judge(net, rec(r), r.head("piece", accused=m, use="load", chain=r.chain() + chain)) == m["by"]


def opens(r, at_, by): return r.to("nonces") and r.p[at_].unequal(other=r.out["nonces"][by])
def spoil(q): return dict(keys=lambda s, b: b | dict(run=b["run"] | {q: bytes(32)}))


def unnamed(net):
    """Two cheaters list one false hash of their run key. A third lies in an opened list, the run fails beside an honest coordinator, and the replay names nobody."""
    A, B, r = move(net, FLAT, honest=True, lies={old(2): spoil(old(4)), old(4): spoil(old(2)), new(2): dict(opened=lambda s, b: b | dict(gamma=b["gamma"] + 1))})
    return not r.to("go") and r.blame(rec(r)) == set() and all(hasattr(x, "bared") for x in r.p.values())


def copied(net):
    """Cheater 5 sends dealer 1 the ciphertext of place 3, finds its column from its row, copies the hashes of place 1, and later draws their pair key."""
    K, r = make(net, (5, 1, 2, (5,)), base=(2, 3, 4))
    mirror = lambda x: x[:1] + x[:0:-1]

    def column(s, told):
        row = {q: r.out["deal"][new(q)]["body"]["told"][s.me]["point"] - s.stream(("rows", "point"), new(q), s.me, 3) for q in (2, 3, 4)}
        s.col = {i: at({2: s.got[new(2)]["row"], 5: at(row, 5)}, i) for i in s.col}
        return {q: dict(point=s.col[q[1]]) for q in told}
    r.p[new(5)].lie = {"rows values": column} | dict(cts=lambda s, b: b | {new(1): r.out["keys"][new(3)]["body"][new(1)]}, pairs=lambda s, b: b | {new(1): mirror(r.out["rows"][new(1)]["body"][new(5)])})
    if not made(K, r):
        return False
    x, Ls = K.b[1].store[name(r)]["keys"][new(3)], [r.p["lead", c].box for c in (0, 1)]
    opens(start(Com(net, "b", *WIDE), Ls, K, name(r), lies={old(5): spoil(old(1))}), old(1), old(5))
    return x in net.close()


def off_row(net, shape):
    lie = {"rows values": lambda s, told: s.col[5].__iadd__(1) is None or told | {new(5): dict(point=s.col[5])}}
    return made_off(*make(net, shape, lies={new(shape[3][0]): lie}))


def accuse(net, shape, cell):
    """A cheater complains of a true row, on a false hash that it listed or on true values."""
    c = shape[3][0]
    K, r = make(net, shape, lies={new(c): dict(rows=lambda s, b: s.col[1].__iadd__(1) is None or b)} if cell else {})
    if not made(K, r):
        return False
    r2 = start(Com(net, "b", *shape), [r.p["lead", x].box for x in (0, 1)], K, name(r), lies={old(c): dict(accuse={1})})
    return r2.to("go") and r2.load(stop=True) and r2.cert and judge(net, rec(r2), r2.cert) == old(1)


def from_new(net, shape, what):
    """A cheater complains from its new place, on the cell of its old place and its new point of the mask. The certificate may then lower the count of watchers."""
    A, B, r = move(net, shape)
    assert r.to("go") and r.load(stop=True) and not r.cert
    h, L = A.C[0], r.p[r.lead]
    x, y = r.p[new(h)], r.p[old(h)]
    m = x.out("complaint", dict(j=1, row=r.m["rows"][1], cell=y.mine["col"][1], salt=y.mine["salts"][new(1)][1], told=x.got[old(1)], tsalt=x.salt("deal", old(1), x.me)), x.dg)
    c = r.head("complaint", accused=m, lists=L.lists, D=L.D)
    if what == "named":
        return judge(net, rec(r), c) == old(1)
    good, D = A.good[1:1 + deg(A.com)], Com(net, "d", *shape)
    return moved_false(A, D, start(D, [r.p["lead", i].box for i in (0, 1)], A, A.name, H=tuple(sorted(good + A.C)), S=tuple(sorted(A.C + good[:1])), certs=(c,), lies=bend(net, A, A.C[-1], good)))


def falls(net):
    """Unequal masks, and masks for the tie off degree. Four of nine new places fall once the coin shows. A fitting set of falls exists in about two runs of five, so the play has ten runs."""
    net.r = 1
    A, Ls = born(net, 3, 1, 1, (2,))
    for _ in range(10):
        B, e, o = Com(net, "b", 9, 4, 1), noise(net, NV), noise(net, 10)
        lie = {"deal values": lambda s, told: {q: v | (dict(rho=v["rho"] + e, masks=v["masks"] + o[q[1]]) if q[0] == "new" else {}) for q, v in told.items()}}
        r = start(B, Ls, A, A.name, lies={old(2): lie})
        Hs, N = r.grp["H"], r.grp["new"]
        r.to("dealt"), r.go("degree", [p for p in r.p if p not in N])
        early = r.go("wait", Hs)
        if not early and not (r.go("degree", N) and r.go("wait", Hs)):
            continue
        aim = tie_coin(net, r.p[r.lead].id, [x for _, x in sorted(r.bodies("wait").items())], NV)[0] @ e
        stay = next((U for U in combinations(range(1, 10), 5) if (sum(w * o[h] for h, w in lag(U, 0).items()) + aim) % P == 0), None)
        if not stay:
            continue
        B.C, B.good = sorted(set(B.b) - set(stay)), list(stay)
        B.read(B.C)
        fit = lambda step_, *path: [dig(body(r, step_, new(c), "new"), path[:-1]).__setitem__(path[-1], at({h: dig(body(r, step_, new(h), "new"), path) for h in stay}, c)) for c in B.C]
        if early:
            fit("dealt", "high"), r.go("degree", N)
        r.go("wait", [p for p in r.p if p not in Hs]), r.go("pieces"), fit("pieces", "tie", 2)
        r.next = ORDER.index("opened")
        if moved_false(A, B, r):
            return True


def dig(x, path): return x if not path else dig(x[path[0]], path[1:])
def leaks(net, shape): return (x := move(net, shape)) and moved(*x[1:]) and shows(*x[:2], need=1)
def born_leaks(net, shape, need=NV, **task): return made_shown(*make(net, shape, **task), need)


def shifted(net, shape, where):
    """The coordinator shifts all points of the opened shift, in the lists or in the digest only."""
    edit = dict(lock=lambda p, m: [v.__iadd__(1) for v in m["reply"]["vals"]["base"]["shift"].values()] and m) if where == "dg" else {}
    K, r = make(net, shape, edit=edit)
    if where == "lists" and r.to("pieces"):
        [body(r, "pieces", p, "base")["shift"].__iadd__(1) for p in r.grp["base"]]
    return made_false(K, r)


def left_out(net, shape, u, on=False):
    """Place u is asked for its seed after its echo. It is left out of the lock, or goes on."""
    K, r = make(net, shape)
    if not r.to("opened"):
        return False
    r.ask([u])
    r.skip = set() if on else {u}
    if not made(K, r):
        return False
    return K.b[1].store[name(r)]["keys"][u] in net.close() if u[0] == "lead" else shows(K)


def short_list(net, shape):
    """One place gets all signatures on the digest but one."""
    K, r = make(net, shape, edit=dict(go=lambda p, m: p == new(5) and dict(sigs={q: x for q, x in m["sigs"].items() if q != new(1)})))
    r.to("go")
    r.skip = {new(5)}
    return r.sums() and shows(K)


def roles(net, shape):
    A, Ls = born(net, *shape)
    B = Com(net, "b", *shape, boxes={5: A.b[5]})
    r = start(B, Ls, A, A.name, edit=dict(go=lambda p, m: dict(sigs=m["sigs"] | {new(5): m["sigs"][old(5)]})))
    r.to("opened"), r.ask([new(5)])
    r.skip = {new(5)}
    return moved(B, r) and shows(A, B)


def late_ask(net, shape, how):
    A, B, r = move(net, shape)
    if how == "after":
        r.to("go")
    elif r.to("opened"):
        [r.p[old(j)].go(sigs={}) for j in r.t["S"]]
    r.ask([old(1)])
    return shows(A, B)


def dropped(net, shape):
    A, B, r = move(net, shape)
    r.to("go"), [r.p[p].drop(word="timer") for p in r.grp["new"] if not r.p[p].corrupt]
    B.read(B.good[:1])
    return shows(A, B)


def seed_of_a(net, shape, how):
    """The cheaters fix rho."""
    c = new(shape[3][0])
    K, r = make(net, shape, edit=dict(pieces=lambda p, m: dict(reply={c: m["reply"][c]})) if how == "alone" else {})
    if not r.to("wait"):
        return False
    aim = r.p[c].piece("rho") if how == "alone" else xor_all(r.p[new(x)].piece("rho") for x in K.C[1:])
    if how == "last":
        r.out["wait"][c]["body"] = xor(aim, xor_all(x for p, x in r.bodies("wait").items() if p != c))
    return made(K, r) and r.files[0][1]["rho"] == aim


def copied_hash(net, shape):
    """A cheater lists the hash of the piece of place 1 and later repeats this piece, so that rho stands before place 1 opens."""
    K, r = make(net, shape)
    r.p[new(2)].lie = dict(keys=lambda s, b: b | dict(pieces=r.out["nonces"][new(1)]["body"]["pieces"]), piece=lambda s, b: r.out["wait"][new(1)]["body"])
    early = [new(3), new(4), new(5)]
    assert r.to("degree") and r.go("wait", early) and r.p[new(1)].at == "wait"
    aim = xor_all(r.bodies("wait").values())
    r.go("wait", [p for p in r.p if p not in early])
    r.next = ORDER.index("pieces")
    return made(K, r) and r.files[0][1]["rho"] == aim


def relayed(net, shape, what):
    """An honest coordinator hands on a false piece or share."""
    c = new(shape[3][0])
    K, r = make(net, shape, True, lies={c: dict(piece=lambda s, b: bytes(32)) if what == "piece" else dict(share=lambda s, b: b | dict(R=b["R"] + 1))}, openers=tuple(range(1, shape[1] + 2)))
    if what == "share":
        return r.to("go") and not r.sums() and blamed(r)
    x = r.p[r.lead]
    return r.to("wait") and not r.to("pieces") and not r.cert and judge(net, rec(r), r.head("piece", accused=r.sign(r.lead, "pieces", r.bodies("wait"), x.dl), chain=r.chain())) == r.lead


def false_t(net, shape, kind):
    t = const(noise(net, NT))
    if kind == "make":
        K, r = make(net, shape, edit=dict(sum=lambda p, m: m | dict(t=t)))
        return made(K, r) and (pk := taken(r, K, None)) and same(pk[1], t)
    if kind == "move":
        A, B, r = move(net, shape, edit=dict(load=lambda p, m: m | dict(t=t)))
        return moved(B, r) and (pk := taken(r, B, A.name)) and same(pk[1], t)
    K, r = make(net, shape, edit=dict(serve=lambda p, m: m | dict(t=t)))
    return made(K, r) and any(same(x["file"]["t"], t) for x in r.p["lead", 1].box.store.values())


def false_sum(net, shape):
    """The places open their keys on a false sum, and the judge names the coordinator that signed it."""
    K, r = make(net, shape, edit=dict(sum=lambda p, m: m | dict(t=m["t"] + 1)))
    D = r.to("go") and r.p[r.lead].D
    return not r.sums() and {judge(net, rec(r), r.head("key", D=D, **r.out["end"][new(i)])) for i in K.good} == {r.lead}


def foreseen(net, how):
    """A shift in the kernel of a coin that the cheaters know too early."""
    c = old(2)
    A, Ls = born(net, *FLAT)
    B = Com(net, "b", *FLAT)
    r = start(B, Ls, A, A.name)
    sort = lambda x: [v for _, v in sorted(x.items())]
    if how == "use":
        r.p[c].lie = dict(delta=lambda s, b: b + kernel(net.rng, load_coin(net, s.dg, sort(r.bodies("wait")), NV)))
    elif how == "alone":
        r.p[c].lie = unlike(net, 2, lambda s: kernel(np.random.default_rng(1), tie_coin(net, s.id, [s.piece("tie")], NV)))[c]
        r.edit = dict(pieces=lambda p, m: dict(reply={c: m["reply"][c]}))
    elif how == "chosen":      # the coordinator hands on pieces of its own at all places of H
        x = {p: net.rng.bytes(32) for p in r.grp["H"]}
        r.p[c].lie = unlike(net, 2, lambda s: kernel(np.random.default_rng(1), tie_coin(net, s.id, sort(x), NV)))[c]
        r.edit = dict(pieces=lambda p, m: dict(reply=x))
    elif how == "grind":
        net.r, e = 1, noise(net, NV)
        r.p[c].lie = unlike(net, 2, e)[c]
        r.to("wait")
        r.out["wait"][c]["body"] = next(x for x in iter(lambda: net.rng.bytes(32), 0) if tie_coin(net, r.p[c].id, sort(r.bodies("wait") | {c: x}), NV)[0] @ e % P == 0)
    elif r.to("go"):
        d = {p[1]: m["body"] for p, m in r.out["go"].items() if m}
        r.open_set(d)
        shown = r.shown
        r.open_set(d | {2: d[2] + kernel(net.rng, load_coin(net, r.p[c].dg, sort(shown), NV))})
        r.shown = shown
    return moved_false(A, B, r)


def loads(net, shape, how):
    """A false delta with a true row or a matching one, or other pieces at the new places."""
    c = shape[3][0]
    A, Ls = born(net, *shape)
    B, lies, edit = Com(net, "b", *shape), bend(net, A, c, []), {}
    if how == "true row":
        del lies[old(c)]["row"]
    if how in ("alone", "false"):
        def edit(p, m):
            pieces = {old(c): m["pieces"][old(c)]} if how == "alone" else m["pieces"] | {old(c): bytes(32)}
            chi = load_coin(net, r.p[p].dg, [v for _, v in sorted(pieces.items())], NV)
            d = m["deltas"] | {c: m["deltas"][c] + 1}
            rows = {j: dict(body=dict(row={h: slot_sums(chi, v, 1) for h in range(1, A.f + 2)})) for j, v in d.items()}
            return m | dict(pieces=pieces, chi=chi, deltas=d, delta=total([v * lam(d)[j] for j, v in d.items()]), rows=rows)
        lies, edit = {}, dict(load=edit)
    r = start(B, Ls, A, A.name, lies=lies, edit=edit)
    return moved_false(A, B, r)
