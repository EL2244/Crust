"""Plays for enrol_forms_inputs.py on forms and codes, and on two further forms. In the first, a dealer posts copies of the pads with their pins, and candidates sign an acknowledgement of this first post. In the second, candidates post tags of short rows in place of trees."""
from _enrol_forms_scene import *

ACK, TAGS = form("ack"), form("tags")


def start(n, F, T, N, C=(1,), new=(), real=True, orders=(1, 2, 3), **more):
    A = born(n, F, T, N, C, real)
    who = enrol(A, N, new, orders, **more)
    x = A.name(1, T, who)
    approve(A, x)
    return A, who, x


def coded(n, T, N, how):
    """The honest candidates are told another code or form."""
    A = born(n, form(), T, N, range(1, T))
    who = enrol(A, T - 1, range(1, T)) + enrol(A, N - T + 1, (), F=form(t=3) if how == "code" else ACK)
    move(A, who, T)
    return falls(n, A, who)


def pins(n, T, N, how):
    """Honest dealers restart after each first post, and are shown an older view or the same one."""
    how == "older" and rows(1)
    A = born(n, ACK, T, N, range(1, T))
    who, views = enrol(A, N, range(1, T)), []
    for o in (1, 2, 3):
        approve(A, A.name(o, T, who)), views.append(len(A.b.items))
    for o in (1, 2, 3):
        [(n.show(A.p[j].first(view=A.b.view())), A.p[j].restart()) for j in A.good]
        if how == "older" and o == 1:
            deal(A, A.name(1, T, who), A.good, who, view=A.b.view(views[0]))
    deal(A, A.name(3, T, who), None, who, view=A.b.view())
    B = claim(A, who)
    B and again(B, T, N)
    return falls(n, A, who)


def waits(n, T, N, how):
    """T honest old places run, and the others are silent. New party 1 cheats. True if no output ends, also after repeats and a higher naming without the party that cheats or is late."""
    A, who, x = start(n, TAGS if how in ("tree", "tag") else ACK, T, N, range(T + 1, N + 1), {1}, lie=dict(tag={j: unit((M,)) for j in range(1, N + 1)}) if how == "tag" else dict(junk=range(1, N + 1)) if how == "open" else {})
    p = A.p[1]
    if how == "salts":
        p.first(view=A.b.view()), p.restart()
    if how == "whole":          # the deal is lost on the way, and the cheater does not sign again
        got = acks(A, p.first(view=A.b.view()), x, who)
        p.deal(view=A.b.view(), acks=got), p.restart(), A.b.post(p.repeat(view=A.b.view(), acks={k: a for k, a in got.items() if k != 1}))
    if how == "tree":
        deal(A, x, [1], post=False), p.restart(), A.b.post(p.repeat(view=A.b.view()))
    if how == "junk":
        p.first(view=A.b.view()), A.b.post(p.deal(view=A.b.view(), acks={N: n.rng.bytes(32)}))
    deal(A, x, A.good, who, {N} if how == "late" else ())
    rest = who[:-1] if how == "late" else who[1:]
    y = A.name(2, T, rest)
    approve(A, y, A.good), A.b.post(*[A.p[j].repeat(view=A.b.view()) for j in A.good]), deal(A, y, A.good, rest)
    return stuck(A)


def copies(n, T, N, how):
    """A cheating dealer aims at the share of the honest party N."""
    A, who, x = start(n, ACK, T, N)
    p, k, got, view = A.p[1], N, {}, A.b.view()
    off = {k: unit((M, 6))}
    solve = lambda y, rows, z: ((num(y) - num(at(rows[0], z))) * inv(num(at(rows[1], z))) % PRIME, z)

    def fit(pins, used, true_):
        pt = solve(pins[k], used[k], 77)
        pins.update({i: value(used[i], pt) for i in used if i != k})
        return pt
    if how == "swap":
        got, p.disk["note"] = {k: acks(A, p.first(view=view), x, who)[k]}, None
    p.lie = {"open": dict(O={k}, keep={k}), "signed": dict(copy=off, true={k}), "opened": dict(pin={k: 1}), "verifier": dict(copy=off, true={k}, solve=fit), "skip": dict(copy=off, skip={k})}.get(how, dict(copy=off))
    sk, vk = n.pair("sig")
    p.lie |= dict(keys={k: vk}) if how == "key" else {}
    fp = p.first(view=view)
    got = acks(A, fp, x, who) | got
    if how == "candidate":
        post = who[k - 1].disk["post"]
        lab = pair(A.rec["K"], post, 1, 1)
        got[k] = acks(A, fp, x, who, point=solve(fp["pins"][k - 1], rows_of(n, n.F(n.decaps(p.disk["dk"], post["cts"][1]), lab), lab, ACK), 77)).get(k)
    if how in ("key", "junk", "read"):
        got[k] = n.sign(who[k - 1].disk["sk"] if how == "read" else sk, ack_string(n, body(fp)))
    A.b.post(p.deal(view=view, acks={i: a for i, a in got.items() if a})), deal(A, x, A.good, who)
    B = claim(A, who)
    return false(B) if how == "read" else hurt(B, N)


def places(n, T, N, how):
    """One new party cheats too. The dealer moves the rows of k - 1 into block k, or the pin of the cheater takes up the error of a false block."""
    A, who, x = start(n, ACK, T, N, (1,), {N} if how == "shift" else {1})
    p, off, true_ = A.p[1], unit((M, 6)), {}
    for k, c in enumerate(who, 1):
        lab = pair(A.rec["K"], c.disk["post"], 1, 1)
        true_[k] = rows_of(n, n.F(n.decaps(p.disk["dk"], c.disk["post"]["cts"][1]), lab), lab, ACK)

    def absorb(r, st, pt, used, lam):
        many = M * (N + 3 + len(lam))
        c = scalars(many + N + 1, "weights", weights_of(n, st, r["y"], 0, list(range(1, N + 1)), {}))[many:]
        r["pins"][1] = r["pins"][1] + num(value(off, pt)) * c[N - 1] * inv(c[0])
    p.lie = dict(O={1}, copy={k: true_[k - 1] - true_[k] for k in range(2, N + 1)}) if how == "shift" else dict(copy={N: off}, true={N}, absorb=absorb)
    A.b.post(p.deal(view=A.b.view(), acks=acks(A, p.first(view=A.b.view()), x, who))), deal(A, x, A.good, who)
    B = claim(A, who)
    return bool(B) and sum(k not in B.p for k in range(1, N)) >= 2 if how == "shift" else false(honest(B))


def guessed(n, T, N, how):
    """First posts in the name of an honest dealer, or on a naming that nobody approved."""
    A, who, x = start(n, ACK, T, N, range(1, T), range(1, T), False)
    y = A.name(2, T, who[::-1])
    A.p[1].lie = dict(naming=y)
    for i in range(9):
        fp = A.p[1].first(view=A.b.view()) if how == "naming" else dict(kind="first", source=rname(A.rec), naming=nhash(n, x), j=T, st=n.rng.bytes(32), root=n.rng.bytes(32), O=[False] * N, pins=[Lin(i)] * N, sig=n.rng.bytes(32))
        n.show(acks(A, fp, y, who[::-1] if how == "naming" else who))
    A.p[1].lie = {}
    deal(A, x, None, who)
    B = claim(A, who)
    B and again(B, T, N)
    return falls(n, A, who)


def gadget(n, T, N):
    """The matrices come with the request to enrol. Under A = 0 and M = 5 each tag spells its pad."""
    A, who, x = start(n, TAGS, T, N, (), told=(((0, 0), (0, 0)), 5))
    ds = deal(A, x, range(1, T + 1))
    pad = lambda tag: np.array([Lin(((num(v) + 12) % PRIME) // 5 - 2) for v in tag], object)
    h = lambda it: [pad(c.disk["post"]["tags"][1][it["header"]["j"]]) + it["rest"]["offsets"].get(k, 0) for k, c in enumerate(who, 1)]
    return all(ds) and same(through(list(range(1, T + 1)), [through(list(range(1, T + 1)), h(it)[:T], 0) for it in ds], 0), n.key)


def shown(n, T, N, how):
    """One honest dealer deals on one naming, or on six in turn, since opened columns can meet."""
    A = born(n, TAGS, T, N, range(1, T))
    who = enrol(A, N, range(1, T), range(1, 7))
    for o in (1,) if how == "one" else range(1, 7):
        approve(A, A.name(o, T, who)), deal(A, None, [T])
    return falls(n, A, who)


def tagged(n, T, N, how):
    """A cheating dealer aims at a false offset or a false share."""
    A, who, x = start(n, TAGS, T, N)
    p, A0, k, post = A.p[1], matrices(), N, who[N - 1].disk["post"]
    lab = pair(A.rec["K"], post, 1, 1)
    far, mine, own = unit((M, 4), 3) * 9 - unit((M, 4), 2) * 9 * A0[1], shorts(p, n.F(n.decaps(p.disk["dk"], post["cts"][1]), lab), lab), p.disk["own"][0]
    p.lie = {"new": dict(wit={k: far}), "old": dict(old={0: far}, shift=unit((M,)) * 9), "new tags": dict(wit={k: -mine}, tags={k: zeros(M)}), "own tags": dict(old={0: -own}, own={0: zeros(M)}, shift=-pad_of(own, A0)),
             "target": dict(offset={k: unit((M,))}), "fit": dict(offset={k: unit((M,))}, fit=True), "high": dict(high={k: far}, offset={k: unit((M,)) * -9})}[how]
    deal(A, x)
    return false(claim(A, who))
