"""Committees, moves and judges for the plays of enrol_forms_inputs.py. The caller is the network, the application and the cheaters."""
from _enrol_forms_parties import *


class Com:
    def __init__(c, net, F, d, rec, p, board): c.net, c.F, c.d, c.rec, c.p, c.b = net, F, d, rec, p, board; board.kept[rec["K"]] = d, rec
    good = property(lambda c: [j for j, p in sorted(c.p.items()) if not p.corrupt])
    bad = property(lambda c: [j for j, p in sorted(c.p.items()) if p.corrupt])
    def read(c, view=None): return read(c.net.anyone, c.d, c.rec, c.F, c.b.view() if view is None else view)
    def name(c, o, T, who, f=None): return dict(K=c.rec["K"], source=rname(c.rec), o=o, T=T, f=f, entries=[x if isinstance(x, tuple) else x.entry if isinstance(x, Lasting) else ("post", H(x.disk["post"])) for x in who])


def born(n, F, T, N, C, real=False, f=None, last={}, key=None, board=None, known=False, dealer=0, word=0):
    """A first committee. last gives the places that lasting keys serve."""
    n.real = n.real or real
    if key is None:
        key = n.key = np.array([Lin(x) for x in n.rng.integers(1, PRIME, M)], object) if n.real else n.secret(M)
    p = {j: last.get(j) or Place(n, "old %d" % j, F, j in C) for j in range(1, N + 1)}
    d = dict(T=T, f=f, keys=[x.entry[1:3] if j in last else x.keys() for j, x in p.items()], naming=None)
    rec, hand = deal_first(n, F, d, key, known)
    for j, x in list(p.items()):
        if j not in last:
            x.hold(d, rec, j, hand[j]["share"], hand[j]["own"], x.fresh(), x.disk)
        elif x.first(d=d, rec=rec, j=j, dealer=dealer, word=word, **hand[j]):
            p[j] = x.places[rec["K"]]
        else:
            del p[j]
    A = Com(n, F, d, rec, p, board or Board(n, F))
    A.hand = hand
    return A


def enrol(A, count, C, orders=(1, 2, 3), F=None, d=None, lie={}, told=None):
    out = []
    for k in range(1, count + 1):
        x = Candidate(A.net, "new %d" % k, F or A.F, k in C)
        x.lie = lie if x.corrupt else {}
        A.b.post(x.enrol(d=d or A.d, orders=list(orders), A=told))
        out.append(x)
    return out


def lasting(A, count, C=()): return [Lasting(A.net, "lasting %d" % k, A.F, k in C) for k in range(1, count + 1)]


def approve(A, x, who=None, word=None):
    who, view = [A.p[j] for j in who or A.p], A.b.view()
    if A.F["approve"] == "posts":
        A.b.post(*[p.approve(view=view, naming=x, word=word or x) for p in who])
    elif A.F["approve"] == "block":
        block = dict(namings=[x], height=len(view))
        A.b.post(dict(kind="block", block=block, naming=x, votes=[v for p in who for v in [p.vote(view=view, block=block, word=word or x)] if v]))


def acks(A, fp, x, who, **more):
    got = {k: c.ack(view=A.b.view(), d=A.d, rec=A.rec, post=A.net.show(fp), namings=[x] + list(A.read()["approved"].values()), **more) for k, c in enumerate(who, 1) if fp and isinstance(c, Candidate) and c.disk}
    return {k: a for k, a in got.items() if a}


def deal(A, x, who=None, new=(), late=(), view=None, post=True, **more):
    """Each of these places deals. In the acknowledged form all of new but the late ones answer the first post."""
    out = []
    for j in who or list(A.p):
        p, v = A.p[j], A.b.view() if view is None else view
        if p.disk:
            A.b.post(*(p.complain(view=v) or []))
            v = A.b.view() if view is None else view
        a = dict(acks={k: s for k, s in acks(A, p.first(view=v), x, new).items() if k not in late}) if A.F["kind"] == "ack" else dict(naming=x, word=x) if A.F["approve"] == "one" else {}
        out.append(p.deal(view=v, **(a | more)))
        post and A.b.post(out[-1])
    return out


def claim(A, who, view=None):
    """Each new party takes its step. Gives the new committee, or None with no output."""
    view = A.b.view() if view is None else view
    out, p = A.read(view)["out"], {}
    for x in who:
        if isinstance(x, Lasting):
            x.claim(view=view, d=A.d, rec=A.rec, word=A.rec["K"])
        elif isinstance(x, Candidate) and x.disk:
            x.step(view=view, d=A.d, rec=A.rec)
    for x in who if out else ():
        h = x.places.get(out["rec"]["K"]) if isinstance(x, Lasting) else getattr(x, "holder", None)
        if h and h.disk and rname(h.disk["rec"]) == rname(out["rec"]):
            p[h.disk["j"]] = h
    return out and Com(A.net, A.F, out["desc"], out["rec"], p, A.b)


def erase(A): return [p.erase(view=A.b.view()) for p in A.p.values() if not p.corrupt and p.disk]


def move(A, who, T, o=1, f=None, dealers=None, late=(), absent=()):
    x = A.name(o, T, who, f)
    approve(A, x), deal(A, x, dealers, who, late)
    B = claim(A, [y for k, y in enumerate(who, 1) if k not in absent])
    erase(A)
    return B


def falls(n, *groups):
    """The cheaters pool their states. True if the view fixes a sum on the key."""
    for g in groups:
        for x in g.p.values() if isinstance(g, Com) else g or ():
            if isinstance(x, Machine) and x.corrupt:
                x.read(), getattr(x, "holder", None) and x.holder.read()
    return n.fixes() > 0


def true(B):
    """All places that hold a share, cheaters by their record, lie on one polynomial through the key."""
    pts = {j: p.disk["share"] for j, p in B.p.items() if p.disk}
    xs = sorted(pts)[:small(B.d) - 1]
    return len(pts) >= small(B.d) and all(same(through([0] + xs, [B.net.key] + [pts[j] for j in xs], j), v) for j, v in pts.items())


def false(B): return bool(B) and len([p for p in B.p.values() if p.disk]) >= small(B.d) and not true(B)
def honest(B): return B and Com(B.net, B.F, B.d, B.rec, {j: B.p[j] for j in B.good}, B.b)          # the committee without its cheaters
def hurt(B, N): return bool(B) and not (len(B.p) == N and true(B))
def stuck(A): return not A.read()["out"]
def unit(shape, at_=0): x = zeros(*shape); x.flat[at_] = Lin(1); return x
def again(B, T=2, N=3, f=None, o=1, dealers=None): return move(B, enrol(B, N, (), (o,)), T, o, f, dealers or B.good + B.bad)


def calm(n, F, T, N, C, held=0, f=None, late=()):
    """Two moves on values, with a dropped naming and a restart in each, and one mark and drop in a form with marks. Cheaters of the first committee do not deal. True if the key arrives at all new places."""
    A = born(n, F, T, N, C, real=True, f=f)
    for term in range(2):
        who = enrol(A, N - held, ()) + lasting(A, held)
        x, y = A.name(1, T, who, f), A.name(2, T, who[::-1], f)
        approve(A, x), deal(A, x, A.good[:1], who, late, post=False), A.p[A.good[0]].restart()
        A.b.post(A.p[A.good[0]].repeat(view=A.b.view())), approve(A, y), deal(A, y, A.good, who[::-1], late)
        B = claim(A, who)
        if not (B and len(B.p) == N and true(B) and all(erase(A))):
            return False
        if F["marks"] and term and not A.b.close(K=old):
            return False
        old, A = A.rec["K"], B
    return True


def hidden(n, F, T, N, held=0, f=None):
    """Two moves beside the most cheaters that the claims allow, on forms. True if no sum on the key shows."""
    c = T - 1 if f is None else f
    A, seen = born(n, F, T, N, range(1, c + 1), f=f), []
    for term in range(2):
        who = enrol(A, N - held, range(1, c + 1)) + lasting(A, held)
        x, y = A.name(1, T, who, f), A.name(2, T, who, f)
        approve(A, x), deal(A, x, A.good, who, late={N}) if len(A.good) < small(A.d) else deal(A, x, A.good[:1], who)
        approve(A, y), deal(A, y, None, who, late={N - 1})
        seen, A = seen + [A, who], claim(A, who)
    return bool(A) and not falls(n, A, *seen)
