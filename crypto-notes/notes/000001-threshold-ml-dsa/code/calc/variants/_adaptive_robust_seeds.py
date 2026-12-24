"""Values, seeds and a small stateless signer, for adaptive_robust_inputs.py.
A value is a number that carries its form, a polynomial in the draws of keys that the adversary does not know. The rank of the view decides what shows."""
from functools import lru_cache
from itertools import combinations

from _adaptive_robust_signed import *

P, D = 2**31 - 1, 2      # the field; coefficients of the key
def inv(x): return pow(int(x), -1, P)


class Q(int):
    def __new__(c, n, form=None):
        x = int.__new__(c, int(n) % P)
        x.form = {k: v % P for k, v in form.items() if v % P} if form is not None else {(): int(n) % P}
        return x
    def __add__(a, b):
        b = b if isinstance(b, Q) else Q(b)
        return Q(int(a) + int(b), {k: a.form.get(k, 0) + b.form.get(k, 0) for k in a.form.keys() | b.form.keys()})
    def __mul__(a, b):
        b, out = b if isinstance(b, Q) else Q(b), {}
        for k, v in a.form.items():
            for l, w in b.form.items():
                out[tuple(sorted(k + l))] = (out.get(tuple(sorted(k + l)), 0) + v * w) % P
        return Q(int(a) * int(b), out)
    def __neg__(a): return a * -1
    def __sub__(a, b): return a + -Q.of(b)
    def __rsub__(a, b): return -a + b
    __radd__, __rmul__, __hash__ = __add__, __mul__, int.__hash__
    @staticmethod
    def of(x): return x if isinstance(x, Q) else Q(x)


def number(*a): return int.from_bytes(flow(8, *a), "little") % P


def draw(net, key, *label):
    """One value from a key. It is a variable of the view while the key is unknown."""
    n = number("draw", key, label)
    if key in net.known:
        return Q(n)
    v = net.__dict__.setdefault("vars", {}).setdefault((key, repr(plain(label))), len(net.vars) + 1)
    net.__dict__.setdefault("back", {})[v] = key, n
    return Q(n, {(v,): 1})


def see(net, x):
    """The adversary sees this message."""
    if isinstance(x, Q):
        net.__dict__.setdefault("seen", []).append(x)
    elif isinstance(x, dict):
        see(net, list(x.values()))
    elif isinstance(x, (list, tuple)):
        [see(net, y) for y in x]
    elif isinstance(x, bytes):
        net.known.add(x)
    return x


def knows(net, *targets):
    """True if the view fixes some nonzero sum of the targets, by linear algebra over the products of unknown draws."""
    known, back = net.close(), net.__dict__.get("back", {})

    def cut(x):
        out = {}
        for k, v in x.form.items():
            for u in k:
                v = v * back[u][1] % P if back[u][0] in known else v
            k = tuple(u for u in k if back[u][0] not in known)
            out[k] = (out.get(k, 0) + v) % P
        return {k: v for k, v in out.items() if v and k}

    piv = {}

    def add(r):
        while r:
            lead = max(r, key=lambda k: (len(k), k))
            if lead not in piv:
                piv[lead] = {k: v * inv(r[lead]) % P for k, v in r.items()}
                return True
            t, p = r[lead], piv[lead]
            r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % P] if v}
        return False

    [add(cut(x)) for x in net.__dict__.get("seen", [])]
    return not all([add(cut(x)) for x in targets])


def all_known(net, targets): return all(knows(net, x) for x in targets)


@lru_cache(None)
def lag(xs, z):
    out = []
    for a in xs:
        n = d = 1
        for b in xs:
            if b != a:
                n, d = n * (z - b) % P, d * (a - b) % P
        out.append(n * inv(d) % P)
    return out


def at(pts, z): return sum((w * pts[x] for x, w in zip(sorted(pts), lag(tuple(sorted(pts)), z))), Q(0))
def fits(pts, d): return all(at(dict(sorted(pts.items())[:d + 1]), x) == v for x, v in pts.items())
def decode(pts, d, need):
    """The senders of need or more points on one polynomial of degree d, or None."""
    for head in combinations(sorted(pts), d + 1):
        on = [x for x in sorted(pts) if at({h: int(pts[h]) for h in head}, x) == pts[x]]
        if len(on) >= need:
            return on


def sets(N, f): return list(combinations(range(1, N + 1), N - f))
@lru_cache(None)
def phi(A, N, x): return lag(tuple([0] + [j for j in range(1, N + 1) if j not in A]), x)[0]


def keys(net, N, f):
    """Fresh keys of N places. seeds() gives the ideal part A of key generation."""
    sig, kem = {j: net.pair("sig") for j in range(1, N + 1)}, {j: net.pair("kem") for j in range(1, N + 1)}
    return dict(N=N, f=f, sig=sig, kem=kem, own={j: net.rng.bytes(32) for j in sig}, place={j: {} for j in sig})


def seeds(net, N, f, four=False):
    ks = {j: net.rng.bytes(32) for j in range(1, 5)} if four else {A: net.rng.bytes(32) for A in sets(N, f)}
    return dict(name=net.rng.bytes(32), seeds=ks, pairs={e: net.rng.bytes(32) for e in combinations(range(1, N + 1), 2)})


def disk(K, S, j, four=False):
    return dict(me=j, sk=K["sig"][j][0], dk=K["kem"][j][0], own=K["own"][j], hello=H("hello", K["own"][j]),
                seeds={A: k for A, k in S["seeds"].items() if (A != j if four else j in A)}, pairs={e[0] + e[1] - j: k for e, k in S["pairs"].items() if j in e})


def fall(net, d):
    """A read of a place."""
    net.tell(d["sk"], d["dk"], d["own"], *d["seeds"].values(), *d["pairs"].values())
    see(net, d.get("share"))


def key(net, name="key"):
    k = [draw(net, name.encode(), i) for i in range(D)]
    net.__dict__.setdefault("keys", {})[H("t", k)] = k
    return k, H("t", k)


def committee(net, N, f, bad=(), k=None, order=1, cls=None, four=False):
    """A first committee, by ideal key generation."""
    K, S = keys(net, N, f), seeds(net, N, f, four)
    (k, t), hid = k or key(net), net.rng.bytes(32)
    rec = dict(digest=H("kd", S["name"], t), N=N, f=f, vk={j: x[1] for j, x in K["sig"].items()}, t=t, order=order, version=1, desc=H("first", S["name"]), four=four)
    disks = {j: dict(disk(K, S, j, four), rec=rec) for j in K["sig"]}
    [fall(net, disks[j]) for j in bad]
    pieces = {j: [draw(net, hid, j, i) for i in range(D)] for j in (1, 2, 3)}
    pieces[4] = [k[i] - sum(pieces[j][i] for j in (1, 2, 3)) for i in range(D)]
    for j, d in disks.items():
        d["share"] = {a: x for a, x in pieces.items() if a != j} if four else [k[i] + sum(j ** e * draw(net, hid, e, i) for e in range(1, f + 1)) for i in range(D)]
    [fall(net, disks[j]) for j in bad]
    net.__dict__.setdefault("true", {})[rec["digest"]] = S["seeds"], N
    return {j: cls(net, d, j in bad) for j, d in disks.items()}


def secret(net, rec, *label):
    """The value at 0 of a labelled draw, for ideal parts and for the judges of plays."""
    ks, N = net.true[rec["digest"]]
    return sum((draw(net, k, rec["digest"], *label) for k in ks.values()), Q(0))


def passes(psi): return number("test", [int(x) for x in psi]) % 2 == 0
def verify(net, t, mu, sig, strict=True):
    ok = isinstance(sig, dict) and t in net.keys and (not strict or all(0 <= z < P for z in sig["z"]))
    return ok and H("w", [(z - number("c", sig["w"], mu) * int(k)) % P for z, k in zip(sig["z"], net.keys[t], strict=True)]) == sig["w"]


class Place(Signer, Reader):
    """A stateless party. The rounding circuit is ideal: it gives the commitment w of the true nonce. Tests of the base refuse under the name form."""

    def __init__(s, net, d, corrupt=False):
        Party.__init__(s, net, d["me"], corrupt)
        s.d, s.me, s.sk, s.rec, s.ok, s.version = d, d["me"], d["sk"], d.get("rec"), set(), 1
    @property
    def f(s): return s.rec["f"]
    def live(s): s.form(not s.d.get("erased") and "share" in s.d)
    def rand(s, *label): return sum((phi(A, s.rec["N"], s.me) * draw(s.net, k, s.rec["digest"], *label) for A, k in s.d["seeds"].items()), Q(0))
    def van(s, h, *label): return sum((phi(A, s.rec["N"], s.me) * draw(s.net, k, s.rec["digest"], "van", *label) for A, k in s.d["seeds"].items() if h not in A), Q(0))
    def mac(s, i, j, *m): return flow(32, "tag", s.d["pairs"].get(i + j - s.me), s.rec["digest"], s.version, i, j, m)
    def tags(s, *m): return {j: s.mac(s.me, j, *m) for j in s.d["pairs"]}
    def tagged(s, tags, *m): return {j for j, x in tags.items() if j in s.d["pairs"] and x == s.mac(j, s.me, *m)}
    def cookie(s, *m): return flow(32, "cookie", s.d["own"], s.rec["digest"], s.version, m)
    def approve(s, mu): s.ok.add(mu)
    def may(s, mu): s.form(s.corrupt or mu in s.ok)
    def opened(s, view, mine, vecs, tags):
        """The robust opening of the base."""
        s.form(len(vecs) == s.f and s.me not in vecs)
        pts = {**vecs, s.me: mine}
        val = lambda z: [int(at({j: v[i] for j, v in pts.items()}, z)) for i in range(D)]
        s.form(s.corrupt or sum(j in s.d["pairs"] and x == s.mac(j, s.me, view, val(j)) for j, x in tags.items()) >= 2 * s.f)
        return val(0)
    def send(s, view, pts): return dict(points=pts, tags=s.tags(view, pts))
    def psi(s, mu, a):
        w = H("w", [secret(s.net, s.rec, s.version, mu, a, "y", i) - secret(s.net, s.rec, s.version, mu, a, "m", i) for i in range(D)])
        return w, [s.rand(s.version, mu, a, "y", i) + number("c", w, mu) * s.d["share"][i] for i in range(D)]
    def mask(s, mu, a): return [s.rand(s.version, mu, a, "m", i) for i in range(D)]
    def start(s, mu): s.may(mu)

    @step("mu", "a")
    def first(s, mu, a):
        s.live(), s.start(mu)
        w, pts = s.psi(mu, a)
        return dict(s.send(("psi", mu, a), pts), w=w)

    @step("mu", "a", "vecs", "tags")
    def test(s, mu, a, vecs, tags):
        s.live(), s.start(mu)
        w, pts = s.psi(mu, a)
        psi = s.opened(("psi", mu, a), pts, vecs, tags)
        return dict(cookie=s.cookie(mu, a, passes(psi)), seen=s.cookie("public", mu, a, w, psi))

    def passed(s, mu, a, cookies): return cookies.get(a) == s.cookie(mu, a, True)
    def failed(s, mu, a, cookies): return all(cookies.get(b) == s.cookie(mu, b, False) for b in range(a))
    def release(s, mu, a, cookies):
        s.form(s.corrupt or 0 <= a and s.passed(mu, a, cookies) and s.failed(mu, a, cookies))
        return s.send(("m", mu, a), s.mask(mu, a))

    @step("mu", "a", "cookies")
    def last(s, mu, a, cookies):
        s.live(), s.start(mu)
        return s.release(mu, a, cookies)


def ask(K, what, who=None, each=None, /, **m):
    """One request to several parties, over the network of the adversary. Gives the answers."""
    out = {j: see(K[j].net, getattr(K[j], what)(**m, **(each(j) if each else {}))) for j in who or K}
    return {j: x for j, x in out.items() if x is not None}


def relay(got, f):
    """What a coordinator hands each party in a robust opening, and the value."""
    on = set(got)
    for i in range(D):
        on &= set(decode({j: got[j]["points"][i] for j in got}, f, 2 * f + 1) or ())
    if len(on) <= 2 * f:
        return None, None
    hand = lambda j: dict(vecs={h: got[h]["points"] for h in sorted(on - {j})[:f]}, tags={h: got[h]["tags"].get(j) for h in got if h != j})
    return hand, [int(at({j: got[j]["points"][i] for j in on}, 0)) for i in range(D)]


def ahead(K, mu, who=None, upto=None):
    """All steps but the last, up to the first attempt that passes (or the attempts below upto). Gives the attempts and the cookies."""
    runs, cookies = {}, {j: {} for j in K}
    for a in range(upto or 40):
        got = ask(K, "first", who, mu=mu, a=a)
        hand, psi = relay(got, next(iter(K.values())).f) if got else (None, None)
        if not hand:
            return None
        for j, x in ask(K, "test", who, hand, mu=mu, a=a).items():
            cookies[j][a], cookies[j][-1 - a] = x["cookie"], x["seen"]
        runs[a] = dict(w=next(iter(got.values()))["w"], psi=psi, ok=passes(psi))
        if runs[a]["ok"] and not upto:
            break
    return dict(mu=mu, runs=runs, cookies=cookies, a=min(a for a in runs if runs[a]["ok"]))


def finish(R, a, got, f, need=None):
    """The signature from points of the mask."""
    on = [decode({j: x["points"][i] for j, x in got.items()}, f, need or f + 1) for i in range(D)]
    return all(on) and dict(w=R["runs"][a]["w"], z=[(R["runs"][a]["psi"][i] - int(at({j: got[j]["points"][i] for j in on[i]}, 0))) % P for i in range(D)])


def sign(K, mu, who=None):
    R = ahead(K, mu, who)
    return R and finish(R, R["a"], ask(K, "last", who, lambda j: dict(cookies=R["cookies"][j]), mu=mu, a=R["a"]), next(iter(K.values())).f)
