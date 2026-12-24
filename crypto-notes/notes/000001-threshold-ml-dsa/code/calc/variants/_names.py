"""Runs with names (words from seeds, tallies and accounts) for the exact signer on seeds. One evaluator gives points, constants or values."""
from functools import lru_cache
from itertools import combinations
from math import prod

from _exact_group import *

W_OF = {0: K, 2: F, 3: W_}
PT = {0: B, 2: P, 3: N_}
THETA = np.array([1, 2, 4, 8, 16], np.uint8)
slot = lambda fam, s: (0, 31, 30, 29)[s] if fam == 0 else -s % PT[fam].mod
smul = lambda fam, a, b: int(EM[a, b]) if fam == 0 else a * b % PT[fam].mod
ssub = lambda fam, a, b: a ^ b if fam == 0 else (a - b) % PT[fam].mod
@lru_cache(None)
def lag(fam, x, node, nodes): return int(weight(fam, x, node, nodes)[0])
def vec(fam, xs): return np.array(xs, PT[fam].dtype)
def scale(ring, w, a): return ring.sc(w, a) if ring.whole else ring.mul(w.reshape(w.shape + (1,) * (a.ndim - w.ndim)), a)


def digest(x):
    """Each input has one reading: the type is hashed with the value, and other types are refused."""
    kind = type(x)
    if kind is np.ndarray and x.dtype.kind in "biu": return H("a", x.dtype.str, x.shape, x)
    if kind is Box: return H("b", digest(vars(x)))
    if kind is dict: return H("d", *sorted(H(digest(k), digest(v)) for k, v in x.items()))
    if kind in (list, tuple): return H(kind.__name__, *[digest(v) for v in x])
    if kind in (bytes, str, int, bool, type(None)): return H("v", kind.__name__, x)
    raise Stop("form")
def formed(ring, v, n, wide=None):
    """Whether v holds n values of the ring, or n rows of 'wide' values, each in its range."""
    if type(v) is not np.ndarray or (v.shape, v.dtype) != ((n,) + ((wide,) if wide else ring.tail), ring.dtype): return False
    return ring is K or not v.size or bool(v.min() >= 0 and v.max() < (32 if ring is B else ring.mod))


@lru_cache(6000)
def stream(key, U, name, n, label):
    if name == "E": return np.frombuffer(H(key, U, label, size=n), np.uint8) & 31
    return values({"B": B, "Q": P, "p": N_, "K": K, "F": F, "P": W_}[name], n, None, key, U, label)


class Ev:
    """What holder 'who' computes for wires that are read at party j: the points at 'at', or at j itself. j = None gives values."""
    def __init__(s, keys, who, j, at=0, pieces=True, consts=True, drop=()):
        s.keys, s.who, s.j, s.at, s.pieces, s.consts, s.drop = keys, who, j, at or j, pieces, consts, drop
        s.sets = [U for U in keys.sets if who not in U and s.at not in U] if pieces else []

    def piece(s, U, name, n, label): return stream(s.keys.seeds[s.who][U], U, name, n, repr(label).encode())
    def const(s, ring, shape, fn): return np.asarray(fn()).astype(ring.dtype) if s.consts else np.zeros(shape, ring.dtype)

    def draw(s, ring, label, n, slots=0):
        out, fam = ring.zero(n), ring.fam
        for U in s.sets:
            w = [1 if s.at is None else lag(fam, s.at, slot(fam, t), (slot(fam, t),) + U) for t in range(4)]
            out = ring.add(out, scale(ring, vec(fam, w)[np.atleast_1d(slots)], s.piece(U, ring.name, n, label).astype(ring.dtype)))
        return out

    def veil(s, ring, label):
        """A point of a polynomial of degree f that is zero at j, from the seeds whose sets hold j."""
        out = ring.zero(1)
        for U in s.sets:
            if s.j in U: out = ring.add(out, scale(ring, vec(ring.fam, [lag(ring.fam, s.at, 0, (0,) + U)]), s.piece(U, ring.name, 1, (label, s.j)).astype(ring.dtype)))
        return out

    def word(s, ring, label, n, O, S):
        """Points of a polynomial of degree under |O| that is zero on the slots S. A seed's part is zero on its members in O. At another point: the wire with this value at j."""
        out, fam = ring.zero(n), ring.fam
        for U in s.sets:
            zero = U if "zero inside O only" in s.drop else [u for u in U if u in O]
            d = len(O) - len(S) - len(zero)
            if d <= 0 or s.j in U: continue
            w = lag(fam, s.at, s.j, (s.j,) + U)
            for x in list(zero) + [slot(fam, t) for t in S]: w = smul(fam, w, ssub(fam, s.j, x))
            r = s.piece(U, "E" if ring is B else ring.name, n * d, (label, O, S)).astype(ring.dtype).reshape((d, n) + ring.tail)
            for t in range(d):
                out = ring.add(out, scale(ring, vec(fam, [w]), r[t])); w = smul(fam, w, s.j)
        return out

    def wire(s, w, slots=0):
        n = int(np.prod(w.shape)); ring = PT[w.fam]
        if np.ndim(slots): slots = np.repeat(slots, n // len(slots))
        return ring.add((s.draw(ring, w.label, n, slots) if w.label else ring.zero(n)).reshape(w.shape), s.const(ring, w.shape, lambda: w.e))


def value(ring, form):
    lin, prods, dots = form
    for x, y in prods: lin = ring.add(lin, ring.mul(x, y))
    lin = lin.copy()
    for i, x, y in dots: lin[i:i + 1] = ring.add(lin[i:i + 1], ring.dot(x, y))
    return lin


def join(groups, key, k):
    """Rows under weights, as one claim for each family and slot: sum <X_s, Y_s> = sum Z_s."""
    out = {}
    for i, g in enumerate(groups):
        W = W_OF[g.fam]; X, Y, Zs = out.setdefault(g.fam, ([[] for _ in range(k)], [[] for _ in range(k)], [W.zero(1) for _ in range(k)]))
        mul = lambda a, o: W.mul(a, o) if a.shape[1:] == W.tail and a.dtype == W.dtype and a.ndim > 1 else W.sc(a, o)
        at = np.broadcast_to(g.slots, (len(g.lin),))
        if g.kind == "tensor":      # lin[j, h] + sum_i b[j, i] e_s[h, i], with the weights alpha_j alpha'_h
            J, Hn = g.lin.shape; al, be = values(W, J, None, "w", key, i, 0), values(W, Hn, None, "w", key, i, 1)
            for t in sorted(set(at.tolist())):
                r, u = np.nonzero(at == t)[0], t if k > 1 else 0
                X[u].append((g.b[r].T @ al[r]) % p); Y[u].append((g.e[t].T @ be) % p)
                Zs[u] = W.sub(Zs[u], W.total(W.mul(al[r], (g.lin[r] @ be) % p)))
            continue
        o = values(W, len(g.lin), None, "w", key, i)
        for t in sorted(set(at.tolist())):
            r = np.nonzero(at == t)[0]
            for x, y in g.prods: X[t].append(mul(x[r], o[r])); Y[t].append(W.up(y[r]))
            Zs[t] = W.sub(Zs[t], W.total(mul(g.lin[r], o[r])))
        for a, x, y in g.dots: X[0].append(W.mul(x, o[a:a + 1])); Y[0].append(y)
    cat = lambda W, v: np.concatenate(v) if v else W.zero(0)
    return {fam: ([cat(W_OF[fam], v) for v in X], [cat(W_OF[fam], v) for v in Y], Zs) for fam, (X, Y, Zs) in out.items()}


def rows(fam, lin, prods=(), slots=0, dots=()): return Box(kind="plain", fam=fam, lin=lin, prods=list(prods), slots=slots, dots=list(dots))
def holders(g, O): return type(O) is tuple and all(type(j) is int and j in g.all for j in O) and len(set(O)) == len(O)
def fill(W, v, n): return np.concatenate([v, W.zero(n - len(v))])
def nodes(W, v, b):
    """The values at the nodes 1 .. 2b - 2 of the polynomial with the b blocks of v at the nodes 0 .. b - 1."""
    v = v.reshape((b, -1) + W.tail); out = list(v[1:])
    for m in range(b, 2 * b - 1):
        a = W.zero(v.shape[1])
        for i in range(b): a = W.add(a, W.sc(vec(W.fam, [lag(W.fam, m, i, tuple(range(b)))]), v[i]))
        out.append(a)
    return out
def at_coin(W, v, b, z):
    v, a = v.reshape((b, -1) + W.tail), W.zero(len(v) // b)
    for i, w in enumerate(basis(W, b, z.tobytes())): a = W.add(a, W.mul(v[i], w))
    return a
def next_claim(W, Z, kept, b, z):
    """Z holds the parts of the claim by slot, and kept the wires at the nodes 1 .. 2b - 2, in the first slot."""
    w = basis(W, 2 * b - 1, z.tobytes()); out = [W.mul(x, w[0]) for x in Z]
    out[0] = W.add(W.sub(out[0], W.mul(W.total(kept[:b - 1]), w[0])), W.total(W.mul(kept, np.concatenate(w[1:]))))
    return out
def coin(W, *label):
    z = values(W, 1, None, "coin", *label)
    if W.node(z): raise Stop("node")
    return z


class Prog:
    """The program of a run or an audit, on one evaluator. 'tr' holds digests, public facts and, for all but testers, replies."""
    def __init__(s, ev, O, M, label, tr, live=None, drop=()):
        s.ev, s.O, s.label, s.tr, s.live, s.drop, s.f = ev, O, label, tr, live, drop, ev.keys.f
        s.k, s.flat, s.places, s.all, s.rows, s.r, s.log = min(M - 2 * s.f, s.f + 1), len(O) > 3 * s.f, [], [], [], 0, {}
        s.kt = min(len(O) - 2 * s.f, s.k)

    def fact(s, name, fn):
        if name not in s.tr.fact: s.tr.fact[name] = fn()
        return s.tr.fact[name]
    def test(s, name, fn):
        if not s.fact(("test", name), lambda: bool(fn())): raise Stop(name)
    def L(s, fam, t, over=None): return lag(fam, slot(fam, t), s.ev.j, over or s.O)
    def Ls(s, fam, slots): return vec(fam, [s.L(fam, t) for t in range(4)])[slots]
    def rep(s, x, shape=None): return s.ev.const(x.ring, shape or (x.n,) + x.ring.tail, lambda: s.tr.reply[x.name])
    def mark(s, item, state):
        if s.live: s.live[item].state = state

    def place(s, name, ring, kind, n, form, senders=None, S=None):
        x = Box(name=name, ring=ring, kind=kind, n=n, form=form, senders=senders or s.O, S=S, r=s.r + 1)
        s.places.append(x); s.all.append(x); return x
    def word(s, name, ring, n, S, g=None):
        g = b"" if "digest in words" in s.drop else g or s.tr.g[s.r]
        return lambda: s.ev.word(ring, ("runword", s.label, name, g), n, s.O, S)
    def summed(s, name, ring, n, form, kind="sum", g=None):
        """form gives weighted terms. The word is zero on the first slot and takes its weight."""
        w = s.word(name, ring, n, (0,), g)
        def whole(get):
            lin, prods, dots = form(get)
            return ring.add(lin, scale(ring, s.Ls(ring.fam, [0]), w())), prods, dots
        return s.place(name, ring, kind, n, whole)
    def round(s):
        places, s.places = s.places, []
        yield places
        s.r += 1

    def claim(s, idx, groups):
        """Folds, if there are 3f or fewer, and the messages of a tally."""
        C, ev, k, last = join(groups, ("check", idx, s.tr.g[s.r]), s.k), s.ev, s.k, {}
        plan = {fam: sizes(max(map(len, X)) + 1) for fam, (X, Y, Zs) in C.items() if any(map(len, X)) and not s.flat}
        for fam, b in plan.items():
            W, n = W_OF[fam], int(np.prod(b)); X, Y, Zs = C[fam]; x0 = ev.draw(W, ("runlast", s.label, idx), k, np.arange(k)) if "last mask" not in s.drop else W.zero(k)
            s.log["last", fam] = Box(plan=b, at=[len(v) for v in X], coins=[])
            C[fam] = ([fill(W, np.concatenate([v, x0[t:t + 1]]), n) for t, v in enumerate(X)], [fill(W, v, n) for v in Y], Zs)
        for i in range(max(map(len, plan.values()), default=-1) + 1):
            sent = {}
            for fam, b in plan.items():
                W = W_OF[fam]; X, Y, Zs = C[fam]
                if i < len(b):
                    n = 2 * b[i] - 2; mu = ev.draw(W, ("runmask", s.label, idx, i), n); NX, NY = [nodes(W, v, b[i]) for v in X], [nodes(W, v, b[i]) for v in Y]
                    s.log["level", idx, fam, i] = (NX, NY, mu)
                    form = lambda get, W=W, n=n, mu=mu, NX=NX, NY=NY: (W.sub(W.zero(n), W.sc(s.Ls(W.fam, [0]), mu)), [], [(m, W.sc(s.Ls(W.fam, [t]), NX[t][m]), NY[t][m]) for m in range(n) for t in range(k)])
                    sent[fam] = (s.summed(("level", idx, fam, i), W, n, form), mu)
                elif i == len(b): sent[fam] = (s.summed(("open", idx, fam), W, k, lambda get, W=W, X=X: (W.sc(s.Ls(W.fam, np.arange(k)), np.concatenate(X)), [], [])), None)
            yield from s.round()
            for fam, (x, mu) in sent.items():
                W = W_OF[fam]; X, Y, Zs = C[fam]
                if mu is None: last[fam] = (x, s.fact(x.name, lambda: s.tr.reply[x.name])); continue
                z, b = coin(W, idx, i, s.tr.g[s.r]), plan[fam][i]; s.log["last", fam].coins.append(z)
                C[fam] = ([at_coin(W, v, b, z) for v in X], [at_coin(W, v, b, z) for v in Y], next_claim(W, Zs, W.add(mu, s.rep(x)), b, z))
        g, keep, out = s.tr.g[s.r], s.places, []; s.log["claim"] = C
        for fam, (X, Y, Zs) in sorted(C.items()):
            W = W_OF[fam]; Zs = np.concatenate(Zs); at = np.arange(k)
            b = lambda W=W: W.sc(s.Ls(W.fam, at), np.concatenate([ev.draw(W, ("runblind", s.label, idx), 1, t) for t in range(k)]))
            if fam in last:
                x, e = last[fam]; b2 = lambda W=W: W.sc(s.Ls(W.fam, at), ev.draw(W, ("runblind", s.label, idx, "x"), k, at))
                form = lambda get, W=W, X=X, Y=Y, Zs=Zs, x=x, e=e, b=b, b2=b2: (W.zero(1), [], [(0, b2(), W.sub(np.concatenate(X), s.rep(x))), (0, b(), W.sub(W.mul(np.concatenate(Y), e), Zs))])
            elif any(map(len, X)):
                aux = Box(name=(s.label, "error", idx, fam), ring=W, n=k, val=lambda W=W, X=X, Y=Y, Zs=Zs: W.sub(np.concatenate([W.dot(a, c) if len(a) else W.zero(1) for a, c in zip(X, Y)]), Zs),
                          rows=lambda hat, W=W, X=X, Y=Y, Zs=Zs: [rows(W.fam, W.sub(W.sub(W.zero(1), Zs[t:t + 1]), hat[t:t + 1]), dots=[(0, X[t], Y[t])]) for t in range(k)])
                form = lambda get, W=W, aux=aux, b=b: (W.zero(1), [], [(0, b(), get(aux))])
            else: form = lambda get, W=W, Zs=Zs, b=b: (W.zero(1), [], [(0, b(), W.sub(W.zero(k), Zs))])
            s.places = []; out.append(s.summed(("tally", idx, fam), W, 1, form, "tally", g))
        s.places = keep
        return Box(idx=idx, g=g, parts=out)

    def commit(s, t):
        if "commit" not in s.drop: s.places.append(Box(name=("root", t.idx), kind="commit", tally=t, senders=s.O))
    def reveal(s, t): s.places.append(Box(name=("list", t.idx), kind="reveal", tally=t, senders=s.O))
    def passed(s, t):
        def good():
            got = s.tr.reply["list", t.idx] | ({s.ev.j: t.mine} if hasattr(t, "mine") else {})
            if set(got) != set(s.O) or not ("form of entries" in s.drop or all(opened(t, got[l], s.drop) for l in s.O)): return False
            root = H("root", *[seal(t, l, got[l], s.drop) for l in s.O])
            return ("commit" in s.drop or root == s.tr.reply["root", t.idx]) and not any(x.ring.total(np.concatenate([got[l][0][x.name] for l in s.O])).any() for x in t.parts)
        s.test("check %s" % t.idx, good)
    def check(s, idx, before=None):
        groups, s.rows = s.rows, []
        t = yield from s.claim(idx, groups)
        if "commit" not in s.drop: s.commit(t); yield from s.round()
        if before: before()
        s.reveal(t); yield from s.round(); s.passed(t)


def seal(t, l, m, drop=()): return H("commit", t.g, t.idx, l, *[m[0][x.name] for x in t.parts], b"" if "salt" in drop else m[1])
def opened(t, m, drop=()):
    """Whether a reveal holds one value for each ring of the tally, nothing else, and a salt."""
    if type(m) is not tuple or len(m) != 2 or type(m[0]) is not dict or type(m[1]) is not bytes or len(m[1]) != 32 and "salt" not in drop: return False
    return (len(m[0]) == len(t.parts) or "parts of a reveal" in drop) and all(formed(x.ring, m[0].get(x.name), 1) for x in t.parts)


def fair(x, m, drop=()):
    """The coordinator's test of the form of a message."""
    if "form of messages" in drop: return True
    if x.kind == "commit": return type(m) is bytes and len(m) == 64
    return opened(x.tally, m, drop) if x.kind == "reveal" else formed(x.ring, m, x.n)
def plain(x, e, drop=()):
    """A party's test of the form of a reply. It tests the entries of a list when it reads them."""
    if "form of replies" in drop: return True
    if x.kind in ("commit", "reveal"): return type(e) is bytes and len(e) == 64 if x.kind == "commit" else type(e) is dict
    return formed(x.ring, e, x.n, len(x.S) if x.kind == "poly" else None)


def signer(s, pub, req, it, key, omega=55):
    """The run. it holds the wires of the attempt, of its kept part and of the gate."""
    ev, f, k, O, R = s.ev, s.f, s.k, s.O, (s.f + 1) * (2**BITS - 1)
    kt = len(O) - f if "slots of Top" in s.drop else s.kt
    n = -(-6144 // (5 * kt)); S = tuple(range(kt))
    def bundle(t):      # the elements of w1 in slot t
        w = fill(B, ev.wire(it.att.w1, t), n * 5 * kt).reshape(n, kt, 5)[:, t]
        return np.bitwise_xor.reduce(EM[THETA, w], 1)
    el = [bundle(t) for t in S]; wd = s.word("top", B, n, S); I = lambda fam, t, S: vec(fam, [lag(fam, ev.j, slot(fam, t), tuple(slot(fam, u) for u in S))])
    top = s.place(("top",), B, "poly", n, lambda get: (np.bitwise_xor.reduce([EM[I(0, t, S), el[t]] for t in S] + [wd()]), [], []), S=S)
    yield from s.round()
    w1 = lambda: word((s.tr.reply[top.name][:, :, None] >> np.arange(5) & 1).ravel()[:6144].reshape(4, -1))
    ct = s.fact("ct", lambda: challenge(message_rep(pub.pk, req.M), w1())); c = sample_in_ball(ct)
    e = s.rep(top, (n, kt))
    if "row of Top" not in s.drop: s.rows += [rows(0, el[t] ^ e[:, t], slots=t % k) for t in S] if kt <= k else []
    both = [(times(c, ev.wire(key.p1, t), p), times(c, ev.wire(key.p2, t), p)) for t in range(k)]
    E = {"w": [b.reshape(24, 64) for a, b in both], "K": [a[:3].reshape(24, 32) for a, b in both], "F": [a[3:].reshape(16, 32) for a, b in both]}
    part = {}
    def load(x):
        src = {"w": it.att.w, "K": it.K.slots, "F": it.att.F}[x]; J = src.zeta.shape[0]; at = np.arange(J) % k
        t = part[x] = Box(J=J, at=at, H=len(E[x][0]), **{a: ev.wire(getattr(src, a), at) for a in ("a", "b", "zeta", "lam", "A", "B")})
        t.psi = Box(name=(s.label, "psi", x), ring=N_, n=J * t.H, val=lambda: np.concatenate([t.b[i] @ E[x][at[i]].T % p for i in range(J)]),
                    rows=lambda hat: [Box(kind="tensor", fam=3, lin=-hat.reshape(J, -1) % p, b=t.b, e=E[x], slots=at)])
    def fetch(x):
        t = part[x]; t.mu = ev.draw(N_, ("runmask", s.label, "fetch", x), t.J * t.H, np.repeat(t.at, t.H)).reshape(t.J, -1); nb, t.sent = -(-t.J // k), []
        pad = lambda v: np.concatenate([v.reshape(t.J, -1), np.zeros((nb * k - t.J, t.H), np.int64)]).reshape(nb, k, -1)
        for a in range(0, k, s.kt):
            S = tuple(range(a, min(a + s.kt, k))); wd = s.word(("fetch", x, S), N_, nb * t.H, S)
            form = lambda get, S=S, wd=wd: ((sum(I(3, u, S) * (pad(get(t.psi)) - pad(t.mu))[:, u].ravel() for u in S) + wd()) % p, [], [])
            t.sent.append(s.place(("fetch", x, S), N_, "poly", nb * t.H, form, S=S))
    def fetched(x):
        t = part[x]; e = np.concatenate([s.rep(y, (y.n, len(y.S))).reshape(-1, t.H, len(y.S)) for y in t.sent], 2)
        t.Y = (t.mu + e.transpose(0, 2, 1).reshape(-1, t.H)[:t.J]) % p
        s.rows.append(Box(kind="tensor", fam=3, lin=-t.Y % p, b=t.b, e=E[x], slots=t.at))
    def shift(x):
        t = part[x]; L = s.Ls
        t.shift = s.summed(("shift", x), N_, t.J, lambda get: (L(3, t.at) * t.zeta % p, [(L(3, t.at) * t.a[:, h] % p, (get(t.psi).reshape(t.J, -1) if s.flat else t.Y)[:, h]) for h in range(t.H)], []))
    def shifted(x):
        t = part[x]; t.v = s.fact(("v", x), lambda: s.tr.reply["shift", x])
        s.rows.append(rows(3, (t.zeta - s.rep(t.shift)) % p, [(t.a[:, h], t.Y[:, h]) for h in range(t.H)], t.at))
    def mark(x):
        t = part[x]; T = (np.arange(34 * 32).reshape(1, 34, 32) + t.v[:, None, None] + 196) % p < 393
        full, some = T.all(2), T.any(2) & ~T.all(2); at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(t.J)
        c5 = -(-t.J // (5 * k)); grp = lambda v: fill(B, v.astype(np.uint8), c5 * 5 * k).reshape(c5, 5, k).transpose(1, 2, 0).reshape(5, -1)
        lin = np.bitwise_xor.reduce(EM[THETA[:, None], grp(t.lam ^ np.bitwise_xor.reduce(t.A * full, 1))], 0); prods = []
        for i in range(3):
            a, b = grp(t.A[r, at[:, i]] * use[:, i]), grp(np.bitwise_xor.reduce(t.B * T[r, at[:, i]], 1)); prods += [(EM[THETA[u], a[u]], b[u]) for u in range(5)]
        sl = np.repeat(np.arange(k), c5); t.form = (lin, prods, sl)
        t.mark = s.summed(("mark", x), B, len(lin), lambda get: (EM[s.Ls(0, sl), lin], [(EM[s.Ls(0, sl), a], b) for a, b in prods], []))
    def marked(xs):
        for x in xs: t = part[x]; s.rows.append(rows(0, t.form[0] ^ s.rep(t.mark), t.form[1], t.form[2]))
        s.test("mark " + xs, lambda: not any(s.tr.reply["mark", x].any() for x in xs))
    def bare(name, x, other=None):      # other: a part in the second slot, which the rules bar
        ends, out = [len(x) * i // len(O) for i in range(len(O) + 1)], []
        for i in range(len(O)):
            a, S = x[ends[i]:ends[i + 1]], tuple(sorted((O[i:] + O[:i])[:f + 1]))
            if other is not None: out.append((s.place((name, i), P, "sum", len(a), lambda get, a=a, b=other[ends[i]:ends[i + 1]], S=S: ((s.L(2, 0, S) * a + s.L(2, 1, S) * b) % Q, [], []), S), a))
            elif len(a): out.append((s.place((name, i), P, "bare", len(a), lambda get, a=a: (a, [], []), S), a))
        yield from s.round()
        s.rows += [rows(2, (a - s.rep(y)) % Q) for y, a in out]
        return lambda: np.concatenate([s.tr.reply[y.name] for y, a in out])
    spend = lambda: None if "gate at reveal" in s.drop else s.mark("gate", "spent")
    for xs in ("w", "KF"):
        for x in xs: load(x)
        if xs == "KF": s.mark("K", "spent")
        for x in xs: fetch(x); s.flat and shift(x)
        yield from s.round()
        for x in xs: fetched(x)
        if not s.flat:
            for x in xs: shift(x)
            yield from s.round()
        for x in xs: shifted(x)
        if s.flat and xs == "KF":
            first, s.rows = s.rows, []; t1 = yield from s.claim(1, first); s.commit(t1); s.rows = list(first)      # rows stay for an audit
        for x in xs: mark(x)
        yield from s.round()
        try: marked(xs)
        except Stop:
            if s.flat and xs == "KF" and "close at a mark" in s.drop: s.reveal(t1); yield from s.round()
            raise
    if s.flat:
        spend(); s.rows = s.rows[len(first):]; s.reveal(t1); yield from s.round(); s.passed(t1)
    else: yield from s.check(1, spend)
    s.mark("gate", "spent")
    y = np.concatenate([ev.wire(it.K.y), ev.wire(it.att.y)]); m = ev.wire(it.gate.m)
    x = (ev.const(P, (1536,), lambda: (Q - 1) // 2 - w1()) - 16 * intt(mat(pub.A, ntt(y))).ravel()) % Q
    u = (x * pow(16, -1, Q) + times(c, ev.wire(key.q2), Q).ravel()) % Q; s.log["low"] = (u, m, ev.wire(it.gate.m, 1))
    V = yield from (bare("low", u, s.log["low"][2]) if "slot of the gate" in s.drop else bare("low", u if "mask at Low" in s.drop else (u + m) % Q))
    e0 = centre(times(c, pub.t0, Q).ravel()); ends = lambda: (hints(np.maximum(V() - R, 197), e0, w1()), hints(np.minimum(V(), G - 197), e0, w1()))
    s.test("range", lambda: V().min() >= 197 and V().max() <= G - 197 + R); s.test("count", lambda: np.logical_and(*ends()).sum() <= omega)
    doubt = s.fact("doubt", lambda: np.nonzero(np.logical_xor(*ends()))[0] if np.logical_or(*ends()).sum() > omega else np.zeros(0, int))
    yield from s.check(2)
    if len(doubt):
        u = yield from bare("band", m[doubt])
        s.test("count at Band", lambda: (u().min() >= 0 or "range at Band" in s.drop) and u().max() <= R and np.logical_and(*ends()).sum() + hints(V()[doubt] - u(), e0[doubt], w1()[doubt]).sum() <= omega)
        yield from s.check(3)
    s.log["z"] = z = (y + times(c, ev.wire(key.q1), Q)).ravel() % Q
    z = yield from bare("z", z)
    return Box(z=lambda: centre(z().reshape(5, 256)), ct=ct, c=c, w1=lambda: w1().reshape(6, 256))


def auditor(s, left):
    """One tally on the rows that no passed check covered, with no last reply."""
    t = yield from s.claim("audit", left)
    if "commit" not in s.drop: s.commit(t); yield from s.round()
    s.reveal(t); yield from s.round()


def pump(gen, s):
    try:
        for _ in gen:
            if len(s.tr.g) <= s.r + 1: break
    except Stop: pass


def replay(g, ev, case):
    out, left = [], []
    if hasattr(case, "one"): return [(0, Box(name=("point",), ring=PT[case.one.fam], n=1, form=lambda get: (ev.wire(case.one).ravel()[:1], [], [])))], None      # one point of one wire
    for i, d in enumerate(case.runs):
        s = Prog(ev, d.O, g.N, d.label, d.tr, drop=g.drop); pump(signer(s, g.pub, d.req, d.it, g.key, d.omega), s); out += [(i, x) for x in s.all]; left += s.rows; last = s
    if case.audit:
        d = case.runs[0]; last = s = Prog(ev, d.O, g.N, (d.label, "audit"), case.audit, drop=g.drop); pump(auditor(s, left), s); out += [("audit", x) for x in s.all]
    return out, last


def strip(x):
    """A description with no reply, no message and no public part of a wire."""
    if isinstance(x, Box): return Box(**{a: strip(v) for a, v in vars(x).items() if a not in ("e", "reply", "M", "state")})
    return [strip(v) for v in x] if isinstance(x, list) else x


def delta(g, ev, case, pf, msgs=None, build=False, hashed=False, lie=None, bend=False):
    """The check value of an account, for each family. build: the prover on its points. hashed: form the coins."""
    groups, hats, own = [], {}, lambda W, n, *name: ev.draw(W, ("account", ev.j, pf.st) + name, n)
    const = lambda W, n, fn: ev.const(W, (n,) + W.tail, fn)
    def given(W, n, part, a):      # the test of form on the message of a prover
        if hashed and not formed(W, getattr(pf, part).get(a), n) and "form of accounts" not in g.drop: raise Stop("form")
    def get(aux):
        if aux.name not in hats:
            mask = own(aux.ring, aux.n, aux.name)
            if build: pf.d[aux.name] = aux.ring.sub(aux.val(), mask)
            given(aux.ring, aux.n, "d", aux.name)
            hats[aux.name] = aux.ring.add(mask, const(aux.ring, aux.n, lambda: pf.d[aux.name])); groups.extend(aux.rows(hats[aux.name]))
        return hats[aux.name]
    for i, x in replay(g, ev, case)[0]:
        if (i, x.name) in pf.sent:
            lin, prods, dots = x.form(get); groups.append(rows(x.ring.fam, x.ring.sub(lin, const(x.ring, x.n, lambda: msgs[i, x.name])), prods, 0, dots))
    if hashed: pf.h0 = H(pf.st, *[pf.d[a] for a in hats])
    out = {}
    for fam, ((X,), (Y,), Zs) in sorted(join(groups, ("account", pf.h0), 1).items()):
        W, h = W_OF[fam], H(pf.h0, fam); D = W.sub(W.zero(1), Zs[0])
        if len(X):
            plan = sizes(len(X) + 1); n = int(np.prod(plan)); X, Y = fill(W, np.concatenate([X, own(W, 1, "last")]), n), fill(W, Y, n)
            for i, b in enumerate(plan):
                mask = own(W, 2 * b - 2, "level", i)
                if build:
                    pf.d[fam, i] = W.sub(np.concatenate([W.dot(u, v) for u, v in zip(nodes(W, X, b), nodes(W, Y, b))]), mask)
                    if lie: pf.d[fam, i] = lie(W, i, len(plan), pf.d[fam, i])
                given(W, 2 * b - 2, "d", (fam, i))
                if hashed: h = H(h, pf.d[fam, i]); pf.coin[fam, i] = coin(W, h)
                z = pf.coin[fam, i]; X, Y, Zs = at_coin(W, X, b, z), at_coin(W, Y, b, z), next_claim(W, Zs, W.add(mask, const(W, 2 * b - 2, lambda: pf.d[fam, i])), b, z)
            theta = lambda x: values(W, 1, None, "t", h, b"" if "x in theta" in g.drop else x)
            if build: pf.x[fam] = W.mul(W.sub(Zs[0], W.mul(theta(X), X)), W.inv(W.sub(Y, theta(X)))) if bend else X      # bend: a cheater fits x to the coin that it expects
            given(W, 1, "x", fam)
            if hashed: pf.t[fam] = theta(pf.x[fam])
            D = W.add(W.sub(W.mul(Y, pf.x[fam]), Zs[0]), W.mul(pf.t[fam], W.sub(X, const(W, 1, lambda: pf.x[fam]))))
        out[fam] = D
    if hashed and (set(pf.d) != set(hats) | set(pf.coin) or set(pf.x) != set(pf.t)) and "form of accounts" not in g.drop: raise Stop("form")
    return out


def summary(g, case, j, msgs, pf, drop=()):
    """What a holder reads. Prover and coordinator each form it from their own bytes. drop: tests that a cheater leaves out."""
    q = Box(st=digest([strip(case), j, msgs]), sent=sorted(msgs, key=repr), d=pf.d, x=pf.x, coin={}, t={})
    was, g.drop = g.drop, g.drop + drop
    try: c = delta(g, Ev(g.keys, 0, j, pieces=False), case, q, msgs, hashed=True)
    finally: g.drop = was
    return sealed(Box(case=strip(case), j=j, sent=q.sent, st=q.st, h0=q.h0, coin=q.coin, x=q.x, t=q.t, c=c), g.drop)
def sealed(sm, drop=()):      # the digests, from all other fields
    vars(sm).pop("hash", None); vars(sm).pop("shape", None)
    rest = [sm.j, sm.sent, sm.st, sm.h0, sm.coin, sm.x, sm.t]
    sm.hash, sm.shape = digest(rest if "rows in the summary" in drop else sm), digest([sm.case] + rest)
    return sm
def through(W, pts, x):
    """The value at x of the polynomial through the points, given as {place: value}."""
    at = tuple(pts)
    return W.total(np.concatenate([W.sc(vec(W.fam, [lag(W.fam, x, a, at)]), v) for a, v in pts.items()]))


def account(g, j, case, msgs, how=None):
    """The prover. An honest one sends nothing unless its value is zero. how: the move of a cheater."""
    pf = Box(st=digest([strip(case), j, msgs]), sent=sorted(msgs, key=repr), d={}, x={}, coin={}, t={})
    lie = (lambda W, i, n, d: W.add(d, values(W, len(d), None, "lie", i)) if i == 0 else d) if how == "level" else None
    D0 = delta(g, Ev(g.keys, j, j, drop=g.drop), case, pf, msgs, True, True, lie, how == "theta")
    if how is None and any(x.any() for x in D0.values()): return None
    pf.sig = g.claim(j, b"summary", summary(g, case, j, msgs, pf).hash)
    return pf


def readable(g, sm):
    """Refusals of step 4: a wire in another ring or shape than its place reads, a public value outside its ring, a set O that R1' refuses, the label of veils, and caps."""
    label = lambda w: w.label is None or type(w.label) is tuple and (type(w.label[0]) is not tuple or w.label[0][0] != "veil" or "label veil" in g.drop)
    wire = lambda w, fam, *shape: label(w) and ((w.fam, w.shape) == (fam, shape) or "rings of wires" in g.drop)
    value_ = lambda ring, v, n: formed(ring, v, n) or "range of constants" in g.drop
    def part(S, x):
        n, J, b0, b1 = SLOTS[x]
        return wire(S.a, 3, J, n >> b0) and wire(S.b, 3, J, 2**b0) and wire(S.zeta, 3, J) and wire(S.lam, 0, J) and wire(S.A, 0, J, 34) and wire(S.B, 0, J, 32)
    def fact(a, v):
        if a in ("ct", "doubt"): return type(v) is bytes and len(v) == 48 if a == "ct" else len(v) <= 1536 and formed(P, v, len(v)) and not (v >= 1536).any()
        return type(v) is bool if a[0] == "test" else value_(N_, v, SLOTS[a[1]][1]) if a[0] == "v" else a[0] == "open" and value_(W_OF[a[2]], v, g.f + 1)
    facts = lambda tr: set(vars(tr)) == {"g", "fact"} and all(fact(a, v) for a, v in tr.fact.items())
    if not all(value_(W_OF[fam], v, 1) for fam, v in [*sm.c.items(), *sm.x.items(), *sm.t.items()] + [(a[0], v) for a, v in sm.coin.items()]): return False
    if hasattr(sm.case, "one"):      # its row lies in the ring of the wire
        w = sm.case.one
        return label(w) and ("caps" in g.drop or type(w.shape) is tuple and all(type(n) is int and n > 0 for n in w.shape) and prod(w.shape) <= 6144)
    if len(sm.case.runs) > 5 and "caps" not in g.drop: return False
    for d in sm.case.runs:
        it = d.it
        if not (holders(g, d.O) and len(d.O) > 2 * g.f and sm.j in d.O and facts(d.tr) and part(it.att.w, "w") and part(it.K.slots, "K") and part(it.att.F, "F")): return False
        if not (wire(it.att.w1, 0, 6144) and wire(it.att.y, 2, 2, 256) and wire(it.K.y, 2, 3, 256) and wire(it.gate.m, 2, 1536)): return False
    return not sm.case.audit or facts(sm.case.audit)


def answer(g, l, sm, sig):
    """A holder's value on a summary, or None. It forms the digests itself and keeps no state, and the table only saves time."""
    if "form of summaries" not in g.drop and (type(sm) is not Box or set(vars(sm)) - {"hash", "shape"} != {"case", "j", "sent", "st", "h0", "coin", "x", "t", "c"}): return None
    try: sm = sm if "own digest" in g.drop else sealed(copy.deepcopy(sm), g.drop)
    except (Stop, RecursionError): return None
    if "signature" not in g.drop and not g.holds(sm.j, sig, b"summary", sm.hash): return None
    k = (g.keys.kid, l, sm.shape, g.drop); ev = Ev(g.keys, l, sm.j, l, consts=False, drop=g.drop)
    try:
        if not readable(g, sm): return None
        if k not in g.memo:
            kept = g.keys.mem[l].get(getattr(sm.case, "named", None)) if "description" in g.drop else None      # a point from memory, whatever the summary describes
            g.memo[k] = delta(g, Ev(g.keys, l, sm.j, l), Box(one=kept.y), sm, {a: np.zeros(1, np.int64) for a in sm.sent}) if kept else delta(g, ev, sm.case, sm)
    except (AttributeError, LookupError, TypeError, ValueError): return None      # a field is missing or has another form
    if set(g.memo[k]) != set(sm.c): return None
    out = {}
    for fam, D in g.memo[k].items():
        W = W_OF[fam]; out[fam] = W.add(D, sm.c[fam])
        if "veil" not in g.drop: out[fam] = W.add(out[fam], ev.veil(W, ("veil", sm.st if "summary in the veil" in g.drop else sm.hash)))
    return out
def decode(got, f, need):
    """Values arrive in the order of got, each in all rings of the summary. Gives f + 1 of them as soon as 'need' values lie on their polynomial."""
    who = list(got)
    for n in range(need, len(who) + 1):
        for base in combinations(who[:n], f + 1):
            if sum(on(got, base, l) for l in who[:n]) >= need: return base
def at_point(got, base, x): return {fam: through(W_OF[fam], {a: got[a][fam] for a in base}, x) for fam in got[base[0]]}
def on(got, base, l): return l in base or all((v == got[l][fam]).all() for fam, v in at_point(got, base, l).items())
def bent(true, j, end, fit, l):
    """The value at l of the polynomial through the true values on 'fit' and the value 'end' at j."""
    return {fam: through(W_OF[fam], {j: W_OF[fam].add(W_OF[fam].zero(1), end(W_OF[fam]))} | {a: true[a][fam] for a in fit}, l) for fam in true[fit[0]]}
def pack(l, sm, v, drop=()): return H("value", sm, l, *([v[fam] for fam in sorted(v)] if "rings of values" in drop else [digest(v)]))
def judge(keys, f, j, sm, sig, signed, drop=()):
    """Names j on its signature and 2f + 1 signed values in the same rings that fit, with no zero at j. It reads public keys only."""
    def ok(l, s, m):
        try: keys[l].verify(s, m); return True
        except Exception: return False
    form = lambda v: "rings of values" in drop or type(v) is dict and all(type(fam) is int and fam in W_OF and formed(W_OF[fam], x, 1) for fam, x in v.items())
    good = {l: v for l, (v, s) in signed.items() if type(l) is int and l > 0 and form(v) and ok(l, s, b"value" + pack(l, sm, v, drop))}
    for rings in {frozenset(v) for v in good.values()} if type(j) is int and j > 0 and ok(j, sig, b"summary" + sm) else ():
        got = {l: v for l, v in good.items() if set(v) == rings}; base = decode(got, f, 2 * f + 1)
        if base is not None and any(v.any() for v in at_point(got, base, j).values()): return True
    return False


class Names(Group):
    drop, count, memo, real = (), 0, {}, None
    def claim(g, j, kind, m):
        """A signature under the key for claims: ML-DSA-87 if keys are given, else ideal."""
        return g.real[j].sign(kind + m) if g.real else H("claim", g.keys.kid, j, kind, m)
    def holds(g, j, sig, kind, m):
        if type(sig) is not bytes or not holders(g, (j,)) and "key of a holder" not in g.drop: return False
        if not g.real: return sig == g.claim(j, kind, m)
        try: g.real[j].public_key().verify(sig, kind + m); return True
        except Exception: return False
    def deal(g, ring, x):
        g.count += 1; label = ("out", g.count); mu = Ev(g.keys, 0, None).draw(ring, label, x.size).reshape(x.shape)
        w = Box(fam=ring.fam, label=label, shape=x.shape, e=ring.sub((x if ring is B else x % ring.mod).astype(ring.dtype), mu))
        return dict.fromkeys(g.all, w)
    def signature(g, o):
        try: return super().signature(o)
        except IndexError: return b""      # too many hints
    @property
    def key(g): return g.keys.mem[1]["key"]

    def drive(g, live, co, cheat, move, i, log):
        """Rounds through the coordinator, whose own program runs on constants. move may change or split replies."""
        out = {}
        while True:
            sent, mine = {}, {}
            for j in list(live):
                try: mine[j] = next(live[j][1])
                except (Stop, StopIteration) as end: out[j] = str(end); del live[j]
            try: places = next(co[1])
            except (Stop, StopIteration) as end: out[0] = str(end); break
            for j, xs in mine.items():
                do = cheat.get(j, lambda n, m: m); direct = lambda aux: aux.val()
                for x in xs:
                    if j not in x.senders: continue
                    if x.kind in ("commit", "reveal") and not hasattr(x.tally, "mine"): x.tally.mine = ({y.name: do(y.name, value(y.ring, y.form(direct))) for y in x.tally.parts}, do(("salt", x.tally.idx), g.rng.bytes(32)))
                    m = seal(x.tally, j, x.tally.mine, g.drop) if x.kind == "commit" else do(x.name, x.tally.mine if x.kind == "reveal" else value(x.ring, x.form(direct)))
                    if m is not None: sent[j, x.name] = copy.deepcopy(m)
            told, bad = {}, {(j, x.name) for x in places for j in x.senders if (j, x.name) in sent and not fair(x, sent[j, x.name], g.drop)}
            log.named |= {j for j, _ in bad}      # a malformed message names its sender
            if any(a[0] != "z" for _, a in bad):
                log.late |= {j for x in places for j in x.senders if (j, x.name) not in sent}; out[0] = "malformed"; return out
            for x in places:
                got = {j: x.ring.zero(x.n) if (j, x.name) in bad else sent[j, x.name] for j in x.senders if (j, x.name) in sent}      # after a malformed Release, Verify refuses
                if len(got) < len(x.senders):
                    if not move: log.late |= set(x.senders) - set(got); out[0] = "late"; return out
                    told[x.name] = got if x.kind == "reveal" else bytes(64) if x.kind == "commit" else np.zeros((x.n,) + ((len(x.S),) if x.S else x.ring.tail), x.ring.dtype); continue
                if x.kind == "commit": x.tally.h = got; told[x.name] = H("root", *[got[j] for j in x.senders]); continue
                if x.kind == "reveal":
                    told[x.name] = got
                    for j, m in got.items():
                        if "commit" not in g.drop and seal(x.tally, j, m, g.drop) != x.tally.h[j]: log.named.add(j)
                        log.msgs[j] |= {(i, a): m[0][a] for a in (m[0] if "parts of a reveal" in g.drop else [y.name for y in x.tally.parts])}
                    log.sums[x.tally.idx] = not any(y.ring.total(np.concatenate([m[0][y.name] for m in got.values()])).any() for y in x.tally.parts)
                    continue
                for j, m in got.items():
                    if (j, x.name) not in bad: log.msgs[j][i, x.name] = m
                mix = lambda t: [scale(x.ring, vec(x.ring.fam, [1 if x.kind == "sum" else lag(x.ring.fam, slot(x.ring.fam, t), j, x.senders)]), m) for j, m in got.items()]
                add = lambda v: v[0] if len(v) == 1 else x.ring.add(v[0], add(v[1:]))
                told[x.name] = np.stack([add(mix(t)) for t in x.S], 1) if x.kind == "poly" else add(mix(0))
            log.true |= told; log.sent |= sent
            if any(x.name[0] == "z" or x.name == ("list", "audit") for x in places): co[0].tr.reply |= told; out[0] = "end"; break
            split = (move(told, sent, places) if move else None) or {}
            if split == "stop": out[0] = "stop"; break
            for j in [j for j in live if split.get(j) == "cut"]: del live[j]
            for j, (s, _) in list(live.items()) + [(0, co)]:
                e, now = told | split.get(j, {}), mine.get(j, places)
                if j and not all(x.name in e and plain(x, e[x.name], g.drop) for x in now): out[j] = "form"; del live[j]; continue
                s.tr.reply |= copy.deepcopy(e if "one root" in g.drop else {x.name: e[x.name] for x in now})      # only the replies to this round
                s.tr.g.append(H("chain", s.r + 1, s.tr.g[-1], *[e[x.name] for x in now if x.kind in ("poly", "sum", "bare")]))
        return out

    def run(g, att, gate, msg, O=None, cheat={}, move=None, omega=55, mem={}, approve=None):
        O = O or g.all; log = Box(late=set(), named=set(), msgs={j: {} for j in O}, sums={}, true={}, sent={}, case={}, prog={}); live = {}; req = Box(M=msg)
        if not holders(g, O) and "distinct parties" not in g.drop:      # each party refuses
            log.out, log.end, log.O = {0: "refused"}, "refused", O; return log
        g0 = H("run", g.keys.kid, O, att, gate, msg)
        def begin(j, m, ev, state):
            d = Box(O=O, label=att, req=req, it=Box(att=m[att], K=m[m[att].K], gate=m[gate]), tr=Box(g=[g0], fact={}, reply={}), omega=omega)
            s = log.prog[j] = Prog(ev, O, g.N, att, d.tr, state, g.drop); log.case[j] = Box(runs=[d], audit=None)
            return s, signer(s, g.pub, req, d.it, g.key, omega)
        kinds = lambda m: hasattr(m.get(att), "K") and hasattr(m.get(gate), "m") or "kinds of names" in g.drop      # a held attempt and a held gate
        for j in O:
            m = mem.get(j, g.keys.mem[j])
            if not kinds(m) or m[att].state != "ready" or m[gate].state != "free" or approve is not None and j not in approve or 2 * len(O) - g.N <= g.f and "two sets" not in g.drop: continue
            m[att].state, m[gate].state = "running", "locked"
            live[j] = begin(j, m, Ev(g.keys, j, j, drop=g.drop), dict(att=m[att], K=m[m[att].K], gate=m[gate]))
        if not live and not kinds(g.keys.mem[O[0]]):
            log.out, log.end, log.O = {0: "refused"}, "refused", O; return log
        began = dict(live); co = begin(0, g.keys.mem[O[0]], Ev(g.keys, 0, O[0], pieces=False), None)
        log.out = g.drive(live, co, cheat, move, 0, log)
        for j, (s, _) in began.items():      # to close: the wires stay for an audit or an account only
            st = s.live; st["att"].state = "closed"; st["gate"].state = "free" if st["gate"].state == "locked" else st["gate"].state; st["K"].state = "free" if st["K"].state == "bound" else st["K"].state
        log.end, log.O = log.out[0], O
        if log.end == "end":
            tr = co[0].tr; w1 = word((tr.reply["top",][:, :, None] >> np.arange(5) & 1).ravel()[:6144].reshape(4, -1)).reshape(6, 256)
            log.o = Box(z=centre(np.concatenate([tr.reply["z", i] for i in range(len(O))]).reshape(5, 256)), ct=tr.fact["ct"], c=sample_in_ball(tr.fact["ct"]), w1=w1)
        return log

    def audit(g, logs, cheat={}):
        """One tally on the open rows of refused attempts of one online set."""
        O = logs[0].O; log = Box(late=set(), named=set(), msgs={j: {} for j in O}, sums={}, true={}, sent={}, case={}, O=O); progs = {}
        for j in (0,) + O:
            if any(j not in x.prog for x in logs): continue      # it did not run one of them
            runs = [x.case[j].runs[0] for x in logs]; tr = Box(g=[H("audit", *[d.tr.g[-1] for d in runs[:1 if "all runs in the audit" in g.drop else None]])], fact={}, reply={}); log.case[j] = Box(runs=runs, audit=tr)
            s = Prog(logs[0].prog[j].ev, O, g.N, (runs[0].label, "audit"), tr, drop=g.drop); progs[j] = (s, auditor(s, [r for x in logs for r in x.prog[j].rows]))
            for i, x in enumerate(logs):
                if j: log.msgs[j] |= {(i, a[1]): v for a, v in x.msgs[j].items()}
            same = all(d.O == O for d in runs) or "O of an audit" in g.drop      # the O of the party's own description, and not that of the coordinator's record
            listed = len({d.label for d in runs}) == len(runs) <= 5 and same and all(x.out.get(j) in ("mark w", "mark KF", "range", "count", "count at Band") for x in logs)
            if j and (any(x.prog[j].live["att"].state != "closed" for x in logs) or not listed and "lists of audits" not in g.drop):      # one audit for an attempt
                del progs[j]
                if "marks on a refusal" not in g.drop: continue
            for x in logs if j and "one audit" not in g.drop else (): x.prog[j].live["att"].state = "audited"
        co = progs.pop(0); g.drive(progs, co, cheat, None, "audit", log)
        return log

    def dispute(g, log, how={}, frame=(), agree=(), only=None, need=None):
        """Each sender gives an account, and all holders answer. agree: cheaters that back false accounts. frame: cheaters that bend honest ones. Cheaters answer first."""
        named, late, seen = set(log.named), set(log.late), {}
        for j in log.O:
            msgs = {a: v for a, v in log.msgs[j].items() if not only or only(a[1])}
            if not msgs: continue
            move = how.get(j); pf = None if move == "silent" else account(g, j, log.case[j], msgs, move)
            if move == "torn": pf.d = {a: v[:-1] for a, v in pf.d.items()}
            if move in ("more", "twice"):
                pf.x = pf.x | ({1: F.zero(1)} if move == "more" else {0: np.concatenate([pf.x[0]] * 2)}); pf.sig = g.claim(j, b"summary", summary(g, log.case[0], j, msgs, pf, ("form of accounts",)).hash)
            if move in ("no d", "no sig"): vars(pf).pop(move[3:])
            if pf and [type(vars(pf).get(a)) for a in ("d", "x", "sig")] != [dict, dict, bytes] and "form of accounts" not in g.drop: named.add(j); continue
            try: sm = pf and summary(g, log.case[0], j, msgs, pf)
            except Stop: named.add(j); continue      # a malformed account
            if pf is None or not g.holds(j, pf.sig, b"summary", sm.hash): late.add(j); continue
            true = {l: answer(g, l, sm, pf.sig) for l in g.all}; bad = (set(agree) if move == "fit" else set()) | {j} if move else set(frame) - {j}
            fit = tuple(l for l in g.all if l != j and l not in bad and l not in frame)[:g.f]; end = (lambda W: W.zero(1)) if move else (lambda W: values(W, 1, None, "frame"))
            got = {l: bent(true, j, end, fit, l) for l in sorted(bad)} | {l: true[l] for l in fit}; got |= {l: v for l, v in true.items() if l not in got}
            if move == "short": del got[j][3]      # the prover answers first, with a ring left out
            if move == "listed": got[j] = list(got[j])
            late |= {l for l, v in got.items() if v is None}; got = {l: v for l, v in got.items() if v is not None}
            short = {l for l, v in got.items() if type(v) is not dict or set(v) != set(sm.c) or not all(formed(W_OF[fam], x, 1) for fam, x in v.items())} if "rings of answers" not in g.drop else set()
            named |= short; got = {l: v for l, v in got.items() if l not in short}
            base = decode(got, g.f, need or 2 * g.f + 1); seen[j] = Box(sm=sm, sig=pf.sig, got=got, zero=not any(v.any() for v in at_point(got, base, j).values()))
            if not seen[j].zero: named.add(j)
            named |= {l for l in got if not on(got, base, l)}
        return named, late, seen

    def again(g, log, named):
        """After a release that fails, other parties send their points of z."""
        use = tuple(j for j in log.O if j not in named)[:g.f + 1]
        log.o.z = centre(sum(lag(2, 0, j, use) * log.prog[j].log["z"] % Q for j in use).reshape(5, 256))
