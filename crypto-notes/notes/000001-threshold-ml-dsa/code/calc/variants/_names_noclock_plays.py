"""Moves that the toy and the plays on Yedoma with no clock share. Holder 1 is corrupt beside the coordinator, unless said. Plays read true values to pick attempts and to judge what has shown."""
from _names_noclock_inputs import *

def solve(A, b, m):
    """One solution of A x = b modulo a prime, and the rank."""
    M, r, at = np.concatenate([A, b[:, None]], 1) % m, 0, []
    for c in range(A.shape[1]):
        i = np.nonzero(M[r:, c])[0]
        if not len(i): continue
        M[[r, r + i[0]]] = M[[r + i[0], r]]; M[r] = M[r] * pow(int(M[r, c]), -1, m) % m; v = M[:, c].copy(); v[r] = 0; M = (M - v[:, None] * M[r]) % m; at.append(c); r += 1
        if r == len(M): break
    x = np.zeros(A.shape[1], np.int64); x[at] = M[:r, -1]; return x, r
def bump(m, by=1):
    m = m.copy(); i = (0,) * m.ndim; m[i] = m[i] ^ m.dtype.type(1) if m.dtype != np.int64 else (m[i] + by) % p if m[i] < p else m[i] - by
    return m
def lie(*name): return lambda x, m, *a: bump(m, 300) if x[:len(name)] == name else m
def points(kind): return lambda x, m, *a: m | dict(points={W: bump(v) for W, v in m["points"].items()}) if x == (kind,) and m else m
def tags(kind):
    spoil = lambda t: {v: b"" if v % 2 else u for v, u in t.items()}
    return lambda x, m, *a: (spoil(m) if kind == "echo" else m | dict(tags=spoil(m["tags"]))) if x == (kind,) and m else m
def both_(a, b): return lambda x, m, *r: a(x, b(x, m, *r), *r)
FOLD = lambda x, m, *a: False if x == ("passed",) else m      # a false report forces the folds
fitted = lambda x, m, *a: m + 1 if x == "V" else a[0] % Q if x == "e" else m      # false bits under the note of the true number, so that only the link fails
next_number = lambda x, m, *a: m + 1 if x == "V" else m      # the bits of another number under their own note, so that only the tie modulo q fails
def low_of(w, a, m):
    """The low part u, c t0 and w1 of the stock pass."""
    t, r = w.true(a), w.stock(a, m); x = ((Q - 1) // 2 - 16 * w.g.mv(t.y).ravel() - t.w1) % Q
    return (x * pow(16, -1, Q) + times(r.c, w.g.s2, Q).ravel()) % Q, centre(times(r.c, w.g.pub.t0, Q).ravel()), t.w1
def gate_of(w, x): return w.g.part("gate", w.reg[x])
def banded(w, why="sign"):
    """Attempts on which the first gate of the next batch leaves the count undecided."""
    def want(a, m):
        if w.stock(a, m).why != why or w.stock(a, m, 55).why != "sign": return False
        u, e, w1 = low_of(w, a, m); R = (w.f + 1) * 1023; V = u + w.g.part("gate", w.next["gate"] - 2); lo, hi = hints(np.maximum(V - R, 197), e, w1), hints(np.minimum(V, G - 197), e, w1)
        return (lo & hi).sum() <= w.p["omega"] < (lo | hi).sum()
    return want
def clear(w, c, *drop, tgt=None):
    """The programs under a check, on true values."""
    ev = NEv(w.keys, 0, tgt, drop=Drop(w.net, *drop)); return replay(ev, c.d, ev.drop)
def sums(w, rid):
    c = w.h[0].ch[rid]; s = pump(lines(s := NP(NEv(w.keys, 0), c.d.k, rid, c.d.tr, Drop(w.net)), c.d), s); return sum(b.astype(np.int64) << i for i, b in enumerate(s.T)) % Q
def parts(w, k=1, n=1, **more):
    """Pairs of new parts K and F."""
    a = w.ideal(w.request(parts=[("K", 0)] * n + [("F", 0)] * n, k=k, **more)); return list(zip(a[:n], a[n:]))
def carried(w, a, k=1): return w.g.part("K", w.reg[a]).y.ravel()[:5 * k] % Q
def small(net, k, cheat={}, how="plain", N=4, rate=0.3, seed=0, silent=(), **profile):
    """A small batch under the honest coordinator. Gives whether it passed, whether its sums are true, and the coordinator."""
    w = World(net, N, N // 3, tuple(cheat), **profile); g = Co(w, 1, rate, seed, silent, cheat, dict.fromkeys(cheat, how)); at = parts(w, k)
    g.held = set(g.all[::-1][:N - w.f - 1]) - set(cheat) - set(silent) if cheat or silent else set(); rid, ok = g.small(k, at)
    return ok, (sums(w, rid) == carried(w, at[0][0], k)).all(), g


class Lead:
    """A corrupt coordinator on one chain. who lists the processes that it drives, and the first of them shows it the places."""
    def __init__(r, w, name, who, co=1, kid=None): r.w, r.name, r.who, r.co, r.kid, r.log, r.out = w, name, list(who), co, kid, [], {}
    def say(me, j, op, /, **q): return me.w.say(j, op, me.co, me.kid, **q)
    def tell(me, op, who=None, /, **q): return {me.w.h[j].j: me.say(j, op, **q) for j in who or me.who if j}
    @property
    def c(r): return r.w.h[r.who[0]].ch[r.name]
    def step(r, send=True, change=None, to=None, by=None, **more):
        """One round in the plain form. With send False nobody is asked. change makes up the reply, and more goes into it."""
        c = r.c; n, lst = c.p.r + 1, more.get("lst"); now = [c.p.ask(lst)] if lst else c.now
        got = {j: m for j, m in r.tell("ask", by, chain=r.name, r=n, kk=1, **(dict(lst=lst) if lst else {})).items() if m} if send else {}
        e = {x.name: np.stack([mix(x.ring, {j: m[x.name, t] for j, m in got.items()}, slot(x.ring.fam, t)) for t in range(x.k)], 1) if len(got) > 2 * r.w.f else np.zeros((x.n, x.k) + x.ring.tail, x.ring.dtype) for x in now}
        r.true, r.got = e, got; e = change(e) if change else e; r.log.append(e); r.out = {j: r.say(j, "reply", chain=r.name, r=n, values=e, **more) for j in to or r.who}; return e
    def go(r, n=99, **k):
        while n and not r.c.done: r.step(**k); n -= 1
        return r
def run(w, atts, gates, m, who=None, approve=None, co=1, kid=None, **more):
    """Starts a run, and drives the shadow and the processes that have started."""
    for j in w.good if approve is None else approve: w.h[j].approve(kid=kid or w.kid, message=m)
    got = {j: w.say(j, "run", co, kid, M=m, attempts=tuple(atts), gates=tuple(gates), **more) for j in (0,) + tuple(w.all if who is None else who)}
    r = Lead(w, got[0]["run"], [j for j in got if got[j]], co, kid); r.m = m; return r
def toward(j, got): return {l: (m["points"], m["tags"].get(j)) for l, m in got.items() if m and l != j}
def by_all_(r, n, base=None, to=None, by=None, change=lambda got: got):
    """A check by all. Gives the values, and whether an honest holder has passed."""
    base = base or ("run", r.name, 0); r.say(0, "check", base=base, n=n, kind="all"); got = change(r.tell("check", by, base=base, n=n, kind="all"))
    out = {j: r.say(j, "tagged", check=(base, n), kind="all", got=toward(r.w.h[j].j, got)) for j in to or r.who if j}
    for j in (0,) + r.w.bad:
        if (base, n) in r.w.h[j].ch: r.w.h[j].good(r.w.h[j].ch[base, n])
    return got, any(out[j] for j in out if j in r.w.good)
def folded(r, n, base=None, upto=0, who=None):
    """A check by folds, but its last 'upto' levels."""
    base = base or ("run", r.name, 0); C = Lead(r.w, (base, n), who or r.who, r.co, r.kid); C.first = {j: C.say(j, "check", base=base, n=n, kind="folds") for j in C.who}; C.who = [j for j in C.who if C.first[j] is not None]
    return C.go(max(max(len(x.plan) for a, x in C.c.p.log.items() if a[0] == "plan") - upto, 0))
def echoes(C, out=None): return {C.w.h[j].j: m["echo"] for j, m in (out or C.out).items() if j and m and "echo" in m}
def ends_(C, e=None, to=None): e = echoes(C) if e is None else e; return {C.w.h[j].j: C.say(j, "tagged", check=C.name, kind="echo", got={l: t.get(C.w.h[j].j) for l, t in e.items()}) for j in to or C.who if j}
def passes(C, got, to=None):
    out = {j: C.say(j, "tagged", check=C.name, kind="ends", got=toward(C.w.h[j].j, got)) for j in to or C.who if j}
    for j in (0,) + C.w.bad: C.w.h[j].good(C.w.h[j].ch[C.name])
    return any(out[j] for j in out if j in C.w.good)
def bare(r, op, i=0, **q):
    """The value that bare points give, or None."""
    got = {j: v for j, v in r.tell(op, run=r.name, i=i, **q).items() if v is not None}
    return mix(P, got, slot(2, r.c.d.atts[i].slot)) if len(got) > r.w.f else None
def accept(r, what, V, i=0, change=lambda got: got):
    got = change(r.tell("opened", run=r.name, i=i, what=what, values=V)); h = next(m["h"] for m in got.values() if m)
    return {j: r.say(j, "tested", run=r.name, i=i, h=h, got=toward(r.w.h[j].j, got)) for j in r.who if j}
def finish(r, i=0):
    """Low, Band if the count asks for it, and Release. Gives z, or None."""
    r.V = bare(r, "opening", i, what="low")
    if r.V is None: return None
    if any(m and m["end"] == "band" for j, m in accept(r, "low", r.V, i).items() if j in r.w.good): accept(r, "band", bare(r, "opening", i, what="band"), i)
    z = bare(r, "sign", i); return z if z is None else centre(z.reshape(5, 256))
def signs(w, atts, gates, m, i=0, n=1, **k):
    """A whole run on true replies. Gives the run and z."""
    r = run(w, atts, gates, m, **k)
    if len(r.who) < 2 * w.f + 2: return r, None
    r.go()
    if i in r.c.closed: return r, None
    if len(r.who) <= w.N or not by_all_(r, n, ("run", r.name, i))[1]: C = folded(r, n + 1, ("run", r.name, i)); passes(C, ends_(C))
    return r, finish(r, i)
def verifies(w, r, z, m, i=0, g=None): h, g = z is not None and r.c.p.head[i], g or w.g; return h and g.verify(g.signature(Box(z=z, ct=h.ct, c=h.c, w1=h.w1.reshape(6, 256))), m)
def divided(v, e):
    """Polynomials v over a polynomial e, modulo X^256 + 1 and q. None if e is no unit."""
    t = ntt(e); return intt(ntt(v) * np.array([pow(int(x), -1, Q) for x in t]) % Q) if t.all() else None
def gives_s1(w, r, z, s, y, rows=slice(0, 3)):
    """Two releases on one part of a nonce: their difference over the difference of the challenges is s1 there."""
    if z is None or y is None: return False
    x = divided((y - z)[rows], s.c.p.head[0].c - r.c.p.head[0].c); return x is not None and (x == w.g.s1[rows] % Q).all()
refused = lambda z: z is not None and abs(z).max() >= G1 - BETA
def w1_of(pts, k=1):
    """The bits that points of Top give. pts holds for each slot the points of its senders."""
    return word((np.stack([mix(B, x, slot(0, t)) for t, x in enumerate(pts)], 1)[:, :, None] >> np.arange(5) & 1).ravel()[:6144].reshape(4, -1))
def opened_batch(w, attempts=(), k=1, who=None, **more):
    """Starts a small batch under a corrupt coordinator."""
    rid, on = w.start(w.request(attempts=attempts, gates=(0,), k=k, small=True, **more), who); return Lead(w, rid, [0] + on)
def dealt_(r, L, change=lambda ls: ls, **k):
    """Asks the dealers of L and gives their messages as the reply."""
    ls = change({j: m for j, m in r.tell("deal", [j for j in r.who if j in L], chain=r.name, lst=L).items()}); n = r.c.p.r + 1
    if any(ls.get(j) is None for j in L): return None
    r.out = {j: r.say(j, "reply", chain=r.name, r=n, values=tuple(ls[a] for a in L), lst=L) for j in k.get("to") or r.who}; return ls
def needs(play):
    """A play fails if the holders refuse a step that it builds on."""
    def go(net):
        try: return play(net)
        except (TypeError, KeyError, StopIteration, Stop):
            if not net.refused: raise
    go.play = play; return go
def main(table, idle=(), honest=()):
    import sys
    done = []
    def check(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
    controls(check, table, idle, honest); print(f"{sum(done)} of {len(done)} checks hold"); sys.exit(not all(done))
