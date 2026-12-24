"""Moves of a lying coordinator with corrupt parties, for carried_inputs.py. Each play gives True if the move worked."""
import copy

from _carried_drive import *

FORCE = {3: "deep", 4: True}


def start(net, T=2, N=3, S=None, corrupt=None, batch=True, lie=None, key="stock", **more):
    if getattr(net, "two", False):      # two honest signers beside one cheater
        T, N, corrupt = 3, 5, (2,)
    S = S or tuple(range(1, T + 1))
    ps, kid = born(net, N, T, S[1:] if corrupt is None else corrupt, key)
    for j, p in ps.items():
        if p.corrupt:
            p.lie.update(lie or {})
    r = Session(net, ps, kid, S, **more)
    r.all = ps
    if batch and r.batch() is None:
        r.name = None
    return r


def falsely(r, tries=40, **kw): return r.name is not None and bool(r.until(r.false, tries, **kw))
def divide(x, c): return intt(ntt(x) * np.array([[pow(int(v), Q - 2, Q) for v in c]]) % Q)
def share(r, part): return r.net.recs[r.good[0]]["share"][part]
def lam(r): return r.view()["lam"][r.good[0]]
def got(out, k, r): return out.at >= k and isinstance(out.parts[k][r.good[0]], np.ndarray)


def solve(A, b):
    """x with A x = b, from the first L rows, in all slots of the transform at once."""
    M = np.concatenate([A[:L], ntt(b)[:L, None]], 1)
    for i in range(L):
        M[i] = M[i] * np.array([inv(x) for x in M[i, i]]) % Q
        M = np.stack([a if k == i else (a - a[i] * M[i]) % Q for k, a in enumerate(M)])
    return intt(M[:, L])


def opened(r, k, value, chat):
    """value is chat times the part of the honest share that step k reads, under its public factor. A division gives this part, and the public image gives the other one. The judge compares the whole share."""
    if not chat.all():
        return False
    A, image, part = r.net.key.A, r.net.images[r.good[0]], divide(value % Q * inv((-16 if k == 2 else 8) * lam(r)) % Q, chat)
    found = (solve(A, image - part), part) if k == 2 else (part, (image - apply(A, part)) % Q)
    return bool((np.concatenate(found) == share(r, slice(None))).all())


def two(r, a, b, k):
    """Two answers of the honest signer on one value under two challenges give its share."""
    return got(a, k, r) and got(b, k, r) and opened(r, k, a.parts[k][r.good[0]] - b.parts[k][r.good[0]], (a.chat - b.chat) % Q)


def beside_piece(r, out, piece):
    """The answer at step 3 beside the piece of its nonce gives the share."""
    return got(out, 3, r) and opened(r, 3, out.parts[3][r.good[0]] - piece, out.chat)


def run(r, att, until, msg=b"m", **kw):
    r.approve(msg)
    out = r.attempt(att=att, until=until, msg=msg, force=FORCE, **kw)
    out.chat = r.state(att).get("chat")
    return out


def shows(r, out, known, k, within):
    """The answer at step k beside a value that the adversary knows to within some steps gives c times the share that closely."""
    if not got(out, k, r):
        return False
    part, f = (slice(L, None), -16) if k == 2 else (slice(L), 8)
    return bool(np.abs(centre(out.parts[k][r.good[0]] - known - f * lam(r) * times(out.chat, share(r, part)))).max() <= within)


# Moves on attempts, approvals and hints
def sets(net, how):
    S, more = dict(short=((1, 2), {}), repeat=((1, 2, 2), {}), points=((1, 2, 3), dict(points={1: 1, 2: 4, 3: 5})))[how]
    return falsely(start(net, 3, 5, S, **more), 60)


def margins(net, how): return falsely(start(net, **dict(row=dict(row=dict(beta=-150)), form=dict(form="programmed", lie=dict(m=40000)))[how]), 80)


def hinted(net, how):
    """The coordinator goes on only where more than 55 hints may arise, and closes all other attempts."""
    r = start(net, **(dict(t0=np.zeros((K, 256), np.int64)) if how == "t0" else {}))
    P, t0 = r.view()["P"], power2round(net.key.t)[1]
    for _ in range(60):
        if r.batch(new=int(not r.frees()), na=20, carry=r.frees()) is None:
            return False
        r.forget()
        while r.atts:
            r.approve()
            out = r.attempt(until=2)
            if out.at == 2 and got(out, 2, r):
                a, total = r.state(out.att), sum(out.parts[2].values()) % Q
                if P.lo2 <= total.min() and total.max() < P.hi2 and hints(P, total, a["w1"], centre(times(a["chat"], t0))) > OMEGA and r.false(r.attempt(cont=out)):
                    return True
            r.each(lambda j, p: p.close(ses=r.name, att=out.att))
    return False


def restored(net):
    r = start(net)
    p = r.ps[r.good[0]]
    p.disk = copy.deepcopy((p.ses, p.ctxs))
    a = run(r, (1, 0), 2)
    p.restart()
    for q in r.ps.values():
        if q.corrupt:
            q.ses[r.name]["atts"][1, 0]["stage"] = 0
    return r.name in p.ses and two(r, a, run(r, (1, 0), 2, b"other"), 2)


def approval(net, how):
    r = start(net)
    kid, S, ctx = dict(none=(0, 0, 0), kid=(b"x", r.S, b""), set=(r.kid, (1, 3), b""), context=(r.kid, r.S, b"c"), mu=(r.kid, r.S, b""), c=(r.kid, r.S, b""), again=(r.kid, r.S, b""))[how]
    for p in r.ps.values():
        p.approved += [(r.kid, r.S, b"", b"m")] * 99 if p.corrupt else [(kid, S, ctx, b"m")] if kid else []
    goal = b"evil" if how in ("mu", "c") else b"m"
    mu = mu_of(net.key.pk, b"", goal)
    hook = lambda k, j, out: dict(ct=challenge(mu, (r.state(out.att)["hat"] - out.sums[2]) % 16)) if k == 2 and how == "c" else {}
    win = lambda out: out.released and verifies(net.key.pk, r.signature(out, msg=goal), b"", goal)
    if how == "again":      # two attempts take the one approval, and both go on
        r.batch(new=40, na=40)
        outs = [r.attempt(att=(2, a), until=4) for a in range(40)]
        return sum(win(r.attempt(cont=o)) for o in outs if o.at == 4 and o.parts[4][r.good[0]] is True) > 1
    return bool(r.until(win, 60, again=False, hook=hook, **(dict(mu=mu) if how == "mu" else {})))


def digits(net):
    """Each batch tests one digit of the verifier. Then false sums carry true tags."""
    r = start(net)
    h, c, D = r.good[0], r.S[1], {}
    for places, part in ((22, 0), (23, 1)):
        for p in range(places):
            for d in range(1, DIG):
                r.ps[c].lie.update({"cols": lambda x: x + (x.shape[-2] == places and x.shape[-1] == COMBOS) * (np.arange(x.shape[-2]) == p)[:, None], "batch tags": lambda t, j: [(x - (i == part) * d * (np.arange(len(x)) == p)[:, None]) % Q for i, x in enumerate(t)]})
                if r.batch(new=1, na=1) is not None:
                    break
                if r.view()["dead"]:
                    return False
            else:
                d = 0
            D[places, p] = d
    r.ps[c].lie.clear()
    return forged(r, {m: np.array([D[m, p] for p in range(m)]) for m in (22, 23)})


def forged(r, D):
    c, P = r.ps[r.S[1]], r.view()["P"]

    def mend(t, j, a):
        true = [sum(r.now.parts[k].values()) for k in (2, 3)]
        e2, e = (a["sums"][1] - true[0]) % Q, (a["sums"][2] - true[1]) % Q
        return (t[0] + D[22][:, None] * code(comb(a["w"][2], e))) % Q, (t[1] + D[23][:, None] * code(comb(a["w"][1], e2))) % Q
    c.lie["tags"] = mend
    return falsely(r, force=FORCE, hook=lambda k, j, out: setattr(r, "now", out) or {})


# Moves on tags, key steps and carried values
DELTA = np.zeros((L + K, 256), np.int64)
DELTA[L:, :] = 3000


def false_share(net, how):
    """The cheater tags another share at the set-up, and tries to pass the key step with it."""
    r = start(net, batch=False, lie=dict(share=DELTA))
    c = r.ps[r.S[1]]
    if how == "later":
        return r.batch(stop="turn") is not None and r.batch() is not None and falsely(r)
    if how == "untied":      # the matrix holds the true share
        ses = c.ses[r.name]
        ses["share"], keep = ses["rec"]["share"], ses["share"]
        done = r.batch()
        ses["share"] = keep
        return done is not None and falsely(r)
    fit = lambda coin, b: -dot(weights(coin, (r.S[1], "chi"), 2816), DELTA.ravel())
    if how == "claim":
        c.batch_show = lambda name, f=c.batch_show: c.lie.update(y=fit(c.ctxs[name]["coins"]["tie"]["value"], name)) or f(name=name)
    early = (lambda coin, b: c.lie.update(nu=-fit(coin, b))) if how == "early" else None
    return r.batch(early=early) is not None and falsely(r)


def late_share(net):
    """The cheater holds back its tags on the share until coin 2 shows, and tags a false share in the kernel of the weights."""
    r = start(net, batch=False, late=lambda p, name: p.ses[name].update(share=p.ses[name]["rec"]["share"]))
    c = r.ps[r.S[1]]
    ses, show = c.ses[r.name], c.batch_show

    def late(name):
        b = c.ctxs[name]
        if b["number"] == 1:
            w, d = c.omega(b, c.name, c.values(b, b["v"]))[1][:, -256:], np.full(256, 3000)
            d[-COMBOS:] = null(np.concatenate([(w[:, :-COMBOS] * 3000 % Q).sum(1, keepdims=True) % Q, w[:, -COMBOS:]], 1))[1:]
            c.false = ses["share"] + np.concatenate([np.zeros((L, 256), np.int64), np.tile(d, (K, 1))])
            ses["Ms"] = c.tags(ses, "s1", ses["share"][:L]), c.tags(ses, "s2", c.false[L:])
        return show(name=name)
    c.batch_show = late
    if r.batch() is None:
        return False
    ses["share"] = c.false % Q
    return falsely(r)


def beside(play):
    def run(net):
        net.two = True
        return play(net)
    return run


def sums_on_share(net, how):
    """Two or three key steps give a sum on the honest share with no pad."""
    ps, kid = born(net, 5, 3, (2, 3))
    eqs = []
    for _ in range(2):
        r = Session(net, ps, kid, (1, 2, 3))
        if how == "tau":
            [ps[j].lie.update(delta=1) for j in (2, 3)]
        b = r.batch(new=1, na=1, stop="pass", named=np.array([1, 0]) if how == "weights" else None)
        if b is None or not r.fine(r.shown):
            return False
        c, link = ps[2].ctxs[b], lambda j, what: net.links.get((r.name, ps[1].lk, ps[j].lk, repr(plain((what, b)))))
        chi, y, nu = ps[2].chi(c, 1), r.shown[1]["y"], 0
        if how == "weights":
            nu = link(2, "corr")[1]
        if how == "pad":
            (w, x), (w2, x2) = ((pair(b, 1, j, link(j, "corr")[0]), link(j, "corr")[1]) for j in (2, 3))
            nu = (x * w2[1] - x2 * w[1]) % Q * inv(w[0] * w2[1] - w2[0] * w[1]) % Q
        if how == "tau":
            tau, rec = (link(2, "echo") or [0, 0, b""])[2], net.recs[2]
            nu = 0 if isinstance(tau, bytes) else (tau - dot(np.append(chi, 1), rec["keys"][1]) - rec["delta"] * y + c["E"][1]) % Q
        eqs.append((chi, (y - nu) % Q))
    return dot(eqs[0][0] - eqs[1][0], net.recs[1]["share"].ravel()) == (eqs[0][1] - eqs[1][1]) % Q


def tested_bits(net):
    """A false share beside false corrections on 20 transfers. The check refuses these unless the 20 bits are zero. With no check the last hash refuses the share, whatever the bits are."""
    err = np.zeros((BITS, 2), np.int64)
    err[:20, 0] = 1
    return falsely(start(net, lie=dict(share=DELTA, corr=err)))


def made(net, how):
    lie = dict(index=dict(index=1 << 16), m=dict(m=40000), m2=dict(m2=3000), point=dict(point=16 * 3000))[how] if how != "top" else {}
    r = start(net, batch=False, lie=lie)
    return r.batch(move=how == "top") is not None and falsely(r, more=dict(move=how == "top"))


def moved(net, how):
    """The cheater carries another Y into a later batch."""
    r = start(net)
    c = r.ps[r.S[1]]
    one = np.zeros((L, 256), np.int64)
    one[0, 0] = 1
    for x in r.frees():
        n = c.ses[r.name]["nonces"][x]
        if how == "dither":      # another dither under the same xi
            n["step"] = step = np.where(n["u"] < 7, one, -one)
            n["u"], n["Y"] = n["u"] + step, (n["Y"] + 2 * G * step) % Q
    if how != "dither":
        c.lie["Y"] = 5 * one
    if how == "combos":
        c.lie["combos"] = lambda x: true(x)
        def true(x):
            b = list(c.ctxs)[-1]
            v = dict(c.ctxs[b]["v"], oldY={k: (y - 5 * one) % Q for k, y in c.ctxs[b]["v"]["oldY"].items()})
            return c.shown(c.ctxs[b], c.name, v)
    r.atts = []
    return r.batch(new=0, na=12, carry=r.frees()) is not None and falsely(r, 12, more=dict(new=0))


def columns(net):
    """Tags on another value than the matrix holds, then a false share of psi' under these tags."""
    r = start(net, batch=False)
    c, err = r.ps[r.S[1]], np.full((K, 256), 48000)
    tags = c.tags
    c.tags = lambda ses, label, x, lie=None: tags(ses, label, x + (err if label[-1] == "bare" else 0))
    second = c.second
    c.second = lambda **kw: None if (x := second(**kw)) is None else (x + err) % Q
    return r.batch() is not None and falsely(r)


def split(net, how):
    """Two honest signers carry different nonces into one attempt."""
    ps, kid = born(net, 5, 3, (2,)) if how == "three" else born(net, 3, 2, (), how)
    r = Session(net, ps, kid, (1, 2, 3) if how == "three" else (1, 2))
    r.batch()
    r.atts = []
    if r.batch(new=0, na=12, on=lambda j: [(1, (a + j) % 3) for a in range(12)]) is None:
        return False
    for a in range(12):
        r.approve()
        if r.attempt().released:
            return True
    return False


def views(net, how):
    """A cheater moves one place of a dither by 1 toward the second of two honest signers: in its tags, under another first root and in its combinations. The play counts a pass of both signers on the two values."""
    r = start(net, 3, 5, corrupt=(2,))
    p, far, but = r.ps[2], 3, r.but
    k, top, part = ("u2", 15, "bare") if how == "attempt" else ("newu", 7, "u")
    now = lambda: list(p.ctxs.values())[-1]

    def step(v):
        d = np.zeros_like(v[k])
        d[0, 0, 0] = 1 if v[k][0, 0, 0] < top else -1
        return d

    def other(v):
        w = dict(v, **{k: v[k] + step(v)})
        if how == "attempt":
            w.update(bare=(v["bare"] + step(v)) % Q, xi2=(v["xi2"] + step(v)) % Q, X2=(v["X2"] + step(v)) % (16 * Q))
        return w

    def tags(ses, label, x, lie=None): return {j: net.tag(ses["name"], label, p.lk, ses["lk"][j], code(x + step(now()["v"]) if (label[-1], j) == (part, far) else x)) for j in ses["rest"]}

    def relay(d, j):
        c, out = now(), but(d, j)
        if j == far:
            out[2] = net.commit((c["name"], 2), other(c["v"])) if isinstance(d[2], bytes) else dict(combos=p.shown(c, 2, other(c["v"])))
        return out
    p.tags, r.but = tags, relay
    b = r.batch(new=1, na=1)
    if b is None:
        return False
    held = [net.roots[r.ps[j].ctxs[b]["roots"][2]][1][k] for j in r.good]
    return all((2, 0) in r.view(j)["atts"] for j in r.good) and bool((held[0] != held[1]).any())


def stalled(net, how):
    """A batch stalls before its last check and shows its indices. Then an attempt of it is taken, on a new or a carried nonce, or its nonce is carried on."""
    r = start(net)
    h, P = r.ps[r.good[0]], r.view()["P"]
    b = r.batch(stop="check", **(dict(new=0, na=1, carry=[(1, 0)]) if how == "carried" else dict(new=1, na=1)))
    seen = net.spoil(b, h.lk)
    if how != "nonce":
        r.each(lambda j, p: p.early(name=b))
        known = ((seen.I2[0] % 2 ** P.B2) * Q >> P.B2) - P.sigma2
        return (2, 0) in r.view()["atts"] and shows(r, run(r, (2, 0), 2), known, 2, 600)
    r.each(lambda j, p: p.items(p.ctxs[b], "new") or p.ses[r.name]["atts"].pop((2, 0)) or 1)      # the values are in memory
    return r.batch(new=0, na=1, carry=[(2, 0)]) is not None and shows(r, run(r, (3, 0), 3), (seen.I[0] * Q >> P.B) - P.sigma, 3, 70)


def spoiled(net, how):
    """A batch that carries a nonce is spoiled. Then an old attempt on this nonce goes on."""
    r = start(net)
    b = r.batch(new=0, na=1, carry=[(1, 0)], stop="join")
    if b is None:
        return False
    seen = net.spoil(b, r.ps[r.good[0]].lk)
    if how == "other":
        r.batch(new=1, na=1)
    if how == "drop":
        r.each(lambda j, p: p.drop(name=b))
        r.each(lambda j, p: p.batch_nonce(name=b, g=np.zeros((0, L, 256), np.int64)))
    if how == "close":
        r.each(lambda j, p: p.close(ses=r.name, att=(1, 3)))
    r.ps[r.S[1]].ses[r.name]["marks"][1, 0] = "free"
    return beside_piece(r, run(r, (1, 0), 3), seen.X[1, 0])


def unheld(net, how):
    """A taken attempt that does not hold the lock is closed beside a spoiled batch. It was taken on the locked nonce, or it was closed before and is closed again."""
    r = start(net)
    marks = r.ps[r.S[1]].ses[r.name]["marks"]
    shut = lambda: r.each(lambda j, p: p.close(ses=r.name, att=(1, 0)))
    if how == "again":
        run(r, (1, 0), 1)
        shut()
    b = r.batch(new=0, na=1, carry=[(1, 0)], stop="join")
    seen = net.spoil(b, r.ps[r.good[0]].lk)
    if how == "locked":
        run(r, (1, 0), 1)
    shut()
    marks[1, 0] = "free"
    return beside_piece(r, run(r, (1, 3), 3), seen.X[1, 0])


# Moves on reopened attempts, weights and shares
def twice(net, how):
    r = start(net)
    free = lambda: r.ps[r.S[1]].ses[r.name]["marks"].update({(1, 0): "free", (1, 1): "free"})
    if how in ("taken", "retaken"):      # an open attempt is taken again, or a closed one
        a = run(r, (1, 0), 2)
        if how == "retaken":
            r.each(lambda j, p: p.close(ses=r.name, att=(1, 0)))
        r.ps[r.S[1]].ses[r.name]["atts"][1, 0]["stage"] = 0
        return two(r, a, run(r, (1, 0), 2, b"other"), 2)
    if how == "sum":
        a = run(r, (1, 0), 2)
        b = Box(att=a.att, at=1, parts={1: {j: (x + 1) % 8 for j, x in a.parts[1].items()}}, sums={}, released=False)
        r.ps[r.S[1]].ses[r.name]["atts"][1, 0]["stage"] = 1
        b = r.attempt(cont=b, until=2)
        b.chat = r.state(a.att)["chat"]
        return two(r, a, b, 2)
    if how == "spent":
        a = run(r, (1, 0), 3)
        free()
        return two(r, a, run(r, (1, 3), 3), 3)
    if how == "named":
        for b in range(2, 12):
            r.batch(new=4, na=4)
            for a in range(4):
                r.approve()
                if r.false(r.attempt(att=(b, a), nonce=(b, (a + 1) % 4))):
                    return True
                r.each(lambda j, p: p.close(ses=r.name, att=(b, a)))
        return False
    a = run(r, (1, 0), 2)      # two attempts are open on one nonce, or a closed one goes on
    if how == "closed":
        r.each(lambda j, p: p.close(ses=r.name, att=(1, 0)))
    free()
    b = run(r, (1, 3), 2)
    if not got(b, 2, r):
        return False
    for o in (a, b):
        r.ps[r.S[1]].ses[r.name]["marks"][1, 0] = o.att
        r.ps[r.S[1]].ses[r.name]["atts"][o.att]["stage"] = 2
        r.attempt(cont=o, until=3, force=FORCE)
    return two(r, a, b, 3)


def reply(net, how):
    r = start(net)
    h = r.good[0]
    own = lambda out: tuple(out.sums[k + 1] - sum(x for j, x in out.parts[k].items() if j != h) for k in (1, 2, 3))
    hook = {"plain": None, "own": lambda k, j, out: dict(own=own(out)) if k == 5 else {}, "named": lambda k, j, out: dict(named=np.zeros((3, NINE, 256), np.int64)) if k == 4 else {},
            "only": lambda k, j, out: dict(only=[]) if k == 5 else {}}[how]
    if how == "only":      # with no partner the test asks that the others add to zero
        return alone(r)
    return falsely(r, force=FORCE, hook=hook)


def alone(r):
    h = r.good[0]
    for _ in range(60):
        if not r.atts and r.batch(new=6, na=6) is None:
            return False
        r.approve()
        att, p = r.atts.pop(0), r.ps[h]
        x = p.sign(ses=r.name, att=att, ctx=b"", msg=b"m")
        for f in (p.second, p.third, p.fourth):
            x = f(ses=r.name, att=att, total=x) if isinstance(x, np.ndarray) else None
        if x is True and p.fifth(ses=r.name, att=att, only=[]) is not None and r.false(Box(att=att, released=True)):
            return True
    return False


def kernel(net):
    """Weights that do not read the sums are known ahead, so a false sum can lie in their kernel."""
    r = start(net)

    def hook(k, j, out):
        if k != 4:
            return {}
        if "moved" not in vars(out):
            w, P, true = weights(H("weights", r.name, out.att, r.state(out.att)["mu"], 0), 0, (3, NINE, 256))[2], r.view()["P"], out.sums[4]
            out.moved = true.copy()
            for i, p in zip(*np.nonzero((true < P.lo) | (true >= P.hi))):
                cols = [p] + [x for x in range(256) if P.lo <= true[i, x] < P.hi][:NINE]
                out.moved[i, cols] = (out.moved[i, cols] + null(w[:, cols]) * (Q // 2)) % Q
            out.sums[4] = out.moved
        return dict(total=out.moved)
    return falsely(r, 150, hook=hook)


def null(M):
    """A vector in the kernel of M modulo q, with first entry 1."""
    M = [[int(x) for x in np.append(a[1:], -a[0] % Q)] for a in M]
    for i in range(len(M)):
        k = next(k for k in range(i, len(M)) if M[k][i])
        M[i], M[k] = M[k], M[i]
        M[i] = [x * inv(M[i][i]) % Q for x in M[i]]
        M = [a if k == i else [(x - a[i] * y) % Q for x, y in zip(a, M[i])] for k, a in enumerate(M)]
    return np.array([1] + [a[-1] for a in M])


def other_mu(net, same=False):
    """Two honest signers take different messages, and a release follows on the true sums. With same they take one message, as a control."""
    r = start(net, corrupt=())
    msg = lambda j: b"m" if same else b"m%d" % j
    for p in r.ps.values():
        p.approved += [(r.kid, r.S, b"", msg(p.name))] * 99
    return bool(r.until(lambda o: o.released, 60, again=False, hook=lambda k, j, out: dict(msg=msg(j)) if k == 1 else {}))


def plain_run(net): return falsely(start(net), 80)


def bad_output(net, how, fips=False, key="stock"):
    """The coordinator is honest. The cheater moves one place of a share, inside its range: of u or m at step 5, or of zeta at step 1. Or it moves one place of X' by about 8q in each batch, by its mask m' or directly.
    The play counts a signature that has an encoding and fails the verifier."""
    place = np.zeros((K, 256), np.int64)
    place[0, 0] = 8
    r = start(net, key=key, lie=dict(m2=dict(m2=G * place), point=dict(point=place)).get(how))
    if r.name is None:
        return False
    c = r.ps[r.S[1]]
    sign, fifth = c.sign, c.fifth

    def move(x, to):
        x[0, 0] = to(x[0, 0])
        return x
    if how == "zeta":
        c.sign = lambda **kw: None if (x := sign(**kw)) is None else move(x, lambda v: (v + 8) % 16)
    elif how in ("u", "m"):
        c.fifth = lambda **kw: (lambda u, m: (move(u, lambda v: (v + 1) % 8), m) if how == "u" else (u, move(m, lambda v: v - 1 if v > 0 else v + 1)))(*fifth(**kw))
    out = r.until(lambda o: o.released, 80)
    sig = out and r.signature(out, **(dict(t0=power2round(net.key.t)[1]) if fips else {}))
    return bool(sig) and len(sig) == 3309 and not verifies(net.key.pk, sig, b"", b"m")
