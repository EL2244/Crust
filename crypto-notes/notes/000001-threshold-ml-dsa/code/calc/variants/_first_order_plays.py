"""Moves of a lying coordinator with corrupt parties, for first_order_inputs.py. The plays of carried_inputs.py run on the signer of this order."""
import _carried_drive as drive
import _carried_plays as C
from _carried_plays import DELTA, FORCE, falsely, null, start
from _first_order_signer import *

drive.Full, drive.Session, C.Session = Early, Ordered, Ordered
SAME = {"size", "distinct", "points", "row", "form", "t0", "memory only", "approved", "approval kid", "approval set", "approval context", "approval spent", "close taken", "close holds lock", "unused", "first sum", "spent is final", "step 1 keeps locks", "lock", "closed",
        "nonce formed", "mu formed", "c formed", "low window", "hints", "high window", "weights formed", "weights read mu", "weights read sums", "tags", "own values", "all partners", "verify"}


class Met(set):
    """Rules that this order leaves as they are. They hold here, and carried_inputs.py plays them."""

    def add(m, rule): rule in SAME or set.add(m, rule)


class World(Ideal):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met = Met()


class Fixed:
    """A mask that a cheater sets in place of its draw."""

    __array_ufunc__ = None

    def __init__(f, x): f.x = x
    def __radd__(f, drawn): return np.full_like(drawn, f.x)


def cheat(r): return r.ps[r.S[1]]


def wide(net):
    """Two cheaters set their masks to the largest value that nine plain bits hold."""
    return falsely(start(net, 3, 5, lie=dict(m=Fixed(511 - 333 // 2))), 400)


def dither(net, how):
    """The point of a nonce moves by 4q, or that of an attempt by 8q, under a second copy of its dither."""
    lie = dict(turn=8) if how == "attempt" else dict(index=4 << 17, joined=lambda c: c["v"].update(ub=(c["v"]["newu"] + 4) % 8))
    return falsely(start(net, lie=lie))


def twin(net, how):
    """The point of each attempt moves by 8q. Take a function H that gives on a twin message and w what it gives on the message and w + 8. The release then meets the tests of Verify on the twin, which nobody approved."""
    r = start(net, lie=dict(turn=8, dither=how))

    def win(out):
        if not out.released:
            return False
        a, key = r.state(out.att), net.key
        z = centre((out.sums[4] + r.true[a["nonce"]][1] - sum(x[0] for x in out.parts[5].values())) * inv(8) - r.view()["P"].c0 - sum(x[1] for x in out.parts[5].values()))
        v = (apply(key.A, z) - times(a["chat"], power2round(key.t)[0] << D)) % Q
        top, low, h = high_bits(v), centre(v - G * high_bits(v)), high_bits(v) != (a["w1"] - 8) % 16
        used = np.where(h, np.where(low > 0, top + 1, top - 1) % 16, top)
        return np.abs(z).max() < G1 - BETA and h.sum() <= OMEGA and challenge(a["mu"], (used + 8) % 16) == a["ct"]
    return r.name is not None and bool(r.until(win, 60))


def untied(net):
    """The adder takes other indices than the matrix holds."""
    return falsely(start(net, lie=dict(index=1 << 16, matrix=lambda v: dict(v, I=(v["I"] - (1 << 16)) % 2 ** 20))))


def swapped(net):
    """Each attempt meets the relation on the Y of the next nonce."""
    r = start(net, batch=False)
    p = cheat(r)

    def joined(c):
        v = c["v"]
        v["Y"] = np.roll(v["Y"], 1, axis=0)
        v["bare"] = c["parts"]["bare"] = (16 * (apply(c["ses"]["rec"]["A"], v["Y"] - v["m"]) + v["m2"]) + v["u2"]) % Q
        c["M"]["bare"] = Full.tags(p, c["ses"], (c["number"], "bare"), v["bare"])
    p.lie.update(hold=("bare",), joined=joined)
    return r.batch() is not None and falsely(r, more=dict(new=3, carry=()))


def late_tags(net, how):
    """Tags on another value than the matrix holds. The cheater sends them, or those on its mask blocks, once coin 2 has shown."""
    r = start(net, batch=False, lie=dict(hold=("bare", "six") if how == "mask" else ("bare",)))
    p, err = cheat(r), {}
    tag = lambda c, k, x: c["M"].update({k: Full.tags(p, c["ses"], (c["number"], k), x % Q)})
    if how == "mask":
        p.lie["joined"] = lambda c: tag(c, "bare", c["v"]["bare"] + 48000)

    def show(name, f=p.batch_show):
        c = p.ctxs[name]
        n = len(c["on"])
        w, d = p.omega(c, c["me"], p.values(c, c["v"]))[1][:, 256 * n:512 * n].reshape(COMBOS, n, 256), np.full((n, 256), 48000)
        for a in range(n if how == "new" else 0):
            d[a, -COMBOS:] = null(np.concatenate([(w[:, a, :-COMBOS] * 48000 % Q).sum(1, keepdims=True) % Q, w[:, a, -COMBOS:]], 1))[1:]
        err.update({(c["number"], a): d[a] for a in range(n)})
        tag(c, "bare", c["v"]["bare"] + d[:, None, :]) if how == "new" else tag(c, "six", (c["v"]["six"] - (w * d % Q).sum((1, 2)))[None])
        return f(name=name)
    p.batch_show = show
    p.second = lambda f=p.second, **kw: None if (x := f(**kw)) is None else (x + err[tuple(kw["att"])]) % Q
    return r.batch() is not None and falsely(r, 80)


def fit(p, c): return dot(p.chi(c, c["me"]), DELTA.ravel())


def late_root(net):
    """A false share under the tags of the session. The matrix comes after coin 2, with a pad that takes up the error."""
    r = start(net, batch=False, lie=dict(share=DELTA))
    p = cheat(r)
    return r.batch(late=lambda b: p.ctxs[b]["v"].update(w=(p.ctxs[b]["v"]["w"] - fit(p, p.ctxs[b])) % Q)) is not None and falsely(r)


def copies(net, how):
    """One copy meets the tags or the hashes, and another copy meets the proof."""
    if how == "y":
        r = start(net, batch=False, lie=dict(share=DELTA))
        p = cheat(r)
        p.batch_show = lambda name, f=p.batch_show: p.lie.update(y=-fit(p, p.ctxs[name])) or f(name=name)
        return r.batch(copies=lambda b: dict(ys={p.name: (r.shown[p.name]["y"] + fit(p, p.ctxs[b])) % Q})) is not None and falsely(r)
    r = start(net)
    p, one = cheat(r), np.zeros((L, 256), np.int64)
    one[0, 0] = 5
    last = lambda: p.ctxs[list(p.ctxs)[-1]]
    p.lie.update(Y=one, combos=lambda x: p.shown(last(), p.name, dict(last()["v"], oldY={k: (y - one) % Q for k, y in last()["v"]["oldY"].items()})))
    r.atts, more = [], dict(new=0, copies=lambda b: dict(combos={p.name: p.shown(last(), p.name, last()["v"])}))
    return r.batch(na=12, carry=r.frees(), **more) is not None and falsely(r, 12, more=more)


def answered(net, how):
    """A false share, whose prover sends the first hash back, or hashes the tag that came in its place."""
    r = start(net, batch=False, lie=dict(share=DELTA))
    p = cheat(r)
    p.lie["second"] = lambda c, h, first, x: first if how == "back" or isinstance(first, bytes) else p.hashed(c, 2, c["me"], h, first)
    return r.batch() is not None and falsely(r)


def shown_tag(net):
    """Corrupt verifiers send a false difference of keys. The answers of two sessions give a sum on the honest share with no pad."""
    ps, kid = born(net, 5, 3, (2, 3))
    eqs = []
    for _ in range(2):
        r = Ordered(net, ps, kid, (1, 2, 3))
        ps[2].lie.update(delta=1)
        b = r.batch(new=1, na=1, stop="check")
        tau, c = net.links.get((r.name, ps[1].lk, ps[2].lk, repr(plain(("second", b))))), ps[2].ctxs[b]
        if not isinstance(tau, int):
            return False
        eqs.append((ps[2].chi(c, 1), (r.shown[1]["y"] - tau + ps[2].wanted(c, 1)) % Q))
    return dot(eqs[0][0] - eqs[1][0], net.recs[1]["share"].ravel()) == (eqs[0][1] - eqs[1][1]) % Q


def ahead(net):
    """One honest signer echoes before its test of tags, which fails. The other one passes, and a release is tried."""
    r = start(net, 3, 5, corrupt=(2,))
    cheat(r).lie["batch tags"] = lambda t, j: [(x + (j == 1)) % Q for x in t]
    r.batch(new=3, na=6, ahead=(1,))
    net.passed = (2, 0) in r.view(3)["atts"]
    for att in [(2, a) for a in range(6)]:
        r.approve()
        if all(p.sign(ses=r.name, att=att, ctx=b"", msg=b"m") is not None for p in r.ps.values()):
            return True
    return False


def move(net, ps, kid, places):
    """An ideal move. Each party gets a record of the same key at its new place, under a new name and beside the old one."""
    rng, old = net.rng, ps[1].store[kid]
    coef = [net.key.s % Q] + [rng.integers(0, Q, net.key.s.shape) for _ in range(old["T"] - 1)]
    new = {x: ps[j] for j, x in places.items()}
    lks, share = tuple(new[x].lk for x in sorted(new)), {x: reduce(lambda acc, c: (acc * x + c) % Q, coef[::-1]) for x in new}
    pad, delta = ({x: int(rng.integers(1, Q)) for x in new} for _ in "ab")
    keys, name = {(h, x): rng.integers(0, Q, 2817) for h in new for x in new if h != x}, H("kid", old["pk"], lks, rng.bytes(32))
    for x, p in new.items():
        p.store[name] = dict(old, lks=lks, me=x, kid=name, share=share[x], pad=pad[x], delta=delta[x], keys={i: keys[x, i] for i in new if i != x},
                             macs={h: (keys[h, x] + delta[h] * np.append(share[x], pad[x])) % Q for h in new if h != x})
    return new, name


def solve(M, y):
    """A solution of M x = y modulo q, for a matrix of full column rank, or None."""
    Z, n = np.concatenate([M, y], 1) % Q, M.shape[1]
    for c in range(n):
        at = np.nonzero(Z[c:, c])[0]
        if not len(at):
            return None
        Z[[c, c + at[0]]] = Z[[c + at[0], c]]
        Z[c] = Z[c] * inv(Z[c, c]) % Q
        f = Z[:, c].copy()
        f[c] = 0
        Z = (Z - f[:, None] * Z[c]) % Q
    return Z[:n, n:]


def across(net, how):
    """A session is open, and the key moves to a list with other numbers. False passing sums draw responses and tags on one approval, and the cheater withholds its own tags."""
    r = start(net, batch=False, lie=dict(digits=True))
    r.batch(new=32, na=32)
    kid = move(net, r.all, r.kid, {1: 2, 2: 3, 3: 1})[1]
    if how == "erased":
        r.all[1].erase(r.kid)
    r.approve()
    p, rows, sums = cheat(r), [], []
    ses = p.ses[r.name]
    while r.atts and len(rows) < 29:
        out = r.attempt(until=4, force=FORCE)
        tags = net.links.get((r.name, r.all[1].lk, p.lk, repr(plain(("tags", out.att)))))
        if tags is not None:
            a = ses["atts"][out.att]
            seen = (tags[0] - p.folded(ses, a, 1, ses["lam"][1], 2, ses["Ks"])[0])[:L] * np.array([[inv(d)] for d in ses["D"][22][:L]]) % Q
            c = intt(a["chat"])
            rows.append(times(ntt(np.append(c[:1], -c[:0:-1])), a["w"][2]))
            sums.append(((seen - comb(a["w"][2], out.parts[3][1])) * inv(8 * ses["lam"][1]) % Q).T)
    d = solve(np.concatenate(rows), np.concatenate(sums)) if len(rows) == 29 else None
    if d is None:
        return False
    l, m = ([lagrange(pts, i) for i in (0, 1)] for pts in ([1, 2], [2, 3]))
    s1 = (d.T + l[1] * inv(l[0]) % Q * p.store[r.kid]["share"][:L] - m[1] * inv(m[0]) % Q * p.store[kid]["share"][:L]) % Q * inv(inv(l[0]) - inv(m[0])) % Q
    return bool((s1 == net.key.s[:L] % Q).all())


def erased(net):
    """The caller has erased the record, and its session is asked to sign."""
    r = start(net)
    r.all[1].erase(r.kid)
    out = r.until(lambda o: o.released, 80)
    return bool(out) and verifies(net.key.pk, r.signature(out), b"", b"m")


def both(net):
    """After a move, the open session on the old record and a session on the new one sign."""
    ps, kid = born(net, 3, 2, ())
    r = Ordered(net, ps, kid, (1, 2))
    r.batch()
    new, name = move(net, ps, kid, {1: 2, 2: 3, 3: 1})
    fine = True
    for x in (r, Ordered(net, new, name, (1, 3))):
        for msg in (b"a", b"b"):
            x.approve(msg)
            out = x.until(lambda o: o.released, 120, again=False, msg=msg)
            sig = out and x.signature(out, b"", msg)
            fine = fine and bool(sig) and sig == stock(net.key, mu_of(net.key.pk, b"", msg), x.nonce(out.att))
    return fine
