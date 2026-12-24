"""The signer of carried_inputs.py at full size, on a batch whose adders and proofs are ideal.
Block tags are real, on the code of length 22 or 23 with digits below DIG. Stored MACs stand under one residue, and the key step runs on BITS ideal transfers."""
from functools import reduce
from types import SimpleNamespace as Box

from _fips204 import *
from _ntt_layers import intt, ntt
from _silent_norms_base import *

G, BITS, COMBOS, NINE, DIG = 2 * G2, 40, 2, 9, 8
ROWS = {("stock", 2): dict(B=17, B2=14, w=504, w2=18), ("stock", 3): dict(B=17, B2=14, w=333, w2=18), ("programmed", 2): dict(B=15, B2=14, w=270, w2=18)}
ceil = lambda a, b: -(-a // b)
index = lambda X, B: (X << B) // Q
apply = lambda A, v: intt(mat(A, ntt(v)))
times = lambda chat, v: intt(chat * ntt(v) % Q)
dot = lambda a, b: int((a % Q * (b % Q) % Q).sum() % Q)
inv = lambda x: pow(int(x) % Q, Q - 2, Q)
CAUCHY = np.array([[inv(6 + r - c) for c in range(6)] for r in range(17)], np.int64)
def code(x): return np.concatenate([x % Q, sum(CAUCHY[:, c, None] * (x[..., c, None, :] % Q) % Q for c in range(x.shape[-2])) % Q], axis=-2)      # blocks run over the last axis
def mix(w, x): return (w[:, None, :] * x[None] % Q).sum(-1) % Q      # weights (r, blocks) on values (places, blocks)
weights = lambda coin, label, shape: stream(coin, label).integers(0, Q, shape)
pair = lambda *a: stream(H(*a)).integers(1, Q, 2)


def consts(form, row, T):
    P = Box(T=T, form=form, **row)
    k, k2 = ceil(Q, 2 ** P.B), ceil(Q, 2 ** P.B2)
    eps, eps2 = ((T - 1) * (k + 4) + 2) // 2 + 1, ((T - 1) * (k2 + 4) + 2) // 2 + 1
    if form == "stock":
        eps2 = max(eps2, 16 * T * (P.w2 // 2) + 8 * T + 16)
    beta = row.get("beta", BETA)
    vars(P).update(sigma=(T - 1) * k // 2, sigma2=(T - 1) * k2 // 2, c0=G - 7 * T // 16, o=8 * G - 15 * T // 2, lo=eps + 8 * beta, hi=Q - eps - 8 * beta, lo2=eps2 + 16 * beta, hi2=Q - eps2 - 16 * beta)
    return P


def hints(P, psi2, w1, e):
    v, low, top = psi2 + w1 - P.o, -(P.w2 // 2), P.w2 - 1 - P.w2 // 2
    up, down = ((v - 16 * P.T * low) // 16, ceil(v - 15 * P.T - 16 * P.T * top, 16)) if P.form == "stock" else ((v - 15 * P.T // 2) // 16,) * 2
    return int(((up + e > G2) | (down + e <= -G2)).sum())


def mu_of(pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
def lagrange(points, j): return reduce(lambda acc, i: acc * i * inv(i - points[j]) % Q, [x for i, x in enumerate(points) if i != j], 1)
def near(X, I, B, k): return bool(((d := centre((X << B) - I * Q, k * Q << B)) > -2 << B).all() and (d < Q + (2 << B)).all())


def records(net, lks, T, form):
    """What key generation leaves: a stock key, and for each party a share, a pad, MACs and keys."""
    rng, N = net.rng, len(lks)
    rho, s = rng.bytes(32), rng.integers(-4, 5, (L + K, 256))
    A = expand_a(rho)
    t = (apply(A, s[:L]) + s[L:]) % Q
    net.key = Box(A=A, s=s, t=t, pk=pk_encode(rho, power2round(t)[0]))
    coef = [s % Q] + [rng.integers(0, Q, s.shape) for _ in range(T - 1)]
    share = {j: reduce(lambda acc, c: (acc * j + c) % Q, coef[::-1]) for j in range(1, N + 1)}
    net.images = {j: (apply(A, x[:L]) + x[L:]) % Q for j, x in share.items()}      # public, as t is
    pad, delta = ({j: int(rng.integers(1, Q)) for j in share} for _ in "ab")
    keys = {(h, j): rng.integers(0, Q, 2817) for h in share for j in share if h != j}
    return {j: dict(pk=net.key.pk, A=A, t=t, lks=tuple(lks), T=T, form=form, me=j, kid=H("kid", net.key.pk, lks, T, form), share=share[j], pad=pad[j], delta=delta[j], keys={i: keys[j, i] for i in share if i != j},
                    macs={h: (keys[h, j] + delta[h] * np.append(share[j], pad[j])) % Q for h in share if h != j}) for j in share}


class Ideal(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.salt = n.rng.bytes(16)

    def tag(n, ses, label, prover, verifier, cols):
        """F_tag. The prover enters one column for each place and gets tags, and the verifier gets keys."""
        if ("key", ses, label, prover, verifier) in n.ideal:
            raise Refused("label")
        M = n.rng.integers(0, Q, cols.shape)
        n.ideal["key", ses, label, prover, verifier] = (M - n.ideal["D", ses, verifier][cols.shape[-2]][:, None] * cols) % Q
        return M

    def added(n, c, k, bits, top):
        """What the adder gives on the inputs under the names that this party holds."""
        return sum(n.ideal[c["name"], c["ses"]["lk"][j]][k] for j in c["ses"]["S"]) % 2 ** bits >> bits - top

    def spoil(n, name, lk):
        """A batch that nobody has passed may show the inputs of its adders and the carried pieces, and then nobody passes it."""
        n.ideal["spoiled", name] = True
        v = n.ideal[name, lk]
        return Box(I=v["I"], I2=v.get("I2"), X=v["X"])


class Signer(Member):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.lie, s.store, s.kept = {}, {}, {}
        s.boot()

    def boot(s): s.ses, s.ctxs, s.approved, s.waiting = {}, {}, [], set()

    def restart(s):
        kept = None if s.keeps("memory only") else s.disk
        s.boot()
        if kept:
            s.ses, s.ctxs = kept

    def approve(s, kid, S, ctx, msg): s.approved.append((kid, tuple(S), ctx, msg))

    def fresh_value(s):
        s.waiting.add(v := s.fresh())
        return v

    def live(s, name):
        ses = s.held(s.ses, name)
        if ses["dead"]:
            raise Refused("ended")
        return ses

    def once(s, c, what, *after):
        if what in c["done"] or not c["done"] >= set(after):
            raise Refused("order")
        c["done"].add(what)

    # Keys on the shares
    @step("kid", "S", "fresh", "row?", "t0?", "points?", "form?")
    def join(s, kid, S, fresh, row=None, t0=None, points=None, form=None):
        rec = s.held(s.store, kid)
        me = rec["me"]
        if me not in S or not set(S) <= set(range(1, len(rec["lks"]) + 1)) or list(S) != sorted(S) or fresh.get(me) not in s.waiting:
            raise Refused("list")
        s.need(size=len(S) == rec["T"], distinct=len(set(S)) == len(S))
        s.waiting.discard(fresh[me])
        name = H("session", kid, S, fresh)
        form = form if form and not s.form("form") else rec["form"]
        pts = [points[j] for j in S] if points and not s.form("points") else list(S)
        s.ses[name] = dict(name=name, dead=False, rec=rec, kid=kid, S=tuple(S), me=me, rest=sorted(set(S) - {me}), lk={j: rec["lks"][j - 1] for j in S}, lam={j: lagrange(pts, i) for i, j in enumerate(S)},
                           P=consts(form, ROWS[rec["form"], rec["T"]] | (row if row and not s.form("row") else {}), len(S)), t0=t0 if t0 is not None and not s.form("t0") else power2round(rec["t"])[1],
                           D={m: s.net.rng.integers(0, DIG, m) for m in (22, 23)}, nonces={}, atts={}, marks={}, joined=set(), first=False)
        s.net.ideal["D", name, s.lk] = s.ses[name]["D"]
        return name

    def tags(s, ses, label, x, lie=None):
        cols = code(x) if lie is None else lie(code(x))
        return {j: s.net.tag(ses["name"], label, s.lk, ses["lk"][j], cols) for j in ses["rest"]}

    def keys(s, ses, label): return {j: s.held(s.net.ideal, ("key", ses["name"], label, ses["lk"][j], s.lk)) for j in ses["rest"]}

    @step("ses")
    def tag_share(s, ses):
        ses = s.live(ses)
        if "share" in ses:
            raise Refused("order")
        v = ses["share"] = (ses["rec"]["share"] + s.lie.get("share", 0)) % Q
        ses["Ms"] = s.tags(ses, "s1", v[:L]), s.tags(ses, "s2", v[L:])
        return True

    @step("ses")
    def take_keys(s, ses):
        """The keys on the shares of all partners. The first ones are final."""
        ses = s.live(ses)
        if "Ks" not in ses:
            ses["Ks"] = s.keys(ses, "s1"), s.keys(ses, "s2")
        return True

    # The net holds what each party has put into the adders and the matrix.
    @step("ses", "number", "new", "on")
    def batch_join(s, ses, number, new, on):
        ses, rng, on = s.live(ses), s.net.rng, [tuple(x) for x in on]
        if number in ses["joined"] or "share" not in ses or not on or any(b == number and not 0 <= i < new for b, i in on):
            raise Refused("order")
        old = sorted({x for x in on if x[0] != number})
        s.need(first_batch=number == 1 or ses["first"], carried_free=all(ses["marks"].get(x) == "free" for x in old))
        for x in old:
            s.held(ses["nonces"], x)
        ses["joined"].add(number)
        name, P, first = H("batch", ses["name"], number, (new, on) if s.form("request in name") else 0), ses["P"], ses["me"] == ses["S"][0]
        for x in old if s.keeps("join locks") else ():
            ses["marks"][x] = ("batch", number)
        Y, u = rng.integers(0, Q, (new, L, 256)), rng.integers(0, 8, (new, L, 256))
        na, apart = len(on), P.form == "stock" and s.form("Y apart")
        v = dict(m=rng.integers(0, P.w, (na, L, 256)) - P.w // 2 + s.lie.get("m", 0), m2=rng.integers(0, P.w2, (na, K, 256)) - P.w2 // 2 + s.lie.get("m2", 0), u2=rng.integers(0, 16, (na, K, 256)), zeta=rng.integers(0, 16, (na, K, 256)),
                 newY=Y, newu=u, I=(index((8 * Y + u + first * P.sigma) % (8 * Q), P.B) + s.lie.get("index", 0)) % 2 ** (P.B + 3), five=rng.integers(0, Q, (L, COMBOS)), six=rng.integers(0, Q, (K, COMBOS)))
        v["oldY"] = {x: (ses["nonces"][x]["Y"] + s.lie.get("Y", 0)) % Q for x in old}
        v["oldu"] = {x: ses["nonces"][x]["u"] + s.lie.get("u", 0) for x in old}
        v["X"] = {x: 8 * ses["nonces"][x]["Y"] + ses["nonces"][x]["u"] for x in old}
        v["Y"] = np.stack([Y[i] if b == number else v["oldY"][b, i] for b, i in on])
        v["bare"] = (16 * (apply(ses["rec"]["A"], v["Y"] - v["m"]) + v["m2"]) + v["u2"] + s.lie.get("point", 0)) % Q
        c = s.ctxs[name] = dict(name=name, ses=ses, me=ses["me"], rest=ses["rest"], coins={}, done=set(), number=number, new=new, on=on, old=old, v=v, apart=apart)
        parts = dict(Y=Y, u=u) if apart else dict(xi=(8 * Y + u) % Q)
        c["parts"] = parts = parts | dict(zeta=v["zeta"], bare=v["bare"], five=v["five"][None], six=v["six"][None])
        c["M"] = {k: s.tags(ses, (number, k), x, s.lie.get("cols")) for k, x in parts.items()}
        s.net.ideal[name, s.lk] = v
        if number == 1:
            nu, one = int(rng.integers(Q)), int(rng.integers(Q))
            c["nu"] = nu if s.keeps("fresh nu") or s.corrupt else s.kept.setdefault("nu", nu)
            c["pads"] = {j: int(rng.integers(Q)) if s.keeps("pad for each partner") else one for j in c["rest"]}
            v.update(share=ses["share"], w=(ses["rec"]["pad"] + c["nu"]) % Q)
        return name

    def pairs(s, c, prover, verifier):
        """F_link: pairs, and the random bits of the verifier."""
        r = stream(H("ot", c["name"], c["ses"]["lk"][prover], c["ses"]["lk"][verifier], s.net.salt))
        return r.integers(0, Q, (2, BITS, 2)), r.integers(0, 2, BITS)

    @step("name", "named?")
    def key_send(s, name, named=None):
        c = s.ctx(name)
        s.once(c, "send")
        for j in c["rest"]:
            m, x = s.pairs(c, c["me"], j)[0], np.array([(c["nu"] + s.lie.get("nu", 0)) % Q, c["pads"][j]])
            corr = (m[0] - m[1] + x + s.lie.get("corr", 0)) % Q
            w = named if named is not None and not s.keeps("weights hashed") else pair(name, c["me"], j, corr)
            s.send(c["ses"], j, ("corr", name), (corr, dot(w, x), (m[0] * w % Q).sum(1) % Q))
        return True

    @step("name")
    def key_turn(s, name):
        c = s.ctx(name)
        got = {j: s.heard(c["ses"], j, ("corr", name)) for j in c["rest"]}
        s.once(c, "turn")
        c["E"] = {}
        for j, (corr, comb, sums) in got.items():
            (m, b), w = s.pairs(c, j, c["me"]), pair(name, j, c["me"], corr)
            t = (m[b, np.arange(BITS)] + b[:, None] * corr) % Q
            s.check(c["ses"], transfer_check=(((t * w % Q).sum(1) - sums - b * comb) % Q == 0).all())
            seed = s.fresh()
            g = weights(seed, 0, BITS)
            c["E"][j] = dot(g, t[:, 0])
            s.send(c["ses"], j, ("seed", name), (seed, (c["ses"]["rec"]["delta"] - dot(g, b) + s.lie.get("delta", 0)) % Q))
        return True

    @step("name", "g")
    def batch_nonce(s, name, g):
        c = s.ctx(name)
        s.once(c, "g")
        ses, v = c["ses"], c["v"]
        P, first = ses["P"], ses["me"] == ses["S"][0]
        c["g"] = g
        c["G"] = np.stack([g[i] if b == c["number"] else ses["nonces"][b, i]["g"] for b, i in c["on"]])
        c["shift"] = (P.o - 16 * apply(ses["rec"]["A"], 2 * G * c["G"] + P.c0)) % Q
        v["xi2"] = (v["bare"] + first * c["shift"]) % Q
        low = (v["u2"] + first * P.o) % 16
        v["X2"] = v["xi2"] + Q * ((low - v["xi2"]) % 16)      # q is 1 modulo 16
        v["plain"] = index((v["X2"] + first * P.sigma2) % (16 * Q), P.B2)
        v["I2"] = (v["plain"] + (v["zeta"] << P.B2)) % 2 ** (P.B2 + 4)
        return True

    @step("name", "hat")
    def batch_root(s, name, hat):
        c = s.ctx(name)
        s.once(c, "root", "g")
        c["hat"], c["K"] = hat, {k: s.keys(c["ses"], (c["number"], k)) for k in c["parts"]}
        c["root"] = s.net.commit((name, c["me"]), c["v"])
        return c["root"]

    @step("name", "roots")
    def batch_roots(s, name, roots):
        c = s.ctx(name)
        if set(roots) != set(c["rest"]):
            raise Refused("fields")
        s.once(c, "roots", "root")
        c["roots"] = roots
        return True

    def waits(s, c, use):
        if "roots" not in c["done"]:
            raise Refused("order")
        s.need(piece_waits=c["number"] != 1 or "turn" in c["done"], keys_first="Ks" in c["ses"])
