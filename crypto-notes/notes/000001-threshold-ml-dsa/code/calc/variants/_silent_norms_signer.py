"""The signer of silent_norms_inputs.py at full size: the record and session rules of Table A of proofs/silent-norms.md and the steps of signing, on a batch whose adders and proofs are ideal.
Tags modulo q stand under one residue of three digits, stored MACs under one residue, and tags on zeta under one element of GF(2^16)."""
from functools import reduce
from types import SimpleNamespace as Box

from _fips204 import *
from _ntt_layers import intt, ntt
from _silent_norms_base import *

G, BITS, COMBOS = 2 * G2, 40, 2
ROWS = {2: dict(B=15, B2=15, b=5, a=5, b2=5, a2=5, cap1=175, cap=256), 3: dict(B=17, B2=17, b=8, a=4, b2=5, a2=5, cap1=230, cap=320)}
ceil = lambda a, b: -(-a // b)
index = lambda X, B: (X << B) // Q
apply = lambda A, v: intt(mat(A, ntt(v)))
times = lambda chat, v: intt(chat * ntt(v) % Q)
dot = lambda a, b: int((a % Q * (b % Q) % Q).sum() % Q)
inv = lambda x: pow(int(x) % Q, Q - 2, Q)
EXP = np.zeros(2 * 65535, np.int64)
x = 1
for i in range(65535):
    EXP[i] = EXP[i + 65535] = x
    x = x << 1 ^ (0x1100B if x >> 15 else 0)
LOG = np.zeros(65536, np.int64)
LOG[EXP[:65535]] = np.arange(65535)
gf = lambda a, b: np.where((a == 0) | (b == 0), 0, EXP[LOG[a] + LOG[b]])
nibbles = lambda v: (v[:, None] >> 4 * np.arange(4) & 15).reshape(K, 256)


def consts(row, T):
    P = Box(T=T, **row)
    k, k2 = ceil(Q, 2 ** P.B), ceil(Q, 2 ** P.B2)
    eps, eps2 = ((T - 1) * (k + 4) + 2) // 2 + 1, max(((T - 1) * (k2 + 4) + 2) // 2 + 1, 8 * T + 16)
    length = lambda a, b: (Q >> a) + (T - 1) * (ceil(Q, 2 ** b) + 4) + 2
    vars(P).update(sigma=(T - 1) * k // 2, sigma2=(T - 1) * k2 // 2, c0=G - 7 * T // 16, o=8 * G - 15 * T // 2, w=row.get("w") or length(P.a, P.b), w2=length(P.a2, P.b2), lead=2 * T - 2,
                   lo=eps + 8 * BETA, hi=Q - eps - 8 * BETA, lo2=eps2 + 16 * BETA, hi2=Q - eps2 - 16 * BETA)
    return P


def may(P, p, w1, e):
    v = p + w1 - P.o
    return (v // 16 + e > G2) | (ceil(v - 15 * P.T, 16) + e <= -G2)


def mu_of(pk, ctx, msg): return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)
def lagrange(points, j): return reduce(lambda acc, i: acc * i * inv(i - points[j]) % Q, [x for i, x in enumerate(points) if i != j], 1)
def near(X, I, B, k): return bool(((d := centre((X << B) - I * Q, k * Q << B)) > -2 << B).all() and (d < Q + (2 << B)).all())


def stock_key(rng):
    rho, s = rng.bytes(32), rng.integers(-4, 5, (L + K, 256))
    A = expand_a(rho)
    t = (apply(A, s[:L]) + s[L:]) % Q
    return Box(rho=rho, A=A, s=s, t=t, pk=pk_encode(rho, power2round(t)[0]))


def records(net, key, lks, T, s=None):
    """What a deal or a key generation leaves: a share, a pad, and for each pair MACs and keys."""
    rng, N = net.rng, len(lks)
    coef = [(key.s if s is None else s) % Q] + [rng.integers(0, Q, key.s.shape) for _ in range(T - 1)]
    share = {j: reduce(lambda acc, c: (acc * j + c) % Q, coef[::-1]) for j in range(1, N + 1)}
    pad, delta = ({j: int(rng.integers(1, Q)) for j in share} for _ in "ab")
    keys = {(h, j): rng.integers(0, Q, 2817) for h in share for j in share if h != j}
    images = H({j: (apply(key.A, v[:L]) + v[L:]) % Q for j, v in share.items()})
    return {j: dict(rho=key.rho, t=key.t, images=images, lks=tuple(lks), T=T, profile="band", share=share[j], pad=pad[j], delta=delta[j], keys={i: keys[j, i] for i in share if i != j},
                    macs={h: (keys[h, j] + delta[h] * np.append(share[j], pad[j])) % Q for h in share if h != j}) for j in share}


class Signer(Member):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.store, s.lie = [], {}
        s.boot()

    def boot(s): s.ses, s.ctxs, s.approved, s.waiting, s.nus = {}, {}, [], set(), {}

    def restart(s):
        kept = None if s.keeps("memory only") else s.disk
        s.boot()
        if kept:
            s.ses, s.ctxs = kept

    # Table A
    def file(s, rec, origin, kid):
        me = [j + 1 for j, x in enumerate(rec["lks"]) if x == s.lk]
        rec["pk"] = pk_encode(rec["rho"], power2round(rec["t"])[0])
        if len(me) != 1 or rec["T"] not in ROWS:
            raise Refused("list")
        s.need(one_record=all(r["pk"] != rec["pk"] for r in s.store))
        rec.update(me=me[0], A=expand_a(rec["rho"]), kid=H("kid", rec["pk"], rec["images"], rec["lks"], rec["T"], rec["profile"], origin) if kid is None or s.keeps("form kid") else kid)
        s.store.append(rec)
        return rec["kid"]

    def expect(s, dealer): s.dealer = dealer      # the caller names the dealer, and the deal comes on its link

    def pad(s, salt): return stream(H("link", s.dealer, s.lk, salt if s.form("salt names link") else 0)).integers(0, Q, (L + K, 256))      # the share travels under it

    @step("salt", "record", "dealer?", "kid?")
    def take_deal(s, salt, record, dealer=None, kid=None):
        record["share"] = (record["share"] - s.pad(salt)) % Q
        return s.file(record, (dealer if dealer and not s.keeps("dealer key") else s.dealer, salt), kid)

    @step("lks", "T", "dealers")
    def keygen(s, lks, T, dealers):
        s.need(dealers=len(set(dealers)) == len(dealers) == T and set(dealers) <= set(range(1, len(lks) + 1)))
        return s.file(s.net.generated(lks, T, dealers)[lks.index(s.lk) + 1], ("run", dealers), None)

    def approve(s, kid, S, ctx, msg): s.approved.append((kid, tuple(S), ctx, msg))

    def fresh_value(s):
        s.waiting.add(v := s.fresh())
        return v

    @step("kid", "S", "fresh", "points?", "row?", "lks?", "leaves?", "t0?")
    def join(s, kid, S, fresh, points=None, row=None, lks=None, leaves=None, t0=None):
        rec = next((r for r in s.store if r["kid"] == kid), None)
        if rec is None or rec["me"] not in S or not set(S) <= set(range(1, len(rec["lks"]) + 1)) or list(S) != sorted(S):
            raise Refused("list")
        me = rec["me"]
        s.need(size=len(S) == rec["T"], distinct=len(set(S)) == len(S), own_value=fresh.get(me) in s.waiting)
        s.waiting.discard(fresh[me])
        name = H("session", rec["pk"], kid if s.form("kid in name") else 0, S, fresh)
        pts = [points[j] for j in S] if points and not s.form("points") else list(S)
        ses = s.ses[name] = dict(name=name, dead=False, rec=rec, kid=kid, S=tuple(S), me=me, rest=sorted(set(S) - {me}), P=consts(row if row and not s.form("row") else ROWS[rec["T"]], len(S)),
                                 lk={j: rec["lks"][j - 1] for j in S} | (lks if lks and not s.keeps("link keys") else {}), lam={j: lagrange(pts, i) for i, j in enumerate(S)},
                                 leaves=leaves if leaves and not s.form("tree") else dict.fromkeys(S, 1), t0=t0 if t0 is not None and not s.form("t0") else power2round(rec["t"])[1],
                                 digits=[int(s.net.rng.integers(1, m)) for m in (256, 256, 127)], d2=int(s.net.rng.integers(1, 65536)), att={}, mask={}, marks={}, runs={}, count=0, calls=set())
        ses["d"] = sum(d << 8 * i for i, d in enumerate(ses["digits"]))
        s.net.ideal[name, s.lk] = ses["d"], ses["d2"], ses["digits"]
        return name

    def live(s, name):
        ses = s.held(s.ses, name)
        if ses["dead"]:
            raise Refused("ended")
        return ses

    @step("ses", "frm", "call", "corr", "value", "sums")
    def vole_check(s, ses, frm, call, corr, value, sums):
        """One call of the VOLE on one value, checked digit by digit."""
        ses = s.live(ses)
        if call in ses["calls"]:
            raise Refused("twice")
        ses["calls"].add(call)
        w = s.net.trees(ses["name"], ses["lk"][frm], s.lk, call)[2]
        s.check(ses, vole_check=all((sums[i] - d * value - w[i] - d * corr[i]) % Q == 0 for i, d in enumerate(ses["digits"])))
        return True

    # A batch. The net holds what each party has put into the adders and the proofs.
    @step("ses", "counts", "shape")
    def batch_join(s, ses, counts, shape):
        ses, rng, (na, nm) = s.live(ses), s.net.rng, shape
        ses["count"] += 1
        name, P = H("batch", ses["name"], {**counts, ses["me"]: ses["count"]}, shape), ses["P"]
        v = dict(xi=rng.integers(0, Q, (na, L, 256)), u=rng.integers(0, 8, (na, L, 256)), u2=rng.integers(0, 16, (na, K, 256)), eta2=rng.integers(0, Q, (na, K, 256)),
                 zeta=rng.integers(0, 65536, (na, 384)), eta=rng.integers(0, Q, (nm, L, 256)) * ("zero mask" not in s.lie), spare=rng.integers(0, Q, 2816 + COMBOS))
        v["u"], v["u2"] = v["u"] + s.lie.get("u", 0), v["u2"] + s.lie.get("u2", 0)
        v["Y"] = (v["xi"] - v["u"]) * inv(8) % Q
        v["I"] = index((8 * v["Y"] + v["u"] + P.sigma * (ses["me"] == ses["S"][0])) % (8 * Q), P.B) + s.lie.get("index", 0)
        v["Im"], v["Im2"] = index(v["eta"], P.b), index(v["eta2"], P.b2)
        s.ctxs[name] = dict(name=name, ses=ses, me=ses["me"], rest=ses["rest"], coins={}, v=v, stage=1, shape=shape)
        s.net.ideal[name, s.lk] = v
        return name

    @step("name", "g")
    def batch_nonce(s, name, g):
        c = s.ctx(name)
        ses, v = c["ses"], c["v"]
        P, first = ses["P"], ses["me"] == ses["S"][0]
        if c["stage"] != 1:
            raise Refused("order")
        X2 = (16 * apply(ses["rec"]["A"], v["Y"] - first * (2 * G * g + P.c0)) + v["u2"] + first * P.o) % (16 * Q)
        v.update(X2=X2, xi2=X2 % Q, I2=index((X2 + first * P.sigma2) % (16 * Q), P.B2))
        c.update(g=g, stage=2)
        return {k: v[k] for k, hid in (("Im", P.b > P.a), ("Im2", P.b2 > P.a2)) if not hid}

    @step("name", "hat", "o", "shown", "sums?")
    def batch_outputs(s, name, hat, o, shown, sums=None):
        c = s.ctx(name)
        P, v = c["ses"]["P"], c["v"]
        if c["stage"] != 2 or set(shown) != set(c["rest"]):
            raise Refused("order")
        if any(set(x) != {k for k, hid in (("Im", P.b > P.a), ("Im2", P.b2 > P.a2)) if not hid} for x in shown.values()):
            raise Refused("fields")
        add = lambda k, b: sums[k] if sums and not s.form("adds indices") else (v[k] + sum(shown[j][k] for j in c["rest"])) % 2 ** b
        c.update(hat=hat, o=o, shown=shown, stage=3, top=add("Im", P.b) if P.b == P.a else o, top2=add("Im2", P.b2))
        s.items(c)
        return True

    def items(s, c):
        ses, v, net = c["ses"], c["v"], s.net
        tag = lambda k: {j: net.tags(ses["name"], c["name"], k, s.lk, ses["lk"][j])[0] for j in c["rest"]}
        key = lambda k: {j: net.tags(ses["name"], c["name"], k, ses["lk"][j], s.lk)[1] for j in c["rest"]}
        c["M"], c["K"] = ({k: f(k) for k in ("xi", "xi2", "eta2", "zeta", "eta", "spare")} for f in (tag, key))
        P, part = ses["P"], lambda t, k, i: {j: x[i] for j, x in t[k].items()}
        for i in range(c["shape"][0]):
            ses["att"][c["name"], i] = dict(batch=c, stage=0, hat=c["hat"][i], start2=(c["top2"][i] * Q >> P.a2) - P.lead, **{k: (v[k][i], part(c["M"], k, i), part(c["K"], k, i)) for k in ("xi", "xi2", "eta2", "zeta")}, u=v["u"][i])
        for i in range(c["shape"][1]):
            ses["mask"][c["name"], i] = dict(batch=c, start=(c["top"][i] * Q >> P.a) - P.lead, eta=(v["eta"][i], part(c["M"], "eta", i), part(c["K"], "eta", i)))

    @step("name")
    def batch_check(s, name):
        """Steps 7 and 8 as ideal tests on what the verifier forms, then the hash of step 9."""
        c = s.ctx(name)
        ses = c["ses"]
        if c["stage"] != 3:
            raise Refused("order")
        s.check(ses, last_test=lambda: s.net.sums_true(ses, c), tie=lambda: all(s.net.tied(ses, c, j) for j in c["rest"]), ranges=lambda: all(s.net.small(ses, c, j) for j in c["rest"]))
        c.update(stage=4, digest=H(c["g"], c["hat"], c["o"], {**c["shown"], c["me"]: {k: c["v"][k] for k in c["shown"][c["rest"][0]]}}))
        for j in c["rest"]:
            s.send(ses, j, ("pass", name), c["digest"])
        return True

    @step("name")
    def batch_pass(s, name):
        c = s.ctx(name)
        if c["stage"] != 4:
            raise Refused("order")
        got = [s.heard(c["ses"], j, ("pass", name)) for j in c["rest"]] if s.keeps("echo") else []
        s.check(c["ses"], echo=all(x == c["digest"] for x in got))
        c["stage"] = 5
        return True


class Ideal(World):
    def generated(n, lks, T, dealers):
        """Key generation: the key is uniform if one dealer is honest, and else the dealers know it."""
        if ("gen", dealers) not in n.ideal:
            n.key = stock_key(n.rng)
            n.leak = None if set(dealers) - n.corrupt else n.key.s
            n.ideal["gen", dealers] = records(n, n.key, lks, T)
        return wire(n.ideal["gen", dealers])

    def tags(n, ses, batch, k, owner, verifier):
        if (batch, k, owner, verifier) not in n.ideal:
            x, (d, d2, _) = n.ideal[batch, owner][k], n.ideal[ses, verifier]
            key = n.rng.integers(0, 65536 if k == "zeta" else Q, x.shape)
            n.ideal[batch, k, owner, verifier] = (key ^ gf(x, d2) if k == "zeta" else (key + d * x) % Q), key
        return n.ideal[batch, k, owner, verifier]

    def trees(n, ses, owner, verifier, call):
        u, v = (stream(H(ses, owner, verifier, call), x).integers(0, Q, 3) for x in "uv")
        return u, v, (v - np.array(n.ideal[ses, verifier][2]) * u) % Q

    def top(n, ses, batch, k, bits, top):
        return sum(ses["leaves"][j] * n.ideal[batch, ses["lk"][j]][k] for j in ses["S"]) % 2 ** bits >> bits - top

    def hat(n, ses, batch):
        z = reduce(np.bitwise_xor, [n.ideal[batch, ses["lk"][j]]["zeta"] for j in ses["rest"] + [ses["me"]]])
        return n.top(ses, batch, "I2", ses["P"].B2 + 4, 4) ^ np.stack([nibbles(x) for x in z])

    def spoil(n, batch, lk):
        """The adversary may see all of a batch that nobody has passed, and then nobody passes it."""
        n.ideal["spoiled", batch] = True
        return n.ideal[batch, lk]

    def sums_true(n, ses, c):
        P = ses["P"]
        return ("spoiled", c["name"]) not in n.ideal and (c["g"] == n.top(ses, c["name"], "I", P.B + 3, 3)).all() and (c["hat"] == n.hat(ses, c["name"])).all() and (P.b == P.a or (c["o"] == n.top(ses, c["name"], "Im", P.b, P.a)).all())

    def small(n, ses, c, j): return all(0 <= n.ideal[c["name"], ses["lk"][j]][k].min() and n.ideal[c["name"], ses["lk"][j]][k].max() < top for k, top in (("u", 8), ("u2", 16)))

    def tied(n, ses, c, j):
        v, P, first = n.ideal[c["name"], ses["lk"][j]], ses["P"], j == ses["S"][0]
        X2 = (16 * apply(ses["rec"]["A"], v["Y"] - first * (2 * G * c["g"] + P.c0)) + v["u2"] + first * P.o) % (16 * Q)
        return ((v["xi"] == (8 * v["Y"] + v["u"]) % Q).all() and (v["xi2"] == X2 % Q).all() and near(8 * v["Y"] + v["u"] + first * P.sigma, v["I"], P.B, 8) and near(X2 + first * P.sigma2, v["I2"], P.B2, 16)
                and near(v["eta"], c["shown"][j].get("Im", v["Im"]), P.b, 1) and near(v["eta2"], c["shown"][j]["Im2"], P.b2, 1))
