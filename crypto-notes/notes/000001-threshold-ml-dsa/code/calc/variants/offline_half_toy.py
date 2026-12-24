"""An offline half: a toy at full size whose parties take messages and make their tests.

A key maker, a dealer, holders, a coordinator and a verifier are objects whose steps read messages and their own stores only. A link names its sender and is private,
but the network can deliver a message again. Nonces are rounded normal vectors, Acc is a float, and OpenSSL's verifier judges signatures.
The four honest runs that count signatures score all 8,192 offsets. All other runs use two cheap builds that rank offsets in a fixed order. Equal calls of the draws are computed once.
Each play runs under all rules, where it must fail, and with the rule of its row dropped, where it must work.
Run: python3 offline_half_toy.py
"""
import functools, heapq, itertools, math
import numpy as np
from collections import namedtuple
from _fips204 import Q, G1, BETA, OMEGA, intt, expand_a, sample_in_ball, centre, high_bits, power2round, pk_encode, message_rep, challenge, sig_encode
from _inputs_kit import Net, Party, Refused, step, controls, wire, flow, rising
from cryptography.hazmat.primitives.asymmetric import mldsa

P, VAR, CELL, CAPC = 240 * Q * 2**13 + 1, 472433829120, 2**37, 1250
SETS = {"narrow": dict(g=(16, 20), se=(3981, 2845), lo=1558256190231, hi=10301429189452, cap=(6567000, 2600 * 10**9)),
        "small": dict(g=(5, 20), se=(11432, 1810), lo=1341888974713, hi=10705314658420, cap=(25 * 181888, 625 * 3184000000))}
PROFILES = {(1, "narrow", 165000), (1, "small", 2**19), (1, "narrow", 16)}      # version, set, M. Only the toy admits the last, for one play.
ROWS = {(4, 32, 9339, 7476), (8, 64, 6252, 5003), (16, 128, 4702, 3762), (8, 3, 6252, 5003)}      # mean draws, cap, widths. Only the toy admits the last, for a run in which places end.
ROW, WEAK, LAST = (8, 64, 6252, 5003), (0, 64, 0.1, 0.1), 2**64 - 1             # WEAK draws no nonce and accepts it
TH = [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929, 34757904388039, 34331561979729,
      33479753327689, 31783118078596, 28444844837152, 22182373592940, 14379542418763, 2514429550063]
G = lambda *a, n=64: flow(n, *a)
gen = lambda *a: np.random.default_rng(list(G(*a, n=32)))
parts = lambda pair: np.repeat(pair, (5, 6))[:, None]
conj = lambda a: np.concatenate([a[:1], -a[:0:-1]])
rd = lambda w: ((w % Q * 2**15 + Q) // (2 * Q)) % 2**14
mp = lambda a, b: (np.array(a, dtype=object) * np.array(b, dtype=object) % P).astype(np.int64)
mv = lambda m, h: (np.array(m, dtype=object).dot(np.array(h, dtype=object)) % P).astype(np.int64)
limbs = lambda b: [int.from_bytes(b, "little") >> (43 * i) & (2**43 - 1) for i in range(12)]
xor = lambda *a: np.bitwise_xor.reduce([np.frombuffer(x, dtype=np.uint8) for x in a]).tobytes()
TW = np.exp(1j * np.pi * np.arange(256) / 256)
fft, ifft = lambda a: np.fft.fft(a * TW, axis=-1), lambda a: (np.fft.ifft(a, axis=-1) / TW).real
LO = np.arange(120) * CELL
HI = np.minimum(LO + CELL, P)
PEN = (np.maximum(0, np.abs((np.arange(1024) + 512) % 1024 - 512) - 390)**2).astype(np.int32)
ident = lambda sk: flow(32, "sig", sk)
pub, lasting = lambda key: flow(32, "link", key), lambda sk: flow(32, "lasting", sk)      # the public end of a link; a key for links that comes from the identity, as corrupt parties use


def nmul(a, b):
    c = np.convolve(a, b)
    return c[:256] - np.append(c[256:], 0)
def shift(v, j):
    s, j = 1 - 2 * (j // 256 % 2), j % 256
    return s * np.concatenate([-v[..., 256 - j:], v[..., :256 - j]], axis=-1)
def cmul(c, v): return sum((c[i] * shift(v, i) for i in np.nonzero(c)[0]), 0 * v)
def adm(S, v):
    up, dn = (v - LO) % P, (v - HI + 1) % P
    return (S["lo"] <= dn) & (dn <= up) & (up < S["hi"])
def gram(s, g): return sum(g[i >= 5]**2 * nmul(s[i], conj(s[i])) for i in range(11))[:128]
def on(net, rule):
    """For rules on how a value is formed. The adversary forms it in the same way."""
    net.met.add(rule)
    return rule not in net.drop
def held(table, key):
    if key not in table:
        raise Refused("not held")
    return table[key]


@functools.lru_cache(6)
def tables(rho):
    """The columns of A by coefficient, whose products are exact in doubles, and the rounded images of the offsets."""
    Ac = centre(intt(expand_a(rho)))
    cols = np.array([shift(Ac[:, j], i).ravel() for j in range(5) for i in range(256)])
    return cols.astype(float), rd(np.concatenate([cols[:256], -cols[:256]])).astype(np.int16), rd(cols[256:272]).astype(np.int16)
def times(rho, y): return (y.reshape(y.shape[:-2] + (1280,)).astype(float) @ tables(rho)[0]).astype(np.int64) % Q
def image(rho, v): return (times(rho, v[..., :5, :]) + v[..., 5:, :].reshape(v.shape[:-2] + (1536,))) % Q
@functools.lru_cache(64)
def half(seed, pset):
    for n in itertools.count():
        s = gen("half", seed, n).integers(-4, 5, (11, 256))
        gm = gram(s, SETS[pset]["g"])
        if gm[0] <= SETS[pset]["cap"][0] and (gm[1:]**2).sum() <= SETS[pset]["cap"][1]:
            return s
def pk_of(d): return pk_encode(d["rho"], power2round((d["tD"] + d["tH"]) % Q)[0])
def t1_of(pk): return (np.unpackbits(np.frombuffer(pk[32:], np.uint8), bitorder="little").reshape(-1, 10).astype(np.int64) << np.arange(10)).sum(1).reshape(6, 256)
def verify(pk, msg, sig):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
        return True
    except Exception:
        return False
def offset(k):
    o = np.zeros((5, 256), dtype=np.int64)
    o[0], o[1] = shift(np.eye(1, 256, dtype=np.int64)[0], k % 512), shift(np.eye(1, 256, dtype=np.int64)[0], k // 512)
    return o
def cc_of(c): return np.append(0, 2 * nmul(c, conj(c))[1:128])


def ranked(build, rho, p):
    if build != "full":
        return range(16) if build == "plain" else range(16, 32)
    _, R0, R1 = tables(rho)
    sc = np.concatenate([PEN[(p[None] + R1[h] + R0) & 1023].sum(1) for h in range(16)])
    return np.lexsort((np.arange(8192), sc))[:16]
def pick(build, rho, mu, p):
    _, R0, R1 = tables(rho)
    for k in ranked(build, rho, p.astype(np.int16)):
        w1 = ((p + R0[k % 512] + R1[k // 512] + 512) % 2**14 // 1024).reshape(6, 256)
        ct = challenge(mu, w1)
        c = sample_in_ball(ct)
        if (cc_of(c)**2).sum() <= 4 * CAPC:
            return k, w1, ct, c
MEMO = {}
def draws(kH, seed, rq, mu, wt, row, build, rho, test=True, fault=False):
    """The block Draws. A fault leaves c sH out of pay."""
    key = G(kH, seed, rq, mu, wt, row, build, rho, test, fault)
    if key not in MEMO:
        len(MEMO) < 3000 or MEMO.clear()
        MEMO[key], sH, sg, refused = None, half(seed, "narrow"), parts(row[2:]), []
        for k in range(row[1]):
            if k % 8 == 0:
                ys = np.array([np.rint(gen("draw", kH, rq, j).normal(0, 1, (11, 256)) * sg) for j in range(k, k + 8)]).astype(np.int64)
                ws = rd(image(rho, ys))
            y, pk_ = ys[k % 8], pick(build, rho, mu, (wt + ws[k % 8]) % 2**14)
            if pk_:
                o, w1, ct, c = pk_
                nu = cmul(c, sH)
                pay = y[:5] + nu[:5] * (not fault) + offset(o)
                if not test or gen("coin", kH, rq, k).random() * row[0] <= math.exp(-float(((2 * y * nu + nu * nu) / (2 * sg**2)).sum())):
                    MEMO[key] = dict(ct=ct, c=c, pay=pay, par=np.packbits(w1.ravel() % 2, bitorder="little").tobytes(), pd=G("pay", rq, ct, pay), k=k, refused=refused)
                    break
                refused.append((ct, pay))
    return MEMO[key]


def rule_of(gid, build): return G("rule", gid, build)
def rq_of(net, rule, name, a, msg, dg):
    return G("rq", rule * on(net, "rule in rq"), (name, a) * on(net, "names in rq"), msg * on(net, "message in rq"), dg * on(net, "digest in rq"))
def pad_w(net, name, a, k): return np.frombuffer(G("hide", (name, a) * on(net, "names in pad"), k, n=3072), np.uint16).astype(np.int64) & 0x3fff
def dg_of(net, name, a, k, ct): return G("dg", (name, a) * on(net, "names in digest"), k, ct)
def pad_z(name, a, kap, M): return gen("pad", name, a, kap).integers(0, M, (5, 256))
def nonce_key(net, gid, rec): return G("nonce key", rec["seed"], gid, n=32) if on(net, "nonce key formed") else rec["kH"]
def zeta(net, kH, rq, d, i, T, M, build):
    """The build "other" cuts the streams one value later."""
    f = lambda j: gen("share", kH, rq, d["pd"] * on(net, "pd in masks"), j % T).integers(0, M, 1281)[int(build == "other"):][:1280].reshape(5, 256)
    return ((f(i) - f(i + 1)) * on(net, "masks") + d["pay"] * (i == 0)) % M
@functools.lru_cache(256)
def of_set(seed, name, M):
    r = gen("set", seed, name)
    f = lambda *sh: r.integers(0, P, sh)
    return dict(D=f(5), Dh=f(5, 12), O=f(5, 12), G=f(128), DG=f(128, 5), s=r.integers(0, M, (5, 256)))
@functools.lru_cache(256)
def of_attempt(seed, name, a, M):
    r = gen("attempt", seed, name, a)
    f = lambda *sh: r.integers(0, P, sh)
    return dict(kw=r.bytes(32), u=f(256), rho=f(1), Du=f(256, 5), m=f(5), K=f(120, 5), R=f(5), y=r.integers(0, M, (5, 256)))
def m2(x, y, c): return int((-12 * ((c @ x["u"] + cc_of(c) @ y["G"]) % P) + x["rho"][0]) % P)
def m3(net, S, x, y, c, v, dg, rq):
    o = x["R"] + x["K"][adm(S, v % P)].sum(0) + mv(y["O"], limbs(rq)) * on(net, "tag on rq")
    if on(net, "tag on v"):
        o = o - 12 * ((c @ x["Du"] + cc_of(c) @ y["DG"]) % P) + x["m"] - mp(y["D"], v) - mv(y["Dh"], limbs(dg)) * on(net, "tag on digest")
    return o % P
def m4(x, y, c): return x["y"] + cmul(c, y["s"])
def entry(net, d, sD, name, a, seeds, r, fault=False):
    """What a dealer writes for one attempt, from its draws r."""
    S, M = SETS[d["set"]], d["M"]
    g, gm = parts(S["g"]), gram(sD, S["g"])
    x = np.rint(r.normal(0, math.sqrt(VAR), (11, 256))).astype(np.int64)
    x[0, 0] += 1000 * fault
    y = np.rint(x / (2 * g) + r.normal(0, 1, (11, 256)) * parts(S["se"])).astype(np.int64)
    u, t = sum(g[i] * nmul(x[i], conj(sD[i])) for i in range(11)) % P, r.integers(0, 2**46, 12)
    E = sum(2**(31 + i) * int(t[i] < TH[i]) for i in range(11)) + 2**42 * (int(t[11] < TH[11]) + int(t[11] < TH[12])) + int(r.integers(0, 2**31, 4).sum())
    mask, kap = int(r.integers(0, P)), r.integers(0, P, 5)
    rho = (E + mask - 588 * int(gm[0])) % P
    X, Y = [of_attempt(z, name, a, M) for z in seeds], [of_set(z, name, M) for z in seeds]
    sm = lambda Z, k, m=P: sum(z[k] for z in Z) % m
    D, K = sm(Y, "D"), np.zeros((120, 5), dtype=np.int64)
    K[mask // CELL] = (kap - sm(X, "R")) % P
    kw = xor(*[z["kw"] for z in X])
    ct = rd(image(d["rho"], y)) ^ pad_w(net, name, a, kw)
    dg = dg_of(net, name, a, kw, ct)
    net.cell[name, a] = mask // CELL      # for the judge of a play only
    return dict(alpha=a, ct=ct, dg=dg, dk=G("release", name, a, kap, n=32), u=(u - sm(X, "u")) % P, rho=(rho - sm(X, "rho")) % P, R=0 * kap, Du=(mp(u[:, None], D[None]) - sm(X, "Du")) % P,
                m=(mp(rho, D) + mv(sm(Y, "Dh"), limbs(dg)) * on(net, "tag on digest") - sm(X, "m")) % P, K=(K - sm(X, "K")) % P, y=(y[:5] + pad_z(name, a, kap, M) - sm(X, "y", M)) % M)


def lift(d, zs, c, par):
    """Lifts by one modulus, likeliest first, tested on the parity of the first row."""
    M, S, cols = d["M"], SETS[d["set"]], tables(d["rho"])[0]
    var = VAR / 4 / S["g"][0]**2 + S["se"][0]**2 + d["row"][2]**2
    res = centre(zs, M).ravel()
    alt = res - np.where(res > 0, M, -M)
    cost = (alt.astype(float)**2 - res.astype(float)**2) / (2 * var)
    idx = np.argsort(cost)[:40]
    base, heap = (times(d["rho"], res.reshape(5, 256))[:256] - cmul(c, t1_of(pk_of(d))[0] << 13)) % Q, [(0.0, ())]
    col = [(alt[j] - res[j]) * cols[j, :256].astype(np.int64) % Q for j in idx]
    for tr in range(1, 3001):
        w, sub = heapq.heappop(heap)
        if (high_bits(base + sum(col[j] for j in sub)) % 2 != par[:256]).sum() < 60:
            res[idx[list(sub)]] = alt[idx[list(sub)]]
            return res.reshape(5, 256), tr
        nx = sub[-1] + 1 if sub else 0
        if nx < 40:
            heapq.heappush(heap, (w + cost[idx[nx]], sub + (nx,)))
            if sub:
                heapq.heappush(heap, (w - cost[idx[sub[-1]]] + cost[idx[nx]], sub[:-1] + (nx,)))
    return None, tr
def bits(par): return np.unpackbits(np.frombuffer(par, np.uint8), bitorder="little").astype(np.int64)
def assemble(pk, ct, z, par):
    h = high_bits(times(pk[:32], z) - cmul(sample_in_ball(ct), t1_of(pk) << 13).ravel()) % 2 != par
    return sig_encode(ct, z, h.reshape(6, 256)) if h.sum() <= OMEGA and np.abs(z).max() < G1 - BETA else None
def joined(pieces, n):
    out = bytearray(n)
    for i, b in enumerate(pieces):
        out[i::len(pieces)] = b
    return bytes(out)


class World(Net):
    """Links, the public store, the copies that operators guard and the count of approvals."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.box, n.store, n.cell, n.yes, n.copies = {}, {}, {}, {}, {}

    def seal(n, sk, link, **body):
        h = n.rng.bytes(16)
        n.box[h] = (ident(sk), link, wire(body))
        return h

    def open(n, key, h):
        frm, link, body = held(n.box, h)
        if link != pub(key):
            raise Refused("link")
        return frm, wire(body)


def form(s, d):
    if d.keys() != FIELDS:
        raise Refused("fields")
    s.need(listed_profile=(d["version"], d["set"], d["M"]) in PROFILES, listed_row=d["row"] in ROWS, sizes=2 <= d["T"] <= d["N"] == len(d["holders"]),
           distinct_holders=len(set(d["holders"])) == len(d["holders"]), dealer_apart=d["dealer"] not in d["holders"])
FIELDS = {"version", "N", "T", "holders", "dealer", "set", "M", "row", "rho", "tD", "tH"}


def stamp(store): return dict(store, digest=G("store", {k: v for k, v in store.items() if k != "digest"}, n=32))
def act(*fields):
    """A step of a party that has made or loaded its store."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **msg):
            s.need(refused_load=not s.halted)
            return f(s, **msg)
        return step(*fields)(run)
    return mark


class Role(Party):
    """The dealer or a holder. Its operator names its identity and the key maker. Its store has the key of its link, one record for each gid, and each gid that it has ever held."""

    def __init__(s, net, sk, maker):
        super().__init__(net, ident(sk))
        s.sk, s.maker, s.keys, s.gids, s.lk, s.places, s.keep, s.halted, s.disk, s.old = sk, maker, {}, [], None, {}, False, True, None, {}

    link = property(lambda s: pub(s.lk))
    def save(s): s.disk = stamp(wire(dict(owner=s.name, lk=s.lk, keys=s.keys, gids=s.gids, places=s.places if s.keep else {})))
    @step()
    def make_store(s):
        s.old = s.disk["keys"] if s.disk and not s.keeps("old store goes") else {}
        s.keys, s.gids, s.places, s.halted, s.lk = {}, [], {}, False, s.fresh() if s.keeps("new link") else lasting(s.sk)
        s.save()
        return s.link
    def mail(s, mail, then):
        frm, body = s.net.open(s.lk, mail)
        return then(frm=frm, **body)
    def write(s, rec):
        s.own(rec)
        gid = G("gid", rec["dsc"])
        s.need(record_once=gid not in s.gids)
        s.keys[gid] = rec
        s.gids.append(gid)
        s.save()
        return gid
    @act("mail")
    def take_key(s, mail): return s.mail(mail, s.key)
    def made(s, frm, **rec):
        s.need(maker=frm == s.maker)
        form(s, rec["dsc"])
        s.need(maker_apart=frm != rec["dsc"]["dealer"])
        return s.write(s.blank(**rec))
    @act("gid")
    def copy(s, gid): return {k: v for k, v in held(s.keys, gid).items() if k in ("dsc", "number", "seed", "kH")} | dict(gid=gid)
    @act("gid", "dsc", "seed", "number?", "kH?")
    def take_copy(s, gid, **rec):
        s.need(gid_of_a_copy=G("gid", rec["dsc"]) == gid)
        form(s, rec["dsc"])
        return s.write(s.blank(**rec) | s.old.get(G("gid", rec["dsc"]), {}) | rec)
    @step("store")
    def load(s, store):
        s.keys, s.gids, s.places, s.halted = {}, [], {}, True
        if store.keys() != {"owner", "lk", "keys", "gids", "places", "digest"}:
            raise Refused("fields")
        s.lk = None if s.keeps("refused values") else store["lk"]
        s.need(store_digest=lambda: stamp(store)["digest"] == store["digest"], owner=store["owner"] == s.name)
        for gid, rec in store["keys"].items():
            s.need(gid_at_load=lambda: G("gid", rec["dsc"]) == gid)
            form(s, rec["dsc"])
            s.own(rec)
        s.lk, s.keys, s.gids, s.halted = store["lk"], store["keys"], store["gids"], False
        s.places = store["places"]
        s.save()
        return True
    @act("gid")
    def leave(s, gid):
        held(s.keys, gid)
        s.places = {q: r for q, r in s.places.items() if r["name"][0] != gid}
        s.keys.pop(gid)
        s.keeps("gid stays") or s.gids.remove(gid)
        s.save()


class Reader(Party):
    """A verifier or a coordinator. It keeps no store. Its caller names the key maker and each gid."""

    def __init__(s, net, sk, maker):
        super().__init__(net, ident(sk))
        s.maker, s.keys = maker, {}
    @step("gid", "dsc")
    def take(s, gid, dsc):
        form(s, dsc)
        s.need(gid_of_description=G("gid", dsc) == gid, maker_apart=dsc["dealer"] != s.maker)
        s.keys[gid] = dsc


class Verifier(Reader):
    @step("gid", "msg", "sig")
    def check(s, gid, msg, sig): return any(verify(pk_of(d), msg, sig) for d in ([held(s.keys, gid)] if s.keeps("verifier picks gid") else s.keys.values()))


class Maker(Party):
    def __init__(s, net, sk):
        super().__init__(net, ident(sk))
        s.sk, s.links, s.kept = sk, {}, None
    @step("name", "link")
    def take_link(s, name, link): s.links[name] = link
    @step("version", "N", "T", "holders", "dealer", "set", "M", "row", "links?")
    def make(s, links=None, **d):
        form(s, d | dict.fromkeys(("rho", "tD", "tH")))
        s.need(maker_apart=d["dealer"] != s.name)
        to = lambda x: held(s.links if s.keeps("maker links") or links is None else links, x)
        if s.keeps("fresh seeds") or not s.kept:
            s.kept = [s.fresh() for _ in range(4)]
        rho, sD, sH, kH = s.kept
        d.update(rho=rho, tD=image(rho, half(sD, d["set"])), tH=image(rho, half(sH, "narrow")))
        more = {} if on(s.net, "nonce key formed") else dict(kH=kH)
        mail = [(d["dealer"], s.net.seal(s.sk, to(d["dealer"]), dsc=d, seed=sD))]
        return dict(dsc=d, gid=G("gid", d), mail=mail + [(h, s.net.seal(s.sk, to(h), dsc=d, number=j, seed=sH, **more)) for j, h in enumerate(d["holders"], 1)])


class Dealer(Role):
    fault = False

    def own(s, rec):
        d = rec["dsc"]
        s.need(own_line=d["dealer"] == s.name, image=lambda: (image(d["rho"], half(rec["seed"], d["set"])) == d["tD"]).all())
    def blank(s, dsc, seed): return dict(dsc=dsc, seed=seed, secret=s.fresh(), sets={}, links={})
    def seeds(s, rec, name): return [G("party", rec["secret"], name, i, n=32) for i in range(len(name[2]))]
    @step("frm", "dsc", "seed")
    def key(s, **msg): return s.made(**msg)
    @act("gid", "number", "link")
    def take_link(s, gid, number, link):
        rec = held(s.keys, gid)
        s.need(dealer_members=1 <= number <= rec["dsc"]["N"])
        rec["links"][number] = link
        s.save()
        return [] if s.keeps("no old seed") else [s.net.seal(s.sk, link, name=nm, seed=s.seeds(rec, nm)[nm[2].index(number)]) for nm in rec["sets"] if number in nm[2]]
    @act("name")
    def end_set(s, name):
        sets = held(s.keys, name[0])["sets"]
        held(sets, name)
        del sets[name]
        s.save()
    @act("gid", "S", "T?", "links?", "ident?")
    def serve(s, gid, S, T=None, links=None, ident=bytes(32)):
        rec = held(s.keys, gid)
        d = rec["dsc"]
        T = d["T"] if s.keeps("T formed") or T is None else T
        s.need(dealer_size=len(S) == T, dealer_distinct=len(set(S)) == len(S), dealer_members=all(1 <= j <= d["N"] for j in S))
        to = [held(rec["links"], j) for j in S] if s.keeps("dealer links") or links is None else links
        name = (gid, s.name, S, s.fresh() if s.keeps("fresh identifier") else ident)
        seeds, sD, M = s.seeds(rec, name), half(rec["seed"], d["set"]), d["M"]
        Y, gm, zero = [of_set(z, name, M) for z in seeds], gram(sD, SETS[d["set"]]["g"]), of_set(b"", name, M)
        sm = lambda k, m=P: sum((y[k] for y in Y), 0 * zero[k]) % m
        rec["sets"].setdefault(name, [])
        s.save()
        s.net.store[name] = dict(D=0 * sm("D"), Dh=0 * sm("Dh"), O=-sm("O") % P, G=(gm - sm("G")) % P, DG=(mp(gm[:, None] % P, sm("D")[None]) - sm("DG")) % P, s=(sD[:5] - sm("s", M)) % M)
        return dict(name=name, mail=[s.net.seal(s.sk, x, name=name, seed=z) for x, z in zip(to, seeds)])
    @act("name", "alpha")
    def deal(s, name, alpha):
        rec = held(s.keys, name[0])
        dealt = held(rec["sets"], name) if s.keeps("served set") else rec["sets"].setdefault(name, [])
        s.need(ranges=0 < alpha <= LAST, deal_once=alpha not in dealt)
        dealt.append(alpha)
        s.save()
        s.net.store[name, alpha] = entry(s.net, rec["dsc"], half(rec["seed"], rec["dsc"]["set"]), name, alpha, s.seeds(rec, name), gen("deal", rec["secret"], name, alpha), s.fault)
        return True


class Holder(Role):
    """keep: records of places are kept as marks are. fault: the next run of the draws errs."""
    fault = False

    def __init__(s, net, sk, maker, app, build="plain", keep=False):
        super().__init__(net, sk, maker)
        s.app, s.build, s.keep = app, build, keep
    def own(s, rec):
        d = rec["dsc"]
        s.need(own_line=dict(enumerate(d["holders"], 1)).get(rec["number"]) == s.name, image=lambda: (image(d["rho"], half(rec["seed"], "narrow")) == d["tH"]).all())
    def blank(s, dsc, number, seed, kH=None): return dict(dsc=dsc, number=number, seed=seed, kH=kH, sets={}, last=LAST)
    @step("frm", "dsc", "number", "seed", "kH?")
    def key(s, **msg): return s.made(**msg)
    @act("gid", "last")
    def limit(s, gid, last):
        held(s.keys, gid)["last"] = last
        s.save()
    @act("name")
    def end_set(s, name):
        sets = held(s.keys, name[0])["sets"]
        held(sets, name)
        s.places = {q: r for q, r in s.places.items() if r["name"] != name}
        sets[name].pop("seed", None) if s.keeps("name stays") else sets.pop(name)
        s.save()
    @step("gid", "msg")
    def approve(s, gid, msg):
        s.app.add((gid, msg))
        s.net.yes.setdefault((gid, msg), set()).add(s.name)
    def approved(s, gid, msg): return (gid, msg) in s.app if s.keeps("approval names gid") else msg in {m for _, m in s.app}
    @act("mail")
    def take_seed(s, mail): return s.mail(mail, s.seed)
    @step("frm", "name", "seed", "T?")
    def seed(s, frm, name, seed, T=None):
        gid, dealer, S, idn = name
        rec = held(s.keys, gid)
        d = rec["dsc"]
        T = d["T"] if s.keeps("T formed") or T is None else T
        s.need(ranges=len(seed) == len(idn) == 32, seed_from_dealer=frm == dealer == d["dealer"], holder_size=len(S) == T, holder_distinct=len(set(S)) == len(S),
               holder_members=all(1 <= j <= d["N"] for j in S), in_list=rec["number"] in S, name_once=name not in rec["sets"])
        rec["sets"][name] = dict(seed=seed, mark=0)
        s.save()
        return True
    @act("name", "msg", "places")
    def request(s, name, msg, places):
        rec = held(s.keys, name[0])
        st, als, rule = held(rec["sets"], name), [a for a, _ in places], rule_of(name[0], s.build)
        s.need(ranges=len(places) > 0 and all(0 < a <= LAST and len(dg) == 64 for a, dg in places), approval_first=lambda: s.approved(name[0], msg),
               mark=lambda: held(dict(enumerate(als)), 0) > st["mark"], rising=rising(als), last_number=lambda: als[-1] <= rec["last"])
        held(st, "seed")
        st["mark"] = als[-1]
        for a, dg in places:
            s.places[rq_of(s.net, rule, name, a, msg, dg)] = dict(name=name, a=a, dg=dg, msg=msg, rule=rule, step=1)
        if s.keeps("mark on disk"):
            s.save()
        return [of_attempt(st["seed"], name, a, rec["dsc"]["M"])["kw"] for a in als]
    def place(s, rq, pos=None, alpha=None, test="rule in the record"):
        r = held(s.places, rq)
        if s.keeps(test) and r["rule"] != rule_of(r["name"][0], s.build):
            del s.places[rq]
            s.keep and s.save()
            raise Refused(test)
        rec, S = held(s.keys, r["name"][0]), r["name"][2]
        sd, M, a = held(held(rec["sets"], r["name"]), "seed"), rec["dsc"]["M"], r["a"] if s.keeps("number from record") or alpha is None else alpha
        if s.keeps("own position") or pos is None:
            pos = held({j: i for i, j in reversed(list(enumerate(S)))}, rec["number"])
        return r, rec, rec["dsc"], pos, of_attempt(sd, r["name"], a, M), of_set(sd, r["name"], M)
    @act("rq", "k", "ct", "pos?", "T?", "msg?", "dg?", "pk?", "row?")
    def step2(s, rq, k, ct, pos=None, T=None, msg=None, dg=None, pk=None, row=None):
        r, rec, d, i, x, y = s.place(rq, pos)
        take = lambda rule, given, own: own if s.keeps(rule) or given is None else given
        msg, dg, pk, row = take("message from record", msg, r["msg"]), take("digest from record", dg, r["dg"]), take("key from description", pk, pk_of(d)), take("row from description", row, d["row"])
        s.need(step_2_once=r["step"] == 1, ranges=len(k) == 32 and ct.shape == (1536,) and 0 <= ct.min() and ct.max() < 2**14, digest_test=lambda: dg_of(s.net, r["name"], r["a"], k, ct) == dg)
        wt = (ct[:1536] ^ pad_w(s.net, r["name"], r["a"], k)) % 2**14
        out = draws(nonce_key(s.net, r["name"][0], rec), rec["seed"], rq, message_rep(pk, msg), wt, row, s.build, pk[:32], s.keeps("holders' test"), s.fault)
        s.fault = False
        if out is None:
            del s.places[rq]
            s.keep and s.save()
            return dict(end=True)
        r.update(step=2, **{f: out[f] for f in ("ct", "c", "pay", "par", "pd")})
        s.keep and s.save()
        return dict(v=m2(x, y, r["c"]), ct=r["ct"][i::take("T at signing", T, d["T"])], **({} if s.keeps("refused stay inside") else dict(refused=out["refused"])))
    @act("rq", "v")
    def step3(s, rq, v):
        r, rec, d, i, x, y = s.place(rq)
        c = held(r, "c")
        if not s.keeps("approval first") and not s.approved(r["name"][0], r["msg"]):
            raise Refused("approval late")
        s.need(step_3_once=r["step"] == 2, ranges=0 <= v < P)
        r["step"] = 3
        if s.keeps("record before message") and s.keep:
            s.save()
        return m3(s.net, SETS[d["set"]], x, y, c, v, r["dg"], rq)
    @act("rq", "pos?", "T?", "alpha?", "M?")
    def step4(s, rq, pos=None, T=None, alpha=None, M=None):
        r, rec, d, i, x, y = s.place(rq, pos, alpha, "rule before step 4")
        c, T = held(r, "c"), d["T"] if s.keeps("T at signing") or T is None else T
        s.need(masks_up_to_T=i < T)      # the block gives masks for T positions; without this test zeta reads a position modulo T
        z = m4(x, y, c) + zeta(s.net, nonce_key(s.net, r["name"][0], rec), rq, r, i, T, d["M"], s.build)
        return dict(z=z % (d["M"] if s.keeps("modulus from description") or M is None else M), par=r["par"][i::T])


class Coordinator(Reader):
    """An honest coordinator. It holds no secret. Its caller names the revision, the set, the message and the numbers."""

    @step("build", "name", "msg", "numbers", "header", "entries")
    def ask(s, build, name, msg, numbers, header, entries):
        d = held(s.keys, name[0])
        s.need(entry_number=[e["alpha"] for e in entries] == numbers)
        rule = rule_of(name[0], build)
        s.run = dict(d=d, name=name, msg=msg, y=header, at=[dict(e=e, rq=rq_of(s.net, rule, name, e["alpha"], msg, e["dg"])) for e in entries])
        return dict(name=name, msg=msg, places=[(e["alpha"], e["dg"]) for e in entries])
    def all(s, replies):
        if len(replies) != s.run["d"]["T"] or any(r is None for r in replies):
            raise Refused("count")
    @step("replies")
    def join1(s, replies):
        s.all(replies)
        return [dict(rq=p["rq"], k=xor(*[r[n] for r in replies]), ct=p["e"]["ct"]) for n, p in enumerate(s.run["at"])]
    @step("n", "replies")
    def join2(s, n, replies):
        s.all(replies)
        p = s.run["at"][n]
        if all("v" in r for r in replies):
            p["ct"] = joined([r["ct"] for r in replies], 48)
            p["c"] = sample_in_ball(p["ct"])
            p["v"] = (sum(r["v"] for r in replies) + m2(p["e"], s.run["y"], p["c"])) % P
            return dict(rq=p["rq"], v=p["v"])
    @step("n", "replies")
    def join3(s, n, replies):
        s.all(replies)
        p, R = s.run["at"][n], s.run
        p["kap"] = (sum(replies) + m3(s.net, SETS[R["d"]["set"]], p["e"], R["y"], p["c"], p["v"], p["e"]["dg"], p["rq"])) % P
        passed = G("release", R["name"], p["e"]["alpha"], p["kap"], n=32) == p["e"]["dk"]
        return dict(rq=p["rq"]) if passed or not s.keeps("release digest") else None
    @step("n", "replies")
    def join4(s, n, replies):
        s.all(replies)
        p, R = s.run["at"][n], s.run
        d, par = R["d"], bits(joined([r["par"] for r in replies], 192))
        z, s.trials = lift(d, sum(r["z"] for r in replies) + m4(p["e"], R["y"], p["c"]) - pad_z(R["name"], p["e"]["alpha"], p["kap"], d["M"]), p["c"], par)
        sig = z is not None and assemble(pk_of(d), p["ct"], z, par)
        s.need(final_check=lambda: not sig or verify(pk_of(d), R["msg"], sig))
        return sig or None


def again(p, store, **how):
    """A new process of the same party on this store."""
    q = Holder(p.net, p.sk, p.maker, p.app, how.get("build", p.build), p.keep) if isinstance(p, Holder) else Dealer(p.net, p.sk, p.maker)
    q.load(store=store)
    q.disk = q.disk if not q.halted else store
    return q
def anew(p):
    """The operator makes a new store and gives its copies. Gives the new link."""
    link = p.make_store()
    [p.take_copy(**rec) for rec in p.net.copies.get(p.name, {}).values()]
    return link


class Group:
    """One key. bad holds the numbers of corrupt holders (case A), or the dealer is corrupt (case B). The adversary reads the mail of corrupt parties only.
    The group also plays the operators, and the caller that hands gid from the key maker to coordinator and verifier."""

    def __init__(W, net, N=3, T=2, bad=(), fallen=False, build="plain", keep=False, share=None, hold=False, **change):
        W.net, W.build, W.a, W.bad = net, build, 0, ["adv", *bad] + ["dealer"] * fallen
        if share:
            W.sk, W.maker, W.co, W.ver = dict(share.sk), share.maker, share.co, share.ver
        else:
            W.sk = {x: net.pair("sig")[0] for x in ["maker", "dealer", "co", "ver", "adv"] + list(range(1, N + 1))} | change.get("sk", {})
            W.maker = Maker(net, W.sk["maker"])
            W.readers()
        W.sk.update(change.pop("sk", {}))
        W.h = share.h if share and not bad else {j: Holder(net, W.sk[j], W.maker.name, set(), build, keep) for j in range(1, N + 1) if j not in bad}
        W.dealer = None if fallen else share.dealer if share else Dealer(net, W.sk["dealer"], W.maker.name)
        maker, honest = change.pop("maker", None) or W.maker, dict(W.h, dealer=W.dealer)
        for x in ["dealer", *range(1, N + 1)]:
            p = honest.get(x)
            maker.take_link(name=ident(W.sk[x]), link=pub(lasting(W.sk[x])) if not p else p.link if p.disk else p.make_store())
        call = dict(version=1, N=N, T=T, holders=tuple(ident(W.sk[j]) for j in range(1, N + 1)), dealer=ident(W.sk["dealer"]), set="narrow", M=165000, row=ROW)
        made = maker.make(**call | {k: v(W) if callable(v) else v for k, v in change.items()})
        W.ok = made is not None
        if W.ok:
            W.d, W.mail, W.gid, W.pk = made["dsc"], made["mail"], made["gid"], pk_of(made["dsc"])
            W.mine = [W.peek(m) for _, m in W.mail if W.peek(m)]
            W.H = next((b for b in W.mine if "number" in b), None)
            W.sD = next((half(b["seed"], W.d["set"]) for b in W.mine if "seed" in b and "number" not in b), None)
            hold or W.deliver()

    def readers(W): W.co, W.ver = Coordinator(W.net, W.sk["co"], W.maker.name), Verifier(W.net, W.sk["ver"], W.maker.name)
    def peek(W, m):
        for x in W.bad:
            try:
                return W.net.open(lasting(W.sk[x]), m)[1]
            except Refused:
                pass
    def deliver(W, read=True):
        for p in [W.dealer, *W.h.values()]:
            if any([p.take_key(mail=m) for to, m in W.mail if p and to == p.name]):
                W.net.copies.setdefault(p.name, {})[W.gid] = p.copy(gid=W.gid)
        W.links()
        read and [p.take(gid=W.gid, dsc=W.d) for p in (W.co, W.ver)]
    def links(W):
        """The operator of the dealer gives the links that it lacks."""
        for j in range(1, W.d["N"] + 1):
            if W.dealer and j not in W.dealer.keys.get(W.gid, dict(links=[j]))["links"]:
                W.dealer.take_link(gid=W.gid, number=j, link=W.h[j].link if j in W.h else pub(lasting(W.sk[j])))
    def approve(W, msg, who): [W.h[j].approve(gid=W.gid, msg=msg) for j in who]
    def snap(W): return {j: wire(p.disk) for j, p in W.h.items()}
    def back(W, old=None, **how):
        for j, p in W.h.items():
            W.h[j] = again(p, wire((old or {}).get(j, p.disk)), **how)
    def gives(W, t, s1): return s1 is not None and np.abs(s1).max() <= 4 and np.abs(centre(W.d[t] - times(W.d["rho"], s1))).max() <= 4
    def forged(W, msg, sig, bad=0): return bool(sig) and W.ver.check(gid=W.gid, msg=msg, sig=sig) and len(W.net.yes.get((W.gid, msg), ())) + bad < W.d["T"]
    def serve(W, S, hold=False, **more):
        out = W.dealer.serve(gid=W.gid, S=S, **more)
        if out:
            W.name, W.grants, W.known = out["name"], out["mail"], {}
            for i, (j, m) in enumerate(zip(S, out["mail"])):
                if W.peek(m):
                    W.known[i] = W.peek(m)["seed"]
                elif not hold:
                    W.h[j].take_seed(mail=m)
        return out
    def fresh(W):
        W.a += 1
        W.dealer.deal(name=W.name, alpha=W.a)
        return W.a

    def sign(W, msg, n=1, lie=None, log=None):
        """One request of the honest coordinator, for n places, to the honest set W.name."""
        numbers, ps, co = [W.fresh() for _ in range(n)], [W.h[j] for j in W.name[2]], W.co
        entries = [W.net.store.get((W.name, a)) for a in numbers]
        req = all(entries) and co.ask(build=W.build, name=W.name, msg=msg, numbers=numbers, header=W.net.store[W.name], entries=(lie or {}).get("entries", lambda e: e)(entries))
        opened = req and co.join1(replies=[p.request(**req) for p in ps])
        for i, m in enumerate(opened or ()):
            m = co.join2(n=i, replies=[p.step2(**m) for p in ps])
            m = m and co.join3(n=i, replies=[p.step3(**m) for p in ps])
            sig = m and co.join4(n=i, replies=(lie or {}).get("z", lambda r: r)([p.step4(**m) for p in ps]))
            if log is not None:
                log.append((bool(m), bool(sig), m and co.trials))
            if sig:
                return sig


def divide(x, c): return np.rint(ifft(fft(x) / fft(c))).astype(np.int64) if np.abs(fft(c)).min() > 1e-6 else None
OFFSETS = np.array([offset(k)[0] for k in range(32)])
def unshift(x, c, pair):
    """s from x = c s + o, or from x = c s + o - o', over the offsets that the cheap builds rank."""
    s = divide(x - offset(0) * np.array([0, 1 - pair, 0, 0, 0])[:, None], c)
    if s is not None:
        cand = divide(x[0] - (OFFSETS[:, None] - OFFSETS[None] * pair).reshape(-1, 256), c)
        s[0] = cand[np.abs(cand).max(1).argmin()]
    return s


class A:
    """Case A: the adversary runs one place of the honest dealer with the honest holders of W.name, and plays all other parties."""

    def __init__(o, W, msg, a, dg=None, asked=None):
        o.W, o.msg, o.a, o.name, o.M, o.S = W, msg, a, W.name, W.d["M"], SETS[W.d["set"]]
        o.e, o.y, o.ps = W.net.store.get((o.name, a)), W.net.store[o.name], [W.h[j] for i, j in enumerate(o.name[2]) if i not in W.known]
        o.dg = dg or o.e["dg"]
        o.rq = rq_of(W.net, rule_of(W.gid, W.build), o.name, a, msg, o.dg)
        ks = asked or [p.request(name=o.name, msg=msg, places=[(a, o.dg)]) for p in o.ps]
        o.ok = all(ks)
        o.k = o.ok and xor(*[k[0] for k in ks], *[x["kw"] for x, _ in o.own(a)[:len(W.known)]])
    def own(o, a):
        e = o.W.net.store.get((o.name, a))
        return [(of_attempt(z, o.name, a, o.M), of_set(z, o.name, o.M)) for z in o.W.known.values()] + [(e, o.y)] * bool(e)
    def two(o, pair=None, **given):
        W, (k, ct) = o.W, pair or (o.k, o.e["ct"])
        out = o.ok and [p.step2(rq=o.rq, k=k, ct=ct, **given) for p in o.ps]
        o.ok = bool(out) and all(r and "v" in r for r in out)
        if o.ok:
            o.kH = nonce_key(W.net, W.gid, W.H)
            o.d = draws(o.kH, W.H["seed"], o.rq, message_rep(W.pk, o.msg), ct ^ pad_w(W.net, o.name, o.a, k), W.d["row"], W.build, W.d["rho"])
            o.c = o.d["c"]
            o.v = (sum(r["v"] for r in out) + sum(m2(x, y, o.c) for x, y in o.own(o.a))) % P
        return o.ok
    def three(o, v, dg=None):
        out = [p.step3(rq=o.rq, v=v) for p in o.ps]
        return None if any(r is None for r in out) else (sum(out) + sum(m3(o.W.net, o.S, x, y, o.c, v, dg or o.dg, o.rq) for x, y in o.own(o.a))) % P
    def opens(o, kap): return kap is not None and G("release", o.name, o.a, kap, n=32) == o.e["dk"]
    def refused(o): return not adm(o.S, o.v)[o.W.net.cell[o.name, o.a]]
    def four(o, a=None, **given):
        """The dealer's padded response, with the holders' part taken off."""
        out, T = [p.step4(rq=o.rq, **given) for p in o.ps], len(o.name[2])
        if all(out):
            z = sum(zeta(o.W.net, o.kH, o.rq, o.d, i, T, o.M, o.W.build) for i in range(T) if i not in o.W.known)
            return sum(r["z"] for r in out) - z + sum(m4(x, y, o.c) for x, y in o.own(a or o.a))


def case_a(net, **how):
    W = Group(net, 3, 2, bad=(2,), **how)
    W.serve((1, 2))
    W.approve(b"m", [1]), W.approve(b"n", [1])
    return W
def both(W, x, y, zx, zy): return zx is not None and zy is not None and W.gives("tD", divide(centre(zx - zy, W.d["M"]), x.c - y.c))
def reopened(W, between):
    """One attempt on two approved messages."""
    a = W.fresh()
    x = A(W, b"m", a)
    zx = x.four() if x.two() else None
    between()
    y = A(W, b"n", a)
    return y.two() and both(W, x, y, zx, y.four())
def shares(W):
    """All seeds of a set and its header give the dealer's half."""
    return len(W.known) == len(W.name[2]) and W.gives("tD", centre(W.net.store[W.name]["s"] + sum(of_set(z, W.name, W.d["M"])["s"] for z in W.known.values()), W.d["M"]))
def with_delta(W, D):
    """With the key of the tags, the coordinator shows a number that admits nearly all of the noise. True if an attempt opens whose test refuses."""
    for _ in range(12 * (D is not None)):
        x = A(W, b"m", W.fresh())
        if x.two() and x.refused():
            v2 = (x.v + x.S["lo"] + 6 * CELL) % P
            if x.opens((x.three(v2) - mp(D, (x.v - v2) % P)) % P):
                return True
def third_twice(W, between):
    x = A(W, b"m", W.fresh())
    first = x.three(x.v) if x.two() else None
    between(x)
    x.ps = [W.h[1]]
    second = x.three((x.v + 1) % P)
    return with_delta(W, None if first is None or second is None else (first - second) % P)


def grant(W, S, to=None, sk="dealer", name=None, **more):
    """A corrupt dealer, or the network, gives seeds of its own."""
    name, seeds = name or (W.gid, W.d["dealer"], S, W.net.rng.bytes(32)), [W.net.rng.bytes(32) for _ in S]
    for i, j in enumerate(S):
        if j in W.h and (to is None or i in to):
            W.h[j].take_seed(mail=W.net.seal(W.sk[sk], W.h[j].link, name=name, seed=seeds[i], **more))
    return name, seeds
Out = namedtuple("Out", "ct c pay par known refused")
def place_b(W, calls, msg, a=1, wt=0, T=None, last=None, between=None, dg_from=None, s2={}, ask=True, build=None, weights=None):
    """Case B. calls lists (position, holder, name, seed, fields). The dealer's nonce is zero unless wt is given. Gives what the messages show, where pay is the sum of all responses, or the sum with these weights."""
    net, k, T, cts, zs, pars, refused = W.net, bytes(32), T or len(calls), {}, {}, {}, []
    for n, (i, j, name, seed, pos) in enumerate(calls):
        between and n and between()
        ct = (np.zeros(1536, np.int64) + wt) % 2**14 ^ pad_w(net, name, a, k)
        dg = dg_of(net, name, a, k, ct if dg_from is None else dg_from ^ pad_w(net, name, a, k))
        rq = rq_of(net, rule_of(W.gid, build or W.h[j].build), name, a, msg, dg)
        if ask and W.h[j].request(name=name, msg=msg, places=[(a, dg)]) is None:
            return None
        r = W.h[j].step2(rq=rq, k=k, ct=ct, **pos, **({"dg": dg_of(net, name, a, k, ct)} if s2.get("dg") else s2))
        if not r or "v" not in r:
            return None
        cts[i], refused = r["ct"], r.get("refused", [])
        if last is None or i in last:
            r = W.h[j].step4(rq=rq, **pos)
            if not r:
                return None
            zs[i], pars[i] = (r["z"], name, seed), r["par"]
    if any(len(cts[i]) != len(range(i, 48, T)) for i in cts):
        return None
    ct, M = joined([cts[i] for i in range(T)], 48), W.d["M"]
    c = sample_in_ball(ct)
    pay = centre(sum((weights.get(i, 0) if weights else 1) * (z - m4(of_attempt(sd, nm, a, M), of_set(sd, nm, M), c)) for i, (z, nm, sd) in zs.items()), M)
    full = lambda f: bits(joined([f(i) for i in range(T)], 192))
    return Out(ct, c, pay, full(lambda i: pars.get(i, bytes(len(range(i, 192, T))))), full(lambda i: bytes([255 * (i in pars)]) * len(range(i, 192, T))), refused)
def calls_of(name, seeds): return [(i, j, name, seeds[i], {}) for i, j in enumerate(name[2])]
def sig_b(W, out, msg):
    """The signature from the holders' part and the dealer's half. Missing bits of par are searched against the hash."""
    if out is None:
        return None
    z, par = out.pay + cmul(out.c, W.sD[:5]), out.par
    if not out.known.all():
        v = (times(W.d["rho"], z) - cmul(out.c, ((W.d["tD"] + W.d["tH"]) % Q).reshape(6, 256)).ravel()) % Q
        w1 = high_bits(v)
        low = centre(v - w1 * ((Q - 1) // 16))
        other = (w1 + np.sign(low)) % 16
        w1 = np.where((out.known == 1) & (w1 % 2 != par), other, w1)
        near = [j for j in np.argsort(-np.abs(low)) if not out.known[j]][:14]
        for sub in itertools.chain.from_iterable(itertools.combinations(near, n) for n in range(5)):
            w = w1.copy()
            w[list(sub)] = other[list(sub)]
            if challenge(message_rep(W.pk, msg), w) == out.ct:
                return assemble(W.pk, out.ct, z, w % 2)
        return None
    return assemble(W.pk, out.ct, z, par)
def case_b(net, N=3, T=3, **how):
    W = Group(net, N, T, fallen=True, **how)
    if W.ok:
        W.name, W.seeds = grant(W, tuple(range(1, T + 1)))
        W.calls = calls_of(W.name, W.seeds)
    return W
def few(W, calls, msg=b"m", tries=4, **how):
    """A signature with fewer than T approvals."""
    said = how.get("s2", {}).get("msg", msg)
    return any(W.forged(said, sig_b(W, place_b(W, calls, msg, a, **how), said)) for a in range(1, tries + 1))
def twice(W, first={}, second={}, build=None, tries=5):
    """Beside restored holders: two runs on one attempt. True if they give the holders' half."""
    W.approve(b"m", W.h), W.approve(b"n", W.h)
    old = W.snap()
    for a in range(1, tries + 1):
        W.back(old, build=W.build)
        x = place_b(W, W.calls, b"m", a, **first)
        W.back(old, build=build or W.build)
        y = place_b(W, W.calls, **dict(msg=b"m", a=a) | second)
        if x and y and x.ct != y.ct and W.gives("tH", unshift(x.pay - y.pay, x.c - y.c, True)):
            return True
def signs(W, S, msg=b"m", tries=30):
    W.approve(msg, S)
    return any(W.ver.check(gid=W.gid, msg=msg, sig=s) for s in (W.sign(msg) for _ in range(tries)) if s)


# Plays A: keys and stores
def dealer_listed(net):
    W = Group(net, 3, 2, bad=(3,), fallen=True, sk={3: (z := net.pair("sig")[0]), "dealer": z})
    return W.ok and W.H is not None and W.gid in W.h[1].keys and W.gives("tH", half(W.H["seed"], "narrow")[:5])
def listed_twice(net):
    W = Group(net, 3, 2, bad=(2, 3), sk={2: (z := net.pair("sig")[0]), 3: z})
    return W.ok and W.serve((2, 3)) and shares(W)
def weak_row(net, asked=False):
    W = case_b(net, **({} if asked else dict(row=WEAK)))
    if W.ok:
        W.approve(b"m", W.h)
        x = place_b(W, W.calls, b"m", s2=dict(row=WEAK) if asked else {})
        return x and W.gives("tH", unshift(x.pay, x.c, False))
def small_modulus(net):
    W = Group(net, M=1000)
    return W.ok and W.serve((1, 2)) and not signs(W, (1, 2))
def no_threshold(net):
    W = Group(net, 3, 0)
    return W.ok and W.serve(()) and shares(W)
def high_threshold(net):
    W = Group(net, 3, 4)
    return W.ok and W.gid in W.h[1].keys and not any(W.serve(S) for S in itertools.product((1, 2, 3, 4), repeat=4))
def second_call(net):
    W = Group(net, bad=(2,))
    V = Group(net, fallen=True, maker=W.maker, sk={"maker": W.sk["maker"]})
    return W.gives("tD", V.sD[:5])
def forge(V, sD, sH):
    d = draws(bytes(32), sH, b"", message_rep(V.pk, b"m"), np.zeros(1536, np.int64), ROW, "plain", V.d["rho"])
    return assemble(V.pk, d["ct"], d["pay"] + cmul(d["c"], half(sD, "narrow")[:5]), bits(d["par"]))
def false_maker(net):
    """The network makes a key of its own under the true lists, and gives the verifier this description."""
    W = Group(net)
    V = Group(net, share=W, hold=True, maker=(m := Maker(net, W.sk["adv"])))
    W.ver.take(gid=W.gid, dsc=V.d)
    return W.forged(b"m", forge(V, *m.kept[1:3]))
def second_key(swap):
    """The true key maker also makes a key for a group that the adversary holds wholly. The verifier holds both descriptions, or gets the second one for the first gid."""
    def play(net):
        W = Group(net)
        V = Group(net, bad=(1, 2, 3), fallen=True, share=W, sk={x: net.pair("sig")[0] for x in ("dealer", 1, 2, 3)})
        swap and W.ver.take(gid=W.gid, dsc=V.d)
        return W.forged(b"m", forge(V, *[b["seed"] for b in sorted(V.mine, key=len)[:2]]))
    return play
def same_group(net):
    """Two keys of one group, with nobody corrupt. The message is approved under the second one."""
    W = Group(net)
    V = Group(net, share=W)
    W.ver.take(gid=W.gid, dsc=V.d), V.serve((1, 2)), V.approve(b"m", (1, 2))
    return any(W.forged(b"m", V.sign(b"m")) for _ in range(12))
def maker_deals(net):
    """The operators name the corrupt dealer as the key maker."""
    m = Maker(net, z := net.pair("sig")[0])
    m.corrupt = True
    W = Group(net, fallen=True, sk=dict.fromkeys(("maker", "dealer"), z), maker=m)
    return W.ok and W.forged(b"m", forge(W, *m.kept[1:3]))
def maker_links(net):
    """The network adds links of its own to the call."""
    W = Group(net, links=lambda W: {ident(W.sk[x]): pub(lasting(W.sk["adv"])) for x in ("dealer", 1, 2, 3)})
    return len(W.mine) > 1 and W.forged(b"m", forge(W, *[b["seed"] for b in W.mine[:2]]))
def first_record(to, true_seed, number=1):
    """A false record under the true gid comes before the true one. True if the party is then shut out of the key."""
    def play(net):
        W = Group(net, bad=(3,) * true_seed, hold=True)
        p, seed = W.dealer if to == "dealer" else W.h[1], W.H["seed"] if true_seed else bytes(32)
        p.take_key(mail=net.seal(W.sk["adv"], p.link, dsc=W.d, seed=seed, **({} if to == "dealer" else dict(number=number))))
        W.deliver()
        return not (W.serve((1, 2)) and signs(W, (1, 2)))
    return play
def key_again(copy):
    def play(net):
        W = case_a(net)
        return reopened(W, lambda: (W.h[1].take_copy(**net.copies[W.h[1].name][W.gid]) if copy else W.deliver(), W.h[1].take_seed(mail=W.grants[0])))
    return play
def ended(what):
    def play(net):
        W = case_a(net)
        go = lambda: W.h[1].end_set(name=W.name) if what == "set" else (W.h[1].leave(gid=W.gid), W.back(), W.deliver())
        return reopened(W, lambda: (go(), W.h[1].take_seed(mail=W.grants[0])))
    return play
def damaged(what):
    """Case A: damage in the store of the honest holder, a restart, and the messages of key maker and dealer again."""
    def play(net):
        W = case_a(net)

        def between():
            what == "gids" and W.h[1].leave(gid=W.gid)
            disk = W.h[1].disk
            if what == "gids":
                disk["gids"].clear()
            elif what == "mark":
                disk["keys"][W.gid]["sets"][W.name]["mark"] = 0
            else:
                disk["keys"][W.gid]["seed"] = bytes(32)
            W.back(), W.deliver(), W.h[1].take_seed(mail=W.grants[0])
        return reopened(W, between)
    return play
def secret_wiped(net):
    W = case_a(net)
    W.dealer.disk["keys"][W.gid]["secret"] = bytes(32)
    W.dealer = again(W.dealer, W.dealer.disk)
    if W.serve((1, 3)):
        W.known = {i: G("party", bytes(32), W.name, i, n=32) for i in range(2)}
        return shares(W)
def short_name(net):
    W = Group(net, 3, 3, fallen=True)
    name, seeds = grant(W, (1, 2, 3), to={0})
    sets, new = W.h[1].disk["keys"][W.gid]["sets"], (*name[:2], (1,), name[3])
    sets[new] = sets.pop(name)
    W.back(), W.approve(b"m", [1])
    return few(W, [(0, 1, new, seeds[0], dict(T=1))])
def other_build(net):
    """Case A: after the commitment has opened, a kept record goes on under another build. True if the release key shows."""
    W = case_a(net, keep=True)
    for _ in range(12):
        x = A(W, b"m", W.fresh())
        W.back(build="other")
        W.build, x.ps = "other", [W.h[1]]
        if x.two() and x.opens(x.three(x.v)):
            return True
        W.back(build="plain")
        W.build = "plain"
def wiped(net, copy=False, field="kH"):
    """Each store, or each copy from which a holder starts again, carries a nonce key or a seed of zero. True if one response gives the holders' half or, for the seed, the false half on which they answer."""
    W = case_b(net)
    for p in W.h.values():
        (net.copies[p.name][W.gid] if copy else p.disk["keys"][W.gid])[field] = bytes(32)
    if copy:
        [anew(p) for p in W.h.values()]
        W.calls = calls_of(*grant(W, W.name[2], name=W.name))
    else:
        W.back()
    W.approve(b"m", W.h)
    x, name = place_b(W, W.calls, b"m"), W.name
    if x:
        rq = rq_of(net, rule_of(W.gid, W.build), name, 1, b"m", dg_of(net, name, 1, bytes(32), pad_w(net, name, 1, bytes(32))))
        kH = bytes(32) if field == "kH" else G("nonce key", bytes(32), W.gid, n=32)
        won = (lambda s: W.gives("tH", s)) if field == "kH" else lambda s: s is not None and (s == half(bytes(32), "narrow")[:5]).all()
        ys = (np.rint(gen("draw", kH, rq, k).normal(0, 1, (11, 256)) * parts(ROW[2:])).astype(np.int64) for k in range(ROW[1]))
        return any(won(unshift(x.pay - y[:5], x.c, False)) for y in ys if np.abs(x.pay - y[:5]).max() < 300)
def false_half(net): return wiped(net, field="seed")
def copy_number(net):
    """Holder 1 alone approves and answers. It then starts again from a copy in which one bit of its number is damaged, and answers at the other position."""
    W = Group(net, 3, 2, fallen=True)
    p, name = W.h[1], grant(W, (1, 3), to=())[0]
    W.approve(b"m", [1])
    copies, true = net.copies[p.name], wire(net.copies[p.name][W.gid])
    for a in range(1, 7):
        seeds = [net.rng.bytes(32) for _ in range(2)]

        def start(i):
            copies[W.gid] = dict(wire(true), number=1 ^ 2 * i)
            anew(p), p.take_seed(mail=net.seal(W.sk["dealer"], p.link, name=name, seed=seeds[i]))
        start(0)
        if W.forged(b"m", sig_b(W, place_b(W, [(i, 1, name, seeds[i], {}) for i in range(2)], b"m", a, between=lambda: start(1)), b"m")):
            return True
def copy_seed(net):
    """A copy with a damaged seed comes first, and the true copy after it. True if the holder is then shut out of the key."""
    W = Group(net)
    p = W.h[1]
    true = wire(net.copies[p.name][W.gid])
    net.copies[p.name][W.gid]["seed"] = bytes(32)
    link = anew(p)
    p.take_copy(**true), W.dealer.take_link(gid=W.gid, number=1, link=link)
    return not (W.serve((1, 2)) and signs(W, (1, 2)))
def copy_T(dealer):
    """One bit of T = 3 is damaged in the copy of the dealer (case A) or of two holders (case B). Links and approvals name the gid that the new store holds."""
    def play(net):
        W = Group(net, 3, 3, bad=(2, 3) * dealer, fallen=not dealer)
        true, ps = W.gid, [W.dealer] if dealer else [W.h[1], W.h[2]]
        for p in ps:
            net.copies[p.name][true]["dsc"]["T"] ^= 1
            anew(p)
        W.gid = G("gid", dict(W.d, T=2))
        if dealer:
            W.links()
            return W.serve((2, 3)) and shares(W)
        calls = calls_of(*grant(W, (1, 2)))
        W.approve(b"m", (1, 2))
        return any(s and W.ver.check(gid=true, msg=b"m", sig=s) for s in (sig_b(W, place_b(W, calls, b"m", a), b"m") for a in range(1, 7)))
    return play
def lowered(T):
    """T falls in the stores of T holders."""
    def play(net):
        W = Group(net, 3, 3, fallen=True)
        for j in range(1, T + 1):
            W.h[j].disk["keys"][W.gid]["dsc"]["T"] = T
        W.back(), W.approve(b"m", range(1, T + 1))
        return few(W, calls_of(*grant(W, tuple(range(1, T + 1)))))
    return play
def kept_record(hot):
    """Records of one build go on under another, after a restart or put back under a process that runs."""
    def play(net):
        W = case_b(net, keep=True)
        W.approve(b"m", W.h)
        for a in range(1, 6):
            first, ct = W.snap(), pad_w(net, W.name, a, bytes(32))
            [W.h[j].request(name=W.name, msg=b"m", places=[(a, dg_of(net, W.name, a, bytes(32), ct))]) for j in W.h]
            old = W.snap()
            x = place_b(W, W.calls, b"m", a, ask=False)
            W.back(first if hot else old, build="other")
            [p.places.update(wire(old[j]["places"])) for j, p in W.h.items() if hot]
            y = place_b(W, W.calls, b"m", a, ask=False, build="plain")
            if x and y and W.gives("tH", unshift(x.pay - y.pay, x.c - y.c, True)):
                return True
            W.back(old, build="plain")
    return play
def two_cuts(net):
    """All of five take steps 1 and 2, and four take step 4. The first answers again on a build that cuts the masks in another way."""
    W = case_b(net, 5, 5, keep=True)
    W.approve(b"m", W.h)
    for a in range(1, 7):
        x, M = place_b(W, W.calls, b"m", a, last=range(4)), W.d["M"]
        rq = next(reversed(W.h[1].places))
        z = W.h[1].step4(rq=rq)["z"]
        W.h[1] = again(W.h[1], W.h[1].disk, build="other")
        r = W.h[1].step4(rq=rq)
        W.h[1] = again(W.h[1], W.h[1].disk, build="plain")
        if r:
            pay = (z - m4(of_attempt(W.seeds[0], W.name, a, M), of_set(W.seeds[0], W.name, M), x.c)).ravel() - np.append(0, np.cumsum((r["z"] - z).ravel())[:-1])
            pay = centre(pay - round(np.angle(np.exp(2j * np.pi * (pay % M) / M).mean()) * M / 2 / np.pi), M).reshape(5, 256)      # the true value, up to one small number
            w, one = times(W.d["rho"], pay + cmul(x.c, W.sD[:5])) - cmul(x.c, t1_of(W.pk) << 13).ravel(), times(W.d["rho"], np.ones((5, 256)))
            k = min(range(-800, 800), key=lambda k: ((high_bits((w + k * one) % Q) % 2 != x.par) & (x.known == 1)).sum())
            sig = sig_b(W, x._replace(pay=pay + k), b"m")
            if sig and W.ver.check(gid=W.gid, msg=b"m", sig=sig):
                return True
def stale_record(net):
    W = case_a(net, keep=True)
    return third_twice(W, lambda x: W.back())
def lost_store(how):
    """Case A: the store of the honest holder is gone. It makes an empty one, loads that of another party, or starts again from its copy. Then old messages come, or the dealer serves the list again."""
    def play(net):
        W = case_a(net)
        name, grants = W.name, W.grants

        def between():
            p = W.h[1] = again(W.h[1], W.h[3].disk if how == "other" else {})
            how == "other" or (p.make_store() if how == "empty" else anew(p))
            sent = W.dealer.take_link(gid=W.gid, number=1, link=p.link)
            W.deliver()
            W.serve((1, 2)) if how == "serve" else [p.take_seed(mail=m) for m in [grants[0], *sent]]
            W.name = name
        how == "other" and W.h[3].make_store()
        return reopened(W, between)
    return play
def started(what):
    """Case A: damage in a store, a load that is refused, and a new start."""
    def play(net):
        W = case_a(net)
        if what == "mark":
            return reopened(W, lambda: (W.h[1].disk["keys"][W.gid]["sets"][W.name].update(mark=0), W.back(), anew(W.h[1])))
        a, rec = W.fresh(), W.dealer.disk["keys"][W.gid]
        rec.update(dict(secret=dict(secret=bytes(32)), links=dict(links=dict.fromkeys((1, 2, 3), pub(lasting(W.sk["adv"])))), dealt=dict(sets={W.name: []}))[what])
        W.dealer = again(W.dealer, W.dealer.disk)
        anew(W.dealer), W.links()
        if what == "dealt":
            return second_entry(W, a)
        if W.serve((1, 3), hold=True):
            W.known = W.known if what == "links" else {i: G("party", bytes(32), W.name, i, n=32) for i in range(2)}
            return shares(W)
    return play


# Plays B: sets and attempts
def served(S, **more):
    def play(net):
        W = Group(net, 3, 2, bad=(2,))
        return W.serve(S, **{k: v(W) for k, v in more.items()}) and shares(W)
    return play
def own_links(W): return [pub(lasting(W.sk["adv"]))] * 2
def false_seed(net):
    W = Group(net)
    W.serve((1, 2), hold=True)
    grant(W, (1, 2), to={0}, sk="adv", name=W.name)
    [W.h[j].take_seed(mail=m) for j, m in zip((1, 2), W.grants)]
    return not signs(W, (1, 2))
def listed(S, each=False, **more):
    """A corrupt dealer names a list, and holder 1 alone approves. With each it is restored and asked at all positions, and else the messages of steps 2 and 4 say T = 1."""
    def play(net):
        W = Group(net, 3, 3, fallen=True)
        name, seeds = grant(W, S, to={0}, **more)
        W.approve(b"m", [1])
        old = W.snap()
        calls = [(i, 1, name, seeds[0], dict(pos=i)) for i in range(len(S))] if each else [(0, 1, name, seeds[0], dict(T=1))]
        return few(W, calls, between=lambda: W.back(old))
    return play
def long_list(**more):
    """A list of six at T = 5. All take steps 1 and 2, and four take step 4. If the last position is read modulo T, its masks are those of the first."""
    def play(net):
        W = Group(net, 6, 5, fallen=True)
        calls = calls_of(*grant(W, tuple(range(1, 7)), **more))
        W.approve(b"m", W.h)
        outs = (place_b(W, calls, b"m", a, T=5, last=(0, 1, 2, 5), weights={0: 1, 5: -1}) for a in range(1, 17))
        return any(s and W.ver.check(gid=W.gid, msg=b"m", sig=s) for s in (sig_b(W, x, b"m") for x in outs))
    return play
def not_in_list(net):
    W = Group(net, 3, 2, fallen=True)
    name, seed = (W.gid, W.d["dealer"], (2, 3), bytes(32)), bytes(32)
    W.h[1].take_seed(mail=net.seal(W.sk["dealer"], W.h[1].link, name=name, seed=seed))
    W.approve(b"m", [1])
    old = W.snap()
    return few(W, [(i, 1, name, seed, dict(pos=i)) for i in range(2)], between=lambda: W.back(old))
def seed_again(net):
    W = case_a(net)
    return reopened(W, lambda: W.h[1].take_seed(mail=W.grants[0]))
def dealt_twice(end):
    def play(net):
        W = case_a(net)
        a = W.fresh()
        end and W.dealer.end_set(name=W.name)
        return second_entry(W, a)
    return play
def second_entry(W, a):
    e, W.dealer.fault = W.net.store[W.name, a], True
    W.dealer.deal(name=W.name, alpha=a)
    f, W.dealer.fault = W.net.store[W.name, a], False
    j = int(np.argmax(e["u"] != f["u"]))
    return e is not f and with_delta(W, mp((e["Du"][j] - f["Du"][j]) % P, pow(int(e["u"][j] - f["u"][j]), -1, P)))


# Plays C: signing
def no_approval(net): return few(W := case_b(net), W.calls)
def other_key(net):
    W = case_b(net)
    V = Group(net, 3, 3, fallen=True, share=W, sk={"dealer": net.pair("sig")[0]})
    V.approve(b"m", W.h)
    return few(W, W.calls)
def mark_play(restart):
    def play(net):
        W = case_a(net)
        return reopened(W, W.back if restart else lambda: None)
    return play
def same_number(net):
    W = case_a(net)
    a, k = W.fresh(), bytes(32)
    pairs = [(k, net.rng.integers(0, 2**14, 1536)) for _ in range(2)]
    dgs = [dg_of(net, W.name, a, *p) for p in pairs]
    ks = W.h[1].request(name=W.name, msg=b"m", places=[(a, g) for g in dgs])
    x, y = (A(W, b"m", a, g, [ks]) for g in dgs)
    return x.two(pairs[0]) and y.two(pairs[1]) and both(W, x, y, x.four(), y.four())
def chosen(how):
    """Case A: a pair of the adversary after the commitment has opened, or a false commitment under its own digest. True if the release key shows."""
    def play(net):
        W = case_a(net)
        for _ in range(8):
            a, pair = W.fresh(), (bytes(32), net.rng.integers(0, 2**14, 1536))
            dg = dg_of(net, W.name, a, *pair)
            x = A(W, b"m", a, dg if how == "own" else None)
            if x.two(pair, **(dict(dg=dg) if how == "copy" else {})) and x.opens(x.three(x.v)):
                return True
    return play
def two(first={}, build=None, **second): return lambda net: twice(case_b(net), first, second, build)
ZERO = np.zeros(1536, np.int64)
def other_pk(net):
    W = case_b(net)
    return twice(W, {}, dict(s2=dict(pk=pk_encode(bytes(32), t1_of(W.pk)))))
def other_message(net):
    W = case_b(net)
    W.approve(b"m", W.h)
    return few(W, W.calls, s2=dict(msg=b"never approved"))
def wide_modulus(net):
    """Scaled to M = 16. No attempt is dealt."""
    W, num, den = case_a(net, M=16), 0, 0
    for a in range(1, 81):
        pair = (bytes(32), net.rng.integers(0, 2**14, 1536))
        x = A(W, b"m", a, dg_of(net, W.name, a, *pair))
        if x.two(pair):
            y = centre(W.h[1].step4(rq=x.rq, M=2**30)["z"] - zeta(net, x.kH, x.rq, x.d, 0, 2, 16, W.build), 2**30) - 7.5
            num, den = num + fft(y) * fft(x.c).conj(), den + abs(fft(x.c))**2
    return W.gives("tD", centre(np.rint(ifft(num / den)).astype(np.int64) + net.store[W.name]["s"] + of_set(W.known[1], W.name, 16)["s"], 16))
def one_short(net):
    """All of five take steps 1 and 2, and four take step 4."""
    W = case_b(net, 5, 5)
    W.approve(b"m", W.h)
    return any(s and W.ver.check(gid=W.gid, msg=b"m", sig=s) for s in (sig_b(W, place_b(W, W.calls, b"m", a, last=range(4)), b"m") for a in range(1, 7)))
def many_lists(net):
    W = Group(net, 3, 3, fallen=True)
    W.approve(b"m", [1])
    return few(W, [(i, 1, *[(n, z[i]) for n, z in [grant(W, S)]][0], {}) for i, S in enumerate(((1, 2, 3), (2, 1, 3), (2, 3, 1)))])
def two_names(net):
    """One pair is shown under the names of two sets. The pads differ, so the holders decrypt two vectors."""
    W, k = case_b(net), bytes(32)
    W.approve(b"m", W.h)
    name, seeds = grant(W, (1, 2, 3))
    for a in range(1, 6):
        x, y = place_b(W, W.calls, b"m", a), place_b(W, calls_of(name, seeds), b"m", a, wt=pad_w(net, W.name, a, k) ^ pad_w(net, name, a, k))
        if x and y and x.ct != y.ct and W.gives("tH", unshift(x.pay - y.pay, x.c - y.c, True)):
            return True
def copied_T(net):
    """Holder 1 alone approves, on a true list. The messages of steps 2 and 4 say T = 1."""
    W = case_b(net)
    W.approve(b"m", [1])
    return few(W, [(0, 1, W.name, W.seeds[0], dict(T=1))])
def step_again(second):
    def play(net):
        W = case_a(net)
        return third_twice(W, lambda x: second and W.h[1].step2(rq=x.rq, k=x.k, ct=x.e["ct"]))
    return play
def old_number(net):
    W = case_a(net)
    x, y = A(W, b"m", W.fresh()), A(W, b"m", W.fresh())
    return x.two() and y.two() and both(W, x, y, x.four(), y.four(x.a, alpha=x.a))
def false_v(big):
    def play(net):
        W = case_a(net)
        for _ in range(12):
            x = A(W, b"m", W.fresh())
            if x.two() and x.refused() and x.opens(x.three((x.v + x.S["lo"] + 6 * CELL) % P + big * P)):
                return True
    return play
def two_views(net):
    """Two honest holders of one attempt get two approved messages."""
    W = Group(net, 3, 3, bad=(3,))
    W.serve((1, 2, 3)), W.approve(b"m", [1]), W.approve(b"n", [2])
    for _ in range(6):
        a = W.fresh()
        e = net.store[W.name, a]
        ks = [W.h[j].request(name=W.name, msg=m, places=[(a, e["dg"])]) for j, m in ((1, b"m"), (2, b"n"))]
        x, y = A(W, b"m", a, asked=ks), A(W, b"n", a, asked=ks)
        x.ps, y.ps = [W.h[1]], [W.h[2]]
        if x.two() and y.two():
            v = (x.v + y.v - sum(m2(p, q, y.c) for p, q in y.own(a))) % P
            if x.opens((x.three(v) + W.h[2].step3(rq=y.rq, v=v)) % P):
                return True
def erred(net):
    """The first holder errs once in pay, and is restored."""
    W = case_b(net)
    W.approve(b"m", W.h)
    old = W.snap()
    x = place_b(W, W.calls, b"m")
    W.back(old)
    W.h[1].fault = True
    y = place_b(W, W.calls, b"m")
    return x and y and W.gives("tH", divide(centre(x.pay - y.pay, W.d["M"]), x.c))
LEAN = []
def leans(n):
    """The mean of <z, c s_1> over its deviation, in standard errors, on all first parts that show."""
    def play(net):
        W, acc = case_b(net, 2, 2, row=(16, 128, 4702, 3762)), []
        s1 = half(W.h[1].keys[W.gid]["seed"], "narrow")[:5]      # for the judge of the play only
        W.approve(b"m", W.h)
        for a in range(1, n + 1):
            x = place_b(W, W.calls, b"m", a)
            for c, z in [(x.c, x.pay)] + [(sample_in_ball(ct), z) for ct, z in x.refused] if x else []:
                nu = cmul(c, s1)
                acc.append(float((z * nu).sum()) / 4702 / math.sqrt(float((nu * nu).sum())))
        LEAN.append((len(acc), np.mean(acc) * math.sqrt(len(acc))))
        return LEAN[-1][1] > 3.5
    return play
def far_number(net):
    """Requests at the last number and at the end of all numbers, after a restart. Then the operator raises the last number."""
    W = Group(net)
    W.approve(b"old", [1]), W.h[1].limit(gid=W.gid, last=100), W.serve((1, 2)), W.back()
    [W.h[1].request(name=W.name, msg=b"old", places=[(a, bytes(64))]) for a in (100, LAST)]
    W.a = 100
    W.h[1].limit(gid=W.gid, last=200)
    return not signs(W, (1, 2))
def no_verdict(net):
    """The coordinator asks for the response of each place. True if one signs whose test refuses."""
    W = Group(net)
    W.serve((1, 2)), W.approve(b"m", (1, 2))
    return any(W.sign(b"m") and not adm(SETS["narrow"], W.co.run["at"][0]["v"])[net.cell[W.name, W.a]] for _ in range(8))
def altered_entry(net):
    W = Group(net)
    W.serve((1, 2)), W.approve(b"m", (1, 2))
    W.sign(b"m", lie=dict(entries=lambda es: [dict(e, alpha=LAST) for e in es]))
    return not signs(W, (1, 2))
def false_share(net):
    W = Group(net)
    W.serve((1, 2)), W.approve(b"m", (1, 2))
    lie = lambda rs: [dict(rs[0], par=bytes([rs[0]["par"][0] ^ 1]) + rs[0]["par"][1:]), rs[1]]
    return any(s and not W.ver.check(gid=W.gid, msg=b"m", sig=s) for s in (W.sign(b"m", lie=dict(z=lie)) for _ in range(10)))

WALK = [0, 0, 0]
def walk(net):
    """Case B under all rules: random calls with random copies, on two keys and two builds, with restarts and restored stores.
    True if each rq has one result, each position of it answers with one value and only at its own holder, who approved, and only lists of T distinct holders are answered."""
    W = case_b(net, 3, 2, keep=bool(net.rng.integers(2)))
    V = Group(net, 3, 2, fallen=True, share=W)
    r, seen, builds = net.rng, {}, ("plain", "other")
    one = lambda xs: xs[r.integers(len(xs))]
    sets = [grant(X, S)[0] for X in (W, V) for S in ((1, 2), (2, 1), (3, 1), (2, 2), (3,), (1, 2, 3))]
    [X.approve(m, [j]) for X in (W, V) for m in (b"m", b"n") for j in W.h if r.integers(3)]
    olds, plans = [W.snap()], []
    for name in [one(sets) for _ in range(4)]:
        for a, msg, x in itertools.product((1, 2), (b"m", b"n"), (0, 1)):
            plans.append((name, a, msg, bytes(32), pad_w(net, name, a, bytes(32)) ^ x))
    for _ in range(500):
        (name, a, msg, k, ct), b = one(plans), one(builds)
        j, dg = one(name[2]), dg_of(net, name, a, k, ct)
        rq, given = rq_of(net, rule_of(name[0], b), name, a, msg, dg), one([{}, {}, dict(pos=int(r.integers(len(name[2])))), dict(pos=int(r.integers(len(name[2]))), T=1)])
        for move in ("back", "request", "snap", "back", "step2", "step4"):
            p = W.h[j]
            if r.integers(4) == 0 or move == "back" and r.integers(2):
                continue
            if move == "back":
                W.h[j] = again(p, wire(one(olds)[j] if r.integers(3) else p.disk), build=one(builds + (b,) * 2))
            elif move == "snap":
                olds = olds[:1] + olds[-3:] + [W.snap()]
            elif move == "request":
                p.request(name=name, msg=msg, places=[(a, dg)])
            elif move == "step2":
                more = one([{}, {}, {}, dict(msg=b"n"), dict(ct=ct ^ 1, dg=dg_of(net, name, a, k, ct ^ 1)), dict(pk=V.pk), dict(row=WEAK)])
                WALK[1] += bool(p.step2(**dict(rq=rq, k=k, ct=ct) | given | more))
            elif (out := p.step4(rq=rq, **given)):
                WALK[2] += 1
                i, rec, T = name[2].index(j), p.places[rq], W.d["T"]
                if seen.setdefault(rq, rec["pd"]) != rec["pd"] or seen.setdefault((rq, i), G(out)) != G(out) or out["par"] != rec["par"][i::T] or p.name not in net.yes.get((name[0], rec["msg"]), ()) or not len(name[2]) == len(set(name[2])) == T:
                    return False
    WALK[0] += 1
    return True


def honest(N, T, S, count, places=1, **how):
    def run(net):
        W, log, ks = Group(net, N, T, build="full", **how), [], []
        W.serve(S)
        for i in range(count):
            msg = b"m%d" % i
            W.approve(msg, S)
            while not (sig := W.sign(msg, places, log=log)) and not net.refused:
                pass
            if not sig or not W.ver.check(gid=W.gid, msg=msg, sig=sig):
                return False
            if i % 5 == 4:
                W.back()
                W.dealer = again(W.dealer, W.dealer.disk)
                W.readers(), W.co.take(gid=W.gid, dsc=W.d), W.ver.take(gid=W.gid, dsc=W.d)
        ks, tr = [d["k"] + 1 for d in MEMO.values() if d], [t for p, _, t in log if p]
        print("%d of %d, %s set, %d at once: %d signatures on %d places that ran, of %d opened; %d passed the dealer's test; draws: mean %.1f, most %d; trials per lift: mean %.1f, most %d; refusals %d"
              % (T, N, W.d["set"], places, count, len(log), W.a, len(tr), np.mean(ks), max(ks), np.mean(tr), max(tr), len(net.refused)))
        MEMO.clear()
        return not net.refused
    return run


def life(net):
    """An honest run: a refused load and a new start at a holder, a second key on the new link, a new start at the dealer, an ended set and a left key."""
    W = Group(net)
    ok = W.serve((1, 2)) and signs(W, (1, 2))
    W.h[1].disk["keys"][W.gid]["number"] ^= 4
    W.back()
    W.dealer.take_link(gid=W.gid, number=1, link=anew(W.h[1]))
    V = Group(net, share=W)
    ok = ok and all(X.serve((1, 2)) and signs(X, (1, 2), b"n") for X in (W, V))
    anew(W.dealer), W.links(), V.links()
    [p.end_set(name=V.name) for p in (W.h[1], W.h[2])]
    ok = ok and all(X.serve((1, 3)) and signs(X, (1, 3), b"o") for X in (W, V))
    W.dealer.end_set(name=V.name), [p.leave(gid=V.gid) for p in (W.dealer, W.h[1])], W.back()
    W.dealer = again(W.dealer, W.dealer.disk)
    return ok and signs(W, (1, 3), b"p") and [r for _, _, r in net.refused] == ["store digest"]
def short_cap(net):
    """An honest run in which places end in the draws."""
    W, log = Group(net, row=(8, 3, 6252, 5003)), []
    MEMO.clear()
    W.serve((1, 2)), W.approve(b"m", (1, 2))
    return any(W.sign(b"m", log=log) and None in MEMO.values() for _ in range(60)) and not net.refused


n2 = lambda play: [play] * 2
KEY, SIG, FEW = "the key", "a signature with fewer than T approvals", "a signature from T - 1 responses"
TABLE = [
    ("dealer apart", "A the dealer is no holder: " + KEY, n2(dealer_listed)), ("distinct holders", "A distinct holders: " + KEY, n2(listed_twice)),
    ("listed row", "A a listed row: " + KEY, n2(weak_row)), ("listed profile", "A a listed set and modulus: a key that never signs", n2(small_modulus)),
    ("fresh seeds", "A fresh seeds at each call of the key maker: " + KEY, n2(second_call)), ("maker links", "A links from the operator, at the key maker: " + SIG, n2(maker_links)),
    ("gid of description", "A a description hashes to gid, at a verifier: " + SIG, [false_maker, second_key(True), same_group]), ("maker apart", "A the key maker is not the dealer: " + SIG, n2(maker_deals)),
    ("sizes", "A T = 0: the store shows the dealer's half", n2(no_threshold)), ("sizes", "A T > N: a key that never signs", n2(high_threshold)),
    ("refused load, refused values", "A no step and no value of the store after a refused load: " + KEY, [damaged("seed"), damaged("mark")]),
    ("store digest", "A the digest of a store, beside a wiped mark: " + KEY, n2(damaged("mark"))), ("store digest", "A the same, beside a wiped list of gids: " + KEY, n2(damaged("gids"))),
    ("store digest", "A the same, beside a wiped secret of the dealer: " + KEY, n2(secret_wiped)),
    ("maker, image", "A sender and image: a holder or the dealer is shut out", [first_record("holder", False), first_record("dealer", False)]),
    ("maker, own line", "A sender and own line: a holder is shut out", n2(first_record("holder", True, 2))),
    ("name stays", "A a name outlives its seed: " + KEY, n2(ended("set"))), ("gid stays", "A gid outlives its record: " + KEY, n2(ended("key"))),
    ("record once", "A a record is taken once, from a message or a copy: " + KEY, [key_again(False), key_again(True)]), ("store digest, nonce key formed", "A digest and nonce key from the seed, beside wiped stores: " + KEY, n2(wiped)),
    ("own line", "A the test of the number, beside a damaged copy: " + SIG, n2(copy_number)), ("image", "A the test of the seed, beside a damaged copy: a holder is shut out", n2(copy_seed)),
    ("nonce key formed", "A the nonce key from the seed, beside wiped copies: " + KEY, n2(lambda net: wiped(net, True))),
    ("store digest, image", "A digest and the test of the seed, beside wiped seeds in stores: holders answer on a false half", n2(false_half)),
    ("gid of a copy", "A gid in a copy, beside T = 2 in the copy of the dealer: " + KEY, n2(copy_T(True))), ("gid of a copy", "A the same, in two copies of holders: " + SIG, n2(copy_T(False))),
    ("store digest, gid at load", "A digest and gid at loading, beside T = 2 in two stores: " + SIG, n2(lowered(2))),
    ("rule in the record, rule before step 4", "C rule in the record, after a restart and under a process that runs, case B: " + KEY, [kept_record(False), kept_record(True)]),
    ("rule in the record", "C the same, case A: a release on a chosen challenge", n2(other_build)), ("rule before step 4", "C the same at step 4 alone: " + FEW, n2(two_cuts)),
    ("record before message", "A a kept record before the message: a refused attempt opens", n2(stale_record)),
    ("new link", "A a new link with each new store: " + KEY, [lost_store("empty"), lost_store("copy")]), ("no old seed", "A no old seed on a new link: " + KEY, n2(lost_store("copy"))),
    ("old store goes", "A a new store takes nothing from the old one, beside a wiped mark, a wiped secret and false links: " + KEY, [started("mark"), started("secret"), started("links")]),
    ("old store goes", "A the same, beside wiped dealt numbers and a fault: a refused attempt opens", n2(started("dealt"))),
    ("fresh identifier", "B a fresh identifier, on a new store of a holder: " + KEY, n2(lost_store("serve"))), ("served set", "B no attempt on an ended set, beside a fault: a refused attempt opens", n2(dealt_twice(True))),
    ("dealer size", "B the size of S at the dealer: " + KEY, n2(served((2,)))), ("dealer distinct", "B distinct members at the dealer: " + KEY, n2(served((2, 2)))),
    ("T formed", "B T from the description at the dealer: " + KEY, n2(served((2,), T=lambda W: 1))), ("dealer links", "B links from the record: " + KEY, n2(served((1, 3), links=own_links))),
    ("seed from dealer", "B the sender of a seed: the set is dead", n2(false_seed)), ("holder size, masks up to T", "B the size of S at a holder, with positions read modulo T: " + FEW, n2(long_list())),
    ("T formed, masks up to T", "B T from the description in this test, with positions read modulo T: " + FEW, n2(long_list(T=6))),
    ("holder distinct, own position", "B distinct members at a holder, and the own position: " + SIG, n2(listed((1, 1, 1), True))),
    ("in list, own position", "B the own number in S, and the own position: " + SIG, n2(not_in_list)),
    ("name once", "B a name is taken once: " + KEY, n2(seed_again)), ("deal once", "B an attempt is dealt once, beside a fault: a refused attempt opens", n2(dealt_twice(False))),
    ("approval first", "C approval before step 1: " + SIG, n2(no_approval)), ("approval names gid", "C an approval names gid: " + SIG, n2(other_key)),
    ("mark", "C numbers above the mark: " + KEY, n2(mark_play(False))), ("mark on disk", "C the mark is written in the same act: " + KEY, n2(mark_play(True))),
    ("last number", "C a last number: the mark moves past all numbers", n2(far_number)), ("rising", "C numbers rise in a request: " + KEY, n2(same_number)),
    ("rule in rq", "C rule in rq: " + KEY, n2(two(build="other"))), ("message in rq", "C the message in rq: " + KEY, n2(two(msg=b"n"))), ("digest in rq", "C the digest in rq: " + KEY, n2(two(wt=77))),
    ("names in rq, names in digest", "C names in rq and in the digest: " + KEY, n2(two_names)), ("names in rq, names in digest, names in pad", "C the same, and the name in the pad: " + SIG, n2(many_lists)),
    ("digest test", "C the test of the pair, case B: " + KEY, n2(two(wt=77, dg_from=ZERO))), ("digest test", "C the same, case A: a release on a chosen challenge", n2(chosen("none"))),
    ("digest from record", "C the digest from the record, case B: " + KEY, n2(two(wt=77, dg_from=ZERO, s2=dict(dg=True)))), ("digest from record", "C the same, case A: a release on a chosen challenge", n2(chosen("copy"))),
    ("message from record", "C the message from the record: " + SIG, n2(other_message)), ("key from description", "C pk and A from the description: " + KEY, n2(other_pk)),
    ("row from description", "C the row from the description: " + KEY, n2(lambda net: weak_row(net, True))), ("modulus from description", "C M from the description, at M = 16: " + KEY, n2(wide_modulus)),
    ("own position", "C the own position: " + SIG, n2(listed((1, 2, 3), True))), ("T at signing", "C T from the description at steps 2 and 4: " + SIG, n2(copied_T)), ("number from record", "C the number from the record: " + KEY, n2(old_number)),
    ("step 2 once", "C step 2 once: a refused attempt opens", n2(step_again(True))), ("step 3 once", "C step 3 once: a refused attempt opens", n2(step_again(False))),
    ("tag on v", "C the tags, on a false number: a refused attempt opens", n2(false_v(0))), ("tag on digest", "C the tag on the digest: a release on a chosen challenge", n2(chosen("own"))),
    ("masks", "C masks: " + FEW, n2(one_short)), ("pd in masks", "C pd in the masks, beside a fault: " + KEY, n2(erred)),
    ("holders' test", "C the holders' test: responses lean toward the key", [leans(1500)]), ("refused stay inside", "C refused draws stay inside: the same", [leans(150)]),
    ("entry number", "C the number of an entry, at the coordinator: the set is dead", n2(altered_entry)), ("final check", "C the last verification: a false signature goes out", n2(false_share)),
    ("verifier picks gid", "C a verifier picks the description by gid: " + SIG, n2(second_key(False))),
]
IDLE = [
    ("owner", "the owner of a store", [lost_store("other")]), ("store digest", "the digest of a store, beside a list S cut to one number", [short_name]),
    ("refused load", "the halt after a refused load alone", [damaged("seed"), damaged("mark")]), ("refused values", "the ban on values of a refused store alone", [damaged("seed"), damaged("mark")]),
    ("holder size", "the size of S at a holder alone", [listed((1,)), long_list()]), ("T formed", "T from the description in this test alone", [listed((1,), T=1), long_list(T=6)]),
    ("masks up to T", "masks for T positions only, alone", [long_list(), long_list(T=6)]), ("holder distinct", "distinct members at a holder alone", [listed((1, 1, 1), True)]),
    ("nonce key formed", "the nonce key from the seed alone, at a load", [wiped]), ("gid at load", "gid at loading alone", [lowered(2), lowered(1)]), ("dealer members", "members of the description at the dealer", [served((1, 7), links=own_links)]),
    ("release digest", "the digest of the release key at the coordinator", [no_verdict]), ("maker", "the sender of a record at a holder or the dealer alone", [first_record("holder", False), first_record("dealer", False), first_record("holder", True), first_record("holder", True, 2)]),
    ("image", "the image alone, at a load or from a message", [first_record("holder", False), false_half]), ("own line", "the own line alone, from a message", [first_record("holder", True, 2)]),
    ("holder members", "members of the description at a holder", [listed((1, 7, 8), True)]), ("in list", "the own number in S alone", [not_in_list]),
    ("names in rq", "names in rq alone", [two_names, many_lists]), ("names in digest", "names in the digest alone", [two_names, many_lists]), ("names in pad", "the name in the pad alone", [many_lists]),
    ("names in rq, names in digest", "names in rq and in the digest, on the play at all positions", [many_lists]),
    ("tag on rq", "the tag on rq", [two_views]), ("ranges", "the range of v", [false_v(1)]),
]
bad = []
def check(text, ok):
    print("ok  " if ok else "FAIL", text, flush=True)
    ok or bad.append(text)
controls(check, TABLE, IDLE, [honest(25, 17, tuple(range(20, 3, -1)), 20), honest(5, 3, (5, 1, 3), 20), honest(5, 3, (2, 3, 4), 10, 3, keep=True), honest(3, 2, (1, 3), 10, set="small", M=2**19), life, short_cap] + [walk] * 30, World)
print("walks under all rules: %d, with %d answers to step 2 and %d to step 4" % tuple(WALK))
for rule in ("rule in the record, rule before step 4", "rule before step 4", "rule in rq", "digest from record", "message from record", "key from description", "own position", "T at signing", "approval names gid", "holder distinct", "holder size"):
    check("walks find a fault without the rule %s" % rule, not all(walk(World(i, rule.split(", "))) for i in range(30)))
print("lean toward the key, responses and standard errors: under all rules %d, %.1f and %d, %.1f; with no test %d, %.1f; with refused draws shown %d, %.1f" % (*LEAN[0], *LEAN[2], *LEAN[1], *LEAN[3]))

# Apart from the parties: a second image of the half, and a secret subset of dealt nonces
rng, s = np.random.default_rng(2026), half(bytes(32), "narrow")
from _fips204 import ntt, mat
A1, A2 = expand_a(bytes(32)), expand_a(bytes([1]) * 32)
Dm, rhs, sol = (A2 - A1) % Q, (mat(A2, ntt(s[:5])) - mat(A1, ntt(s[:5]))) % Q, np.zeros((5, 256), dtype=np.int64)
for j in range(256):
    X = [[int(v) for v in Dm[r, :, j]] + [int(rhs[r, j])] for r in range(5)]
    for k in range(5):
        p = next(r for r in range(k, 5) if X[r][k])
        X[k], X[p] = X[p], X[k]
        X[k] = [x * pow(X[k][k], -1, Q) % Q for x in X[k]]
        X = [X[r] if r == k else [(x - X[r][k] * y) % Q for x, y in zip(X[r], X[k])] for r in range(5)]
    sol[:, j] = [X[r][5] for r in range(5)]
print("a second image gives the first part of a half:", "yes" if (centre(intt(sol)) == s[:5]).all() else "no")
for nn in (256, 1024, 1270, 1600):
    Y, bb = np.rint(rng.normal(0, 124000 / math.sqrt(nn / 2), (1280, nn))), rng.integers(0, 2, nn)
    zz = Y @ bb + cmul(sample_in_ball(rng.bytes(48)), s[:5]).ravel()
    print("least squares finds a secret subset of %d dealt nonces:" % nn, "yes" if (np.rint(np.linalg.lstsq(Y, zz, rcond=None)[0]) == bb).all() else "no")
def boxed(Y, z, rounds=3000):
    """Least squares over the box [0, 1], by projected steps with momentum. It stops when the rounded point leaves a rest as short as c s_1."""
    x = v = np.full(Y.shape[1], 0.5)
    step, t = 1 / np.linalg.norm(Y, 2)**2, 1
    for k in range(rounds):
        nx, nt = np.clip(v - step * (Y.T @ (Y @ v - z)), 0, 1), (1 + math.sqrt(1 + 4 * t * t)) / 2
        v, x, t = nx + (t - 1) / nt * (nx - x), nx, nt
        if k % 50 == 49 and np.abs(z - Y @ np.rint(x)).max() <= BETA:
            break
    return np.rint(x)
for nn in (1600, 2000, 2400, 2800):
    Y, bb = np.rint(rng.normal(0, 124000 / math.sqrt(nn / 2), (1280, nn))), rng.integers(0, 2, nn)
    zz = Y @ bb + cmul(sample_in_ball(rng.bytes(48)), s[:5]).ravel()
    print("least squares over a box finds a secret subset of %d dealt nonces:" % nn, "yes" if (boxed(Y, zz) == bb).all() else "no")
print("all checks passed" if not bad else "A CHECK FAILED")
