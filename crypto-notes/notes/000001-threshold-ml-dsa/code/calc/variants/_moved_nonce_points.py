"""Parties of Frazil with moved nonces that take messages and make tests on them.

Seeds, points, pads, chains, locks, boxes and histories are real. Keys come from an honest dealer. The set-up, and the gates and the check of a batch, are ideal.
A batch passes if all honest preparers hold one name, and its outputs follow from this name. The pair of high parts is drawn from one number on 52 bits.
A history is a string of entries of 56 bytes: eight for the members of the set, filled with zeros, and 48 for the hash. A value that is not held reads as zero.
"""
import os
from collections import Counter, defaultdict
from functools import reduce
from math import exp, floor

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _inputs_kit import Net, Refused, controls, rising, step
from _inputs_kit import Party as Base
from _moulin_tables_points import *

PP, ZERO, RHO, KINDS = 60392640 * Q + 1, bytes(32), (0.74, 0.74), ("attempt", "plain", "double", "coin")
KEYS = [Key(np.random.default_rng(s)) for s in (77, 79)]
consts = lru_cache(None)(lambda f, N: Consts(3, f, f + 2, 2 * f + 1, comb(N, f)))
canon = lambda x: sorted((k, canon(v)) for k, v in x.items()) if isinstance(x, dict) else x
under = lambda x, m: type(x) is int and 0 <= x < m
row = lambda x, n, m: type(x) in (list, tuple) and len(x) == n and all(under(y, m) for y in x)
ints = lambda x: [int(v) for v in x]
entry = lambda S, ct: bytes(S).ljust(8, b"\0") + ct
entries = lru_cache(8)(lambda h: [h[i:i + 56] for i in range(0, len(h), 56)])
members = lambda e: tuple(x for x in e[:8] if x)
stage = lambda h: -(-len(h) // 56)
folded = lambda a: np.concatenate([a[:1], a[1:128] - a[:128:-1]])
layer = lambda k, kid: flow(32, "layer", k, kid)


def small(j, v):
    """A product in GF(2^256) with a point under 8."""
    r = (v if j & 1 else 0) ^ (v << 1 if j & 2 else 0) ^ (v << 2 if j & 4 else 0)
    return r & MASK ^ r >> 256 ^ r >> 256 << 2 ^ r >> 256 << 5 ^ r >> 256 << 10


@lru_cache(16)
def chained(d, h, cut):
    """The digest of an attempt after the entries of its history. cut names the bytes of an entry that are hashed."""
    for e in entries(h) if cut else ():
        d = hashlib.shake_256(b"moved" + d + e[cut[0]:cut[1]]).digest(64)
    return d


@lru_cache(16)
def summed(h): return sum((n * sample_in_ball(e[8:]) for e, n in Counter(entries(h)).items()), np.zeros(256, np.int64))


@lru_cache(None)
def thresholds(C, rho): return [[int(r * mexp(-mpf(C.L) / C.G * i) * 2 ** 52 + 0.5) for i in range(C.G - C.k0)] for r in rho]


def fits(C, rho):
    n = floor((2 * C.level * C.B - 2.0 ** -14) * C.G / C.L)
    return min(rho) >= 1 / 16 and max(rho) + min(rho) * exp(-(n - 1) * C.L / C.G) <= 1 - 2.0 ** -40


def pads(j, keys, kid, label, count=0, m=0):
    """The sum of the pads of j with the other ends, from their layer keys."""
    out = 0
    for l, k in keys.items():
        lab = (label, kid, min(l, j), max(l, j))
        out = (out + (1 if j < l else -1) * res(k, lab, count, m)) % m if m else out ^ kval(k, lab)
    return out


class Seeds(Holder):
    def __init__(s, seeds, j): s.seeds, s.j = seeds, j


class Public:
    """What rho and the high bits of t give."""

    def __init__(k, K): k.pk, k.A, k.off, k.finish, k.t1, k.memo = K.pk, K.A, K.off, K.finish, K.t1, {}

    def shift(k, kappa, d1, i):
        b = np.frombuffer(hashlib.shake_256(H(kappa, d1, i)).digest(2000), np.uint8)
        return (b[b < 252][:1280] % 9).astype(np.int64) - 4

    def pick(k, mu, w, y, h, t):
        """Pick on w* + rd(A y+ - C t): public part of z, w1, hash, c, offset, and the weights of Gamma in T and T'."""
        at = (mu, w.shape, w.tobytes(), y.tobytes(), h, t.tobytes())
        if at not in k.memo:
            C, k.memo[at] = summed(h), None
            w = (w + rd((k.A.times(y) - times_q(C, t)) % Q)) % 2 ** 14
            for o in np.argsort(k.off.scores(w), kind="stable")[:16].tolist():
                w1, ct, c, auto = challenge(mu, k.off.moved(w, o))
                if (auto[1:] ** 2).sum() <= FILTER:
                    own, cross = np.concatenate([auto[:1], 2 * auto[1:]]), folded(star(c, C))
                    k.memo[at] = y + k.off.vector(o), w1, ct, c, o, own - 2 * cross, own + 2 * cross
                    break
        return k.memo[at]


class World:
    """The holders and the ideal parts. The first M holders prepare."""

    def __init__(W, net, M, f, T, corrupt, N=0, K=3, rho=RHO, fixed=False, cap=10 ** 6):
        N = N or M
        W.net, W.rng, W.f, W.holders, W.all, W.C, W.bad = net, net.rng, f, tuple(range(1, N + 1)), tuple(range(1, M + 1)), consts(f, N), tuple(sorted(corrupt))
        W.seeds, W.pair = {U: W.rng.bytes(32) for U in combinations(W.holders, f)}, {p: W.rng.bytes(32) for p in combinations(W.holders, 2)}
        W.pro = dict(M=W.all, f=f, T=T, K=K, rho=rho, fixed=fixed, lanes=tuple(range(N + 1, N + 1 + T - f)), cap=cap)
        W.p, W.keys, W.pubs, W.made, W.truth, W.secret = {j: Member(W, j, j in corrupt) for j in W.holders}, {}, {}, {}, {}, net.rng.bytes(32)
        W.kid = W.key(KEYS[0])

    def forms(W, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        W.net.met.add(rule)
        return rule not in W.net.drop

    def key(W, K):
        """An honest dealer."""
        salt = W.rng.bytes(64)
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.holders})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(W.f)])
        lanes, gam, W.pubs[K.pk] = [deal(K.s[:1280] % Q, at, Q) for at in W.pro["lanes"]], deal((W.C.g * K.gam % PP).astype(object), 0, PP), Public(K)
        for j, p in W.p.items():
            p.dealt(salt=salt, pk=K.pk, t=K.t, lanes=[x[j] for x in lanes], gam=gam[j])
        kid = H("dealt", salt, canon(W.pro), K.pk, K.t.tobytes())
        W.keys[kid] = K
        return kid

    def label(W, rid, kind, a): return (rid, kind if kind in ("attempt", "coin") or W.forms("kind in the address") else "kit", a)
    def second(W): return "mask'" if W.forms("second mask") and W.forms("mask not negated") else "mask"
    def sign(W, mark): return -1 if mark and not W.forms("mask not negated") else 1
    def name(W, kid, counts, S, salts): return H("name", kid, counts if W.forms("both kinds in the name") else (counts[0], counts[1] + counts[2], counts[3]), S, canon(salts))
    def family(W, l): return tuple(x for x in W.holders if x != l)[-W.f:]      # one set without l
    def cut(W): return W.forms("history in d1") and (0 if W.forms("set in an entry") else 8, 56 if W.forms("hash in an entry") else 8)
    def d1(W, kid, S, mu, coin, pos, ds): return H("list", kid, S, mu, coin, [(chained(d, h, W.cut()), k) for d, (_, k, h) in zip(ds, pos)])
    def next(W, d, reply, count, picks): return H(d, reply, count, [p[2:5:2] for p in picks] if W.forms("challenge in d") else 0)

    def outputs(W, run):
        """The outputs of a name at each holder."""
        rid, C = run["rid"], W.C
        if rid not in W.made:
            rng, val, out = np.random.default_rng(list(H(W.secret, rid))), Seeds(W.seeds, None), {j: {} for j in W.holders}
            for kind, n in zip(KINDS, run["counts"]):
                for a in range(n):
                    lab, at, true = W.label(rid, kind, a), {j: {} for j in W.holders}, {}
                    if kind == "attempt":
                        x = true["x"] = C.nonce(rng)
                        e = true["eu"] = (W.keys[run["kid"]].u(x) - val.src((lab, "r"), 256, 2 ** C.n)) % 2 ** C.n
                        for part, m, v in (("x1", C.n, x[:1280]), ("x2", C.n2, x[1280:])):
                            r = [rng.integers(0, 2 ** m, (len(v), 3)) for _ in range(W.f)]
                            for j in W.holders:
                                y = np.zeros((len(v), 3), np.int64)
                                for c in r:
                                    y = gmul(y + c, gpoint(j), m)
                                y[:, 0] += v
                                at[j].update({part: y % 2 ** m, "eu": e})
                    if kind == "double":
                        t, U = thresholds(C, run["rho"]), int(rng.integers(2 ** 52))
                        U2 = U if W.forms("tie") else int(rng.integers(2 ** 52))
                        hi = sum(U < x for x in t[0]) - 1, sum(U2 >= 2 ** 52 - x for x in t[1]) - 1
                    for n2, mark in enumerate(("", "'")[:dict(plain=1, double=2).get(kind, 0)]):
                        o, (lo, top) = int(rng.integers(2 ** RING)), C.coin(rng)
                        o = true["o"] = true["o"] if mark and not W.forms("second o") else o
                        e = true["eo" + mark] = (o - lo - W.sign(mark) * int(val.src((lab, W.second() if mark else "mask"), 1, PP, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING
                        bits = C.bits_of(o, top) if kind == "plain" else [int(hi[n2] >= max(0, -(((o >> C.low) - j - C.k0 - 1) % C.G + C.k0 + 1 - C.G))) for j in range(C.G)]
                        true["bits" + mark], r = bits, [[int.from_bytes(rng.bytes(32), "little") for _ in range(W.f)] for _ in bits]
                        for j in W.holders:
                            at[j].update({"eo" + mark: e, "bits" + mark: [reduce(lambda v, x: small(j, v ^ x), c, 0) ^ b for b, c in zip(bits, r)]})
                    W.truth[H("last", rid), kind, a] = dict(true, lab=lab)
                    for j in W.holders:
                        out[j][kind, a] = at[j]
            W.made[rid] = out
        return W.made[rid]

    def verdict(W):
        """Join and Verdict. Gives the last digest, or None."""
        runs = [W.p[j].run for j in W.all if not W.p[j].corrupt]
        if len({r["rid"] for r in runs}) != 1:
            return None
        for j in W.all:
            W.p[j].passed(runs[0]["rid"], W.outputs(runs[0])[j])
        return H("last", runs[0]["rid"])

    def scores(W, a, k, pick, kid=None):
        """The true values of T and T' modulo P. Only the tests of plays read them."""
        x, n = W.truth[a], 2 ** W.C.n
        u = Seeds(W.seeds, None).src((x["lab"], "r"), 256, n, to=PP, mod=PP, coin=False) + scaled(x["eu"], n, PP, n // 2 + 0 * x["eu"])
        cu, gam = int(pick[3].astype(object) @ u), (W.C.g * W.keys[kid or W.kid].gam).astype(object)
        return (cu + int(pick[5].astype(object) @ gam)) % PP, (int(pick[6].astype(object) @ gam) - cu) % PP


def closing(f):
    """A refusal closes the list that the message names."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None and msg.get("coin") in s.lists and not s.corrupt:
            s.shut(msg["coin"])
        return out
    return run


class Member(Base):
    def __init__(s, W, j, corrupt):
        super().__init__(W.net, j, corrupt)
        s.W, s.j, s.profile, s.keys, s.count = W, j, W.pro, {}, defaultdict(int)      # seeds and keys are the store, and the caller keeps the count
        s.seeds, s.pair = {U: k for U, k in W.seeds.items() if j not in U}, defaultdict(lambda: ZERO, {l: W.pair[min(j, l), max(j, l)] for l in W.holders if l != j})
        s.restart()

    def restart(s): s.newest, s.run, s.items, s.lists, s.ok, s.masked, s.rng = None, None, {}, {}, [], [], np.random.default_rng(s.net.rng.integers(2 ** 62))
    def approve(s, kid, message, S=None): s.ok.append((kid, message, S))

    def must(s, holds):
        if not holds:
            raise Refused("held")

    @step("salt", "pk", "t", "lanes", "gam")
    def dealt(s, salt, pk, t, lanes, gam):
        """Takes the profile of its caller and a deal."""
        pro = s.profile
        M, f, T = len(pro["M"]), pro["f"], pro["T"]
        s.need(sizes=2 * f + 1 <= T <= M and (2 * T - M > f or pro["fixed"]), rates=fits(s.W.C, pro["rho"]))
        s.keys[H("dealt", salt, canon(pro), pk, t.tobytes())] = dict(pro=pro, pub=s.W.pubs[pk], t=t, lanes=lanes, gam=gam)
        return True

    @step("kid")
    def report(s, kid):
        s.must(kid in s.keys)
        return s.keys[kid]["pub"].pk, s.keys[kid]["t"]

    def at(s, own=False): return Seeds(s.seeds, None if own else s.j)
    def kk(s, x, slot, owner=None, own=False): return s.at(own).ksrc((s.items[x]["lab"], slot), owner)
    def pp(s, x, slot, owner=None, own=False): return s.at(own).src((s.items[x]["lab"], slot), 6, PP, owner=owner) + np.zeros(6, object)

    def third(s, k, l, own=False):
        seeds = s.seeds if s.W.forms("all sets") else {U: x for U, x in s.seeds.items() if U == s.W.family(l)}
        return Seeds(seeds, None if own else s.j).ksrc((s.items[k]["lab"], ("s", l, 2 if s.W.forms("move seed") else 1)), l) if s.items[k]["kind"] == "double" else 0

    def seeds_of(s, k): return (lambda a: (a, a ^ s.kk(k, ("s", s.j, 1), s.j, True), a ^ s.third(k, s.j, True)))(s.kk(k, ("s", s.j, 0), s.j, True))
    def held(s, x): return type(x) is tuple and x in s.items and (s.items[x]["state"] != "spent" or not s.keeps("not spent"))
    def pad(s, kid, among, label, count=0, m=0): return pads(s.j, {l: layer(s.pair[l], kid) for l in set(among) - {s.j}}, kid, label, count, m)
    def term(s, L, use, i, wire, count=0, m=0): return s.pad(L["kid"], L["S"], (use, L["d"], i, wire), count, m)

    @step("kid")
    def salt(s, kid):
        s.must(kid in s.keys and s.j in s.keys[kid]["pro"]["M"])
        s.newest = kid, s.fresh(64)
        return s.newest[1]

    @step("kid", "counts", "salts", "S?", "rho?")
    def join(s, kid, counts, salts, S=None, rho=None):
        s.must(kid in s.keys and row(counts, 4, 65) and sum(counts[:3]) > 0 and tuple(salts) == s.keys[kid]["pro"]["M"])
        pro = s.keys[kid]["pro"]
        s.must((S is not None) == pro["fixed"] and (S is None or len(S) == pro["T"] and rising(S) and set(S) <= set(pro["M"])))
        s.need(own_salt=s.newest == (kid, salts[s.j]), count=s.count[kid] + counts[0] <= pro["cap"])
        s.newest, s.count[kid] = None, s.count[kid] + counts[0]
        s.run = dict(rid=s.W.name(kid, counts, S, salts), kid=kid, counts=counts, S=S, rho=pro["rho"] if rho is None or s.W.forms("own rates") else rho)
        return True

    def passed(s, rid, out):
        """The pass, from the ideal batch."""
        run, s.run, g = s.run, None, H("last", rid)
        for kind, n in zip(KINDS, run["counts"]):
            for a in range(n):
                if (kind, a) in out:
                    s.items[g, kind, a] = dict(out[kind, a], kind=kind, lab=s.W.label(rid, kind, a), state="held" if kind == "attempt" else "free", kid=run["kid"], S=run["S"])

    @step("run")
    def rebuild(s, run):
        """After a restart the coordinator hands over the request and the replies of a batch."""
        s.need(no_rebuild=False)
        s.run = run
        s.passed(run["rid"], s.W.outputs(run)[s.j])
        return True

    @step("attempt")
    def commit(s, attempt):
        s.must(s.held(attempt) and s.items[attempt]["state"] == "held")
        it, C, out = s.items[attempt], s.W.C, {}
        key = s.keys[it["kid"]]
        M, mu, it["state"] = key["pro"]["M"], s.at().src((it["lab"], "mu"), 1280, Q), "committed"
        for part, n, k, V, size, wire in (("x1", C.n, C.k1, C.V1, C.T1, -mu), ("x2", C.n2, C.k2, C.V2, C.T2, key["pub"].A.times(mu))):
            out[part] = np.full(len(wire), -1)
            for start in range(len(M)):
                P_ = tuple(sorted(M[(attempt[2] + start + i) % len(M)] for i in range(size)))
                if s.j in P_:
                    a = gmul(it[part][start::len(M)] * k % 2 ** n, gweight(s.j, P_, n), n)[:, 0]
                    y = np.rint(Q * a / 2 ** n + s.rng.normal(0, V ** .5, len(a))).astype(np.int64)
                    d = (y + lagrange(s.j, P_, Q) * wire[start::len(M)] + s.pad(it["kid"], P_, ("commit", attempt, part, start), len(a), Q)) % Q
                    out[part][start::len(M)] = d if part == "x1" else (d << C.r) // Q
            del it[part]
        return out

    @step("attempt", "w")
    def take(s, attempt, w):
        s.must(s.held(attempt) and attempt[1] == "attempt" and s.items[attempt]["state"] != "held")
        it = s.items[attempt]
        s.need(take_once=it["state"] == "committed", form_of_w=commitment(w))
        it.update(w=w, d=H(attempt, w.tolist()), h=b"", state="free" if it["state"] == "committed" else it["state"])
        return True

    def shut(s, coin, keep=()):
        """Closes a list and spends its items."""
        for x in s.lists.pop(coin)["names"]:
            if x not in keep and not s.corrupt:
                s.items.pop(x, None)

    @step("item")
    def spend(s, item):
        s.must(s.held(item))
        [s.shut(coin) for coin, L in list(s.lists.items()) if item in L["names"]]
        s.items.pop(item, None)
        return True

    @step("coin")
    def close(s, coin):
        s.must(coin in s.lists)
        s.shut(coin)
        return True

    def start(s, **msg):
        """List. A second List on a coin closes the first."""
        if msg.get("coin") in s.lists and s.keeps("close at a second List"):
            s.shut(msg["coin"])
        return s.listing(**msg)

    @step("kid", "S", "message", "coin", "pos", "mu?", "stages?")
    def listing(s, kid, S, message, coin, pos, mu=None, stages=None):
        """A position is an attempt, a kit and a history."""
        s.must(kid in s.keys and 0 < len(pos) <= 16 and all(len(p) == 3 and type(p[2]) is bytes for p in pos))
        names, key = [coin] + [x for p in pos for x in p[:2]], s.keys[kid]
        s.must(all(s.held(x) for x in names))
        its, pro = [s.items[x] for x in names], key["pro"]
        ok = [a for a in s.ok if a[1] == message and (a[0] == kid or not s.keeps("approval kid")) and (a[2] in (None, S) or not s.keeps("approval S"))]
        s.need(approval=bool(ok), size_of_S=len(S) == pro["T"], distinct_S=rising(S), members_of_S=set(S) <= set(pro["M"]), member=s.j in S, S_of_the_items=all(i["S"] in (None, S) for i in its),
               sorts=coin[1] == "coin" and all(a[1] == "attempt" and k[1] in KINDS[1:3] for a, k, _ in pos), item_kid=all(i["kid"] == kid for i in its),
               distinct=len(set(names)) == len(names), free=all(i["state"] == "free" for i in its))
        s.must(all("w" in s.items[a] and "bits" in s.items[k] for a, k, _ in pos))
        for n, (a, k, h) in enumerate(pos):
            own = s.items[a]["h"]
            more, at = [members(e) for e in set(entries(h[len(own):] if h.startswith(own) else h))], stage(h) if stages is None or s.keeps("own stage") else stages[n]
            s.need(form_of_h=len(h) % 56 == 0 and all(e == entry(members(e), e[8:]) for e in set(entries(h))), own_history=h.startswith(own), no_trust=not (pro["fixed"] and more), not_named=all(s.j not in e for e in more),
                   size_of_an_entry=all(len(e) == pro["T"] for e in more), distinct_in_an_entry=all(rising(e) for e in more), members_of_an_entry=all(set(e) <= set(pro["M"]) for e in more),
                   cap=at <= pro["K"], kind=s.items[k]["kind"] == KINDS[1 + (at < pro["K"])])
        if ok and s.keeps("approval once"):
            s.ok.remove(ok[0])
        for i in its:
            i["state"] = "listed"
        for a, _, h in pos:
            s.items[a]["h"] = s.items[a]["h"] if s.keeps("history stays at List") else h
        its[0]["state"], mu = "spent", message_representative(key["pub"].pk, message) if mu is None or s.keeps("form mu") else mu
        d, s.masked = s.W.d1(kid, S, mu, coin, pos, [s.items[p[0]]["d"] for p in pos]), []
        s.lists[coin] = L = dict(kid=kid, S=S, mu=mu, d1=d, d=d, coin=coin, pos=pos, names=names, at=0, last=[], kappa=None, first=True, pick={}, num={}, sent=set(),
                                 ch=H("chain", d, s.j, s.kk(coin, ("x", s.j), s.j, True) * s.W.forms("coin key")))
        return [kmul(lagrange(s.j, S, 0), s.kk(coin, i)) ^ s.term(L, "coin", 0, i) for i in (0, 1)]

    def numbers(s, L, i):
        """The points of T + r and, on a double kit, of T' + r'."""
        W, (a, k, _), pk, n = s.W, L["pos"][i], L["pick"][i], 2 ** s.W.C.n
        it, kit, out = s.items[a], s.items[k], []
        cu = int(pk[3].astype(object) @ (s.at().src((it["lab"], "r"), 256, n, to=PP, mod=PP, coin=False) + scaled(it["eu"], n, PP, n // 2 + 0 * it["eu"])))
        for mark, sign, w in (("", 1, pk[5]), ("'", -1, pk[6]))[:1 + (kit["kind"] == "double")]:
            r = int(s.at().src((kit["lab"], W.second() if mark else "mask"), 1, PP)[0]) * W.sign(mark) + (PP * kit["eo" + mark] + 2 ** (RING - 1) >> RING)
            out.append((sign * cu + int(w.astype(object) @ s.keys[L["kid"]]["gam"]) + r) % PP)
        return out

    def body(s, L, i, terms):
        (a, k, h), key = L["pos"][i], s.keys[L["kid"]]
        lanes, c = key["pro"]["lanes"], L["pick"][i][3] - summed(h)
        n = len(lanes)
        z = np.zeros(-(-1280 // n) * n, np.int64)
        for t, at in enumerate(lanes):
            z[t:1280:n] = (s.at().src((s.items[a]["lab"], "mu"), 1280, Q, one=at) + times_q(c, key["lanes"][t]))[t::n] * lagrange(at, lanes, Q, s.j) % Q
        z, (k0, k1, k2) = ser([z.reshape(-1, n).sum(1) % Q]), s.seeds_of(k)
        box = xor(bytes(8) + ser([k0]), flow(40, "box", L["d"], i, s.j, k2)) if s.items[k]["kind"] == "double" else b""
        data = ser(terms) + box + xor(z, flow(len(z), "lock", L["d"], i, s.j, k1))
        out = xor(data, flow(len(data), "body", L["d"], i, L["ch"]))
        L["ch"] = H(L["ch"], k0 * s.W.forms("reject key"))
        L["sent"].add(i)
        return out

    @closing
    @step("coin", "reply", "count", "t?", "start?")
    def more(s, coin, reply, count, t=None, start=None):
        """Mask and Release. A request may name the first position to mask. Under the rule on order it must be the next one."""
        s.must(coin in s.lists)
        L, W, out = s.lists[coin], s.W, {}
        key, S, first, at = s.keys[L["kid"]], L["S"], L["kappa"] is None, L["at"] if start is None else start
        due = [(L, i) for i in L["last"]] if W.forms("own list") else s.masked      # what its last message masked, on this list or on any
        s.need(form_of_the_coin=not first or row(reply, 2, 2 ** 256),
               whole_replies=first or [len(D) for D in reply] == [len(Y["num"][i]) for Y, i in due], ranges=first or all(under(x, PP) for D in reply for x in D),
               order=at == L["at"] and under(count, len(L["pos"]) - at + 1), listed=lambda: all(s.items[p[1]]["state"] == "listed" for p in L["pos"][at:at + count]))
        s.must((count or due or s.corrupt) and 0 <= at and 0 <= at + count <= len(L["pos"]) and (first or all(s.held(x) for Y, i in due for x in Y["pos"][i][:2])))
        now, new, L["kappa"] = [] if first else [(Y, i, D) for (Y, i), D in zip(due, reply)], list(range(at, at + count)), L["kappa"] or reply
        for i in new:
            a, _, h = L["pos"][i]
            L["pick"][i] = key["pub"].pick(L["mu"], s.items[a]["w"], key["pub"].shift(L["kappa"], L["d1"], i), h, key["t"] if t is None or W.forms("own t") else t)
            s.must(L["pick"][i] is not None)
        L["at"], L["d"] = at + count, W.next(L["d"], reply, count, [L["pick"][i] for i in new])
        LP, LK = lagrange(s.j, S, PP), lagrange(s.j, S, 0)
        if now and L["first"]:
            L["first"], gap = False, [s.kk(coin, i) ^ L["kappa"][i] for i in (0, 1)]
            out["xi"] = {l: kmul(LK, s.kk(coin, ("x", l), l) ^ kmul(s.kk(coin, ("b", l, 0)), gap[0]) ^ kmul(s.kk(coin, ("b", l, 1)), gap[1])) ^ s.term(L, "xi", 0, l) for l in S}
        if now:
            k0, out["xp"], out["body"] = now[0][0]["pos"][now[0][1] * W.forms("new key")][1], {}, {}
            blinds = (0, 0) if not W.forms("two blinds") else (0, 1) if W.forms("second blind") else (0,)
            for g in S[:W.f + 1]:
                v = s.pp(k0, ("x", g), g) + sum(s.pp(Y["pos"][i][1], ("b", g, b)) * (x - y) for Y, i, D in now for b, x, y in zip(blinds, Y["num"][i], D))
                out["xp"][g] = (LP * v + s.term(L, "xp", 0, g, 6, PP)) % PP
            if s.j in S[:W.f + 1]:
                L["ch"] = H(L["ch"], ints(s.pp(k0, ("x", s.j), s.j, True) * W.forms("keeper key")))
            for Y, i, D in now:
                k, V = Y["pos"][i][1], dict(L, pos=Y["pos"], pick=Y["pick"], sent=Y["sent"])
                b = [s.items[k].get("bits" + mark, defaultdict(int))[W.C.first(x)] for mark, x in zip(("", "'"), D)] + [0]
                out["body"][i] = s.body(V, i, [kmul(LK, s.kk(k, ("s", l, 0), l) ^ kmul(b[0], s.kk(k, ("s", l, 1), l)) ^ kmul(b[1], s.third(k, l))) ^ s.term(L, "seed", i, l) for l in S])
                L["ch"] = V["ch"]
        out["mask"] = []
        for i in new:
            s.items[L["pos"][i][1]]["state"] = "masked" if s.keeps("kit mark") else "listed"
            L["num"][i] = s.numbers(L, i)
            out["mask"].append([(LP * x + int(s.term(L, "mask", i, n * W.forms("wire in a pad"), 1, PP)[0])) % PP for n, x in enumerate(L["num"][i])])
        L["last"] = new if new or W.forms("one Release") else L["last"]
        s.masked = [(L, i) for i in L["last"]]
        return out

    @closing
    @step("coin", "keys", "entry?")
    def reclaim(s, coin, keys, entry=None):
        """Reclaim. A key is a position, a sort (1 for accept and 2 for move) and the key."""
        s.must(coin in s.lists and keys)
        L = s.lists[coin]
        s.must(all(under(i, len(L["pos"])) and n in (1, 2) and s.held(L["pos"][i][1]) for i, n, _ in keys))
        moves, hits, own = [i for i, n, _ in keys if n == 2], [i for i, n, _ in keys if n == 1], lambda i: s.seeds_of(L["pos"][i][1])
        s.need(body_sent=all(i in L["sent"] for i, _, _ in keys), one_key=len({i for i, _, _ in keys}) == len(keys), one_accept=len(hits) <= 1, accept_last=all(i <= x for i in moves for x in hits),
               plain_move=all(s.items[L["pos"][i][1]]["kind"] == "double" for i in moves),
               showing=lambda: all(key == own(i)[n] or n == 2 and not s.keeps("move key") and key == own(i)[0] for i, n, key in keys))
        behind = [(i, p) for i, p in enumerate(L["pos"]) if hits and i > min(hits)]
        keep = [L["pos"][i][0] for i in moves] + [L["pos"][i][1] for i in moves if not s.keeps("a move frees no kit")]
        keep += [x for _, (a, k, _) in behind for x in (a, k) if s.held(x) and (x == a or s.items[x]["state"] == "listed")]
        for i in moves + [i for i, _ in behind if i in L["pick"] and not s.keeps("no entry behind a release")]:
            if i in L["pick"] and s.held(L["pos"][i][0]):
                s.items[L["pos"][i][0]]["h"] = L["pos"][i][2] + (bytes(L["S"]).ljust(8, b"\0") + L["pick"][i][2] if entry is None or s.keeps("own entry") else entry)
        for x in keep:
            if s.held(x):
                s.items[x]["state"] = "free"
        if s.keeps("spend the rest"):
            s.shut(coin, keep)
        s.lists.pop(coin, None)
        if not s.keeps("forget"):
            s.lists[coin] = L
        return True


class Desk(Base):
    """The coordinator. It holds what was sent, and no key. Plays change what it tells."""

    def __init__(c, W):
        super().__init__(W.net, "desk")
        c.W, c.held, c.known = W, {}, {}

    def public(c, kid):
        """The public key and the whole of t, from the holders."""
        if kid not in c.known:
            told = [(pk, t.tobytes()) for pk, t in filter(None, (p.report(kid=kid) for p in c.W.p.values()))]
            pk, t = next(x for x in told if told.count(x) > c.W.f or not c.keeps("t from f + 1"))
            c.known[kid] = c.W.pubs[pk], np.frombuffer(t, np.int64)
        return c.known[kid]

    def batch(c, counts, kid=None, tell=None, req=None, **more):
        """One batch with Commit. Gives the names of attempts, kits of both kinds and coins, or None."""
        W = c.W
        kid = kid or W.kid
        c.req = req = req or dict(kid=kid, counts=counts, salts={j: W.p[j].salt(kid=kid) for j in W.all}, **more)
        if not all([W.p[j].join(**(tell(j, dict(req)) if tell else req)) for j in W.all]):
            return None
        c.run = dict(rid=W.name(kid, req["counts"], req.get("S"), req["salts"]), kid=kid, counts=req["counts"], S=req.get("S"), rho=W.pro["rho"])
        g = W.verdict()
        if g is None:
            return None
        out = [[(g, kind, a) for a in range(n)] for kind, n in zip(KINDS, req["counts"])]
        for a in out[0]:
            c.commit(a, kid)
        return out

    def commit(c, a, kid):
        W, C = c.W, c.W.C
        sent = [W.p[j].commit(attempt=a) for j in W.all]
        if None not in sent:
            tot = lambda part: sum(np.maximum(m[part], 0) for m in sent)
            e, J = tot("x1") % Q, tot("x2") % 2 ** C.r
            c.held[a] = dict(e=e, w=rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + c.public(kid)[0].A.times(e)) % Q))
            c.tell_w(a)

    def tell_w(c, a): return [c.W.p[j].take(attempt=a, w=c.held[a]["w"]) for j in c.W.all]

    def start(c, msg, coin, pos, S, kid=None, approve=True, told=None, only=None, **more):
        """Round 1. told: other positions for some parties. only: the parties that get the request. Gives a run, or None if a party refuses."""
        W = c.W
        kid, who = kid or W.kid, sorted(set(only or S))
        if approve:
            [W.p[j].approve(kid, msg) for j in who]
        got = [W.p[j].start(kid=kid, S=S, message=msg, coin=coin, pos=(told or {}).get(j, pos), **more) for j in who]
        if None in got:
            return None
        pub, t = c.public(kid)
        mu = more.get("mu") or message_representative(pub.pk, msg)
        d = W.d1(kid, S, mu, coin, pos, [H(p[0], c.held[p[0]]["w"].tolist()) for p in pos])
        kappa = [reduce(int.__xor__, x) for x in zip(*got)]
        return dict(S=S, who=who, kid=kid, msg=msg, mu=mu, coin=coin, pos=pos, pub=pub, t=t, kappa=kappa, next=kappa, d1=d, d=d, ch=None, at=0, last=[], rounds=1,
                    D={}, told={}, bodies={}, opened={}, keys={}, boxes={}, z={}, core={}, out={}, sent={})

    def pick(c, R, i): return R["pub"].pick(R["mu"], c.held[R["pos"][i][0]]["w"], R["pub"].shift(R["kappa"], R["d1"], i), R["pos"][i][2], R["t"])

    def step(c, R, count, reply=None, **more):
        """One more round. It sends the reply, and keeps sums, keys of chains and bodies."""
        W, reply = c.W, R["next"] if reply is None else reply
        if R["rounds"] == 1:
            R["kappa"] = reply
        R["sent"] = got = {j: W.p[j].more(coin=R["coin"], reply=reply, count=count, **more) for j in R["who"]}
        if None in got.values():
            return False
        R["at"] = more.get("start", R["at"])
        new, ms, drop = list(range(R["at"], R["at"] + count)), list(got.values()), W.net.drop
        now = list(ms[0].get("body", ()))
        R["told"].update(zip(now, reply))
        R["d"], R["at"], R["rounds"] = W.next(R["d"], reply, count, [c.pick(R, i) or (0,) * 5 for i in new]), R["at"] + count, R["rounds"] + 1
        if "xi" in ms[0]:
            R["xi"] = {l: reduce(int.__xor__, (m["xi"][l] for m in ms)) for l in R["S"]}
            R["ch"] = {l: H("chain", R["d1"], l, x * ("coin key" not in drop)) for l, x in R["xi"].items()}
        more = {g: ints(sum(m["xp"][g] for m in ms) % PP * ("keeper key" not in drop)) for g in ms[0].get("xp", ())}
        for i in now:
            R["bodies"][i] = dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more=more if i == now[0] else {})
        for n, i in enumerate(new):
            R["D"][i] = tuple(sum(x) % PP for x in zip(*(m["mask"][n] for m in ms)))
        R["next"], R["last"] = [R["D"][i] for i in new], new
        return True

    def response(c, R, i, keys, short=True):
        """mu + (c - C) s1 + e + public part, if these keys open the points: it is short, or (short=False) the points have their form."""
        lanes = c.W.pro["lanes"]
        pts = {j: np.frombuffer(xor(z, flow(len(z), "lock", R["bodies"][i]["d"], i, j, keys[j])), np.int64) for j, (_, _, z) in R["opened"][i].items()}
        if any((p < 0).any() or (p >= Q).any() for p in pts.values()) or not c.pick(R, i):
            return None
        out = np.zeros(len(pts[R["S"][0]]) * len(lanes), np.int64)
        for t, at in enumerate(lanes):
            out[t::len(lanes)] = sum(lagrange(j, R["S"], Q, at) * p % Q for j, p in pts.items()) % Q
        R["core"][i] = out[:1280], c.pick(R, i)[3] - summed(R["pos"][i][2])
        z = centre(out[:1280] + c.held[R["pos"][i][0]]["e"] + c.pick(R, i)[0], Q)
        return z if abs(z).max() < 2 ** 21 or not short else None

    def open(c, R, i, short=True):
        """Opens position i: 1 for a release, 2 for a move, 3 if f + 1 or more boxes open and others do not, and else 0. Callers stop the list at 1 and 3."""
        b, cut, n = R["bodies"][i], 40 * (R["pos"][i][1][1] == "double"), 32 * len(R["S"])
        for g, x in b["more"].items():
            R["ch"][g] = H(R["ch"][g], x)
        data = {j: xor(x, flow(len(x), "body", b["d"], i, R["ch"][j])) for j, x in b["of"].items()}
        R["opened"][i] = got = {j: (unser(x[:n], [0] * len(R["S"])), x[n:n + cut], x[n + cut:]) for j, x in data.items()}
        keys = dict(zip(R["S"], (reduce(int.__xor__, x) for x in zip(*(t for t, _, _ in got.values())))))
        boxes = {j: xor(x, flow(cut, "box", b["d"], i, j, keys[j])) for j, (_, x, _) in got.items()}
        R["boxes"][i] = good = [j for j, x in boxes.items() if cut and x[:8] == bytes(8)]
        z, moved = c.response(R, i, keys, short), len(good) == len(got)
        part = z is None and not moved and len(good) > c.W.f * c.keeps("f + 1 boxes")
        R["keys"][i], R["z"][i], R["out"][i] = keys, z, 1 if z is not None else 2 if moved else 3 if part else 0
        R["ch"] = {j: H(x, (int.from_bytes(boxes[j][8:], "little") if moved else keys[j]) * ("reject key" not in c.net.drop)) for j, x in R["ch"].items()}
        return 0 if part and not c.keeps("stop at part of the boxes") else R["out"][i]

    def after(c, R, i): return R["pos"][i][2] + entry(R["S"], c.pick(R, i)[2])

    def show(c, R, moves, hit=None, to=None, **more):
        keys = lambda j: [(i, 2, R["keys"][i][j]) for i in moves] + ([] if hit is None else [(hit, 1, R["keys"][hit][j])])
        return all([c.W.p[j].reclaim(coin=R["coin"], keys=keys(j), **more) for j in to or R["who"]])

    def end(c, R):
        """The last message of an honest run: to each signer its move keys that opened and the accept key, or a close."""
        for j in R["who"]:
            keys = [(i, 2 if o > 1 else 1, R["keys"][i][j]) for i, o in R["out"].items() if o == 1 or j in R["boxes"][i] and (o == 2 or o == 3 and c.keeps("show at part of the boxes"))]
            c.W.p[j].reclaim(coin=R["coin"], keys=keys) if keys else c.W.p[j].close(coin=R["coin"])

    def finish(c, R, i):
        """The signature, or None. With no Verify it hands out what it has."""
        sig = R["pub"].finish(R["msg"], R["z"][i], *c.pick(R, i)[1:4])
        return (sig or None) if c.keeps("verify") or sig is not False else b"refused"
