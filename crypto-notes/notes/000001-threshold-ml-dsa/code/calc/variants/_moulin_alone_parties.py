"""Parties of Frazil with few signers that take messages and make the tests of Tables A to C (proofs/frazil-alone.md).

Seeds, points, deposits, pads, chains and locks are real. Keys come from an honest dealer. Set-ups, and the gates and the check of a batch, are ideal.
A batch passes if all honest preparers of the request hold one name, and its outputs follow from this name. Points of bits lie in GF(16).
A value lies at a position under the name of its item, so an item that is read as another kind gives its own values:
lambda of a blind lies where a kit has its screen a, and lambda'' lies where a coin has kappa.
A step that reads a value which the party does not hold is refused. Where a play drops this refusal, the value reads as zero.
"""
import os
from collections import defaultdict
from functools import reduce

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

from _inputs_kit import Net, Refused, controls, rising, step
from _inputs_kit import Party as Base
from _moulin_alone import *

ZERO, KEYS = bytes(32), [Key(np.random.default_rng(s)) for s in (78, 79)]


def kpow(a, e):
    r = 1
    while e:
        r, a, e = kmul(r, a) if e & 1 else r, kmul(a, a), e >> 1
    return r


EL = next([0] + [kpow(g, i) for i in range(1, 16)] for z in range(2, 99) for g in [kpow(z, MASK // 15)] if kpow(g, 3) != 1 and kpow(g, 5) != 1)      # GF(16) in GF(2^256)


@lru_cache(None)
def kweight(zeros, at, one):
    r = 1
    for u in zeros:
        r = kmul(r, kmul(EL[at] ^ EL[u], kinv(EL[one] ^ EL[u])))
    return r


klag = lambda j, among, at=0: kweight(tuple(u for u in among if u != j), at, j)
consts = lru_cache(None)(lambda f, M: Consts(3, f, f + 2, 2 * f + 1, comb(M, f)))
canon = lambda x: sorted((k, canon(v)) for k, v in x.items()) if isinstance(x, dict) else x
under = lambda x, m: type(x) is int and 0 <= x < m
row = lambda x, n, m: type(x) is list and len(x) == n and all(under(y, m) for y in x)
SHAPE = dict(g=(128, 6), u=(256, 6), r=(6,), ba=(6,), bl=(6,))


class Seeds(Holder):
    """Points at j of the values that these seeds give, or the values if j is None."""

    def __init__(s, seeds, j): s.seeds, s.j = seeds, j

    def ksrc(s, label, owner=None):
        out = 0
        for U, k in s.seeds.items():
            if owner not in U:
                out ^= kmul(kweight(U, s.j, 0), kval(k, label)) if s.j else kval(k, label)
        return out


class Public:
    """What rho and t give."""

    def __init__(k, K): k.pk, k.A, k.finish, k.K, k.memo = K.pk, K.A, K.finish, K.pick, {}

    def pick(k, mu, w, kappa, d1, i):
        at = (mu, w.shape, w.tobytes(), H(kappa, d1, i))
        if at not in k.memo:
            k.memo[at] = k.K(mu, w, at[3])
        return k.memo[at]


class World:
    """The holders and the ideal parts."""

    def __init__(W, net, M, f, T, four, corrupt, cap):
        W.net, W.rng, W.f, W.all, W.C, W.bad, W.cap = net, net.rng, f, tuple(range(1, M + 1)), consts(f, M), tuple(sorted(corrupt)), cap
        W.p, W.setups, W.keys, W.pubs, W.made, W.ran, W.truth, W.secret = {j: Member(W, j, j in corrupt) for j in W.all}, {}, {}, {}, {}, {}, {}, net.rng.bytes(32)
        W.su = W.setup()
        W.kid = W.key(KEYS[0], W.su, T, four)

    def setup(W, f=None, names=None):
        """A set-up, with its terms: the degree, and who stands at each number."""
        su, seeds, pair = W.rng.bytes(16), {U: W.rng.bytes(32) for U in combinations(W.all, f or W.f)}, {p: W.rng.bytes(32) for p in combinations(W.all, 2)}
        W.setups[su] = seeds, pair
        for j, p in W.p.items():
            p.terms[su] = f or W.f, names or W.all
            p.setups[su] = {U: k for U, k in seeds.items() if j not in U}, defaultdict(lambda: ZERO, {l: pair[min(j, l), max(j, l)] for l in W.all if l != j})
        return su

    def key(W, K, su, T, four, told=()):
        """An honest dealer. The callers of the holders name one profile, and the caller of the dealer names it with the changes told."""
        M, salt = len(W.all), W.rng.bytes(64)
        pro = dict(M=W.all, f=W.f, T=T, four=four, lanes=tuple(range(M + 1, M + 1 + max(T - W.f, 1))), cap=W.cap)
        told = dict(pro, **dict(told))
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in told["M"]})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(told["f"])])
        lanes, gam, W.pubs[K.pk] = [deal(K.s[:1280] % Q, at, Q) for at in told["lanes"]], deal((W.C.g * K.gam % PP).astype(object), 0, PP), Public(K)
        for j, p in W.p.items():
            p.profile = pro
            p.dealt(salt=salt, pk=K.pk, lanes=[x[j] for x in lanes], gam=gam[j], su=su, pro=told)
        kid = H("dealt", salt, canon(pro), su, K.pk)
        W.keys[kid], W.sent = (K, W.pubs[K.pk], pro), lanes
        return kid

    def outputs(W, run):
        """The outputs of a name at each holder."""
        rid, C = run["rid"], W.C
        if rid not in W.made:
            rng, val, out = np.random.default_rng(list(H(W.secret, rid))), Seeds(W.setups[run["su"]][0], None), {j: {} for j in W.all}
            for kind, n in zip(("attempt", "kit", "coin"), run["counts"]):
                for a in range(n):
                    lab, at = (rid, kind, a), {j: {} for j in W.all}
                    if kind == "attempt":
                        x = W.truth[lab] = C.nonce(rng)
                        e = (W.keys[run["kid"]][0].u(x) - val.src((lab, "r"), 256, 2 ** C.n)) % 2 ** C.n
                        for part, m, v in (("x1", C.n, x[:1280]), ("x2", C.n2, x[1280:])):
                            r = [rng.integers(0, 2 ** m, (len(v), 3)) for _ in range(W.f)]
                            for j in W.all:
                                y = np.zeros((len(v), 3), np.int64)
                                for c in r:
                                    y = gmul(y + c, gpoint(j), m)
                                y[:, 0] += v
                                at[j].update({part: y % 2 ** m, "eu": e})
                    if kind == "kit":
                        o, (lo, hi) = int(rng.integers(2 ** RING)), C.coin(rng)
                        e = (o - lo - int(val.src((lab, "mask"), 1, PP, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING
                        bits = W.truth[lab] = C.bits_of(o, hi)
                        r = [[EL[t] for t in rng.integers(0, 16, W.f)] for _ in bits]
                        for j in W.all:
                            at[j].update(eo=e, bits=[reduce(lambda v, x: kmul(EL[j], v ^ x), c, 0) ^ b for b, c in zip(bits, r)])
                    for j in W.all:
                        out[j][kind, a] = at[j]
            W.made[rid], W.ran[rid] = out, run["su"]
        return W.made[rid]

    def verdict(W, preparers, at=-1):
        """Join and Verdict, on the batch that runs at this place. Gives the last digest, or None."""
        runs = [W.p[j].runs[at] for j in preparers if not W.p[j].corrupt]
        if len({r["rid"] for r in runs}) != 1:
            return None
        for j in preparers:
            W.p[j].passed(runs[0]["rid"], W.outputs(runs[0]).get(j, {}), at)
        return H("last", runs[0]["rid"])

    def ghost(W, j, like):
        """A number that is no holder, which the adversary plays. Its pair keys read as zero."""
        p = W.p[j] = Member(W, j, True)
        p.mute, p.keys, p.setups = True, W.p[like].keys, {su: ({}, defaultdict(lambda: ZERO)) for su in W.setups}
        return p


def closing(f):
    """A refusal closes the list that the message names. At List this is the close at a second List on a coin."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None and msg.get("coin") in s.lists and not s.corrupt and (f.__name__ != "start" or s.keeps("second List")):
            s.shut(msg["coin"])
        return out
    return run


class Member(Base):
    def __init__(s, W, j, corrupt):
        super().__init__(W.net, j, corrupt)
        s.W, s.j, s.mute, s.setups, s.terms, s.keys, s.count = W, j, False, {}, {}, {}, defaultdict(int)      # set-ups and keys are the store, and the caller keeps the count
        s.restart()

    def restart(s):
        s.newest, s.runs, s.items, s.lists, s.ok, s.memo, s.rng = None, [], {}, {}, [], {}, np.random.default_rng(s.net.rng.integers(2 ** 62))
        if not s.keeps("count over restarts"):
            s.count.clear()

    def approve(s, kid, message, S=None): s.ok.append((kid, message, S))

    def forms(s, rule):
        """A rule on how a value is formed, which corrupt parties follow too."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, holds):
        if not holds:
            raise Refused("held")

    @step("salt", "pk", "lanes", "gam", "su", "pro")
    def dealt(s, salt, pk, lanes, gam, su, pro):
        """Takes a deal, under the profile of its caller."""
        own = s.profile
        kid = H("dealt", salt, canon(own), su, pk)
        s.need(sizes=own["f"] + 1 <= own["T"] <= 2 * own["f"] < len(own["M"]), dealt_profile=pro == own, setup_terms=s.terms.get(su) == (own["f"], own["M"]))
        s.must(su in s.setups and len(lanes) == len(own["lanes"]) and kid not in s.keys)
        s.keys[kid] = dict(pro=own, su=su, pub=s.W.pubs[pk], lanes=lanes, gam=gam)
        return True

    # values of an item
    def at(s, it, own=False): return Seeds({} if it.get("zero") else s.setups[it["su"]][0], None if own else s.j)
    def kk(s, it, slot, owner=None, own=False): return s.at(it, own).ksrc((it["lab"], slot), owner)
    def pp(s, it, slot, owner=None, own=False): return s.at(it, own).src((it["lab"], slot), 6, PP, owner=owner) + np.zeros(6, object)
    def a(s, k): return s.pp(k, "a") * s.forms("screen")
    def ak(s, k): return s.kk(k, 0) * s.forms("screen for bits")
    def ac(s, c): return s.kk(c, 2) * s.forms("coin screen")
    def beta(s, k, l): return s.pp(k, ("f", l * s.forms("own factor")))
    def betak(s, k, l, b): return s.kk(k, ("f", l, b * s.forms("two factors")))
    def betac(s, c, l): return s.kk(c, ("f", l * s.forms("coin factor")))
    def uhat(s, a): return (lambda e: s.at(a).src((a["lab"], "r"), 256, 2 ** s.W.C.n, to=PP, mod=PP, coin=False) + scaled(e, 2 ** s.W.C.n, PP, 2 ** (s.W.C.n - 1) + 0 * e))(a.get("eu", np.zeros(256, np.int64))) % PP
    def rhat(s, k): return int(s.at(k).src((k["lab"], "mask"), 1, PP, mod=PP)[0]) + (PP * k.get("eo", 0) + 2 ** (RING - 1) >> RING)
    def bit(s, k, j): return k["bits"][j] if "bits" in k else 0
    def seeds(s, k, four): return (lambda a, b: (a, b if four else a ^ b))(s.kk(k, ("s", s.j, 0), s.j, True), s.kk(k, ("s", s.j, 1), s.j, True))
    def stored(s, x): return type(x) is tuple and x in s.items and not s.items[x].get("zero")
    def held(s, x): return s.stored(x) and (s.items[x]["state"] != "spent" or not s.keeps("not spent"))
    def blind(s, it): return s.items[it["blind"]]

    def layer(s, kid, su, l):
        s.need(pair_key_held=l in s.setups[su][1])
        return flow(32, "layer", s.setups[su][1][l], kid, su)

    def erase(s, x):
        it = s.items.pop(x, None)
        s.memo = {k: v for k, v in s.memo.items() if k[0] != x}
        if it and it.get("named"):
            s.items[x] = dict(it, zero=True, state="spent")

    @step("kid", "su")
    def salt(s, kid, su):
        s.must(kid in s.keys and su in s.setups)
        s.need(own_setup=su == s.keys[kid]["su"])
        s.newest = kid, su, s.fresh(64)
        return s.newest[2]

    @step("kid", "su", "preparers", "counts", "S", "O", "blind", "salts")
    def join(s, kid, su, preparers, counts, S, O, blind, salts):
        s.must(kid in s.keys and su in s.setups and len(counts) == 3 and all(under(n, 65) for n in counts) and counts[0] + counts[1] > 0)
        pro, b = s.keys[kid]["pro"], s.items.get(blind, {})
        s.need(own_salt=s.newest == (kid, su, salts.get(s.j)), preparers=preparers == pro["M"] == tuple(salts),
               size_of_O=len(O) == 2 * pro["f"] + 1, distinct_O=rising(O), members_of_O=set(O) <= set(pro["M"]),
               size_of_S=len(S) == pro["T"], distinct_S=rising(S), O_holds_S=set(S) <= set(O), count=s.count[kid] + counts[0] <= pro["cap"])
        if blind is not None:
            s.need(blind_at_join=s.held(blind), blind_kind=blind[1] == "blind", blind_kid=b.get("kid", kid) == kid, blind_S=b.get("S", S) == S)
        named = [x if s.forms("name " + n) else None for n, x in (("S", S), ("O", O), ("blind", blind))]
        s.newest, s.count[kid] = None, s.count[kid] + counts[0]
        s.runs.append(dict(rid=H("name", kid, su, preparers, counts, named, canon(salts)), kid=kid, su=su, counts=counts, S=S, O=O, blind=blind))
        return True

    def passed(s, rid, out, at=-1):
        """The pass, from the ideal batch."""
        run, g = s.runs.pop(at), H("last", rid)
        blind = run["blind"] or (g, "blind", 0)
        rec = lambda kind, a, **more: dict(kind=kind, lab=(rid, kind, a), state="free", blind=blind, **{k: run[k] for k in ("kid", "su", "S", "O")}, **more)
        if blind not in s.items:
            s.items[blind] = rec("blind", 0, zero=run["blind"] is not None)
        s.items[blind]["named"] = True
        for kind, n in zip(("attempt", "kit", "coin"), run["counts"]):
            for a in range(n):
                if kind == "attempt" or s.j in run["O"] or not s.keeps("erasure outside O"):
                    s.items[g, kind, a] = rec(kind, a, **out.get((kind, a), {}))
                    s.items[g, kind, a]["state"] = "held" if kind == "attempt" else "free"

    @step("run")
    def rebuild(s, run):
        """After a restart the coordinator hands over the request and the replies of a batch."""
        s.need(no_rebuild=False)
        s.runs.append(run)
        s.passed(run["rid"], s.W.outputs(run)[s.j])
        return True

    @step("attempt")
    def commit(s, attempt):
        s.must(s.held(attempt) and s.items[attempt]["state"] == "held")
        it, C, out = s.items[attempt], s.W.C, {}
        key = s.keys[it["kid"]]
        M, mu, it["state"] = key["pro"]["M"], s.at(it).src((it["lab"], "mu"), 1280, Q), "committed"
        for part, n, k, V, size, wire in (("x1", C.n, C.k1, C.V1, C.T1, -mu), ("x2", C.n2, C.k2, C.V2, C.T2, key["pub"].A.times(mu))):
            out[part] = np.full(len(wire), -1)
            for start in range(len(M)):
                P_ = tuple(sorted(M[(attempt[2] + start + i) % len(M)] for i in range(size)))
                if s.j in P_:
                    a = gmul(it[part][start::len(M)] * k % 2 ** n, gweight(s.j, P_, n), n)[:, 0]
                    y = np.rint(Q * a / 2 ** n + s.rng.normal(0, V ** .5, len(a))).astype(np.int64)
                    d = (y + lagrange(s.j, P_, Q) * wire[start::len(M)] + s.pad(it, P_, ("commit", attempt, part, start), len(a), Q)) % Q
                    out[part][start::len(M)] = d if part == "x1" else (d << C.r) // Q
            del it[part]
        if s.j not in it["O"] and s.keeps("erasure outside O"):
            s.erase(attempt)
        return out

    def pad(s, rec, among, label, count=0, m=0):
        out = 0
        for l in set(among) - {s.j}:
            k, lab = s.layer(rec["kid"], rec["su"], l), (label, rec["kid"], min(l, s.j), max(l, s.j))
            out = (out + (1 if s.j < l else -1) * res(k, lab, count, m)) % m if m else out ^ kval(k, lab)
        return out

    def parts(s, x, kind, rec, S, O, helper):
        """The weighted products of item x, read as this kind, with hand pads under the key of rec: a deposit, or the shares of a signer."""
        at = (x, kind, rec["kid"], S, O, helper, s.mute)
        if at in s.memo:
            return s.memo[at]
        it, key, out = s.items[x], s.keys[rec["kid"]], {}
        b, four, G = it if kind == "blind" else s.blind(it), key["pro"]["four"], range(s.W.C.G)
        lam, lk, lc = s.pp(b, "a"), s.kk(b, 2), [s.kk(b, i) for i in (0, 1)]
        if kind == "blind":
            out["g",] = lambda: key["gam"][:, None] * lam
        elif kind == "attempt":
            out["u",] = lambda: s.uhat(it)[:, None] * lam
        elif kind == "coin":
            out["lk",] = lambda: kmul(lc[0], s.kk(it, 0)) ^ kmul(lc[1], s.kk(it, 1))
            for l in S:
                out["ca", l] = lambda l=l: kmul(s.betac(it, l), s.ac(it))
                out.update({} if four else {("cl", l, i): lambda l=l, i=i: kmul(s.betac(it, l), lc[i]) for i in (0, 1)})
        else:
            out["r",] = lambda: s.rhat(it) * lam
            out.update({("lb", j): lambda j=j: kmul(lk, s.bit(it, j)) for j in G} if four else {})
            for l in S:
                out["ba", l] = lambda l=l: emul(s.beta(it, l), s.a(it))
                if four:
                    out.update({("b", l, t): lambda l=l, t=t: kmul(s.betak(it, l, t), s.ak(it) ^ lk * t) for t in (0, 1)})
                else:
                    out["bl", l], d = (lambda l=l: emul(s.beta(it, l), lam)), s.kk(it, ("s", l, 1), l)
                    out.update({("bd", l, j): lambda j=j, d=d: kmul(s.bit(it, j), d) for j in G})
        LP, LK = lagrange(s.j, O, PP), klag(s.j, O)      # for a party outside O, the formula of the weights at its point
        for name, f in out.items():
            shape = SHAPE.get(name[0])
            v = (np.zeros(shape, object) if shape else 0) if s.mute else LP * f() % PP if shape else kmul(LK, f())
            part = name if s.forms("cell in a pad") or name[0] not in ("bd", "lb") else name[:-1]
            part = part if s.forms("owner in a pad") or name[0] in ("g", "u", "r", "lk", "lb") else part[:1] + part[2:]
            tag = ("hand", rec["kid"], x[0] if s.forms("batch in a pad") else 0, x[1], x[2] * s.forms("index in a pad"), part)
            for o in (set(S) if helper else set(O) - set(s.items[x]["S"] if O == it["O"] else S)) - {s.j}:
                k, lab = s.layer(rec["kid"], rec["su"], o), tag + ((s.j, o) if helper else (o, s.j))
                v = (v + (1 if helper else -1) * res(k, lab, v.size, PP).astype(object).reshape(shape)) % PP if shape else v ^ kval(k, lab)
            out[name] = v
        s.memo[at] = out
        return out

    @step("item", "S?", "O?")
    def deposit(s, item, S=None, O=None):
        s.must(item in s.items and (s.held(item) or item[1] == "blind") and s.items[item]["state"] != "held")
        it = s.items[item]
        S, O = it["S"] if S is None or s.keeps("own S") else S, it["O"] if O is None or s.keeps("own panel") else O
        s.need(only_helpers=s.j in O and s.j not in S, blind_at_deposit=lambda: s.holds(it))
        out = s.parts(item, it["kind"], it, S, O, True)
        if it["kind"] != "blind" and s.keeps("erasure"):
            s.erase(item)
        return out

    def holds(s, it): return s.held(it["blind"])

    @step("attempt", "w")
    def take(s, attempt, w):
        s.must(s.held(attempt) and attempt[1] == "attempt" and s.items[attempt]["state"] != "held")
        it = s.items[attempt]
        s.need(take_once=it["state"] == "committed", form_of_w=commitment(w))
        it.update(w=w, d=H(attempt, w.tolist()), state="free")
        return True

    @step("item")
    def spend(s, item):
        s.must(s.held(item))
        for coin, L in list(s.lists.items()):
            if item in L["names"] or L["blind"] == item and s.keeps("drop closes"):
                s.shut(coin)
        s.erase(item)
        return True

    def shut(s, coin):
        """Closes a list and spends its items."""
        for x in s.lists.pop(coin)["names"]:
            if not s.corrupt:
                s.erase(x)

    @step("coin")
    def close(s, coin):
        s.must(coin in s.lists)
        s.shut(coin)
        return True

    @closing
    @step("kid", "S", "message", "coin", "pos", "mu?", "O?")
    def start(s, kid, S, message, coin, pos, mu=None, O=None):
        """List."""
        names = [coin] + [x for p in pos for x in p]
        s.must(kid in s.keys and 0 < len(pos) <= 16 and all(len(p) == 2 for p in pos) and all(s.stored(x) for x in names))
        its = [s.items[x] for x in names]
        ok = [a for a in s.ok if a[1] == message and (a[0] == kid or not s.keeps("approval kid")) and (a[2] in (None, S) or not s.keeps("approval S"))]
        s.need(second_List=coin not in s.lists, approval=bool(ok), kinds=[x[1] for x in names] == ["coin"] + ["attempt", "kit"] * len(pos), item_kid=all(i["kid"] == kid for i in its),
               set=all(i["S"] == S for i in its), member=s.j in S, distinct=len(set(names)) == len(names),
               not_spent=all(i["state"] != "spent" for i in its), free=all(i["state"] == "free" for i in its),
               one_blind=len({i["blind"] for i in its}) == 1, blind_at_List=lambda: all(s.holds(i) for i in its),
               values_held=all("w" in s.items[a] for a, _ in pos))
        if ok and s.keeps("approval once"):
            s.ok.remove(ok[0])
        for i in its:
            i["state"] = "listed"
        key, c = s.keys[kid], its[0]
        c["state"], mu = "spent", message_representative(key["pub"].pk, message) if mu is None or s.keeps("form mu") else mu
        d = H("list", kid, S, mu, coin, [(s.items[a].get("d"), k) for a, k in pos])
        s.lists[coin] = L = dict(kid=kid, su=key["su"], S=S, O=None if s.keeps("panel at List") else O, mu=mu, d1=d, d=d, coin=coin, pos=pos, names=names, blind=c["blind"], at=0, last=[],
                                 was=(not key["pro"]["four"], [[], [], []]), kappa=None, first=True, did=False, pick={}, told={}, sent=set(), plain={}, ch=H("chain", d, s.j, s.kk(c, ("x", s.j), s.j, True) * s.forms("coin key")))
        out = [kmul(s.weights(L)[1], s.kk(c, i)) ^ s.term(L, "coin", 0, i) for i in (0, 1)]
        return out + ([] if key["pro"]["four"] else [s.screened(L, [0, 0])])

    def weights(s, L): return (0, 0) if s.mute else (lagrange(s.j, L["S"], PP), klag(s.j, L["S"]))
    def term(s, L, use, i, wire, count=0, m=0): return s.pad(L, L["S"], (use, L["d"], i, wire), count, m)
    def share(s, L, x, kind): return s.parts(x, kind, s.items[x], L["S"], L["O"] or s.items[x]["O"], False)

    def number(s, L, i):
        """The point of T(c) + r."""
        (a, k), (_, _, _, c, w) = L["pos"][i], L["pick"][i]
        return int(c.astype(object) @ s.uhat(s.items[a]) + w.astype(object) @ s.keys[L["kid"]]["gam"] + s.rhat(s.items[k])) % PP

    def screened(s, L, kappa):
        """The share of <lambda'', kappa + kappa*> + a''."""
        c = s.items[L["coin"]]
        lin = s.ac(c) ^ kmul(s.kk(s.blind(c), 0), kappa[0]) ^ kmul(s.kk(s.blind(c), 1), kappa[1])
        return s.share(L, L["coin"], "coin")["lk",] ^ kmul(s.weights(L)[1], lin) ^ s.term(L, "e2", 0, 0)

    def opened(s, L, i, D):
        """The share of lambda (T + r - D) - a."""
        (a, k), (_, _, _, c, w) = L["pos"][i], L["pick"][i]
        kit = s.items[k]
        v = c.astype(object) @ s.share(L, a, "attempt")["u",] + w.astype(object) @ s.share(L, kit["blind"], "blind")["g",] + s.share(L, k, "kit")["r",]
        return (v - s.weights(L)[0] * (D * s.pp(s.blind(kit), "a") + s.a(kit)) + s.term(L, "e", i, 0, 6, PP)) % PP

    def point(s, L, i):
        key, a = s.keys[L["kid"]], s.items[L["pos"][i][0]]
        lanes = key["pro"]["lanes"]
        n = len(lanes)
        z = np.zeros(-(-1280 // n) * n, np.int64)
        for t, at in enumerate(lanes):
            z[t:1280:n] = (s.at(a).src((a["lab"], "mu"), 1280, Q, one=at) + times_q(L["pick"][i][3], key["lanes"][t]))[t::n] * lagrange(at, lanes, Q, s.j) % Q
        return z.reshape(-1, n).sum(1) % Q

    def body(s, L, i, terms, four):
        z, (k0, k1) = s.point(L, i), s.seeds(s.items[L["pos"][i][1]], four)
        L["plain"][i] = (terms, z) if s.corrupt else None
        data = ser(terms) + xor(ser([z]), flow(8 * len(z), "lock", L["d"], i, s.j, k1))
        out = xor(data, flow(len(data), "body", L["d"], i, L["ch"]))
        L["ch"] = H(L["ch"], k0 * s.forms("reject key"))
        L["sent"].add(i)
        return out

    @closing
    @step("coin", "reply", "count", "four?", "at?")
    def more(s, coin, reply, count, four=None, at=None):
        """Mask, Open, Answer and Release. The message may name the first position that it masks."""
        s.must(coin in s.lists)
        L = s.lists[coin]
        at = L["at"] if at is None else at
        s.must(under(at, len(L["pos"]) + 1) and under(count, len(L["pos"]) - at + 1) and bool(count or reply.get("D") or reply.get("e")))
        new = list(range(at, at + count))
        key, C, S, out = s.keys[L["kid"]], s.W.C, L["S"], {}
        own = key["pro"]["four"]
        four = own if four is None or s.keeps("one form") else four
        first, get = L["kappa"] is None, lambda name: reply.get(name, {})
        s.need(held_in_a_step=lambda: all(s.holds(s.items[x]) for x in L["names"]),
               form_of_the_coin=row(reply.get("kappa"), 2, 2 ** 256) if first else "kappa" not in reply,
               whole_replies=set(reply) <= {"kappa", "e2", "D", "e", "ek"} and ("e2" in reply, [list(get(n)) for n in ("D", "e", "ek")]) == L["was"],
               ranges=lambda: under(reply.get("e2", 0), 2 ** 256) and all(under(x, PP) for x in get("D").values()) and all(row(x, 6, PP) for x in get("e").values()) and all(under(x, 2 ** 256) for x in get("ek").values()),
               order=at == L["at"], listed=lambda: all(s.items[L["pos"][i][1]]["state"] == "listed" for i in new),
               values_held=lambda: all("eu" in s.items[L["pos"][i][0]] and "bits" in s.items[L["pos"][i][1]] for i in new))
        now, mid = (sorted(get("ek")), sorted(get("D"))) if four else (L["last"], [])
        LP, LK = s.weights(L)
        L["kappa"], L["e2"] = L["kappa"] or reply["kappa"], reply.get("e2", L.get("e2"))
        for i in new:
            L["pick"][i] = key["pub"].pick(L["mu"], s.items[L["pos"][i][0]].get("w", np.zeros(1536, np.int64)), L["kappa"], L["d1"], i)
            s.must(L["pick"][i] is not None)
        L["at"], L["d"] = at + count, H(L["d"], canon(reply), count, [(L["pick"][i][2], L["pick"][i][0].tobytes()) for i in new])
        L["told"].update(get("D"))
        kit = lambda i: s.items[L["pos"][i][1]]
        kp = lambda i: s.share(L, L["pos"][i][1], "kit")
        if now:
            if L["first"]:
                L["first"], c, cp, out["xi"] = False, s.items[L["coin"]], s.share(L, L["coin"], "coin"), {}
                for l in S:
                    out["xi"][l] = kmul(LK, s.kk(c, ("x", l), l) ^ kmul(s.betac(c, l), L["e2"])) ^ cp["ca", l] ^ s.term(L, "xi", 0, l)
                    out["xi"][l] ^= 0 if four else kmul(cp["cl", l, 0], L["kappa"][0]) ^ kmul(cp["cl", l, 1], L["kappa"][1])
            k0, out["xp"], out["body"] = kit(now[0] * s.forms("new key")), {}, {}
            for l in S:
                v = LP * s.pp(k0, ("x", l), l) + s.term(L, "xp", now[0], l, 6, PP)
                for i in now:
                    v = v + LP * emul(s.beta(kit(i), l), get("e")[i]) + kp(i)["ba", l] - (0 if four else L["told"][i] * kp(i)["bl", l])
                out["xp"][l] = v % PP
            L["ch"] = H(L["ch"], ints(s.pp(k0, ("x", s.j), s.j, True) * s.forms("wrap")))
            for i in now:
                if four:
                    t = [kmul(LK, s.kk(kit(i), ("s", l, b), l) ^ kmul(s.betak(kit(i), l, b), get("ek")[i])) ^ kp(i)["b", l, b] ^ s.term(L, "seed", i, (l, b)) for b in (0, 1) for l in S]
                else:
                    t = [kmul(LK, s.kk(kit(i), ("s", l, 0), l)) ^ kp(i)["bd", l, C.first(L["told"][i])] ^ s.term(L, "seed", i, l) for l in S]
                out["body"][i] = s.body(L, i, t, four)
        if four:
            out["e"] = {i: s.opened(L, i, L["told"][i]) for i in mid}
            out["ek"] = {i: kp(i)["lb", C.first(L["told"][i])] ^ kmul(LK, s.ak(kit(i))) ^ s.term(L, "ek", i, 0) for i in mid}
            if mid and not L["did"]:
                L["did"], out["e2"] = True, s.screened(L, L["kappa"])
        out["D"], out["e0"] = {}, {}
        for i in new:
            kit(i)["state"] = "masked" if s.forms("kit mark") or s.corrupt else "listed"
            out["D"][i] = ((LP and LP * s.number(L, i)) + int(s.term(L, "mask", i, 0, 1, PP)[0])) % PP
            out["e0"].update({} if four else {i: s.opened(L, i, 0)})
        L["last"], L["was"] = new, ("e2" in out, [list(out["D"]), list(out.get("e", out["e0"])), list(out.get("ek", {}))])      # what the next reply must answer
        return out

    @closing
    @step("coin", "at", "key")
    def show(s, coin, at, key):
        """Reclaim."""
        s.must(coin in s.lists)
        L = s.lists[coin]
        s.must(under(at, len(L["pos"])) and s.held(L["pos"][at][1]))
        s.need(body_sent=at in L["sent"], showing=lambda: key == s.seeds(s.items[L["pos"][at][1]], s.keys[L["kid"]]["pro"]["four"])[1])
        keep = [x for a, k in L["pos"][at + 1:] for x in (a, k) if s.held(x) and (x == a or s.items[x]["state"] == "listed")]
        for x in keep:
            s.items[x]["state"] = "free"
        if s.keeps("spend"):
            [s.erase(x) for x in L["names"] if x not in keep]
        if s.keeps("forget"):
            del s.lists[coin]
        return True


class Desk(Base):
    """The coordinator. It holds what was sent, and no key. Plays change what it tells."""

    def __init__(c, W):
        super().__init__(W.net, "desk")
        c.W, c.held, c.rec, c.deps, c.count = W, {}, {}, {}, 0

    def batch(c, S, counts, blind=None, O=None, kid=None, su=None, tell=None, who=None, req=None):
        """One batch with Commit. Gives the names of blind, attempts, kits and coins, or None."""
        W = c.W
        kid, su, who = kid or W.kid, su or W.su, who or W.all
        if req is None:
            salts = {j: W.p[j].salt(kid=kid, su=su) for j in who}
            req = dict(kid=kid, su=su, preparers=who, counts=counts, S=S, O=O or W.all[:2 * W.f + 1], blind=blind, salts=salts)
        c.req, more = req, [j for j in W.p if j not in W.all]
        if not all([W.p[j].join(**(tell(j, dict(req)) if tell else req)) for j in list(who) + more]):
            return None
        c.run = dict(W.p[min(set(who) - set(W.bad))].runs[-1])
        g = W.verdict(list(who) + more)
        if g is None:
            return None
        out = [req["blind"] or (g, "blind", 0)] + [[(g, kind, a) for a in range(n)] for kind, n in zip(("attempt", "kit", "coin"), req["counts"])]
        for x in ([] if req["blind"] in c.rec else out[:1]) + sum(out[1:], []):
            c.rec[x] = dict(S=req["S"], O=req["O"], blind=out[0], lab=(c.run["rid"],) + x[1:], kid=kid)
        for a in out[1]:
            c.commit(a)
        return out

    def commit(c, a, take=True):
        W, C = c.W, c.W.C
        sent = [p.commit(attempt=a) for j, p in W.p.items() if j in W.all]
        if None in sent:
            return
        tot = lambda part: sum(np.maximum(m[part], 0) for m in sent)
        e, J = tot("x1") % Q, tot("x2") % 2 ** C.r
        c.held[a] = dict(e=e, w=rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + W.keys[c.rec[a]["kid"]][1].A.times(e)) % Q))
        c.tell_w(a)

    def tell_w(c, a):
        for j, p in c.W.p.items():
            if j in c.rec[a]["S"] or p.held(a) and c.all_take:
                p.take(attempt=a, w=c.held[a]["w"])

    all_take, helpers = False, None

    def dep(c, x, kind=None, L=None):
        """The sums of the deposits on an item. Corrupt helpers deposit for the kind that the list needs."""
        W, r, kind = c.W, c.rec[x], kind or x[1]
        at = (x, kind, L and L["kid"])
        if at not in c.deps:
            ask = lambda p: p.parts(x, kind, p.items[x], L["S"], r["O"], True) if p.corrupt and L else c.each(x, p.j)
            got = [ask(W.p[i]) for i in (set(r["O"]) - set(r["S"]) if c.helpers is None else c.helpers)]
            if None in got:
                return None
            c.deps[at] = reduce(lambda t, m: {n: add(v, t[n]) if n in t else v for n, v in m.items()}, got, {}) if got else defaultdict(int)
        return c.deps[at]

    def each(c, x, i, **more):
        if (x, i) not in c.deps or more:
            c.deps[x, i] = c.W.p[i].deposit(item=x, **more)
        return c.deps[x, i]

    def start(c, msg, coin, pos, S=None, kid=None, approve=True, **more):
        """Round 1. Gives a run, or None if a party refuses."""
        W = c.W
        S, kid = S or c.rec[pos[0][0]]["S"], kid or W.kid
        R = dict(S=S, kid=kid, msg=msg, coin=coin, pos=pos, pub=W.keys[kid][1], four=W.keys[kid][2]["four"], ch=None, at=0, last=[], mid=[], rounds=1, bodies={}, opened={}, keys={}, z={}, D={}, sums={})
        need = [(coin, "coin")] + [y for a, k in pos for y in ((a, "attempt"), (k, "kit"), (c.rec[k]["blind"], "blind"))]
        if any(c.dep(x, kind, R) is None for x, kind in need):
            return None
        if approve:
            [W.p[j].approve(kid, msg) for j in set(S)]
        got = [W.p[j].start(kid=kid, S=S, message=msg, coin=coin, pos=pos, **more) for j in sorted(set(S))]
        if None in got:
            return None
        tot = [reduce(int.__xor__, t) for t in zip(*got)]
        mu = more.get("mu") or message_representative(R["pub"].pk, msg)
        d = H("list", kid, S, mu, coin, [(c.held[a].get("d") or H(a, c.held[a]["w"].tolist()), k) for a, k in pos])
        R.update(mu=mu, kappa=tot[:2], d1=d, d=d, next=dict(kappa=tot[:2], **({} if R["four"] else dict(e2=tot[2] ^ c.dep(coin, "coin", R)["lk",]))))
        return R

    def pick(c, R, i): return R["pub"].pick(R["mu"], c.held[R["pos"][i][0]]["w"], R["kappa"], R["d1"], i)

    def step(c, R, count, lie=None, **more):
        """One more round. It sends the reply, and keeps sums, keys of chains and bodies."""
        W, S, reply, four = c.W, R["S"], R["next"], more.get("four", R["four"])
        R["at"] = more.get("at", R["at"])
        if lie:
            lie(reply)
        R["kappa"], R["e2"] = reply.get("kappa", R["kappa"]), reply.get("e2", R.get("e2"))
        R["D"].update(reply.get("D", {}))
        R["last e"] = reply.get("e") or R.get("last e")
        got = {j: W.p[j].more(coin=R["coin"], reply=reply, count=count, **more) for j in sorted(set(S))}
        if None in got.values():
            return False
        new, ms, drop = list(range(R["at"], R["at"] + count)), list(got.values()), W.net.drop
        R["d"], R["rounds"] = H(R["d"], canon(reply), count, [(c.pick(R, i)[2], c.pick(R, i)[0].tobytes()) for i in new]), R["rounds"] + 1
        now, R["at"], cp = sorted(reply.get("ek", {})) if four else R["last"], R["at"] + count, c.dep(R["coin"], "coin", R)
        kp, ksum = lambda i: c.dep(R["pos"][i][1], "kit", R), lambda x, *at: reduce(lambda t, m: t ^ reduce(lambda y, n: y[n], at, m), ms, x)
        if "xi" in ms[0]:
            R["xi"] = {l: ksum(cp["ca", l] ^ (0 if four else kmul(cp["cl", l, 0], R["kappa"][0]) ^ kmul(cp["cl", l, 1], R["kappa"][1])), "xi", l) for l in S}
            R["ch"] = {l: H("chain", R["d1"], l, x * ("coin key" not in drop)) for l, x in R["xi"].items()}
        if now:
            R["xp"] = {l: (sum(m["xp"][l] for m in ms) + sum(kp(i)["ba", l] - (0 if four else R["D"][i] * kp(i)["bl", l]) for i in now)) % PP for l in S}
        for i in now:
            R["bodies"][i] = dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more={l: ints(x * ("wrap" not in drop)) for l, x in R["xp"].items()} if i == now[0] else {})
        product = lambda i: (lambda p: p[3].astype(object) @ (c.dep(R["pos"][i][0], "attempt", R)["u",] + np.zeros((256, 6), object)) + p[4].astype(object) @ (c.dep(c.rec[R["pos"][i][1]]["blind"], "blind", R)["g",] + np.zeros((128, 6), object)) + kp(i)["r",])(c.pick(R, i))
        e = {i: ints((sum(m["e" if four else "e0"][i] for m in ms) + product(i)) % PP) for i in ms[0].get("e" if four else "e0", {}) if all(i in m["e" if four else "e0"] for m in ms)}
        R["next"] = dict(D={i: sum(m["D"][i] for m in ms) % PP for i in new}, e=e, ek={i: ksum(kp(i)["lb", W.C.first(R["D"][i])], "ek", i) for i in ms[0].get("ek", {})})
        R["next"].update(dict(e2=ksum(cp["lk",], "e2")) if "e2" in ms[0] else {})
        R["mid"], R["last"] = R["last"], new
        return True

    def unwrap(c, R, i, j):
        b, n = R["bodies"][i], len(R["S"]) * (1 + R["four"])
        data = xor(b["of"][j], flow(len(b["of"][j]), "body", b["d"], i, R["ch"][j]))
        return unser(data[:32 * n], [0] * n), data[32 * n:]

    def unlock(c, R, i, j, key): return (lambda z: np.frombuffer(xor(z, flow(len(z), "lock", R["bodies"][i]["d"], i, j, key)), np.int64) % Q)(R["opened"][i][j][1])

    def response(c, R, i, pts):
        """The sum mu + c s1 + e + public part, if it is short."""
        lanes = c.W.keys[R["kid"]][2]["lanes"]
        out = np.zeros(len(pts[R["S"][0]]) * len(lanes), np.int64)
        for t, at in enumerate(lanes):
            out[t::len(lanes)] = sum(lagrange(j, tuple(pts), Q, at) * p % Q for j, p in pts.items()) % Q
        R.setdefault("core", {})[i] = out[:1280], c.pick(R, i)[3]
        z = centre(out[:1280] + c.held[R["pos"][i][0]]["e"] + c.pick(R, i)[0], Q)
        return z if abs(z).max() < 2 ** 21 else None

    def sums(c, R, i, terms):
        kp, S = c.dep(R["pos"][i][1], "kit", R), R["S"]
        tot = [kp["b", l, v] for v in (0, 1) for l in S] if R["four"] else [kp["bd", l, c.W.C.first(R["D"][i])] for l in S]
        tot = [reduce(int.__xor__, t) for t in zip(tot, *terms)]
        return dict(zip(S, tot)), dict(zip(S, tot[-len(S):]))

    def open(c, R, i):
        """Opens position i. Gives 1 with the response, or 0 with the reject keys in the chains."""
        for g, x in R["bodies"][i]["more"].items():
            R["ch"][g] = H(R["ch"][g], x)
        R["opened"][i] = got = {j: c.unwrap(R, i, j) for j in R["bodies"][i]["of"]}
        R["sums"][i] = both = c.sums(R, i, [t for t, _ in got.values()])
        z = c.response(R, i, {j: c.unlock(R, i, j, both[1][j]) for j in got})
        R["keys"][i], R["z"][i] = both[z is not None], z
        R["ch"] = {j: H(x, both[0][j] * ("reject key" not in c.net.drop)) for j, x in R["ch"].items()}
        return int(z is not None)

    def show(c, R, i, keys=None): return all([c.W.p[j].show(coin=R["coin"], at=i, key=(keys or R["keys"][i])[j]) for j in set(R["S"])])

    def finish(c, R, i):
        """The signature, or None. With no Verify it hands out what it has."""
        sig = R["sig"] = R["pub"].finish(R["msg"], R["z"][i], *c.pick(R, i)[1:4])
        return (sig or None) if c.keeps("verify") or sig is not False else b"refused"
