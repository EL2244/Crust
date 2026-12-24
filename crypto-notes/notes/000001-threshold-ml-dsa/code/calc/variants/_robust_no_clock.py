"""Parties of robust Frazil with no clock after the message (proofs/frazil-robust.md, section 6), which take messages and make tests of Tables A and B.

Set-up, batches, the run for u, audits and Commit are ideal: an output is a mask from the seeds plus a public value. Signatures on claims are ideal too.
After the message all is real: seeds, points, sharings of zero, keys, chains, tags, locks and accounts. An element of F_(P^6) is six residues.
"""
import copy

from _names_tables import *
from _inputs_kit import Net, Party, Refused, controls, step

SPARE = 2 ** 264      # kappa goes in 33 bytes, with eight spare bits
PICKS = {}
tag = lambda d, i, j, kind, key: H("tag", d, i, j, kind, key)[:16]
under = lambda x, m: type(x) is int and 0 <= x < m
near = lambda v: scaled(v, 2 ** 17, PP, 2 ** 16 + 0 * v)


class Profile:
    """Public values and public rules: the profile, the public key, labels, views and the forms of all terms."""

    def __init__(W, net, N, f, key):
        W.net, W.N, W.f, W.T, W.all, W.kid = net, N, f, 2 * f + 1, tuple(range(1, N + 1)), H("kid", net.rng.bytes(16))
        W.C, W.lanes, W.slots, W.K = consts(f, N), tuple(range(N + 1, N + 2 + f)), (0, 40), copy.copy(key)
        W.vk, W.none, W.cap = {}, 0, 64
        del W.K.s, W.K.gam

    def on(W, rule):
        W.net.met.add(rule)
        return rule not in W.net.drop

    def pick(W, mu, w, seed):
        x = (W.K.pk, mu, w.tobytes(), seed)
        if x not in PICKS:
            PICKS[x] = W.K.pick(mu, w, seed)
        return None if seed[0] < W.none else PICKS[x]

    def key(W, V, use, d, i, l, part=0):
        """The description of a key, seed or blind."""
        blind, item = use in ("lam", "lp"), V["coin"] if use in ("xi", "lam") else V["pos"][i][1]
        if blind:
            d = d if W.on("blind digest") else item
            i, l, part = i if W.on("blind position") else 0, l if W.on("blind owner") else 0, part if use == "lp" or W.on("blind parts") else 0
            name = (use if W.on("use") else "key", d, i, l, part)
        else:
            d = item if not W.on("fixed keys") else d if W.on("newest digest") else V["d1"]
            name = (use if W.on("use") else "key", d, i if W.on("key position") and W.on("fixed keys") else 0, l if W.on("key owner") else 0, part)
        return ("w", "P" if use in ("xp", "lp") else "K", name, () if blind else (l,), V["slot"][i] if use in ("sigma", "delta") else 0)

    def zero(W, V, R, use, d, i, part, l, at, j):
        """The sharing of zero for one term, read at j: pairs of a factor and a description."""
        if not W.on("bare " + use):
            return []
        d = d if W.on("zero digest") else (V["coin"], use)
        i, l, part = i if W.on("zero position") else 0, l if W.on("zero owner") else 0, part if use == "xp" or W.on("zero wire") else 0
        out, x, kind = [], R.sub(j, at), "w" if R is RP or W.on("zero whole") else "bit"
        for t in range(W.f if W.on("zero count") else 1):
            name = (use if W.on("zero use") else "", d, i, l, part + 6 * t)
            out.append((x, (kind, R.name, ("zero",) + name if W.on("zero word") else name, (), at)))
            x = R.mul(x, j)
        return out

    def keepers(W, V): return V["S"] if W.on("all keep") else V["S"][:W.f + 1]

    def view(W, rec, S_, mu, coin, pos):
        ws = [rec[a]["w"] for a, _ in pos]
        d = H("list", W.kid, S_, mu, coin, [(H(a, w.tobytes()), k) for (a, k), w in zip(pos, ws)])
        return dict(S=S_, mu=mu, coin=coin, pos=pos, ws=ws, d1=d, d=d, kappa=None, steps=[], at=0, last=[], pick={}, cw={}, const={}, cell={}, eb={},
                    slot=[rec[k]["slot"] for _, k in pos], eu=[rec[a]["eu"] for a, _ in pos], eo=[rec[k]["eo"] for _, k in pos], ebs=[rec[k]["eb"] for _, k in pos])

    def advance(W, V, reply, count):
        """The public part of a step. False at a pick that is none."""
        new, now = list(range(V["at"], V["at"] + count)), V["last"]
        V["kappa"] = V["kappa"] or reply
        for i in new:
            x = V["pick"][i] = W.pick(V["mu"], V["ws"][i], H(V["kappa"], V["d1"], i))
            if x is None:
                return False
            V["cw"][i] = (tuple(int(y) for y in x[3]), tuple(int(y) for y in x[4]))
            V["const"][i] = (sum(c * int(y) for c, y in zip(V["cw"][i][0], near(V["eu"][i]))) + (PP * V["eo"][i] + 2 ** (RING - 1) >> RING)) % PP
        for i, D in zip(now, reply if now else ()):
            V["cell"][i] = W.C.first(D)
            V["eb"][i] = V["ebs"][i][V["cell"][i]]
        d = H(V["d"], reply, count, [(V["pick"][i][2], V["pick"][i][0].tobytes()) for i in new])
        V["steps"].append(dict(d=d, reply=reply, new=new, now=now, first=bool(now) and not any(x["now"] for x in V["steps"])))
        V.update(d=d, at=V["at"] + count, last=new)
        return True

    def num(W, V, i): return ("num", *V["pos"][i], *V["cw"][i])

    def terms(W, V, j, h=99, only=None):
        """The elements of j on the view V, with those of bodies under the height h: name -> (ring, left factors, right factors, linear part, constant, slot)."""
        out, kap = {}, lambda t: ("w", "K", ("kappa", V["coin"], t), (), 0)

        def put(name, R, use, d, i, part, l, X, Y, lin, const, at=0): out[name] = (R, X, Y, lin + W.zero(V, R, use, d, i, part, l, at, j), const, at)
        for t in (0, 1) if only in (None, -1) else ():
            put(("coin", t), RK, "coin", V["d1"], 0, t, 0, [], [], [(1, kap(t))], 0)
        for n, st in enumerate(V["steps"]):
            if only not in (None, n):
                continue
            d, now = st["d"], st["now"]
            for l in V["S"] if st["first"] else ():
                put(("xi", l), RK, "xi", d, 0, 0, l, [([(1, W.key(V, "lam", d, 0, l, t))], 0) for t in (0, 1)],
                    [([(1, kap(t))], V["kappa"][t] & MASK) for t in (0, 1)], [(1, W.key(V, "xi", d, 0, l))], 0)
            for g in W.keepers(V) if now else ():
                for t in range(6):
                    put(("xp", n, g, t), RP, "xp", d, now[0], t, g, [([(1, W.key(V, "lp", d, i, g, t))], 0) for i in now],
                        [([(1, W.num(V, i))], (V["const"][i] - D) % PP) for i, D in zip(now, st["reply"])], [(1, W.key(V, "xp", d, now[0], g, t))], 0)
            for i in now:
                for l in V["S"] if i < h else ():
                    put(("seed", i, l), RK, "seed", d, i, 0, l, [([(1, ("w", "K", ("bm", V["pos"][i][1], V["cell"][i]), (), V["slot"][i]))], V["eb"][i])],
                        [([(1, W.key(V, "delta", d, i, l))], 0)], [(1, W.key(V, "sigma", d, i, l))], 0, V["slot"][i])
            for i in st["new"]:
                put(("mask", i), RP, "mask", d, i, 0, 0, [], [], [(1, W.num(V, i))], V["const"][i])
        return out

    def statement(W, V, j, sent, dl=None):
        """The rows of a dispute, one for each element that was sent in the clear. Weights follow all rows and elements, or only dl if this rule is dropped."""
        terms, rows = W.terms(V, j, 0 if W.on("clear elements") else 99), {}
        seed = H("rows", W.kid, j, V["d"], sorted((n, sent[n]) for n in terms)) if W.on("weights last") else H("weights", V["d"], dl)
        for R in (RK, RP):
            X, Y, lin, const = [], [], [], 0
            for name, (R2, xs, ys, li, c, _) in terms.items():
                if R2 is R:
                    o = R.draw(seed, name)
                    X += [([(R.mul(o, a), x) for a, x in w[0]], R.mul(o, w[1])) for w in xs]
                    Y += ys
                    lin += [(R.neg(R.mul(o, a)), x) for a, x in li]
                    const = R.add(const, R.mul(o, R.sub(sent[name], c)))
            if lin:
                rows[R.name] = (X, Y, (lin, const))
        return rows

    def bundles(W, pts, j):
        """Z(j) from the points of all places in their lanes."""
        n = len(W.lanes)
        z = np.zeros(-(-1280 // n) * n, np.int64)
        for t, at in enumerate(W.lanes):
            z[t:1280:n] = pts[t::n] * lagrange(at, W.lanes, Q, j) % Q
        return z.reshape(-1, n).sum(1) % Q


@lru_cache(None)
def consts(f, N): return Consts(3, f, f + 2, 2 * f + 1, comb(N, f))


class Points(Store):
    """Points at j from a set of seeds and the stored points of the key."""

    def __init__(s, W, j, seeds, lanes=None, gam=None): s.W, s.j, s.seeds, s.lanes, s.gam, s.memo = W, j, seeds, lanes, gam, {}

    def point(s, d):
        if d[0] == "bit":
            return RK.sum(RK.wt(U, s.j, d[4]) for U, k in s.seeds.items() if kval(k, d[2]) & 1)
        return int(s.lanes[d[1]][d[2]]) if d[0] == "s1" else Store.point(s, d)

    def term(s, x):
        R, X, Y, lin, const, _ = x
        return R.add(R.sum(R.mul(s.value(R, a), s.value(R, b)) for a, b in zip(X, Y)), s.value(R, (lin, const)))

    def mine(s, d): return s.known(RINGS[d[1]], d[2], d[3])


class Dealer(Party):
    def deal(s, W, key):
        rng = s.net.rng
        poly = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.all})([rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(W.f)])
        own = s.keeps("own polynomial")      # else one polynomial of degree f takes the value at all f + 1 lanes
        lanes = [poly(key.s[:1280] % Q, at, Q) if own else dict.fromkeys(W.all, key.s[:1280] % Q) for at in W.lanes]
        gam = poly((W.C.g * key.gam % PP).astype(object), 0, PP)
        return {j: dict(lanes=[x[j] for x in lanes], gam=gam[j]) for j in W.all}


class World(Points):
    """The ideal parts. It holds all seeds and the key, and hands each preparer the record of its items."""

    def __init__(s, net, key, N=4, f=1, corrupt=(1,)):
        W = Profile(net, N, f, key)
        Points.__init__(s, W, None, {U: net.rng.bytes(32) for U in combinations(W.all, f)})
        s.net, s.key, s.truth, s.count, s.corrupt = net, key, {}, 0, tuple(corrupt)
        s.p = {j: Signer(W, j, j in corrupt, {U: k for U, k in s.seeds.items() if j not in U}) for j in W.all}
        s.ok = all(p.profile(N=N, f=f, T=W.T) for p in s.p.values())
        for j, m in Dealer(net, "dealer").deal(W, key).items():
            s.p[j].take(**m)

    def batch(s, P, attempts, kits, coins, slot=None):
        """Gives the public record, with the sums e of Commit."""
        W, C, rng, s.count = s.W, s.W.C, s.net.rng, s.count + 1
        out = {}
        for kind, n in (("attempt", attempts), ("kit", kits), ("coin", coins)):
            for i in range(n):
                a = (s.count, kind, i)
                r = out[a] = dict(kind=kind, kid=W.kid, prep=tuple(P))
                if kind == "attempt":
                    x = s.truth[a] = C.nonce(rng)
                    y = np.rint(C.d1 * x[:1280] + rng.normal(0, (C.T1 * C.V1) ** .5, 1280)).astype(np.int64)
                    y2 = np.rint(C.d2 * x[1280:] + rng.normal(0, (C.T2 * C.V2) ** .5, 1536)).astype(np.int64)
                    mu, n_ = s.src(("mu", a), 1280, Q), 0
                    r.update(eu=(s.key.u(x) - s.src(("r", a), 256, 2 ** 17)) % 2 ** 17, w=rd((W.K.A.times(y) + y2) % Q), e=(y - mu) % Q)
                if kind == "kit":
                    o, (lo, hi) = int(rng.integers(2 ** RING)), C.coin(rng)
                    b = s.truth[a] = C.bits_of(o, hi)
                    r.update(eo=(o - lo - int(s.src(("mask", a), 1, PP, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING, slot=W.slots[i % 2] if slot is None else slot,
                             eb=[b[c] ^ s.known(RK, ("bm", a, c), ()) for c in range(C.G)])
        for j in P:
            s.p[j].ready(items={a: {x: v for x, v in r.items() if x != "e"} for a, r in out.items()})
        return out

    def approve(s, msg, who):
        for j in who:
            s.p[j].approve(kid=s.W.kid, msg=msg)

    def number(s, V, i):
        """The true D of a position on the view V."""
        v = Points(s.W, None, s.seeds, gam=(s.W.C.g * s.key.gam % PP).astype(object))
        return (v.point(s.W.num(V, i)) + V["const"][i]) % PP

    def verdict(s, V, i): return s.truth[V["pos"][i][1]][s.W.C.first(s.number(V, i))]
    def response(s, V, i): return (s.src(("mu", V["pos"][i][0]), 1280, Q) + times_q(V["pick"][i][3], s.key.s[:1280])) % Q


class Signer(Party, Points):
    """A holder. Its steps read messages, its own record and its seeds only."""

    def __init__(s, W, j, corrupt, seeds):
        Party.__init__(s, W.net, j, corrupt)
        Points.__init__(s, W, j, seeds)
        s.items, s.lists, s.held, s.approved, s.disk, s.lie, s.plan, s.calls, s.told = {}, {}, {}, [], {}, {}, [], {}, 0
        s.sk, W.vk[j] = W.net.pair("sig")

    def lies(s, kind):
        if s.lie.get(kind, 0) > 0:
            s.lie[kind] -= 1
            s.told += 1
            return True

    def stage(s, call):
        """A cheater's plan sets a lie just before the n-th call of a step."""
        s.calls[call] = s.calls.get(call, 0) + 1
        s.lie.update({kind: 1 for x, n, kind in s.plan if (x, n) == (call, s.calls[call])})

    def guard(s, coin, **tests):
        """Tests whose failure closes the list."""
        try:
            s.need(**tests)
        except Refused:
            s.end(coin)
            raise

    def erase(s, names):
        """Spent is final and erases the item. If this rule is dropped, the item stays under its mark."""
        for x in [x for x in names if x in s.items]:
            s.items[x]["state"] = "spent"
            if s.keeps("spent erases"):
                del s.items[x]

    def end(s, coin, keep=()):
        L = s.lists.pop(coin, None)
        if L:
            s.erase({x for p in L["pos"] for x in p if x not in keep})
            s.held[coin] = L

    @step("N", "f", "T")
    def profile(s, N, f, T):
        s.need(size=N == 3 * f + 1 and T == 2 * f + 1)
        return True

    @step("lanes", "gam")
    def take(s, lanes, gam): s.lanes, s.gam = lanes, gam

    @step("items")
    def ready(s, items):
        s.disk.update(items)
        s.items.update({a: dict(r, state="free") for a, r in items.items()})

    def restart(s):
        s.items, s.lists, s.held, s.approved = {} if s.keeps("restart") else {a: dict(r, state="free") for a, r in s.disk.items()}, {}, {}, []

    @step("kid", "msg")
    def approve(s, kid, msg): s.approved.append((kid, msg))

    @step("kid", "msg", "coin", "pos", "owners?", "mu?")
    def start(s, kid, msg, coin, pos, owners=None, mu=None):
        W, names = s.W, [coin] + [x for p in pos for x in p]
        if coin in s.lists and not s.corrupt:
            s.end(coin)
            raise Refused("second List")
        if s.lies("refuse"):
            raise Refused("a lie")
        if not (kid == W.kid and 0 < len(pos) <= 16 and all(len(p) == 2 for p in pos) and all(x in s.items for x in names)
                and [s.items[x]["kind"] for x in names] == ["coin"] + ["attempt", "kit"] * len(pos) and len(s.lists) + len(s.held) < W.cap):
            raise Refused("key, count, kinds or cap")
        free = lambda xs: all(s.items[x]["state"] == "free" for x in xs)
        s.need(approval=(kid, msg) in s.approved, distinct_attempts=len({a for a, _ in pos}) == len(pos), distinct_kits=len({k for _, k in pos}) == len(pos),
               free_attempt=free(a for a, _ in pos), free_kit=free(k for _, k in pos), free_coin=free([coin]))
        if s.keeps("approval spent") and (kid, msg) in s.approved:
            s.approved.remove((kid, msg))
        for x in names:
            s.items[x]["state"] = "listed"
        S_ = tuple(j for j in W.all if all(j in s.items[x]["prep"] for x in names)) if s.keeps("owners") or owners is None else tuple(owners)
        mu = message_representative(W.K.pk, msg) if s.keeps("mu") or mu is None else mu
        s.lists[coin] = L = W.view(s.items, S_, mu, coin, pos)
        s.erase([coin])
        L.update(ch=None, sent={}, k1={}, pts={}, asked=0)
        return s.send(L, W.terms(L, s.j, only=-1), ("coin",))

    def send(s, L, terms, kinds, i=None):
        out = {n: s.term(x) for n, x in terms.items() if n[0] in kinds and (i is None or n[1] == i)}
        for kind in kinds:
            hit = [n for n in out if n[0] == kind]
            if hit and s.lies(kind):
                hit = [n for n in hit if s.lie.get("target") in n[1 + (kind != "xi"):]] or hit
                n = hit[int(s.net.rng.integers(len(hit)))]
                out[n] = terms[n][0].add(out[n], int(s.net.rng.integers(1, 2 ** 40)))
                L["gap"] = n, terms[n][0].sub(out[n], s.term(terms[n]))
        L["sent"].update(out)
        if out and i is None and s.lies("short"):
            out.popitem()
        return out

    @step("coin", "count", "reply", "at?")
    def next(s, coin, count, reply, at=None):
        W, L = s.W, s.lists.get(coin)
        if L is None:
            raise Refused("no open list")
        first = L["kappa"] is None
        if not s.keeps("next positions") and under(at, len(L["pos"])):      # else the request names the first position of its Mask
            L["at"] = at
        if not (type(reply) is list and all(under(x, SPARE if first else 2 ** 49) for x in reply) and (len(reply) == 2 if first else len(reply) <= len(L["last"]))
                and under(count, len(L["pos"]) - L["at"] + 1) and (count > 0 or L["last"] != [])):
            s.end(coin)
            raise Refused("malformed")
        s.guard(coin, whole_reply=first or len(reply) == len(L["last"]), form_of_kappa=not first or all(x <= MASK for x in reply), form_of_D=first or all(x < PP for x in reply),
                listed_kits=all(s.items.get(k, {}).get("state") == "listed" for _, k in L["pos"][L["at"]:L["at"] + count]))
        L["last"] = L["last"][:len(reply)]
        if not W.advance(L, reply, count):
            s.end(coin)
            return "none"
        n, st = len(L["steps"]) - 1, L["steps"][-1]
        for i in st["new"] if s.keeps("kit mark") else ():
            s.items[L["pos"][i][1]]["state"] = "masked"
        terms, d = W.terms(L, s.j, only=n), st["d"]
        out = dict(clear=s.send(L, terms, ("xi", "xp", "mask")), body={}, tags={})
        if st["first"]:
            L["ch"] = H("chain", L["d1"], s.j, s.mine(W.key(L, "xi", d, 0, s.j)) if W.on("xi in chain") else 0)
        if st["now"]:
            if s.j in W.keepers(L) and (st["first"] or W.on("new xp")):
                L["ch"] = H(L["ch"], [s.mine(W.key(L, "xp", d, st["now"][0], s.j, t)) for t in range(6)])
            out["tags"]["ch"] = tag(d, st["now"][0], s.j, "ch", L["ch"] if not s.lies("chain tag") else 0)
        for i in st["now"]:
            seeds, pts = s.send(L, terms, ("seed",), i), s.resp(L["pos"][i][0], L["cw"][i][0])
            z = W.bundles(pts, s.j)
            if s.lies("response"):
                z[3] = (z[3] + 12345) % Q
            k0 = s.mine(W.key(L, "sigma", d, i, s.j))
            k1 = k0 ^ s.mine(W.key(L, "delta", d, i, s.j))
            data = ser([seeds["seed", i, l] for l in L["S"]]) + xor(ser([z]), flow(8 * len(z), "lock", d, i, s.j, k1))
            out["body"][i] = xor(data, flow(len(data), "body", d, i, L["ch"])) if not s.lies("garbage") else s.net.rng.bytes(len(data))
            keys = (1, 2) if s.lies("seed tags") else (k1, 2) if s.lies("other bit") else (k0, k1)
            out["tags"][i] = [tag(d, i, s.j, "k%d" % b, keys[b]) for b in (0, 1)]
            L["k1"][i], L["pts"][i], L["ch"] = k1, pts, H(L["ch"], k0 if W.on("reject key in chain") else 0)
        return out

    def free(s, coin, L, i):
        keep = [x for a, k in L["pos"][i + 1:] for x in (a, k) if x in s.items and (x == a or s.items[x]["state"] == "listed")]
        for x in keep:
            s.items[x]["state"] = "free"
        s.end(coin, keep)

    @step("coin", "i", "key", "d?")
    def show(s, coin, i, key, d=None):
        L = s.lists.get(coin) or (s.held.get(coin) if not s.keeps("held frees nothing") else None)
        if L is None:
            raise Refused("no open list")
        if i not in L["k1"] or not under(key, 2 ** 256):
            s.end(coin)
            raise Refused("no body")
        own = L["k1"][i] if s.keeps("kept key") or d is None else s.mine(s.W.key(L, "sigma", d, i, s.j)) ^ s.mine(s.W.key(L, "delta", d, i, s.j))
        s.guard(coin, showing=own == key)
        s.free(coin, L, i)
        return True

    @step("coin")
    def close(s, coin): s.end(coin)

    @step("coin")
    def dismiss(s, coin): s.held.pop(coin, None)

    @step("names")
    def spend(s, names):
        for c in [c for c, L in s.lists.items() if any(x in names for p in L["pos"] for x in p)]:
            s.end(c)
        s.erase(names)

    def tick(s):
        """A timer fires."""
        for c in list(s.lists) if not s.keeps("no timer") else ():
            s.end(c)

    @step("coin", "dl?", "wires?")
    def dispute(s, coin, dl=None, wires=None):
        s.end(coin)
        L = s.held.get(coin)
        if L is None:
            raise Refused("no held list")
        s.need(one_answer=not L.get("told"))
        L["told"] = True
        if "held out" in s.lie:      # a cheater fits a message that it has held back to the weights from dl
            (x, gap), y, w = L["gap"], ("xi", s.j), lambda n: RK.draw(H("weights", L["d"], dl), n)
            L["sent"][y] = s.lie.pop("held out")["clear"][y] = L["sent"][y] ^ kmul(kmul(w(x), gap), kinv(w(y)))
        rows = s.W.statement(L, s.j, L["sent"], dl)
        if wires and not s.keeps("own rows"):
            rows = {"K": ([], [], (wires[0], RK.sum(kmul(c, s.point(x)) for c, x in wires[0])))}
        proof = prove(s, "dispute", rows, "level" if s.lies("account level") else "fit" if s.lies("account fit") else None)
        return dict(proof=proof, sig=s.net.sign(s.sk, H(summary(s.W.kid, s.j, "dispute", rows, proof))) if not s.lies("unsigned") else bytes(32))

    @step("sm", "sig")
    def values(s, sm, sig):
        if sm[0] != s.W.kid or sm[1] not in s.W.all or sm[1] == s.j:
            raise Refused("key or prover")
        s.need(signature=s.net.valid(s.W.vk[sm[1]], sig, H(sm)))
        out = answer(s, sm)
        for x in out:
            R = RINGS[x]
            out[x] = out[x] if s.keeps("veil") or s.corrupt and "veil" not in s.net.drop else R.sub(out[x], s.drawn(R, ("veil", sm[1], H(sm), x), only=sm[1]))
            out[x] = R.add(out[x], 1) if s.lies("value") else out[x]
        return out

    def shown(s, coin, i, key):
        L = s.lists.get(coin) or s.held.get(coin)
        if L is None or i not in L["k1"]:
            s.end(coin)
            raise Refused("no body")
        s.guard(coin, key_shown=L["k1"][i] == key)
        if coin in s.lists and L["k1"][i] == key:
            s.free(coin, L, i)
        return L

    @step("coin", "i", "key", "seed")
    def sums(s, coin, i, key, seed):
        """(Z1), on three rows of weights modulo q."""
        L = s.shown(coin, i, key)
        L["asked"] += 1
        if L["asked"] > 2 and not s.corrupt:
            raise Refused("twice at most")
        out = lane_sums(s.W, L["steps"], i, seed, L["pts"][i])
        out[0] = (out[0] + bool(s.lies("lane sum"))) % Q
        return out

    @step("coin", "i", "key")
    def places(s, coin, i, key):
        """(Z2)."""
        out = s.shown(coin, i, key)["pts"][i].copy()
        out[9] = (out[9] + 7 * bool(s.lies("plain point"))) % Q
        return out


def chi(steps, i, seed): return weights(H("sums", [x["d"] for x in steps if i in x["now"]], i, seed), 3, 1280, Q)


def lane_sums(W, steps, i, seed, pts):
    n, w = len(W.lanes), chi(steps, i, seed)
    return np.array([[int((w[t][:len(pts[u::n])] * pts[u::n] % Q).sum() % Q) for u in range(n)] for t in range(3)]).ravel()


def fit(vals, f, need):
    """For vectors modulo q: f + 1 senders whose polynomials hold this many senders, and the senders that are off."""
    for part in combinations(sorted(vals), f + 1):
        off = [l for l in vals if l not in part and (sum(lagrange(j, part, Q, l) * vals[j] % Q for j in part) % Q != vals[l]).any()]
        if len(vals) - len(off) >= need:
            return part, off
    return None, []
