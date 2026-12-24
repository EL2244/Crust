"""The signers and the coordinator for frazil_forms_inputs.py: the steps of Table C, in both forms."""
from _frazil_forms_batch import *


def closing(f):
    """A refusal closes the list that the message names."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None and msg.get("coin") in s.lists and not s.corrupt:
            s.shut(msg["coin"])
        return out
    return run


def view(W, su, kid, d1, kappa):
    """The label of option (5)."""
    return "view", su if W.forms("set-up in the label") else 0, kid if W.forms("kid in the label") else 0, d1 if W.forms("d1 in the label") else 0, tuple(kappa) if W.forms("coin in the label") else 0


def places(W, lab, l):
    """The positions of the key and of both parts of the blind of owner l."""
    b = l if W.forms("owner of a blind") else 0
    return (lab, "x" if W.forms("key apart from blind") else 0, l if W.forms("owner of a key") else 0), (lab, 0, b), (lab, int(W.forms("two parts")), b)


class Member(Preparer):
    def term(s, L, use, i, wire, count=0, m=0): return s.pad(L, L["S"], (use, L["d"], i, wire), count, m)
    def lone(s, L, l): return None if s.W.forms("key over all sets") else tuple(x for x in s.W.setups[L["su"]]["hs"] if x != l)[-s.W.f:]

    @closing
    @step("kid", "S", "message", "coin", "pos")
    def start(s, kid, S, message, coin, pos):
        """List."""
        names, three = [coin] + [x for p in pos for x in p if x], s.W.C.form == 3
        s.must(kid in s.keys and 0 < len(pos) <= 16 and all(s.held(x) for x in names) and [x[1] for x in names] == ["coin"] + list(KINDS[:1 + three]) * len(pos) and len(set(names)) == len(names))
        its, pro = [s.items[x] for x in names], s.keys[kid]["pro"]
        s.must((kid, message) in s.ok and len(S) == pro["T"] and rising(S) and s.j in S and all(i["kid"] == kid and i["state"] == "free" for i in its))
        s.need(members_of_S=set(S) <= set(its[0]["prep"] if s.W.four else pro["prep"]), **{"S of " + k + "s": "1" not in pro["opts"] or all(i["S"] == S for i in its if i["kind"] == k) for k in KINDS}, one_setup=len({i["su"] for i in its}) == 1)
        s.ok.remove((kid, message))
        [i.update(state="listed") for i in its]
        its[0]["state"], mu = "spent", message_representative(s.keys[kid]["pub"].pk, message)
        d = H("list", kid, S, mu, coin, [(s.items[a]["d"], k) for a, k in pos])
        s.lists[coin] = L = dict(kid=kid, su=its[0]["su"], prep=its[0]["prep"], S=S, mu=mu, d1=d, d=d, pos=pos, names=names, at=0, last=[], kappa=None, first=True, pick={}, num={}, sent=set(), lab=its[0]["lab"])
        return [kmul(s.lag(L, S, 0), s.kk(L, (L["lab"], i))) ^ s.term(L, "coin", 0, i) for i in (0, 1)]

    def number(s, L, i, m):
        """The point of T(c) + r modulo m."""
        C, (a, k), (_, _, _, c, w) = s.W.C, L["pos"][i], L["pick"][i]
        it, kt, near = s.items[a], s.items[k or a], lambda v, mod: scaled(v, mod, C.m0, mod // 2 + 0 * v)
        u = it["times"] * s.vec(it, (it["rlab"], "r"), 256, 2 ** C.n, to=C.m0, mod=m, coin=C.form == 2) + sum(near(e, 2 ** C.n) for e in it["eu"])
        g = s.vec(it, (it["lab"], "gamma"), 128, PP, to=C.m0, mod=m) + near(it["eg"].astype(np.int64), PP) if C.form == 2 else s.keys[L["kid"]]["gam"]
        r = int(s.vec(kt, (kt["lab"], "mask"), 1, C.m0, mod=m)[0]) + (C.m0 * kt["eo"] + 2 ** (RING - 1) >> RING)
        return (int(c.astype(object) @ u.astype(object)) + int(w.astype(object) @ g.astype(object)) + r) % m

    def body(s, L, i, terms):
        (a, k), key = L["pos"][i], s.keys[L["kid"]]
        it, lanes = s.items[a], key["pro"]["lanes"]
        n, me = len(lanes), s.pm(it).get(s.j, s.j)
        z = np.zeros(-(-1280 // n) * n, np.int64)
        for t, at in enumerate(lanes):
            z[t:1280:n] = (s.vec(it, (it["lab"], "mu"), 1280, Q, one=at) + times_q(L["pick"][i][3], key["lanes"][t]))[t::n] * lagrange(at, lanes, Q, me) % Q
        z, (k0, k1) = ser([z.reshape(-1, n).sum(1) % Q]), s.keys_of(k or a)
        data = ser(terms) + xor(z, flow(len(z), "lock", L["d"], i, s.j, k1))
        out, L["ch"] = xor(data, flow(len(data), "body", L["d"], i, L["ch"])), H(L["ch"], k0)
        L["sent"].add(i)
        if it["nonce"] in s.nonces and s.keeps("mark tested"):
            s.nonces[it["nonce"]]["mark"] = "tested", a
        return out

    @closing
    @step("coin", "reply", "count", "d1?")
    def more(s, coin, reply, count, d1=None):
        """Mask and Release, or Answer."""
        s.must(coin in s.lists)
        L, W, out = s.lists[coin], s.W, {}
        C, key, S, first = W.C, s.keys[L["kid"]], L["S"], L["kappa"] is None
        s.must((row_of(reply, 2, 2 ** 264) if first else row_of(reply, len(L["last"]) * (C.form == 3), PP)) and under(count, len(L["pos"]) - L["at"] + 1) and (count or L["last"] and C.form == 3))
        new, now = list(range(L["at"], L["at"] + count)), L["last"]
        if first:
            s.need(spare_bits=row_of(reply, 2, 2 ** 256))
            L["kappa"], lab = reply, view(W, L["su"], L["kid"], L["d1"] if d1 is None or W.forms("own d1") else d1, reply) if "5" in key["pro"]["opts"] else None
            L["xi"] = {l: places(W, lab, l) if lab else [(L["lab"], "c", l, i) for i in range(3)] for l in S}
            L["ch"] = H("chain", L["d1"], s.j, s.kk(L, L["xi"][s.j][0], s.j, True, lab and s.lone(L, s.j)) * (not lab or W.forms("key in the chain")))
        for i in new:
            L["pick"][i] = key["pub"].pick(L["mu"], s.items[L["pos"][i][0]]["w"], L["kappa"], L["d1"], i)
            s.must(L["pick"][i] is not None)
        L["at"], L["d"], LK = L["at"] + count, H(L["d"], reply, count, [L["pick"][i][2] for i in new]), s.lag(L, S, 0)
        now = new if C.form == 2 else now
        if now and L["first"]:
            L["first"], gap, five = False, [s.kk(L, (L["lab"], i)) ^ L["kappa"][i] & MASK for i in (0, 1)], "5" in key["pro"]["opts"]
            out["xi"] = {l: kmul(LK, s.kk(L, x[0], l, only=five and s.lone(L, l) or None) ^ kmul(s.kk(L, x[1]), gap[0]) ^ kmul(s.kk(L, x[2]), gap[1])) ^ s.term(L, "xi", 0, l) for l, x in L["xi"].items()}
        if C.form == 2:
            out["body"] = {}
            for i in now:
                a, parts = L["pos"][i][0], []
                it = s.items[a]
                for p in C.primes:
                    v, Lp, n = s.number(L, i, p), s.lag(L, S, p), ceil(256 / log2(p))
                    parts.append((Lp * v + s.term(L, "v", i, p, 1, p)) % p)
                    parts += [(Lp * (s.vec(it, ((it["lab"], "K"), g, p), n, p, g) + v * s.vec(it, ((it["lab"][0], "D"), g, p), n, p, g)) + s.term(L, "label", i, (p, g), n, p)) % p for g in s.garblers(it, a)]
                out["body"][i] = s.body(L, i, parts)
            return out
        LP, kit = s.lag(L, S, PP), lambda i: s.items[L["pos"][i][1]]
        if now:
            k0, out["xp"], out["body"] = kit(now[0]), {}, {}
            for g in S[:W.f + 1]:
                v = s.vec(k0, (k0["lab"], "x", g), 6, PP, g) + sum(s.vec(kit(i), (kit(i)["lab"], "b", g), 6, PP) * (L["num"][i] - D) for i, D in zip(now, reply))
                out["xp"][g] = (LP * v + s.term(L, "xp", 0, g, 6, PP)) % PP
            if s.j in S[:W.f + 1]:
                L["ch"] = H(L["ch"], ints(s.vec(k0, (k0["lab"], "x", s.j), 6, PP, s.j, True)))
            for i, D in zip(now, reply):
                k = kit(i)
                out["body"][i] = s.body(L, i, [kmul(LK, s.kk(k, (k["lab"], "s", l, 0), l) ^ kmul(k["bits"][C.first(D)], s.kk(k, (k["lab"], "s", l, 1), l))) ^ s.term(L, "seed", i, l) for l in S])
        out["mask"] = []
        for i in new:
            kit(i)["state"], L["num"][i] = "masked", s.number(L, i, PP)
            out["mask"].append((LP * L["num"][i] + int(s.term(L, "mask", i, 0, 1, PP)[0])) % PP)
        L["last"] = new
        return out

    @closing
    @step("coin", "at", "key")
    def show(s, coin, at, key):
        """Reclaim."""
        s.must(coin in s.lists and at in s.lists[coin]["sent"])
        L = s.lists[coin]
        s.must(key == s.keys_of(L["pos"][at][1] or L["pos"][at][0])[1])
        keep = [x for a, k in L["pos"][at + 1:] for x in (a, k) if x and (x == a or s.items[x]["state"] == "listed")]
        for x in keep:
            s.items[x]["state"], n = "free", s.nonces.get(s.items[x].get("nonce"))
            if n and not s.keeps("the mark stays"):
                n["mark"] = "bound", x
        s.shut(coin, keep)
        return True


class Desk:
    """The coordinator. It holds what was sent, and no key. Plays change what it tells."""

    def __init__(c, W): c.W, c.held, c.rec, c.eu, c.strict = W, {}, {}, None, True

    def ask(c, counts, su=None, prep=None, out=(), tell=None, **more):
        """Salts, request and Join. Gives the request and the names, or None."""
        W = c.W
        su = su or W.su
        prep = prep or (W.setups[su]["hs"] if W.four else W.pro["prep"])
        salts = {j: W.p[j].salt(kid=W.kids[j], **(dict(su=su) if W.four else {})) for j in prep + out}
        req = dict(dict(kid=W.kids[prep[-1]], su=su, prep=prep, out=out, counts=counts, circuit=W.pro["circuit"], spread=False, salts=salts), **more)
        rids = None not in salts.values() and {W.p[j].join(**dict(req, **(tell or {}).get(j, {}))) for j in prep + out}
        return dict(req, rid=rids.pop()) if rids and len(rids) == 1 and None not in rids else None

    def end(c, req, fail=False, commit=True):
        """The place e_u, Verdict and Commit. Gives the names of attempts, kits and coins, or None."""
        W, rid, who = c.W, req["rid"], req["prep"] + req["out"]
        if len(W.pro["slots"]) > 1 and req["counts"][0]:
            c.eu = [sum(x) % 2 ** W.C.n for x in zip(*filter(None, (W.p[j].open_u(rid=rid) for j in who)))]
            [W.p[j].take_u(rid=rid, eu=c.eu) for j in who]
        g = W.verdict(rid, who, fail)
        if g is None:
            return None
        out = [[(g, kind, a) for a in range(n + len(req.get("carry", ())) * (kind == "attempt"))] for kind, n in zip(KINDS, req["counts"])]
        c.rec.update({x: dict(req, lab=(rid,) + x[1:]) for x in sum(out, [])})
        return out if not commit or all([c.commit(a) for a in out[0]]) else None

    def batch(c, counts, **more): return (lambda req: req and c.end(req))(c.ask(counts, **more))

    def commit(c, a):
        W, C, who = c.W, c.W.C, c.rec[a]["prep"] + c.rec[a]["out"]
        sent = {j: W.p[j].commit(attempt=a) for j in who}
        if None in sent.values() or c.strict and any((sum(m[p] >= 0 for m in sent.values()) < n).any() for p, n in (("x1", C.T1), ("x2", C.T2))):
            return False
        tot = lambda part: sum(np.maximum(m[part], 0) for m in sent.values())
        e, J, rows = tot("x1") % Q, tot("x2") % 2 ** C.r, defaultdict(int)
        [rows.update({x: rows[x] ^ v}) for m in sent.values() for x, v in m.get("rows", {}).items()]
        c.held[a] = dict(e=e, w=rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + W.pub.A.times(e)) % Q), sent=sent, rows=rows)
        return all([W.p[j].take(attempt=a, w=c.held[a]["w"]) for j in who])

    def start(c, msg, coin, pos, S):
        """Round 1. Gives a run, or None if a party refuses."""
        W, kid = c.W, c.rec[coin]["kid"]
        [W.p[j].approve(kid, msg) for j in S]
        got = [W.p[j].start(kid=kid, S=S, message=msg, coin=coin, pos=pos) for j in S]
        if None in got:
            return None
        mu, kappa = message_representative(W.pub.pk, msg), [ksum(x) for x in zip(*got)]
        d = H("list", kid, S, mu, coin, [(H(a, c.held[a]["w"].tolist()), k) for a, k in pos])
        return dict(S=S, msg=msg, mu=mu, coin=coin, pos=pos, true=kappa, kappa=kappa, next=kappa, d1=d, d=d, at=0, rounds=1, D={}, bodies={}, opened={}, keys={}, z={}, core={}, v={})

    def pick(c, R, i): return c.W.pub.pick(R["mu"], c.held[R["pos"][i][0]]["w"], R["kappa"], R["d1"], i)
    def chains(c, R, xi): R.update(xi=xi, ch={l: H("chain", R["d1"], l, x * ("key in the chain" not in c.W.net.drop)) for l, x in xi.items()})

    def step(c, R, count, reply=None, **more):
        """One more round. It sends the reply, and keeps sums, keys of chains and bodies."""
        W, reply = c.W, R["next"] if reply is None else reply
        R["kappa"] = reply if R["rounds"] == 1 else R["kappa"]
        got = {j: W.p[j].more(coin=R["coin"], reply=reply, count=count, **more) for j in R["S"]}
        if None in got.values():
            return False
        new, ms = list(range(R["at"], R["at"] + count)), list(got.values())
        R["d"], R["at"], R["rounds"] = H(R["d"], reply, count, [c.pick(R, i)[2] for i in new]), R["at"] + count, R["rounds"] + 1
        if "xi" in ms[0]:
            c.chains(R, {l: ksum(m["xi"][l] for m in ms) for l in R["S"]})
        keep, now = {g: ints(sum(m["xp"][g] for m in ms) % PP) for g in ms[0].get("xp", ())}, list(ms[0].get("body", ()))
        R["bodies"].update({i: dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more=keep if i == now[0] else {}) for i in now})
        R["D"].update({i: sum(m["mask"][n] for m in ms) % PP for n, i in enumerate(new) if W.C.form == 3})
        R["next"] = [R["D"][i] for i in new] if W.C.form == 3 else []
        return True

    def garblers(c, a): return roles(c.W.pro, c.rec[a]["prep"], c.rec[a].get("S"), a[2], c.W.f + 1, True)

    def keys_of(c, a, seeds, b):
        rho = lambda g, l: seeds[g] if g == l else c.held[a]["sent"][g]["bundles"][b][l] ^ kval("bundle", a, g, l, b, seeds[g])
        return {l: kval(l, b, [rho(g, l) for g in seeds]) for l in c.rec[a]["prep"]}

    def response(c, R, i, keys, short=True):
        """mu + c s1 + e + public part, if these keys open the points and it is short."""
        W, a = c.W, R["pos"][i][0]
        lanes, pm = W.pro["lanes"], W.points(c.rec[a]["su"])
        pts = {pm.get(j, j): np.frombuffer(xor(z, flow(len(z), "lock", R["bodies"][i]["d"], i, j, keys[j])), np.int64) for j, (_, z) in R["opened"][i].items()}
        if any((p < 0).any() or (p >= Q).any() for p in pts.values()):
            return None
        out = np.zeros(len(next(iter(pts.values()))) * len(lanes), np.int64)
        for t, at in enumerate(lanes):
            out[t::len(lanes)] = sum(lagrange(j, tuple(pts), Q, at) * p % Q for j, p in pts.items()) % Q
        R["core"][i] = out[:1280], c.pick(R, i)[3]
        z = centre(out[:1280] + c.held[a]["e"] + c.pick(R, i)[0], Q)
        return z if abs(z).max() < 2 ** 21 or not short else None

    def open(c, R, i, short=True, offer=None):
        """Opens position i. Gives 1 with the response, 0 with the reject keys in the chains, or None if nothing opens."""
        W, a, b = c.W, R["pos"][i][0], R["bodies"][i]
        C, Gs = W.C, c.garblers(a)
        R["ch"].update({g: H(R["ch"][g], x) for g, x in b["more"].items()})
        shape = [0] * len(R["S"]) if C.form == 3 else [x for p in C.primes for x in [1] + [ceil(256 / log2(p))] * len(Gs)]
        cut, data = sum(8 * n or 32 for n in shape), {j: xor(x, flow(len(x), "body", b["d"], i, R["ch"][j])) for j, x in b["of"].items()}
        R["opened"][i] = got = {j: (unser(x[:cut], shape), x[cut:]) for j, x in data.items()}
        if C.form == 3:
            both = [dict(zip(R["S"], (ksum(x) for x in zip(*(t for t, _ in got.values())))))] * 2
        elif any((x < 0).any() or (x >= 64).any() for t, _ in got.values() for x in t):
            return None
        else:
            tot, n = [sum(x) for x in zip(*(t for t, _ in got.values()))], len(Gs) + 1
            v = R["v"][i] = sum(int(tot[t * n][0]) * (C.m0 // p) * C.inv[t] for t, p in enumerate(C.primes)) % C.m0
            d, ks = C.walk(v), {}
            for u, g in enumerate(Gs):
                m = c.held[a]["sent"][g]
                end = sum(m["first"][t][v % p] - cover(a, g, p, v % p, tot[t * n + 1 + u] % p, C.last) for t, p in enumerate(C.primes)) % C.last
                ks[g] = m["last"][d] ^ kval("end", a, g, d, end.tolist())
            seeds = {g: c.held[a]["rows"][W.arc(d), g] ^ ksum(W.cover(a, h, W.arc(d), g, k) for h, k in ks.items()) for g in Gs}
            both = c.keys_of(a, seeds, 0), c.keys_of(a, offer or seeds, 1)
        z = R["z"][i] = c.response(R, i, both[1], short)
        R["keys"][i], R["ch"] = both[z is not None], {j: H(x, both[0][j]) for j, x in R["ch"].items()}
        return int(z is not None)

    def show(c, R, i): return all([c.W.p[j].show(coin=R["coin"], at=i, key=R["keys"][i][j]) for j in R["S"]])
    def close(c, R): return [c.W.p[j].close(coin=R["coin"]) for j in R["S"]]
    def finish(c, R, i): return c.W.pub.finish(R["msg"], R["z"][i], *c.pick(R, i)[1:4])
