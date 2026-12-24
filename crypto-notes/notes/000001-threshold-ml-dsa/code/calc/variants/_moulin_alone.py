"""Parties of Frazil when f + 1 named signers sign alone on deposits (proofs/frazil-alone.md), on the parts of _moulin_tables_points.py.

Blinds, screens and factors come from seeds. Elements of F_(P^6) are six residues, multiplied modulo x^6 - g.
"""
from _moulin_tables_points import *

FORMS[3].update(var=("34/15", "34/5"), bits=(45, 58), hid=(3.1, 1.72), k2=44, G=32, k0=1, level=9.14)      # row 3s
PP = 60392640 * Q + 1
GEN = next(g for g in range(2, 99) if pow(g, (PP - 1) // 2, PP) != 1 and pow(g, (PP - 1) // 3, PP) != 1)


def emul(a, b):
    t = [0] * 11
    for i in range(6):
        for j in range(6):
            t[i + j] += int(a[i]) * int(b[j])
    return np.array([(t[i] + (GEN * t[i + 6] if i < 5 else 0)) % PP for i in range(6)], object)


def epow(a, e):
    r = np.array([1, 0, 0, 0, 0, 0], object)
    while e:
        r, a, e = emul(r, a) if e & 1 else r, emul(a, a), e >> 1
    return r


ints = lambda x: [int(v) for v in x]
add = lambda x, y: x ^ y if isinstance(x, int) else (x + y) % PP


class Alone(World):
    def __init__(W, four, M, f, S_, corrupt, seed, drop=(), key=None):
        super().__init__(3, M, f, len(S_), corrupt, seed, set(drop) | {"sizes"}, key)
        W.four, W.S, W.size, W.O, W.blind = four, S_, len(S_), W.all[:2 * f + 1], (W.rid, "blind", 0)
        for p in W.p.values():
            p.__class__, p.memo = Member, {}


class Member(Party):
    def ext(s, *label): return s.src(label, 6, PP) * (0 if label[0] == "a" and "screen" in s.W.drop else 1)
    def kk(s, *label):
        if label[0] == "ak" and "screen for bits" in s.W.drop or label[0] == "ac" and "coin screen" in s.W.drop:
            return 0
        return s.ksrc(label[:2] + (0,) if label[0] == "betac" and "coin factor" in s.W.drop else label)

    def factor(s, k, l): return s.ext("beta", k, l if "own factor" not in s.W.drop else 0)
    def kfactor(s, k, l, b): return s.kk("betak", k, l, b if "two factors" not in s.W.drop else 0)
    def uhat(s, a): return (s.src(("r", a), 256, 2 ** s.W.C.n, to=PP, mod=PP, coin=False) + scaled(s.items[a]["eu"], 2 ** s.W.C.n, PP, 2 ** (s.W.C.n - 1) + 0 * s.items[a]["eu"])) % PP
    def rhat(s, k): return int(s.src(("mask", k), 1, PP, mod=PP)[0]) + (PP * s.items[k]["eo"] + 2 ** (RING - 1) >> RING)

    def keys(s, k):
        a = s.own(("sigma", k, s.j))
        return (a, s.own(("sigma1", k, s.j))) if s.W.four else (a, a ^ s.own(("delta", k, s.j)))

    def parts(s, x, S_):
        """The weighted products of an item, with hand pads: a deposit from a helper, and the shares of a signer."""
        if (x, S_) in s.memo:
            return s.memo[x, S_]
        W, out = s.W, {}
        lam, lk, lc = s.ext("lam", W.blind), s.kk("lamk", W.blind), [s.kk("lamc", W.blind, i) for i in (0, 1)]
        if x[1] == "blind":
            out["g"] = s.gam[:, None] * lam
        elif x[1] == "attempt":
            out["u"] = s.uhat(x)[:, None] * lam
        elif x[1] == "coin":
            out["lk"] = kmul(lc[0], s.ksrc(("kappa", x, 0))) ^ kmul(lc[1], s.ksrc(("kappa", x, 1)))
            for l in S_:
                b = s.kk("betac", x, l)
                out["ca", l] = kmul(b, s.kk("ac", x))
                out.update({} if W.four else {("cl", l, i): kmul(b, lc[i]) for i in (0, 1)})
        else:
            out["r"], bits = s.rhat(x) * lam, s.items[x]["bits"]
            out.update({("lb", j): kmul(lk, b) for j, b in enumerate(bits)} if W.four else {})
            for l in S_:
                out["ba", l] = emul(s.factor(x, l), s.ext("a", x))
                if W.four:
                    out["b", l, 0], out["b", l, 1] = kmul(s.kfactor(x, l, 0), s.kk("ak", x)), kmul(s.kfactor(x, l, 1), s.kk("ak", x) ^ lk)
                else:
                    out["bl", l], d = emul(s.factor(x, l), lam), s.ksrc(("delta", x, l), l)
                    out.update({("bd", j, l): kmul(b, d) for j, b in enumerate(bits)})
        LP, LK, mine = lagrange(s.j, W.O, PP), lagrange(s.j, W.O, 0), s.j in S_
        for name, v in out.items():
            v = kmul(LK, v) if isinstance(v, int) else LP * v % PP
            tag = ("hand", x if "item in a pad" not in W.drop else x[1], name if "cell in a pad" not in W.drop or name[0] != "bd" else name[2])
            for o in (o for o in W.O if (o in S_) != mine):
                lab = tag + ((o, s.j) if mine else (s.j, o))
                v = v ^ kval(s.pair[o], lab) if isinstance(v, int) else (v + (-1 if mine else 1) * res(s.pair[o], lab, v.size, PP).astype(object).reshape(v.shape)) % PP
            out[name] = v
        s.memo[x, S_] = out
        return out

    def fits(s, S_):                # the batch names T distinct signers inside a panel of 2f + 1
        W = s.W
        return (len(set(S_)) == W.size or not s.keeps("size of S")) and (len(set(W.O)) == 2 * W.f + 1 or not s.keeps("size of O")) and set(S_) <= set(W.O)

    def deposit(s, x, S_):
        """All deposits of an item. Only helpers deposit, and they then erase an attempt, kit or coin and keep a blind."""
        W, once = s.W, x != s.W.blind and s.keeps("erasure")
        if not s.fits(S_) or S_ != W.S and s.keeps("set") or (s.j in S_ or s.j not in W.O) and s.keeps("only helpers"):
            return None
        if once and s.items.get(x, dict(state="spent"))["state"] == "spent":
            return None
        out = s.parts(x, S_)
        if once:
            s.items[x] = dict(state="spent")
            del s.memo[x, S_]
        return out

    def start(s, S_, msg, coin, pos):
        if S_ != s.W.S and s.keeps("set") or not s.fits(S_):
            return None
        out = super().start(S_, msg, coin, pos)
        if out is None:
            return None
        L = s.lists[coin]
        L.update(coin=coin, mid=[], told={}, num={})
        return out + ([] if s.W.four else [s.screened(L, [0, 0])])

    def screened(s, L, kappa):      # the share of <lambda'', kappa + kappa*> + a''
        W, c = s.W, L["coin"]
        lin = s.kk("ac", c) ^ kmul(s.kk("lamc", W.blind, 0), kappa[0]) ^ kmul(s.kk("lamc", W.blind, 1), kappa[1])
        return s.parts(c, L["S"])["lk"] ^ kmul(lagrange(s.j, L["S"], 0), lin) ^ s.term(L, "e2", 0, 0)

    def opened(s, L, i, D):         # the share of lambda (T + r - D) - a
        (a, k), (_, _, _, c, w), S_ = L["pos"][i], L["pick"][i], L["S"]
        v = c.astype(object) @ s.parts(a, S_)["u"] + w.astype(object) @ s.parts(s.W.blind, S_)["g"] + s.parts(k, S_)["r"]
        return (v - lagrange(s.j, S_, PP) * (D * s.ext("lam", s.W.blind) + s.ext("a", k)) + s.term(L, "e", i, 0, 6, PP)) % PP

    def formed(s, L, reply, count):
        """Whether a request has its one form, answers all parts of the last message, names the next positions and leaves something to send."""
        W, under = s.W, lambda x, m: type(x) is int and 0 <= x < m
        row = lambda x, n, m: type(x) is list and len(x) == n and all(under(y, m) for y in x)
        part = lambda name, at, fits: list(reply.get(name, {})) == at and all(fits(x) for x in reply.get(name, {}).values())
        first, opened = L["kappa"] is None, L["mid"] if W.four else L["last"]
        due = bool(opened) and L["first"] if W.four else first      # the reply for e'' is due
        ok = not s.keeps("form of the coin") or (row(reply.get("kappa"), 2, 2 ** 256) if first else "kappa" not in reply)
        if ok and s.keeps("whole replies"):
            ok = set(reply) <= {"kappa", "e2", "D", "e", "ek"} and (under(reply.get("e2"), 2 ** 256) if due else "e2" not in reply)
            ok = ok and part("D", L["last"], lambda x: under(x, PP)) and part("e", opened, lambda x: row(x, 6, PP)) and part("ek", L["mid"], lambda x: under(x, 2 ** 256))
        if ok and s.keeps("order"):
            ok = under(count, len(L["pos"]) - L["at"] + 1) and bool(count or reply.get("D") or reply.get("e"))
            ok = ok and all(s.items[k]["state"] == "listed" for _, k in L["pos"][L["at"]:L["at"] + count])
        return ok

    def step(s, coin, reply, count):
        W, C, L, out = s.W, s.W.C, s.lists.get(coin), {}
        if L is not None and not s.formed(L, reply, count):
            return s.close(coin)
        if L is None or L["at"] + count > len(L["pos"]):
            return None
        now, mid = (sorted(reply.get("e", {})), sorted(reply.get("D", {}))) if W.four else (L["last"], [])
        S_, L["d"], L["round"] = L["S"], H(L["d"], reply, count), L["round"] + 1
        LP, LK, new = lagrange(s.j, S_, PP), lagrange(s.j, S_, 0), list(range(L["at"], L["at"] + count))
        L["at"] += count
        L["kappa"], L["e2"] = L["kappa"] or reply["kappa"], reply.get("e2", L.get("e2"))
        for i in new:
            L["pick"][i] = W.K.pick(L["mu"], s.items[L["pos"][i][0]]["w"], H(L["kappa"], L["d1"], i))
            if L["pick"][i] is None:
                return s.close(coin)
        L["told"].update(reply.get("D", {}))
        if now:
            if L["first"]:
                L["first"], cp, out["xi"] = False, s.parts(coin, S_), {}
                for l in S_:
                    out["xi"][l] = kmul(LK, s.ksrc(("xi", coin, l), l) ^ kmul(s.kk("betac", coin, l), L["e2"])) ^ cp["ca", l] ^ s.term(L, "xi", 0, l)
                    out["xi"][l] ^= 0 if W.four else kmul(cp["cl", l, 0], L["kappa"][0]) ^ kmul(cp["cl", l, 1], L["kappa"][1])
            kit0, out["xp"], out["body"] = L["pos"][now[0]][1], {}, {}
            for l in S_:
                v = LP * s.src(("xp", kit0, l), 6, PP, owner=l) + s.term(L, "xp", 0, l, 6, PP)
                for i in now:
                    k = L["pos"][i][1]
                    v = v + LP * emul(s.factor(k, l), reply["e"][i]) + s.parts(k, S_)["ba", l] - (0 if W.four else L["told"][i] * s.parts(k, S_)["bl", l])
                out["xp"][l] = v % PP
            L["ch"] = H(L["ch"], ints(s.own(("xp", kit0, s.j), 6, PP)) if "wrap" not in W.drop else 0)
            for i in now:
                k, kp = L["pos"][i][1], s.parts(L["pos"][i][1], S_)
                if W.four:
                    t = [kmul(LK, s.ksrc((("sigma", "sigma1")[b], k, l), l) ^ kmul(s.kfactor(k, l, b), reply["ek"][i])) ^ kp["b", l, b] ^ s.term(L, "seed", i, (l, b)) for b in (0, 1) for l in S_]
                else:
                    t = [kmul(LK, s.ksrc(("sigma", k, l), l)) ^ kp["bd", C.first(L["told"][i]), l] ^ s.term(L, "seed", i, l) for l in S_]
                out["body"][i] = s.body(L, i, t)
        if W.four:
            L["mid"] = mid
            out.update(s.open(L, mid))
        out["D"], out["e0"] = {}, {}
        for i in new:
            s.items[L["pos"][i][1]]["state"] = "masked"
            out["D"][i] = (LP * s.number(L, i, PP) + int(s.term(L, "mask", i, 0, 1, PP)[0])) % PP
            out["e0"].update({} if W.four else {i: s.opened(L, i, 0)})
        L["last"] = new
        return out

    def open(s, L, at):
        out = dict(e={i: s.opened(L, i, L["told"][i]) for i in at}, ek={})
        for i in at:
            k = L["pos"][i][1]
            out["ek"][i] = s.parts(k, L["S"])["lb", s.W.C.first(L["told"][i])] ^ kmul(lagrange(s.j, L["S"], 0), s.kk("ak", k)) ^ s.term(L, "ek", i, 0)
        if at and L["first"] and "e2" not in L.setdefault("did", set()):
            L["did"].add("e2")
            out["e2"] = s.screened(L, L["kappa"])
        return out

    def again(s, coin, D):          # a second Open on the same kits, which the rule of one answer for a step refuses
        if s.keeps("one open"):
            return None
        L = s.lists[coin]
        L["told"].update(D)
        L["d"] = H(L["d"], D)
        return s.open(L, list(D))


class Desk(Coordinator):
    def dep(c, x, S_):
        """The sums of all deposits on an item."""
        if (x, S_) not in c.held:
            got = {i: c.W.p[i].deposit(x, S_) for i in c.W.O if i not in S_}
            if None in got.values():
                return None
            c.held[x, S_], c.held[x, S_, "each"] = {}, got
            for m in got.values():
                for name, v in m.items():
                    c.held[x, S_][name] = add(c.held[x, S_][name], v) if name in c.held[x, S_] else v
        return c.held[x, S_]

    def start(c, S_, msg, pos, coin=None):
        W, coin = c.W, coin or c.W.new("coin")
        if any(c.dep(x, S_) is None for x in [coin, W.blind] + [y for p in pos for y in p]):
            return None
        got = [W.p[j].start(S_, msg, coin, pos) for j in S_]
        if None in got:
            return None
        tot = [0] * len(got[0])
        for t in got:
            tot = [x ^ y for x, y in zip(tot, t)]
        mu = message_representative(W.K.pk, msg)
        d = H("list", S_, mu, coin, [(H(a, c.held[a]["w"].tolist()), k) for a, k in pos])
        R = dict(S=S_, msg=msg, mu=mu, coin=coin, pos=pos, kappa=tot[:2], d1=d, d=d, ch=None, at=0, last=[], mid=[], rounds=1, bodies={}, opened={}, keys={}, z={}, D={}, sums={}, next=dict(kappa=tot[:2]))
        R["next"].update({} if W.four else dict(e2=tot[2] ^ c.dep(coin, S_)["lk"]))
        return R

    def product(c, R, i):
        (a, k), (_, _, _, ch, w) = R["pos"][i], c.pick(R, i)
        return ch.astype(object) @ c.dep(a, R["S"])["u"] + w.astype(object) @ c.dep(c.W.blind, R["S"])["g"] + c.dep(k, R["S"])["r"]

    def opens(c, R, got, key):
        e = {i: ints((sum(m[key][i] for m in got) + c.product(R, i)) % PP) for i in got[0].get(key, {})}
        ek = {i: c.dep(R["pos"][i][1], R["S"])["lb", c.W.C.first(R["D"][i])] for i in got[0].get("ek", {})}
        for m in got:
            ek = {i: x ^ m["ek"][i] for i, x in ek.items()}
        return e, ek

    def step(c, R, count, lie=None):
        W, S_, reply = c.W, R["S"], R["next"]
        if lie:
            lie(reply)
        R["kappa"] = reply.get("kappa", R["kappa"])
        R["D"].update(reply.get("D", {}))
        R["e2"] = reply.get("e2", R.get("e2"))
        got = {j: W.p[j].step(R["coin"], reply, count) for j in S_}
        if None in got.values():
            return False
        new, R["d"], R["rounds"], ms = list(range(R["at"], R["at"] + count)), H(R["d"], reply, count), R["rounds"] + 1, list(got.values())
        now, R["at"], cp = sorted(reply.get("e", {})) if W.four else R["last"], R["at"] + count, c.dep(R["coin"], S_)
        if "xi" in ms[0]:
            R["ch"] = {}
            for l in S_:
                x = cp["ca", l] ^ (0 if W.four else kmul(cp["cl", l, 0], R["kappa"][0]) ^ kmul(cp["cl", l, 1], R["kappa"][1]))
                for m in ms:
                    x ^= m["xi"][l]
                R.setdefault("raw", {})[l], R["ch"][l] = x, H("chain", R["d1"], l, x if "coin key" not in W.drop else 0)
        if now:
            kp = lambda i: c.dep(R["pos"][i][1], S_)
            R["xp"] = {l: (sum(m["xp"][l] for m in ms) + sum(kp(i)["ba", l] - (0 if W.four else R["D"][i] * kp(i)["bl", l]) for i in now)) % PP for l in S_}
        for i in now:
            R["bodies"][i] = dict(d=R["d"], of={j: m["body"][i] for j, m in got.items()}, more={l: ints(x) if "wrap" not in W.drop else 0 for l, x in R["xp"].items()} if i == now[0] else {})
        e, ek = c.opens(R, ms, "e" if W.four else "e0")
        R["next"] = dict(D={i: sum(m["D"][i] for m in ms) % PP for i in new}, e=e, ek=ek)
        if "e2" in ms[0]:
            R["next"]["e2"] = cp["lk"]
            for m in ms:
                R["next"]["e2"] ^= m["e2"]
        R["mid"], R["last"] = R["last"], new
        return True

    def shape(c, R, i): return [0] * (len(R["S"]) * (1 + c.W.four))

    def open(c, R, i):
        W, S_, b, k = c.W, R["S"], R["bodies"][i], R["pos"][i][1]
        for g, x in b["more"].items():
            R["ch"][g] = H(R["ch"][g], x)
        R["opened"][i] = got = {j: c.unwrap(R, i, j) for j in b["of"]}
        kp = c.dep(k, S_)
        tot = [kp["b", l, v] for v in (0, 1) for l in S_] if W.four else [kp["bd", W.C.first(R["D"][i]), l] for l in S_]
        for parts, _ in got.values():
            tot = [x ^ y for x, y in zip(tot, parts)]
        R["sums"][i] = both = dict(zip(S_, tot)), dict(zip(S_, tot[-len(S_):]))
        z = c.response(R, i, both[1])
        R["keys"][i], R["z"][i] = both[z is not None], z
        R["ch"] = {j: H(x, both[0][j]) for j, x in R["ch"].items()}
        return int(z is not None)

    def sign(c, S_, msg, pool, width):
        W, rounds = c.W, 0
        while True:
            pool += c.prepare(max(0, 8 - len(pool)))
            R, at, hit = c.start(S_, msg, pool[:8]), 0, None
            while hit is None and at < 8:
                assert c.step(R, min(width, 8 - R["at"]) if not (W.four and R["last"] and R["mid"]) else 0)
                while hit is None and at in R["bodies"]:
                    hit, at = at if c.open(R, at) else None, at + 1
            rounds += R["rounds"]
            if hit is None:
                pool = pool[8:]
                continue
            assert all(W.p[j].reclaim(R["coin"], hit, R["keys"][hit][j]) for j in S_)
            pool = [(a, k if i >= R["at"] else W.new("kit")) for i, (a, k) in enumerate(pool) if i > hit]
            sig = W.K.finish(msg, R["z"][hit], *c.pick(R, hit)[1:4])
            assert sig is not False
            if sig:
                return sig, rounds, pool, R, hit
