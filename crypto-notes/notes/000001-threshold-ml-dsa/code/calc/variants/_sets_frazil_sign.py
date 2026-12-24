"""Signers, members of the robust form and the ideal parts for sets_frazil_inputs.py (Tables C and D)."""
from _sets_frazil_parties import *

ser = lambda parts, C: b"".join(x.to_bytes(C.l // 8, "little") if isinstance(x, int) else np.asarray(x, np.int64).tobytes() for x in parts)
points = lambda z: np.packbits(z[:, None] >> np.arange(23) & 1, bitorder="little").tobytes()      # one vector of 23 bits
unpoints = lambda x: np.unpackbits(np.frombuffer(x, np.uint8), bitorder="little").reshape(-1, 23).astype(np.int64) @ (1 << np.arange(23))


def closing(f):
    """A refusal closes the list that the message names."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None and msg.get("coin") in s.lists and not s.corrupt:
            s.shut(msg["coin"])
        return out
    return run


def sums(C, net, v, a):
    """The weights of (A2): rows on both parts with their factors, and one element over q for each group of places of mu."""
    rng, two = np.random.default_rng(list(H("sums", v, a))), 1 if forms(net, "no row times 2") else 2
    group = C.dq if forms(net, "groups of the degree") else 11
    return [rng.integers(0, 2 ** C.n, (64, C.size[0])), two * rng.integers(0, 2 ** C.n // two, (64, C.size[1]))], group, rng.integers(0, Q, (-(-C.size[0] // group), C.dq))


def on_mu(C, mu, group, om): return sum(fmul(mu[i * group:(i + 1) * group], w, C.dq) for i, w in enumerate(om)) % Q
def on_x(C, X, rows): return [np.stack([(w @ (x[:, i] & 511) + (w @ (x[:, i] >> 9) % 2 ** C.n << 9)) % 2 ** C.n for i in range(x.shape[1])], -1) for w, x in zip(rows, (X[:C.size[0]], X[C.size[0]:]))]


class Signer(Holder):
    @step("ctx", "msg")
    def approve(s, ctx, msg):
        """At the caller, which forms mu."""
        s.must(type(ctx) is bytes and len(ctx) <= 255)
        s.need(kept_contexts=not ctx.startswith(KEPT))
        s.ok.append(s.disk["pub"].mu(ctx, msg))
        return True

    def term(s, L, use, i, wire, count=0, m=0): return s.pad(L["S"], (use, L["d"], i, wire), count, m)
    def shut(s, coin, keep=()): return [s.items.pop(x, None) for x in s.lists.pop(coin)["names"] if x not in keep]

    @closing
    @step("S", "coin", "pos")
    def start(s, S, coin, pos):
        C, names = s.C, [coin] + [x for p in pos for x in p if x]
        s.must(s.ok and len(S) == C.T and rising(S) and s.j in S and set(S) <= set(C.all) and 0 < len(pos) <= 16 and len(set(names)) == len(names) and all(x in s.items and s.items[x]["state"] == "free" for x in names)
               and [x[1] for x in names] == ["coin"] + ["attempt", "kit"][:C.form - 1] * len(pos))
        mu, lab = s.ok.pop(0), s.items[coin]["lab"]
        [s.items[x].update(state="listed") for x in names]
        d = flow(C.D, "list", s.disk["kid"], S, mu, coin, [(s.items[a]["d"], k) for a, k in pos])
        s.lists[coin] = L = dict(S=S, mu=mu, d1=d, d=d, pos=pos, names=names, at=0, last=[], kappa=None, first=True, pick={}, num={}, sent=set(), lab=lab, ch=flow(C.D, "chain", d, s.j, s.at.values().elt(lab, "xi", s.j, (s.j,))))
        return [kmul(lag(s.j, S, C.K), s.at.elt(lab, "kappa", i), C.l) ^ s.term(L, "coin", 0, i) for i in (0, 1)]

    def number(s, L, i):
        """The point of T(c) + r modulo P or M_0."""
        C, (a, k), (_, _, _, c, w, _) = s.C, L["pos"][i], L["pick"][i]
        it, m, n = s.items[a], C.m0, C.scale
        kt, lab, near = s.items[k or a], it["lab"], lambda v, mod: scaled(v, mod, m, mod // 2 + 0 * np.asarray(v))
        piece = lambda key, f, c_, mod, skip=0: s.at.piece(key, lab, f, 0, c_, mod, skip)
        u = s.at.form(lambda key: scaled(piece(key, "r", 256, 0) % 2 ** C.n, n, m, piece(key, "ru", 256, 0) % n if C.form == 2 else n // 2 + np.zeros(256, np.int64)), m) + near(it["eu"], n)
        g = s.at.form(lambda key: scaled(piece(key, "gamma", 128, P), P, m, piece(key, "gu", 128, P)), m) + near(it["eg"], P) if C.form == 2 else s.disk["gam"]
        r = int(s.at.vec(s.kit_of(it) if C.form == 2 else kt["lab"], "mask", 1, m)[0]) + (m * kt["eo"] + 2 ** (RING - 1) >> RING)
        return (int(c.astype(object) @ u) + int(w.astype(object) @ g) + r) % m

    def body(s, L, i, terms):
        C, (a, k) = s.C, L["pos"][i]
        it, n, n1 = s.items[a], len(C.lanes), C.size[0]
        z = np.zeros(-(-n1 // n) * n, np.int64)
        for t, at in enumerate(C.lanes):
            z[t:n1:n] = (s.at.vec(it["lab"], "mu", n1, Q, one=at) + times_q(L["pick"][i][3], s.disk["lanes"][t]))[t::n] * lag(at, tuple(C.lanes), Q, s.j) % Q
        z, (k0, k1) = points(z.reshape(-1, n).sum(1) % Q), s.keys_of(k or a)
        data = ser(terms, C) + xor(z, flow(len(z), "lock", L["d"], i, s.j, k1))
        out, L["ch"] = xor(data, flow(len(data), "body", L["d"], i, L["ch"])), flow(C.D, "reject", L["ch"], k0)
        L["sent"].add(i)
        return out

    @closing
    @step("coin", "reply", "count")
    def more(s, coin, reply, count):
        s.must(coin in s.lists)
        L, C, out = s.lists[coin], s.C, {}
        S, first, mask = L["S"], L["kappa"] is None, 2 ** C.l - 1
        s.must((row_of(reply, 2, 2 ** max(256, C.l)) if first else row_of(reply, len(L["last"]) * (C.form == 3), P)) and under(count, len(L["pos"]) - L["at"] + 1) and (count or L["last"] and C.form == 3))
        if first:
            s.need(length_of_the_coin=row_of(reply, 2, 2 ** C.l))
            L["kappa"] = reply
        new, now = list(range(L["at"], L["at"] + count)), L["last"]
        for i in new:
            L["pick"][i] = s.disk["pub"].pick(C, L["mu"], s.items[L["pos"][i][0]]["w"], L["kappa"], L["d1"], i)
            s.must(L["pick"][i] is not None)
        L["at"], L["d"], LK = L["at"] + count, flow(C.D, "step", L["d"], reply, count, [(L["pick"][i][2], L["pick"][i][5]) for i in new]), lag(s.j, S, C.K)
        now, mul, e = new if C.form == 2 else now, lambda a, b: kmul(a, b, C.l), s.at.elt
        if now and L["first"]:
            L["first"], gap = False, [e(L["lab"], "kappa", i) ^ L["kappa"][i] & mask for i in (0, 1)]
            out["xi"] = {l: mul(LK, e(L["lab"], "xi", l, (l,)) ^ mul(e(L["lab"], "blind0", l), gap[0]) ^ mul(e(L["lab"], "blind1", l), gap[1])) ^ s.term(L, "xi", 0, l) for l in S}
        if C.form == 2:
            out["body"], m = {}, C.m0
            for i in now:
                a = L["pos"][i][0]
                it, v, Lm = s.items[a], s.number(L, i), lag(s.j, S, m)
                parts = [(Lm * v + s.term(L, "v", i, 0, 1, m)) % m]
                for g in s.garblers(it, a):
                    K, D = s.labels(it, a, g, s.at)
                    x = (Lm * ((K + v * D) % m) + s.term(L, "label", i, g, len(K), m)) % m
                    parts += [x[:C.count(p)] % p for p in C.primes]
                out["body"][i] = s.body(L, i, parts)
            return out
        LP, kit = lag(s.j, S, P), lambda i: s.items[L["pos"][i][1]]
        if now:
            k0, out["xp"], out["body"] = kit(now[0])["lab"], {}, {}
            for g in S[:C.f + 1]:
                v = s.at.vec(k0, "xi", C.dP, P, g, 0, (g,)) + sum(s.at.vec(kit(i)["lab"], "blind", C.dP, P, g) * (L["num"][i] - D) for i, D in zip(now, reply))
                out["xp"][g] = ints((LP * v + s.term(L, "xp", 0, g, C.dP, P)) % P)
            if s.j in S[:C.f + 1]:
                L["ch"] = flow(C.D, "keeper", L["ch"], ints(s.at.values().vec(k0, "xi", C.dP, P, s.j, 0, (s.j,))))
            for i, D in zip(now, reply):
                k = kit(i)
                out["body"][i] = s.body(L, i, [mul(LK, e(k["lab"], "sigma", l, (l,)) ^ mul(k["verdict"][C.first(D)], e(k["lab"], "delta", l, (l,)))) ^ s.term(L, "seed", i, l) for l in S])
        out["mask"] = []
        for i in new:
            kit(i)["state"], L["num"][i] = "masked", s.number(L, i)
            out["mask"].append((LP * L["num"][i] + int(s.term(L, "mask", i, 0, 1, P)[0])) % P)
        L["last"] = new
        return out

    @closing
    @step("coin", "at", "key")
    def show(s, coin, at, key):
        s.must(coin in s.lists and at in s.lists[coin]["sent"])
        L = s.lists[coin]
        s.must(key == s.keys_of(L["pos"][at][1] or L["pos"][at][0])[1])
        keep = [x for a, k in L["pos"][at + 1:] for x in (a, k) if x and (x == a or s.items[x]["state"] == "listed")]
        keep += [] if s.keeps("one answer") else [L["pos"][at][0]]      # the attempt that has answered is spent
        [s.items[x].update(state="free") for x in keep]
        s.shut(coin, keep)
        return True

    @step("coin")
    def close(s, coin):
        s.must(coin in s.lists)
        s.shut(coin)
        return True

    # the robust form, from the roots to (A2)
    def claims(s, x):
        it, C, v = s.items[x], s.C, s.at.values()
        team = s.panels(x[2])[1][2]
        out = dict(eta=v.elt(it["lab"], "eta", s.j, (s.j,)), keys={l: v.elt(it["lab"], "term", 32 * min(l, s.j) + max(l, s.j), (l, s.j)) for l in team if l != s.j},
                   centres={y: a >> C.half * y[0] for y, a in s.centres(it, x[2], s.j, it["X"]).items()}, mu=s.at.vec(it["lab"], "mu", C.size[0], Q))
        return s.lie.get("claims", lambda a, c: c)(x, out)

    @step("g")
    def root(s, g):
        mine = sorted(x for x, it in s.items.items() if x[:2] == (g, "attempt") and it["state"] == "held" and "leaf" not in it)
        s.must(s.C.robust and mine)
        for x in mine:
            if s.j in s.panels(x[2])[1][2]:
                c, salt = s.claims(x), s.fresh(s.C.b)
                s.items[x].update(claim=c, salt=salt, sent=replay(s.C, s.disk["pub"], s.panels(x[2]), x, s.j, c))
            s.items[x]["leaf"] = flow(s.C.D, "leaf", x, s.j, s.items[x].get("salt"), s.items[x].get("sent"))
        return flow(s.C.D, "root", g, s.j, [s.items[x]["leaf"] for x in mine])

    @step("g", "audit")
    def reveal(s, g, audit):
        """Commit outside the audited set, and (A1) inside it."""
        mine = sorted(x for x, it in s.items.items() if x[:2] == (g, "attempt") and it["state"] == "held" and "leaf" in it)
        s.must(mine and rising(audit) and set(audit) <= set(mine))
        [s.items[x].update(state="audited" if x in audit else "committed") for x in mine]
        return {x: (s.items[x].get("salt"), s.items[x].get("claim" if x in audit else "sent")) for x in mine}

    @step("attempt", "v")
    def sums(s, attempt, v):
        """(A2)."""
        it = s.items.get(attempt)
        s.must(it and it["state"] == "audited" and type(v) is bytes and len(v) == 32)
        it["state"], it["v"], (rows, group, om) = "summed", v, sums(s.C, s.net, v, attempt)
        it["sums"] = s.lie.get("sums", lambda x: x)(on_x(s.C, it["X"], rows) + [on_mu(s.C, s.at.vec(it["lab"], "mu", s.C.size[0], Q), group, om)])
        return it["sums"]

    @step("attempt", "prover")
    def rows_on(s, attempt, prover):
        """The holder's part of the rows of an account on the sums of (A2). It takes no constant."""
        it = s.items.get(attempt)
        s.must(it and it["state"] == "summed" and prover != s.j)
        rows, group, om = sums(s.C, s.net, it["v"], attempt)
        return on_x(s.C, s.wire(it["bits"], 0 if forms(s.net, "constant in accounts") else 1), rows) + [on_mu(s.C, s.at.vec(it["lab"], "mu", s.C.size[0], Q), group, om)]


def replay(C, pub, panels, x, j, c):
    pad = lambda P_, lab, n: sum((1 if j < l else -1) * (np.frombuffer(flow(8 * n, "commit", c["keys"][l], x, lab), np.uint64) % np.uint64(Q)).astype(np.int64) for l in P_ if l != j) % Q
    return form_commit(C, pub, panels, j, {y: a << C.half * y[0] for y, a in c["centres"].items()}, c["mu"], H("seed", c["eta"], x, j), pad)


def joined(net, C, d):
    """The errors of the rows for e_u, in groups along the basis of the check ring."""
    g, out = C.l if forms(net, "groups of rows") else 256, []
    for at in range(0, 256, g):
        x = np.zeros(max(g, C.l), np.int64)
        x[:len(d[at:at + g])] = d[at:at + g]
        for i in range(len(x) - 1, C.l - 1, -1):
            x[[i - C.l + t for t in (0,) + TAPS[C.l]]] -= x[i]
        out.append(x[:C.l] % 2 ** C.n)
    return np.concatenate(out)


class World:
    """Set-up, dealer, gates and checks."""

    def __init__(W, net, pro, corrupt=(1,), key="deal", bend=None, old=False, given=None):
        W.net, W.rng, W.pro, W.all, W.true, W.seen, W.truth, W.made, W.pubs = net, net.rng, pro, tuple(range(1, pro["N"] + 1)), {}, {}, {}, {}, {}
        W.seeds, W.pair, W.secret = {U: W.rng.bytes(32) for U in combinations(W.all, pro["f"])}, {p: W.rng.bytes(32) for p in combinations(W.all, 2)}, W.rng.bytes(32)
        W.p = {j: Signer(W, j, j in corrupt) for j in W.all}
        W.ok = all([p.enrol(pro=pro) for p in W.p.values()])
        if W.ok:
            W.C = W.p[W.all[-1]].C
            W.ok = key is None or (W.deal(old, given) if key == "deal" else W.keygen(bend))

    def public(W, rho, t): return W.pubs.setdefault((rho, t.tobytes()), None) or W.pubs.update({(rho, t.tobytes()): Public(W.C.S, rho, t.reshape(-1, 256))}) or W.pubs[rho, t.tobytes()]

    def deal(W, old=False, given=None):
        """An honest dealer. With old, the key has the weights and g_0 of row 3 of the base under version 1, and its ring form keeps n bits, as where the check folds and the form has 22."""
        C, S, n1 = W.C, W.C.S, W.C.size[0]
        while True:
            W.s = W.rng.integers(-S.ETA, S.ETA + 1, sum(C.size)) if given is None else given(W.rng)
            if C.fits(C.gamma(W.s)):
                break
            if given:
                return False
        rho = W.rng.bytes(32)
        t = (S.times(S.expand_a(rho), W.s[:n1].reshape(-1, 256) % Q).ravel() + W.s[n1:]) % Q
        held = W.s % 2 ** C.n if forms(W.net, "ring of the key") else np.concatenate([W.s[:n1] % 2 ** C.n, W.s[n1:] % 2 ** (C.n - 1)])
        gam = deal(W.rng, (58520 * C.gamma(W.s, (1, 12)) if old else C.g * C.gamma(W.s)).astype(object) % P, 0, W.all, P)
        lanes, ring, salt = [deal(W.rng, W.s[:n1] % Q, at, W.all, Q) for at in C.lanes], [deal(W.rng, held, at, W.all, C.R) for at in C.slots], W.rng.bytes(C.D)
        kids = {p.dealt(salt=salt, rho=rho, t=t, pro=W.pro, lanes=[x[j] for x in lanes], ring=[x[j] for x in ring], gam=gam[j]) for j, p in W.p.items()}
        for p in W.p.values():
            p.disk["pro"] = dict(W.pro, version=1) if old else W.pro
        W.kid, W.pub = kids.pop(), W.public(rho, t)
        return True

    def keygen(W, bend=None, salts=None):
        """The coordinator hands on salts, or those given, and adds terms. The check, the comparisons and the places rho and t are ideal. A run that fails leaves nothing."""
        C, reply, good, W.view, end = W.C, [], True, {}, lambda: bool([p.forget() for p in W.p.values()] and False)
        new = {j: p.salt(kid=H("profile", canon(W.pro))) for j, p in W.p.items()}
        W.salts = salts or new
        rids = {p.begin(salts=W.salts) for p in W.p.values()}
        if len(rids) > 1 or None in rids:
            return end()
        rid = rids.pop()
        for r in range(6):
            got = [p.keygen(rid=rid, round=r, reply=reply) for p in W.p.values()]
            if None in got:
                return end()
            good &= r == 0 or all((a == b).all() for j in W.all for a, b in zip(W.seen[j, rid, r], true))
            true = [sum(x) % P for x in zip(*filter(None, W.true[rid, r].values()))]
            reply = W.view[r] = [sum(x.astype(object) for x in y) % P for y in zip(*filter(None, got))]
            reply = [x.astype(np.int64) for x in (bend(r, reply) if bend else reply)]
        at0 = lambda name, m: sum(lag(j, W.all[:2], m) * W.p[j].kg[name].astype(object) for j in W.all[:2]) % m
        W.rid, W.s, gam = rid, centre(at0("zero", Q).astype(np.int64), Q), at0("gam", P)
        if not good or not C.fits(np.array([x - P if x > P // 2 else x for x in gam], object)):
            return end()
        rho, n1 = W.rng.bytes(32), C.size[0]
        t = (C.S.times(C.S.expand_a(rho), W.s[:n1].reshape(-1, 256) % Q).ravel() + W.s[n1:]) % Q
        W.kid, W.pub = H("keyname", canon(W.pro), rid, rho, t), W.public(rho, t)
        [p.store(W.kid, W.pub, p.kg["lanes"], p.kg["ring"], C.g * p.kg["gam"] % P) for p in W.p.values()]
        return True

    def outputs(W, rid, counts, C):
        """Points of lifted bits, of verdict bits and e_o, by the program of the name."""
        if rid not in W.made:
            rng, val, out = np.random.default_rng(list(H(W.secret, rid))), Seeds(W.seeds, None, C), {j: {} for j in W.all}
            for a in range(counts[0]):
                xs, pts = [], []
                for p, (n, w) in enumerate(zip(C.size, C.w)):
                    m, sg = C.magnitudes(rng, p, n), rng.integers(0, 2, n)
                    bits, e = np.stack([(m >> i & 1) ^ sg for i in range(w)] + [sg], 1), np.arange(C.n - 1, C.n - 2 - w, -1) - C.less * (p == 0)
                    xs.append((2 * m + 1) * (1 - 2 * sg))
                    pts.append(deal(rng, (bits + (rng.integers(0, 2 ** C.n, bits.shape) << e)) % 2 ** C.n, C.slots[a % len(C.slots)], W.all, C.R))
                W.truth[rid, "attempt", a] = np.concatenate(xs)
                [out[j].update({("attempt", a): [x[j] for x in pts]}) for j in W.all]
            for a in range(counts[1] if C.form == 3 else counts[0]):
                lab, o, (lo, hi) = (rid, "kit", a), int(rng.integers(2 ** RING)), C.coins(rng, 1)
                rho = sum(int(scaled(val.piece(k, lab, "mask", 0, 1, C.m0), C.m0, 2 ** RING, val.piece(k, lab, "mask", 0, 1, C.m0, 1))[0]) for k in W.seeds.values())
                bits = W.truth[lab] = [int(C.bit(o, int(hi[0]), j)) for j in range(C.G)]
                r = [int.from_bytes(rng.bytes(C.l // 8), "little") for _ in bits]
                [out[j].update({("kit", a): dict(eo=(o - int(lo[0]) - rho) % 2 ** RING, verdict=[kmul(j, y, C.l) ^ b for b, y in zip(bits, r)])}) for j in W.all]
            [out[j].update({("coin", a): None}) for a in range(counts[2]) for j in W.all]
            W.made[rid] = out
        return W.made[rid]

    def verdict(W, rid):
        sent = W.true[rid, "u"]
        true = {x: sum(sent[j][x][0] for j in sent if sent[j]) % m for x, (_, m) in sent[W.all[0]].items()}
        zero = lambda x, d: not (joined(W.net, W.C, d) if x[0] == "u" else d).any()
        ok = all(p.runs[rid]["eu"].keys() == true.keys() and all(zero(x, p.runs[rid]["eu"][x] - v) for x, v in true.items()) for p in W.p.values() if not p.corrupt)
        [p.passed(rid) if ok else p.runs.pop(rid) for p in W.p.values()]
        return flow(W.C.D, "last", rid) if ok else None

    def account(W, x, v, j, claimed):
        """An account on the sums of (A2), with no veil: True if the parts of two holders, with the public part, give zero at the prover."""
        C, two = W.C, tuple(l for l in W.all if l != j)[-2:]
        parts, public = {l: W.p[l].rows_on(attempt=x, prover=j) for l in two}, on_x(C, np.tile([1, 0, 0], (sum(C.size), 1)), sums(C, W.net, v, x)[0])
        ring = [(sum(gmul(parts[l][t], lag(l, two, C.R, j), C.n) for l in two) + public[t] - claimed[t]) % 2 ** C.n for t in (0, 1)]
        return not any(y.any() for y in ring) and (sum(parts[l][2] * lag(l, two, Q, j) for l in two) % Q == claimed[2]).all()
