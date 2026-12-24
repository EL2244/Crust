"""Holders for sets_frazil_inputs.py: profile, key generation, deals, the store, batches and Commit (Tables A to D)."""
from _sets_frazil_world import *

power = lru_cache(None)(lambda y: pow(y, ROOT, P))
inverse = lru_cache(None)(lambda y: pow(y, -1, P) if y else 0)


class Public:
    """What rho and t give, with Pick."""

    def __init__(k, S, rho, t): k.S, k.A, k.t1, k.picks, k.memo = S, S.expand_a(rho), power2round(t)[0].ravel(), {}, {}; k.pk = pk_encode(rho, k.t1)
    def mul(k, v): return k.S.times(k.A, v.reshape(-1, 256) % Q).ravel()
    def mu(k, ctx, msg): return hashlib.shake_256(hashlib.shake_256(k.pk).digest(64) + bytes([0, len(ctx)]) + ctx + msg).digest(64)

    def pick(k, C, mu, w, kappa, d1, i):
        at = (C.cap, mu, w.tobytes(), repr(kappa), d1, i)
        if at not in k.memo:
            p = k.picks.get(C.cap) or k.picks.setdefault(C.cap, Pick(k.S, k.A, NEAR[k.S.name, 16], C.cap))
            b = np.frombuffer(flow(2600, "shift", kappa, d1, i), np.uint8)
            h = np.stack([b & 15, b >> 4], 1).ravel()
            y = 4 - h[h < 9][:C.size[0]].astype(np.int64)
            got = p.pick(mu, (w + p.rd(k.mul(y))) % p.m)
            k.memo[at] = got and (y + p.vector(got[0]), got[1], got[2], got[3], np.concatenate([got[4][:1], 2 * got[4][1:]]), got[0])
        return k.memo[at]

    def verify(k, ctx, msg, sig):
        from cryptography.exceptions import InvalidSignature
        from cryptography.hazmat.primitives.asymmetric import mldsa
        try:
            return getattr(mldsa, f"MLDSA{k.S.name}PublicKey").from_public_bytes(k.pk).verify(sig, msg, ctx) is None
        except (InvalidSignature, ValueError):
            return False


def ending(f):
    """A refusal ends the run of key generation."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None and not s.corrupt:
            s.kg = None
        return out
    return run


class Holder(Party):
    def __init__(s, W, j, corrupt):
        super().__init__(W.net, j, corrupt)
        s.W, s.j, s.disk, s.lie, s.pro = W, j, None, {}, None
        s.seeds, s.pair = {U: k for U, k in W.seeds.items() if j not in U}, {l: W.pair[min(j, l), max(j, l)] for l in W.all if l != j}
        s.forget()

    def forget(s): s.salt_, s.runs, s.items, s.lists, s.ok, s.kg = None, {}, {}, {}, [], None

    def must(s, holds):
        """A test of the base."""
        if not holds and not s.corrupt:
            raise Refused("base")

    def use(s, pro): s.pro, s.C = pro, Row(pro, s.net); s.at = Seeds(s.seeds, s.j, s.C)

    def tests(s, p):
        col, two = COLS[p["col"]], p["form"] == 2
        s.must((p["set"], p["sizes"]) in PAIRS and 2 * p["T"] - p["N"] > p["f"] and p["f"] < min(p["T1"], p["T2"]) and (not two or all(p["last"] % x for x in range(2, 15)) and p["last"] <= 211) and (not p["robust"] or not two and p["T2"] == p["T"]))
        s.need(version=p["version"] == 2, column_of_the_set=col[0][0] == p["set"], form_of_the_column=p["form"] in col[1], triple=(p["form"], p["G"], p["k0"]) in ((3, 128, 4), (2, 16, 1), (2, 32, 1)),
               least_prime=not two or p["last"] >= 101, masses=p["masses"] == "row", cut=p["cut"] == "own", coin_of_the_row=p["coin"] == "row", layout=disjoint(p))
        s.must(not p["options"])

    @step("pro")
    def enrol(s, pro):
        """Takes the profile from its caller."""
        s.tests(pro)
        s.use(pro)
        return True

    def pad(s, among, label, count=0, m=0):
        out = 0
        for l in set(among) - {s.j}:
            key = flow(32, "layer", s.pair[l], s.disk["kid"] if s.disk else 0, label, min(l, s.j), max(l, s.j))
            if m:
                out = (out + (1 if s.j < l else -1) * (np.frombuffer(flow(8 * count, key), np.uint64) % np.uint64(m)).astype(np.int64)) % m
            else:
                out ^= int.from_bytes(flow(s.C.l // 8 if forms(s.net, "whole pads") else 32, key), "little") & 2 ** s.C.l - 1
        return out

    # key generation on five values
    def named(s): return s.disk["kid"] if s.disk else H("profile", canon(s.pro))

    @ending
    @step("salts")
    def begin(s, salts):
        """The name of a run hashes the profile and the salts of all holders."""
        s.must(s.salt_ and not s.disk and tuple(salts) == s.C.all)
        s.need(own_salt=salts.get(s.j) == s.salt_)
        s.kg, s.salt_ = dict(rid=flow(s.C.D, "name", s.named(), canon(salts)), round=-1, want=[]), None
        return s.kg["rid"]

    @ending
    @step("rid", "round", "reply")
    def keygen(s, rid, round, reply):
        """Round 0 starts. Each answer holds the terms of the next places, from the wide panel."""
        C, spare, wide = s.C, 4, s.C.all[:3]
        count, src = sum(C.size), lambda name, c: s.at.form(lambda k: (np.frombuffer(flow(8 * c, k, rid, name), np.uint64) % np.uint64(P)).astype(np.int64), P)
        g = s.kg
        s.must(g and g["rid"] == rid and round == g["round"] + 1 < 6 and len(reply) == len(g["want"]) and all(array(x, (n,), P) for x, n in zip(reply, g["want"])))
        reply = [x.astype(object) for x in reply]
        if round == 0:
            g["a"], g["m"] = src("a", count + spare), [src(("m", i), count + spare) for i in range(3)]
            out = [g["a"] * g["a"] - g["m"][0]]
        elif round == 1:
            g["a2"] = (g["m"][0] + reply[0]) % P
            out = [g["a2"] * g["a"] - g["m"][1], g["a2"] * g["a2"] - g["m"][2]]
        elif round == 2:
            g["a3"], g["a4"] = (g["m"][1] + reply[0]) % P, (g["m"][2] + reply[1]) % P
            out = [g["a2"] * g["a3"]]
        elif round == 3:
            y = ints(reply[0])
            live = [i for i in range(count + spare) if y[i] or not s.keeps("zero")]
            s.must(len(live) >= count)
            live = [i if y[i] or not s.keeps("zero") else None for i in range(count)]
            rest = iter(i for i in range(count, count + spare) if y[i])
            live = [next(rest) if i is None else i for i in live]
            s.need(fifth_power=lambda: all(pow(power(y[i]), 5, P) == y[i] for i in live))
            c1 = np.array([inverse(power(y[i])) for i in live], object)
            c2 = c1 * c1 % P
            g["s"] = (LAM1 * (g["a"][live] * c1 - g["a4"][live] * (c2 * c2 % P)) + LAM2 * (g["a2"][live] * c2 - g["a3"][live] * (c2 * c1 % P))) % P
            have = count if forms(s.net, "count of masks") else min(count, 2816)
            g["r"] = lambda m, one=0: s.at.form(lambda k: np.concatenate([s.at.piece(k, (rid, "move"), 0, 0, have, 0) & 2 ** 26 - 1, np.zeros(count - have, np.int64)]), m, one)
            out = [g["s"] + g["r"](P)]
        elif round == 4:
            e = np.array([x - P if x >= P - (2 if s.keeps("range of the move") else 4) else x for x in ints(reply[0])], np.int64)
            one, n1 = np.array([1, 0, 0]), C.size[0]
            g.update(zero=(e - g["r"](Q)) % Q, lanes=[((e - g["r"](Q, at)) % Q)[:n1] for at in C.lanes], ring=[(e[:, None] * one - g["r"](C.R, at)) % 2 ** C.n for at in C.slots], mg=src("gamma", 128))
            out = [star_p(np.concatenate([g["s"][:n1] * C.weights[0], g["s"][n1:] * C.weights[1]]) % P, g["s"])[:128] - g["mg"]]
        else:
            g["gam"], out = (g["mg"] + reply[0]) % P, []
        g.update(round=round, want=[len(x) for x in out])
        out = [lag(s.j, wide, P) * x % P for x in out] if s.j in wide else []
        s.W.true.setdefault((rid, round), {})[s.j] = out
        s.W.seen[s.j, rid, round] = reply
        return [((x + s.pad(wide, (rid, round, i), len(x), P)) % P).astype(np.int64) for i, x in enumerate(out)]

    def store(s, kid, pub, lanes, ring, gam):
        s.disk = dict(kid=kid, pro=s.pro, pub=pub, lanes=lanes, ring=ring, gam=gam)
        s.forget()

    @step("salt", "rho", "t", "pro", "lanes", "ring", "gam")
    def dealt(s, salt, rho, t, pro, lanes, ring, gam):
        s.must(pro == s.pro)
        s.store(H("dealt", salt, canon(pro), rho, t), s.W.public(rho, t), lanes, ring, gam)
        return s.disk["kid"]

    @step("pro?")
    def load(s, pro=None):
        """A start. All items are spent, and the profile is that of the store."""
        pro = s.disk["pro"] if pro is None or forms(s.net, "stored profile") else pro
        s.forget()
        s.pro = None
        s.tests(pro)
        s.use(pro)
        return True

    # a batch
    @step("kid")
    def salt(s, kid):
        """Before a key stands, the digest of the profile stands for kid."""
        s.must(s.pro and kid == s.named())
        s.salt_ = s.fresh(s.C.D)
        return s.salt_

    @step("counts", "turn", "salts")
    def join(s, counts, turn, salts):
        s.must(s.salt_ and salts.get(s.j) == s.salt_ and tuple(salts) == s.C.all and row_of(counts, 3, 65) and under(turn, s.C.N if s.C.form == 2 else 1) and (s.C.form == 3 or not counts[1]))
        rid, s.salt_ = flow(s.C.D, "name", s.disk["kid"], counts, turn, canon(salts)), None
        s.runs[rid] = dict(counts=counts, turn=turn, got=s.W.outputs(rid, counts, s.C)[s.j])
        return rid

    def wire(s, bits, one=1):
        """The point of 2x from the points of its lifted bits."""
        out = []
        for a, w in zip(bits, s.C.w):
            out.append(sum(a[:, i] << i + 1 for i in range(w)) - (a[:, w] << w + 1) + np.array([one, 0, 0]))
        return np.concatenate(out) % 2 ** s.C.n

    @step("rid")
    def open_u(s, rid):
        """Terms for e_u, slot by slot and lane by lane, with fill, and in two rounds for e_Gamma."""
        s.must(rid in s.runs and "X" not in s.runs[rid])
        run, C, out, k = s.runs[rid], s.C, {}, len(s.C.slots)
        n, wide, n1 = C.n, C.all[:3], C.size[0]
        run["X"] = {a: s.wire(run["got"]["attempt", a]) for a in range(run["counts"][0])}
        for a in range(-(-run["counts"][0] // k) * k if s.j in wide else 0):
            at, key = C.slots[a % k], s.disk["ring"][a % k]
            if a in run["X"]:
                x = run["X"][a] - np.array([0 if forms(s.net, "constant in u") else 1, 0, 0])
                x = x * np.repeat([1, 1 if forms(s.net, "no factor 2") else 2], C.size)[:, None] % 2 ** n
                v = gstar(x, key, n) - s.at.form(lambda k_: s.at.piece(k_, (rid, "attempt", a), "r", 0, 256, 0), C.R, at)
            else:
                v = gstar(np.tile([0 if forms(s.net, "fill") else 1, 0, 0], (sum(C.size), 1)), key, n)
            out["u", a] = gmul(v % 2 ** n, lag(s.j, wide, C.R, at), n)[:, 0], 2 ** n
            if a in run["X"] and C.form == 2:
                out["g", a] = lag(s.j, wide, P) * (s.disk["gam"] - s.at.vec((rid, "attempt", a), "gamma", 128, P)) % P, P
        s.W.true.setdefault((rid, "u"), {})[s.j] = out
        return {x: ((v + s.pad(wide, (rid, x), len(v), m)) % m).astype(np.int64) for x, (v, m) in out.items()}

    @step("rid", "reply")
    def take_u(s, rid, reply):
        run = s.runs.get(rid)
        s.must(run and "X" in run and "eu" not in run and all(array(v, (256,), 2 ** s.C.n) if x[0] == "u" else array(v, (128,), P) for x, v in reply.items()))
        run["eu"] = reply
        return True

    def passed(s, rid):
        run, g = s.runs.pop(rid), flow(s.C.D, "last", rid)
        for (kind, a), v in run["got"].items():
            it = dict(lab=(rid, kind, a), state="free", turn=run["turn"])
            if kind == "attempt":
                it.update(state="held", X=run["X"][a], bits=v, eu=run["eu"]["u", a], eg=run["eu"].get(("g", a)), **run["got"].get(("kit", a), {}) if s.C.form == 2 else {})
            if kind != "kit" or s.C.form == 3:
                s.items[g, kind, a] = dict(it, **(v if kind == "kit" else {}))

    def panels(s, a):
        """(part, places, panel) for an attempt."""
        C = s.C
        if C.robust:
            two = [(a + i) % C.N + 1 for i in range(C.T2)]
            return [(0, slice(0, C.size[0]), tuple(sorted(two[:C.T1]))), (1, slice(0, C.size[1]), tuple(sorted(two)))]
        return [(p, slice(n * k // C.N, n * (k + 1) // C.N), C.arc_of(a + k, t)) for p, n, t in zip((0, 1), C.size, (C.T1, C.T2)) for k in range(C.N)]

    def centres(s, it, a, j, X): return {(p, at.start): gmul(X[s.C.size[0] * p:][at] * s.C.k[p] % 2 ** s.C.n, lag(j, P_, s.C.R, s.C.slots[a % len(s.C.slots)]), s.C.n)[:, 0] % 2 ** s.C.rings[p] for p, at, P_ in s.panels(a) if j in P_}

    @step("attempt")
    def commit(s, attempt):
        it, C = s.items.get(attempt), s.C
        s.must(it and it["state"] == "held" and not C.robust)
        it["state"], a = "committed", attempt[2]
        seed = H("noise", s.fresh(48), attempt, s.j)
        out = form_commit(C, s.disk["pub"], s.panels(a), s.j, s.centres(it, a, s.j, it.pop("X")), s.at.vec(it["lab"], "mu", C.size[0], Q), seed, lambda P_, lab, n: s.pad(P_, ("commit", attempt, lab), n, Q))
        return dict(out, **(s.garble(it, attempt, seed) if C.form == 2 else {}))

    def garblers(s, it, a, c=None): return s.C.arc_of(it["turn"] + a[2] * (s.C.f + 1), c or s.C.f + 1)
    def sigma(s, lab, g, b): return (lambda v: v.elt(lab, "sigma", g, (g,)) ^ (v.elt(lab, "delta", g, (g,)) if b else 0))(s.at.values())
    def kit_of(s, it): return it["lab"][0], "kit", it["lab"][2]
    def rho(s, it, a, g, l, b): return s.sigma(s.kit_of(it), g, b) if g == l else flow(s.C.b, "part", s.pair[g if l == s.j else l], s.disk["kid"], a, g, l, b)
    def labels(s, it, a, g, src): return [src.vec(lab, f, s.C.count(31), s.C.m0, i, 0, (g,)) for lab, f, i in ((it["lab"], "K", s.garblers(it, a).index(g)), ((it["lab"][0], "batch"), "D", g))]

    def keys_of(s, x):
        it = s.items[x]
        return tuple(s.sigma(it["lab"], s.j, b) if s.C.form == 3 else flow(64, "key", x, s.j, b, [s.rho(it, x, g, s.j, b) for g in s.garblers(it, x)]) for b in (0, 1))

    def garble(s, it, a, seed):
        C, out, mine = s.C, {}, None
        Gs, P_, kit = s.garblers(it, a), s.garblers(it, a, 2 * C.f + 1), s.kit_of(it)
        if s.j in Gs:
            rng, n = np.random.default_rng(list(H("garble", seed))), C.count(C.last)
            beta, inc, mine, (K, D) = [rng.integers(0, C.last, n) for _ in C.primes], rng.integers(0, C.last, n), [rng.bytes(C.b) for _ in range(C.G)], s.labels(it, a, s.j, s.at.values())
            out["first"] = [[(beta[t] + C.share(t, x) * inc + cover(C, a, s.j, t, x, ((K + x * D) % p)[:C.count(p)])) % C.last for x in range(p)] for t, p in enumerate(C.primes)]
            out["last"] = [xor(mine[C.arc(d)], flow(C.b, "end", a, s.j, d, ints((sum(beta) + d * inc) % C.last))) for d in range(C.last)]
            out["bundles"] = [{l: xor(s.rho(it, a, s.j, l, b), flow(C.b, "bundle", a, s.j, l, b, s.rho(it, a, s.j, s.j, b))) for l in C.all if l != s.j} for b in (0, 1)]
        if s.j in P_:
            L, out["rows"] = lag(s.j, P_, C.K), {}
            for g in Gs:
                x, y = kmul(L, s.at.elt(kit, "sigma", g, (g,)), C.l), kmul(L, s.at.elt(kit, "delta", g, (g,)), C.l)
                for i in range(C.G):
                    out["rows"][i, g] = x ^ kmul(it["verdict"][i], y, C.l) ^ s.pad(P_, ("row", a, i, g)) ^ (row_cover(s.net, C, a, s.j, i, g, mine[i]) if mine else 0)
        return out

    @step("attempt", "w")
    def take(s, attempt, w):
        it = s.items.get(attempt)
        s.must(it and it["state"] == "committed" and array(w, (s.C.size[1],), 2 ** 14))
        s.need(range_of_w=w.max() < s.C.mw)
        it.update(w=w, d=flow(s.C.D, "attempt", attempt, w), state="free")
        return True


def cover(C, a, g, t, x, label): return np.frombuffer(flow(2 * C.count(C.last), "first", a, g, t, x, ints(label)), np.uint16).astype(np.int64) % C.last
def row_cover(net, C, a, h, i, g, key): return int.from_bytes(flow(C.l // 8 if forms(net, "whole covers") else 32, "cover", a, h, i, g, key), "little") & 2 ** C.l - 1


def form_commit(C, pub, panels, j, centres, mu, seed, pad):
    """The terms of Commit from centres, points of mu, the seed of the noise and pads."""
    rng, out, wires = np.random.default_rng(list(seed)), [np.full(n, -1) for n in C.size], (-mu, pub.mul(mu))
    for p, at, P_ in panels:
        if j in P_:
            a = centres[p, at.start]
            d = (np.rint(Q * a / 2 ** C.rings[p] + rng.normal(0, C.V[p] ** .5, len(a))).astype(np.int64) + lag(j, P_, Q) * wires[p][at] + pad(P_, (p, at.start), len(a))) % Q
            out[p][at] = d if p == 0 else (d << C.r) // Q
    return dict(x1=out[0], x2=out[1])
