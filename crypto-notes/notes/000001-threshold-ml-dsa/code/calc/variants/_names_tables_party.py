"""Holders and signers of robust Frazil. Gates, checks of batches and the values e_u are ideal: an output is a mask from the seeds plus a public value."""
from _names_tables import *

tag = lambda d, i, j, kind, key: H("tag", d, i, j, kind, key)[:16]


class Land(Store):
    def __init__(W, N, f, corrupt, seed, key, drop=()):
        W.rng, W.N, W.f, W.T, W.drop, W.j, W.all, W.K = np.random.default_rng(seed), N, f, 2 * f + 1, set(drop), None, tuple(range(1, N + 1)), key
        W.C, W.kid, W.signed, W.pub, W.prep, W.truth, W.picks, W.none = Consts(3, f, f + 2, 2 * f + 1, comb(N, f)), H("kid", seed), set(), {}, {}, {}, {}, 0
        W.seeds = {U: W.rng.bytes(32) for U in combinations(W.all, f)}
        W.lanes = tuple(range(N + 1, N + 2 + f))
        deal = lambda v, at, m: (lambda r: {j: (v + sum(x * pow(j - at, i + 1, m) for i, x in enumerate(r))) % m for j in W.all})([W.rng.integers(0, m, len(v)).astype(v.dtype) for _ in range(f)])
        lanes, gam = [deal(key.s[:1280] % Q, at, Q) for at in W.lanes], deal((W.C.g * key.gam % PP).astype(object), 0, PP)
        W.p = {j: Signer(W, j, j in corrupt, [x[j] for x in lanes], gam[j]) for j in W.all}

    def batch(W, P, rid, attempts, kits, coins):
        """The outputs of a batch that all of P have passed."""
        C, names = W.C, [(rid, kind, i) for kind, n in (("attempt", attempts), ("kit", kits), ("coin", coins)) for i in range(n)]
        W.prep[rid] = P
        for a in names:
            pub = W.pub[a] = {}
            if a[1] == "attempt":
                x = W.truth[a] = C.nonce(W.rng)
                pub.update(x1=(x[:1280] - W.src(("xm", a, "x1"), 1280, 2 ** 17)) % 2 ** 17, x2=(x[1280:] - W.src(("xm", a, "x2"), 1536, 2 ** 16)) % 2 ** 16,
                           eu=(W.K.u(x) - W.src(("r", a), 256, 2 ** 17)) % 2 ** 17)
            if a[1] == "kit":
                o, (lo, hi) = int(W.rng.integers(2 ** RING)), C.coin(W.rng)
                pub["eo"] = (o - lo - int(W.src(("mask", a), 1, PP, to=2 ** RING, mod=2 ** RING)[0])) % 2 ** RING
                W.truth[a] = C.bits_of(o, hi)
            for j in P:
                W.p[j].items[a] = dict(state="new" if a[1] == "attempt" else "free")
        return names

    def eb(W, k, cell): return W.truth[k][cell] ^ W.known(RK, ("bm", k, cell), ())      # the public part of a verdict bit
    def panel(W, a, size): return tuple(sorted(W.prep[a[0]][(a[2] + i) % len(W.prep[a[0]])] for i in range(size)))
    def members(W, a): return W.panel(a, W.C.T2)

    def pick(W, mu, w, seed):
        key = (mu, w.tobytes(), seed)
        if key not in W.picks:
            W.picks[key] = None if seed[0] < W.none else W.K.pick(mu, w, seed)
        return W.picks[key]

    def view(W, S_, mu, coin, pos, ws):
        d = H("list", W.kid, S_, mu, coin, [(H(a, w.tolist()), k) for (a, k), w in zip(pos, ws)])
        return dict(S=S_, f=W.f, mu=mu, coin=coin, pos=pos, ws=ws, d1=d, d=d, kappa=None, steps=[], at=0, last=[], first=True, pick={}, cw={}, const={}, cell={}, eb={})

    def advance(W, V, reply, count):
        """The public part of a step. False at a pick that is none."""
        d, new, now = H(V["d"], reply, count), list(range(V["at"], V["at"] + count)), V["last"]
        V["kappa"] = V["kappa"] or reply
        for i in new:
            x = V["pick"][i] = W.pick(V["mu"], V["ws"][i], H(V["kappa"], V["d1"], i))
            if x is None:
                return False
            (a, k), near = V["pos"][i], lambda v: scaled(v, 2 ** 17, PP, 2 ** 16 + 0 * v)
            V["cw"][i] = (tuple(int(y) for y in x[3]), tuple(int(y) for y in x[4]))
            V["const"][i] = (sum(c * int(y) for c, y in zip(V["cw"][i][0], near(W.pub[a]["eu"]))) + (PP * W.pub[k]["eo"] + 2 ** (RING - 1) >> RING)) % PP
        for i, D in zip(now, reply if now else ()):
            V["cell"][i] = W.C.first(D)
            V["eb"][i] = W.eb(V["pos"][i][1], V["cell"][i])
        V["steps"].append(dict(d=d, reply=reply, new=new, now=now, first=bool(now) and V["first"]))
        V.update(d=d, at=V["at"] + count, last=new, first=V["first"] and not now)
        return True

    def form(W, a, j, centres, mu, eta, pads):
        """The message of Commit, from centres, points of mu, the noise key and the pads."""
        C, rng, out = W.C, np.random.default_rng(int.from_bytes(H("seed", eta, a, j)[:16], "little")), {}
        for part, n, V, size, wire in (("x1", 17, C.V1, C.T1, -mu), ("x2", 16, C.V2, C.T2, W.K.A.times(mu))):
            P_ = W.panel(a, size)
            if j in P_:
                y = np.rint(Q * centres[part] / 2 ** n + rng.normal(0, V ** .5, len(wire))).astype(np.int64)
                d = (y + lagrange(j, P_, Q) * wire + sum((1 if j < l else -1) * pads[l][part] for l in P_ if l != j)) % Q
                out[part], out["low " + part] = d if part == "x1" else (d << C.r) // Q, d
        return out

    def pads(W, a, j, l, key): return {part: res(H(key), ("commit", W.kid, a, part, min(j, l), max(j, l)), n, Q) for part, n in (("x1", 1280), ("x2", 1536))}
    def leaf(W, a, j, salt, m): return H("leaf", a, j, salt, [m[x].tobytes() for x in ("x1", "x2") if x in m])


class Signer(Store):
    def __init__(s, W, j, corrupt, lanes, gam):
        s.W, s.j, s.corrupt, s.lanes, s.gam, s.items, s.lists, s.held, s.approved, s.memo, s.lie, s.tally, s.told = W, j, corrupt, lanes, gam, {}, {}, {}, set(), {}, {}, {}, set()
        s.seeds = {U: k for U, k in W.seeds.items() if j not in U}
        s.pair = {l: H("layer", s.known(RK, ("key", min(j, l), max(j, l)), (l,))) for l in W.all if l != j}
        s.rng = np.random.default_rng(W.rng.integers(2 ** 62))

    def keeps(s, rule): return not s.corrupt and rule not in s.W.drop

    def lies(s, kind):
        """True if a lie of this kind is due now."""
        if s.lie.get(kind, 0) > 0:
            s.lie[kind] -= 1
            return True

    def sign(s, *x): s.W.signed.add(H(s.j, *x))

    def tell(s, kind, R, wire, v):
        """Keeps the row of a value that is sent. Outside a dispute only such a row gets an account."""
        s.told.add(H(kind, R.name, wire[0], R.sub(wire[1], v)))
        return v

    def xpoint(s, a, part):
        n, count = (17, 1280) if part == "x1" else (16, 1536)
        v = s.gsrc(("xm", a, part), count, n)
        v[:, 0] = (v[:, 0] + s.W.pub[a][part]) % 2 ** n
        return v

    def material(s, a):
        W, C = s.W, s.W.C
        cen = {part: gmul(s.xpoint(a, part) * k % 2 ** n, np.array(gwt(tuple(u for u in W.panel(a, size) if u != s.j), 0, s.j, n)), n)[:, 0]
               for part, n, k, size in (("x1", 17, C.k1, C.T1), ("x2", 16, C.k2, C.T2)) if s.j in W.panel(a, size)}
        keys = {l: s.known(RK, ("termkey", a, min(l, s.j), max(l, s.j)), (l,)) for l in W.members(a) if l != s.j}
        return dict(cen=cen, mu=s.src(("mu", a), 1280, Q), eta=s.known(RK, ("noise", a, s.j), ()), keys=keys, pads={l: W.pads(a, s.j, l, k) for l, k in keys.items()})

    def root(s, names):
        W, leaves = s.W, []
        if s.keeps("commit once") and any(s.items[a]["state"] != "new" or "msg" in s.items[a] for a in names):
            return None
        for a in names:
            it = s.items[a]
            if s.j in W.members(a):
                it.update(s.material(a), salt=s.rng.bytes(32))
                mate = s.lie.get("mate")
                if mate in W.members(a):      # two cheaters pick their common pad so that the term of the first lies at the edge of a cell
                    lo = min(s.j, mate)
                    m = W.p[lo].material(a)
                    d = W.form(a, lo, m["cen"], m["mu"], m["eta"], m["pads"])["low x2"]
                    edge = -(-((d << W.C.r) // Q) * Q >> W.C.r)
                    it["pads"][mate] = dict(it["pads"][mate], x2=(it["pads"][mate]["x2"] + edge - d) % Q)
                s.dirty(a, it)
                leaves.append(W.leaf(a, s.j, it["salt"], it["msg"]))
        return None if s.lies("silent root") else H("root", s.j, leaves, "false" if s.lies("root") else "")

    def dirty(s, a, it):
        W, cen, eta = s.W, dict(it["cen"]), it["eta"]
        if s.lies("noise key"):
            eta = it["used eta"] = eta ^ 1
        if s.lies("centre"):
            part = sorted(cen)[-1]
            cen[part] = it["used cen"] = (cen[part] + 2 ** 15) % 2 ** 16
        it["msg"] = m = W.form(a, s.j, cen, it["mu"], eta, it["pads"])
        if s.lies("noise"):
            part = "x1" if "x1" in m else "x2"
            m[part] = m[part].copy()
            m[part][:3] = (m[part][:3] + (900000 if part == "x1" else 400)) % (Q if part == "x1" else 2 ** W.C.r)
            it["dirty"] = True
        if s.lies("cells"):
            m["x2"], it["dirty"] = (m["x2"] + 200) % 2 ** W.C.r, True

    def tally_commit(s, rid, K):
        P, g = s.W.prep[rid], tally_digest(s.W, rid, K)
        if rid in s.tally and s.keeps("one tally"):
            return None
        if s.keeps("own batch") and not (s.j in P and len(set(K)) == len(K) and all(a in s.items and a[:2] == (rid, "attempt") for a in K)):
            return None
        m = kmul(lagrange(s.j, P, 0), s.point(("word", ("word", rid, g), P, s.j))) ^ (1 if s.lies("tally") else 0)
        s.tally[rid] = t = dict(g=g, K=K, m=m, salt=s.rng.bytes(32), passed=False)
        return None if s.lies("silent tally") else H("commit", rid, g, s.j, m, t["salt"])

    def reveal(s, rid, root):
        t = s.tally.get(rid)
        if t is None or "root" in t and s.keeps("one root"):
            return None
        t["root"] = root
        return s.tell("tally", RK, word_wire(rid, t["g"], s.W.prep[rid], s.j), t["m"]), t["salt"]

    def verdict(s, rid, entries):
        t = s.tally.get(rid, {})
        if "root" not in t or "listed" in t and s.keeps("one root"):
            return False
        t["listed"] = True
        t["passed"] = entries.get(s.j) == (t["m"], t["salt"]) and passes(s.W.prep[rid], rid, t["g"], t["root"], entries)
        return t["passed"]

    def after(s, rid, names):
        """Commit outside the audit set and (A1) inside it, on a pass."""
        t, out, due = s.tally.get(rid, {}), {}, ("new",)
        if not t.get("passed") or s.lies("silent commit"):
            return None
        if "K first" in s.W.drop:      # Commit has left, and (A1) is due on attempts of K that are not listed or spent
            names, due = [a for a in names if a in t["K"]], ("sent", "free")
        if s.keeps("own batch") and any(a[:2] != (rid, "attempt") for a in names) or s.keeps("commit once") and (len(set(names)) < len(names) or any(s.items[a]["state"] not in due for a in names)):
            return None
        for a in names:
            it, audit = s.items[a], a in t["K"]
            it["state"] = "audit" if audit else "sent"
            if "msg" in it:
                out[a] = s.opening(a) if audit else (it["salt"], {x: it["msg"][x] for x in ("x1", "x2") if x in it["msg"]})
                if not audit and s.lies("late noise"):
                    out[a][1]["x2"] = (out[a][1]["x2"] + 200) % 2 ** s.W.C.r
                if not audit and s.lies("other commit"):
                    out[a][1]["x2"] = (out[a][1]["x2"] + 1) % 2 ** s.W.C.r
        return out

    def early(s, names):
        """Commit on all attempts before K is named. A party refuses this while K comes first."""
        if s.keeps("K first") or any(s.items[a]["state"] != "new" for a in names):
            return None
        for a in names:
            s.items[a]["state"] = "sent"
        return {a: (it["salt"], {x: it["msg"][x] for x in ("x1", "x2") if x in it["msg"]}) for a in names for it in [s.items[a]] if "msg" in it}

    def opening(s, a):
        it = s.items[a]
        out = dict(salt=it["salt"], eta=it.get("used eta", it["eta"]), keys=dict(it["keys"]), cen=dict(it["cen"]), mu=it["mu"].copy(), pads=it["pads"])
        if "r" in s.W.drop:
            out["r"] = s.gsrc(("r", a), 256, 17)
        if "used cen" in it:
            out["cen"][sorted(out["cen"])[-1]] = it["used cen"]
        if s.lies("term key"):
            out["keys"][min(out["keys"])] ^= 1
        if s.lies("mu point"):
            out["mu"][5] = (out["mu"][5] + 1) % Q
        return out

    def sums(s, a, seed):
        """(A2)."""
        W = s.W
        if s.items[a]["state"] != "audit" and not s.corrupt or s.items[a].get("summed") and s.keeps("sums once"):
            return None
        s.items[a]["summed"] = True
        out = {part: weights(seed, 64, n, 2 ** b) @ s.xpoint(a, part) % 2 ** b for part, n, b in (("x1", 1280, 17), ("x2", 1536, 16))}
        out["mu"] = [s.point(("musum", a, seed, t)) for t in range(3)]
        out["keys"] = s.value(RK, (key_sum(W, a, seed), 0))
        if s.lies("x sum"):
            out["x2"][7, 1] ^= 1
        if s.lies("mu sum"):
            out["mu"][1] = (out["mu"][1] + 1) % Q
        if s.lies("key sum"):
            out["keys"] ^= 1
        for part, n, b in (("x1", 1280, 17), ("x2", 1536, 16)):
            for t, wire in enumerate(x_wires(W, a, part, b, n, seed)):
                s.tell("point", RG[b], wire, tuple(int(x) for x in out[part][t]))
        for t in range(3):
            s.tell("point", RQ, ([(1, ("musum", a, seed, t))], 0), out["mu"][t])
        s.tell("point", RK, (key_sum(W, a, seed), 0), out["keys"])
        return out

    def single(s, a, label, excl):
        """The point of one key of an audited attempt, after (A2)."""
        if s.keeps("single keys") and not (s.items[a]["state"] == "audit" and s.items[a].get("summed") and (label, excl) in key_list(s.W, a)):
            return None
        d = ("w", "K", label, excl, 0)
        return s.tell("point", RK, ([(1, d)], 0), s.point(d))

    def take(s, a, w):
        if s.items[a]["state"] == "sent" and (commitment(w) or not s.keeps("form of w")):
            s.items[a] = dict({} if s.keeps("K first") else s.items[a], state="free", w=w)      # if K may come later, a free attempt keeps what an audit reads

    def start(s, S_, msg, coin, pos):
        W, names = s.W, [coin] + [x for p in pos for x in p]
        if s.keeps("kinds") and not (0 < len(pos) <= 16 and coin[1:2] == ("coin",) and all([x[1:2] for x in p] == [("attempt",), ("kit",)] for p in pos)):
            return s.close(coin)
        if not s.corrupt and not (len(set(S_)) == W.T == len(S_) and s.j in S_ and msg in s.approved and len(set(names)) == len(names) and list(S_) == sorted(S_)
                                  and all(s.items.get(x, {}).get("state") == "free" and set(S_) <= set(W.prep[x[0]]) for x in names)):
            return s.close(coin)
        for x in names:
            s.items[x]["state"] = "listed"
        s.items[coin]["state"] = "spent"
        s.lists[coin] = L = W.view(S_, message_representative(W.K.pk, msg), coin, pos, [s.items[a]["w"] for a, _ in pos])
        L.update(ch=H("chain", L["d1"], s.j, s.own(("xi", coin, s.j))), sent={}, under={}, k1={})
        return None if s.lies("silent list") else s.send(L, lambda n: n[0] == "coin", "coin")

    def send(s, L, want, lie, h=99):
        out, hit = {}, s.lies(lie)
        for name, R, label, index, X, Y, lin, const in places(L, h):
            if want(name) and name not in L["sent"]:
                v = R.add(R.sum(R.mul(s.value(R, x), s.value(R, y)) for x, y in zip(X, Y)), s.value(R, (lin, const)))
                v = R.mul(lagrange(s.j, L["S"], R.m), v)
                for l in L["S"]:
                    if l != s.j:
                        p = pad_of(s.pair[l], R, label, index, s.j, l)
                        v = R.add(v, p if s.j < l else R.neg(p))
                if hit:
                    v, hit = R.add(v, int(s.rng.integers(1, 2 ** 40))), False
                out[name] = L["sent"][name] = v
        return out

    def formed(s, L, reply, count):
        """Whether a request after List has its one form, names the next positions and leaves something to send."""
        under = lambda x, m: type(x) is int and 0 <= x < m
        n, m = (2, 2 ** 256) if L["kappa"] is None else (len(L["last"]), PP)
        ok = type(reply) is list and len(reply) == n and all(under(x, m) for x in reply) or not s.keeps("form of a reply")
        return ok and type(count) is int and count <= len(L["pos"]) - L["at"] and (count >= 0 or not s.keeps("negative count")) and (count != 0 or L["last"] != [])

    def step(s, coin, reply, count):
        W, L = s.W, s.lists.get(coin)
        if L is not None and not s.corrupt and not s.formed(L, reply, count):
            return s.close(coin)
        if L is None or L["at"] + count > len(L["pos"]):
            return None
        if not W.advance(L, reply, count):
            s.close(coin)
            return "none"
        if s.lies("silent step"):
            return None
        st, out = L["steps"][-1], dict(body={}, tags={})
        out["clear"] = {**s.send(L, lambda n: n[0] == "xi", "xi"), **s.send(L, lambda n: n[0] == "xp", "xp"), **s.send(L, lambda n: n[0] == "mask", "mask")}
        if st["now"]:
            if s.j in L["S"][:W.f + 1]:
                L["ch"] = H(L["ch"], [int(x) for x in s.own(("xp", L["pos"][st["now"][0]][1], s.j), 6, PP)])
            out["tags"]["ch"] = tag(L["d"], st["now"][0], s.j, "ch", L["ch"] if not s.lies("chain tag") else 0)
        for i in st["now"]:
            a, k = L["pos"][i]
            terms, n = s.send(L, lambda x: x[:2] == ("seed", i), "seed"), len(W.lanes)
            pts = s.resp(a, L["cw"][i][0])
            z = np.zeros(-(-1280 // n) * n, np.int64)
            for t, at in enumerate(W.lanes):
                z[t:1280:n] = pts[t::n] * lagrange(at, W.lanes, Q, s.j) % Q
            z = z.reshape(-1, n).sum(1) % Q
            if s.lies("response"):
                z[3] = (z[3] + 12345) % Q
            k0 = s.own(("sigma", k, s.j))
            k1 = L["k1"][i] = k0 ^ s.own(("delta", k, s.j))
            L.setdefault("z", {})[i] = z
            data = ser([terms["seed", i, l] for l in L["S"]]) + xor(ser([z]), flow(8 * len(z), "lock", L["d"], i, s.j, k1))
            out["body"][i] = xor(data, flow(len(data), "body", L["d"], i, L["ch"])) if not s.lies("garbage") else s.rng.bytes(len(data))
            swap = s.lies("seed tags")
            out["tags"][i] = [tag(L["d"], i, s.j, "k0", k0 if not swap else 1), tag(L["d"], i, s.j, "k1", k1 if not swap else 2)]
            L["under"][i], L["ch"] = L["ch"], H(L["ch"], k0)
        for i in st["new"]:
            s.items[L["pos"][i][1]]["state"] = "masked"
        return out

    def close(s, coin, keep=()):
        L = s.lists.pop(coin, None)
        if L:
            for x in (x for p in L["pos"] for x in p if x not in keep):
                s.items[x] = dict(s.items[x] if s.corrupt else {}, state="spent")
            s.held[coin] = L

    def reclaim(s, coin, i, key):
        L = s.lists.get(coin) or (None if s.keeps("held") else s.held.get(coin))
        if L is None or L["k1"].get(i) != key or i not in L["k1"] and s.keeps("shown body"):
            s.close(coin)
            return False
        keep = [x for a, k in L["pos"][i + 1:] for x in (a, k) if x == a and s.items[x]["state"] != "spent" or s.items[x]["state"] == "listed"]
        for x in keep:
            s.items[x]["state"] = "free"
        s.close(coin, keep)
        return True

    def dispute(s, coin, h, dl, shown, sent=None):
        """(D1) and (D2). A cheater may prove on the elements as the coordinator reads them."""
        W = s.W
        s.close(coin)
        L = s.held.get(coin)
        if L is None or s.lies("silent dispute"):
            return None
        if h and s.keeps("showing") and (L["under"].get(h - 1) != shown or h - 1 not in L["under"] and s.keeps("sent height")):
            return None
        if L.get("psi") and s.keeps("once"):
            return None
        pl = places(L, h)
        tg, stag = tags_of(W, L["d"], h, dl)
        psi = {}
        for R in (RK, RP):
            for l in L["S"]:
                if l != s.j:
                    r = s.known(R, ("sketch", R.name, stag, min(s.j, l), max(s.j, l)), (l,))
                    psi[R.name, l] = R.sub(sketch(s.pair[l], R, pl, tg, s.j, l), r)
        if s.lies("sketch"):
            x = min(y for y in psi if y[0] == "K")
            psi[x] ^= 1
        L["psi"], L["parts"] = (stag, psi), (L["d"], h, dl, pl)
        rows = statement(L, s.j, pl, tg, stag, sent if s.corrupt and sent else L["sent"], psi)
        if s.lies("shifted sketch"):      # a sketch that cancels the gap of a false element
            for name, (X, Y, Z) in rows.items():
                R = RINGS[name]
                gap = R.sub(R.sum(R.mul(s.value(R, x), s.value(R, y)) for x, y in zip(X, Y)), s.value(R, Z))
                l = max(y for y in L["S"] if y != s.j)
                psi[name, l] = R.sub(psi[name, l], gap if s.j < l else R.neg(gap))
            rows = statement(L, s.j, pl, tg, stag, sent or L["sent"], psi)
        if "response open" in W.drop:      # a row modulo q: the weighted places of each body under the height, less its weighted points Z(j)
            lin = [(lagrange(at, W.lanes, Q, s.j), ("lane", L["pos"][i][0], L["cw"][i][0], H(tg, i), 0, u)) for i in range(h) for u, at in enumerate(W.lanes)]
            rows["q"] = ([], [], (lin, -sum(int((weights(H(tg, i), 3, 1280, Q)[0][:len(L["z"][i])] * L["z"][i] % Q).sum()) for i in range(h)) % Q))
        const = None if s.keeps("constant") else {x: r[2][1] for x, r in rows.items()}      # the text sends only a signature on it
        return psi, s.attest("dispute", rows), const

    def account(s, kind, rows):
        """An account on request, of one value that this party has sent."""
        if s.keeps("sent values") and not (len(rows) == 1 and all(not X and not Y and H(kind, name, *Z) in s.told for name, (X, Y, Z) in rows.items())):
            return None
        return s.attest(kind, rows)

    def attest(s, kind, rows):
        lie = "level" if s.lies("account level") else "fit" if s.lies("account fit") else None
        proof = prove(s, kind, rows, lie)
        if not s.lies("unsigned"):
            s.sign("summary", H(summary(s.W.kid, s.j, kind, rows, proof)))
        return proof

    def values(s, sm):
        if H(sm[1], "summary", H(sm)) not in s.W.signed or s.lies("silent holder"):
            return None
        if s.keeps("ring") and any(d[0] == "s2" and any(x % 2 for x in c) for c, d in sm[4].get("G17", ((), (), ()))[2]):      # a stored point modulo 2^16 is read times 2 only
            return None
        out = answer(s, sm)
        if s.lies("value"):
            x = sorted(out)[0]
            out[x] = RINGS[x].add(out[x], RINGS[x].draw("off", s.j))
        return out

    def claim(s, coin, ring, l):
        L = s.held.get(coin, {})
        psi = L.get("psi", (None, {}))[1]
        if (ring, l) not in psi:
            return None
        d, h, dl, pl = L["parts"]
        D = pair_digest(s.W, min(s.j, l), max(s.j, l), ring, d, h, dl, count_of(pl, ring))
        s.sign("claim", D, psi[ring, l])
        return D

    def key_points(s, a, b, ring, parts, va, vb):
        """(D3) at a holder, which forms the digest and the label of the mask from the parts d, height, dl and count."""
        D, stag = pair_digest(s.W, a, b, ring, *parts), tags_of(s.W, *parts[:3])[1]
        if va == vb or H(a, "claim", D, va) not in s.W.signed or H(b, "claim", D, vb) not in s.W.signed:
            return None
        out = s.drawn(RK, ("key", a, b), (a, b)), s.drawn(RINGS[ring], ("sketch", ring, stag, a, b), (a, b))
        return (out[0] ^ 1, out[1]) if s.lies("key point") else out

    def bare(s, coin, i, key, seed=None):
        """(Z1) on a seed, else (Z2)."""
        L = s.held.get(coin) or s.lists.get(coin)
        if L and i not in L["k1"] and ("body" in s.W.drop or s.corrupt):      # the point is formed on request
            k = L["pos"][i][1]
            L["k1"][i], L["cw"][i] = s.own(("sigma", k, s.j)) ^ s.own(("delta", k, s.j)), (tuple(int(y) for y in s.W.pick(L["mu"], L["ws"][i], H(L["kappa"], L["d1"], i))[3]),)
        if L is None or i not in L["k1"] or (s.keeps("z showing") and L["k1"][i] != key) or s.lies("silent bare"):
            return None
        a, c = L["pos"][i][0], L["cw"][i][0]
        if seed is None:
            out = s.resp(a, c)
            out[9] = (out[9] + (7 if s.lies("plain point") else 0)) % Q
            if "seed" in L and s.lies("kept sums"):      # false points that keep the sums under the first weights
                chi, n = weights(L["seed"], 3, 1280, Q), len(s.W.lanes)
                out[0:4 * n:n] = (out[0:4 * n:n] + np.append(solve(chi[:, :3], -chi[:, 3] % Q).ravel(), 1)) % Q
            return out
        L["asked"], L["seed"] = L.get("asked", 0) + 1, seed
        if L["asked"] > 2 and not s.corrupt:
            return None
        out = {(t, u): s.point(("lane", a, c, seed, t, u)) for t in range(3) for u in range(len(s.W.lanes))}
        if s.lies("lane sum"):
            out[0, 0] = (out[0, 0] + 1) % Q
        if s.lies("fitted lane"):      # sums that fit a false point of the response
            for t in range(3):
                gap = int(weights(seed, 3, 1280, Q)[t][3]) * 12345 % Q
                out[t, 0] = (out[t, 0] + gap * pow(lagrange(s.W.lanes[0], s.W.lanes, Q, s.j), -1, Q)) % Q
        return {(t, u): s.tell("point", RQ, ([(1, ("lane", a, c, seed, t, u))], 0), v) for (t, u), v in out.items()}


def tally_digest(W, rid, K): return H(rid, K if "audit set" not in W.drop else 0)
def word_wire(rid, g, P, j): return [(lagrange(j, P, 0), ("word", ("word", rid, g), P, j))], 0


def passes(P, rid, g, root, entries):
    """The verdict of a tally: the entries of all senders give the root and sum to zero."""
    return sorted(entries) == sorted(P) and RK.sum(m for m, _ in entries.values()) == 0 and root == H("troot", [H("commit", rid, g, l, *entries[l]) for l in sorted(P)])


def x_wires(W, a, part, n, count, seed):
    e = weights(seed, 64, count, 2 ** n) @ W.pub[a][part] % 2 ** n
    return [([((1, 0, 0), ("xsum", a, part, n, count, seed, t))], (int(e[t]), 0, 0)) for t in range(64)]


def tags_of(W, d, h, dl):
    """The seed of the weights and the label of the masks of sketches."""
    t = (d if "view" not in W.drop else 0, h if "height" not in W.drop else 0, dl)
    return H("weights", t), H("stag", t)


def count_of(pl, ring): return sum(p[1].name == ring for p in pl)


def pair_digest(W, a, b, ring, d, h, dl, count):
    """The digest of a sketch, with the number of open elements in its ring."""
    return H("pair", W.kid, a, b, ring, d if "view" not in W.drop else 0, h if not W.drop & {"height", "height in claims"} else 0, dl, count)


def key_list(W, a):
    M = W.members(a)
    return [(("noise", a, j), (j,)) for j in M] + [(("termkey", a, j, l), (j, l)) for j, l in combinations(M, 2) if "term keys" not in W.drop]


def key_sum(W, a, seed): return [(kval(seed, label), ("w", "K", label, excl, 0)) for label, excl in key_list(W, a)]
