"""The batch of silent_norms_inputs.py at small size: three parties, two nodes, n = 21, t = 5, adders of three bits.
The set-up of step 1, masks with tags, pair products for helpers, F_lin and the matrices of step 8 are ideal. A count in step 8 runs modulo 257."""
from _silent_norms_base import *
from _silent_norms_fields import *
from _silent_norms_fields import xor

NODES, ALL, P8, PAR = dict(low=(0, 1), top=(0, 1, 2)), (0, 1, 2), 257, 16
free = [(y, z) for z in reversed(range(T_)) for y in range(N) if z > 1 or y >= ROWS]
SHAPE = dict(checked=dict.fromkeys(NODES, tuple(range(T_))), help=dict(e=dict(low=free[:25]), z=dict(low=free[25:50], top=free[50:75])), h=6)
randL = lambda g, *shape: g.integers(0, ORD + 1, shape)
AT = EMB[:2 * T_ + 1]
WIDEN = np.array([lagrange(AT[:T_ + 1], a) for a in AT])
spread = lambda f: xor(scale(WIDEN, f[None]), 1)
unpack = lambda inp: (inp[..., None] >> np.arange(3) & 1).ravel()


class Parts(World):
    def mask(n, ses, batch, key, shape, field):
        """A uniform value of the caller, its tags toward each partner, and its keys on their values."""
        def of(o):
            if (batch, key, o) not in n.ideal:
                x = EMB[n.rng.integers(0, 64, shape)] if field == "F" else randL(n.rng, *shape)
                n.ideal[batch, key, o] = x, {h: randL(n.rng, *shape) for h in ALL}
            return n.ideal[batch, key, o]
        me = ses["me"]
        return of(me)[0], {h: of(me)[1][h] ^ mul(n.ideal[ses["name"], h], of(me)[0]) for h in ses["rest"]}, {o: of(o)[1][me] for o in ses["rest"]}

    def noise(n, ses, batch, v):
        """Step 1: noise of each member with tags, and shares of e_k e_k'^sigma for each pair, by column."""
        if (batch, v) not in n.ideal:
            e, sh, keys = {}, {}, {(o, h): randL(n.rng, CE, T_, N, 2) for o in NODES[v] for h in NODES[v]}
            for j in NODES[v]:
                e[j] = np.zeros((CE, T_, N, 2), np.int64)
                for k in range(CE):
                    for b in range(T_):
                        e[j][k, :, n.rng.integers(N)] ^= mul2(EMB[n.rng.integers(0, 64, 2)], Z[:, b])
            for i in NODES[v]:
                for j in NODES[v][i + 1:]:
                    sh[i, j] = EMB[n.rng.integers(0, 64, (CE, CE, T_, 2 * N, 2))]
                    sh[j, i] = sh[i, j] ^ conv(e[i][:, None], conj(e[j][None, :]))
            n.ideal[batch, v] = e, sh, keys
        (e, sh, keys), me = n.ideal[batch, v], ses["me"]
        rest = [j for j in NODES[v] if j != me]
        return e[me], xor([sh[me, j] if me < j else conj(sh[me, j]).swapaxes(0, 1) for j in rest]), {h: keys[me, h] ^ mul(n.ideal[ses["name"], h], e[me]) for h in rest}, {o: keys[o, me] for o in rest}

    def norms(n, batch, me):
        """Pair products for helpers from transfers: shares of Nm(f) at 2t + 1 points."""
        if (batch, "norms") not in n.ideal:
            r = randL(n.rng, 2, len(AT))
            n.ideal[batch, "norms"] = [r[0], r[1], r[0] ^ r[1] ^ norm(spread(xor([n.ideal[batch, "f", o][0] for o in ALL])))]
        return n.ideal[batch, "norms"][me]


def terms(j, vec, inp, view, lay, phase, const=False):
    """What party j adds to each sum, from its lanes, norm shares and input bits, as far as the view goes."""
    out, zero = {}, dict(a=np.zeros((N, T_, 2), np.int64), pi=np.zeros((N, T_), np.int64))
    for v, at in lay["help"][phase].items():
        rows, cols, x = *np.array(at).T, vec.get("top", zero)
        out["h", phase, v] = np.concatenate([x["a"][rows, cols], x["pi"][rows, cols, None]], 1)
    wires = {0: inp * (j == 0), 1: inp * (j == 1), 2: inp * (j == 2)}
    for v, (A, B) in dict(low=(0, 1), top=("low", 2)).items() if phase == "z" else ():
        x, g, wires[v] = vec.get(v, zero), 0 * inp[0], 0 * inp
        for i in range(3):
            wires[v][i] = wires[A][i] ^ wires[B][i] ^ g
            if i < 2 and j in NODES[v]:
                (a, b), pi = x["a"][:ROWS, i].T, x["pi"][:ROWS, i]
                out[v, i] = np.stack([PHI[wires[A][i] ^ g] ^ a, PHI[wires[B][i] ^ g] ^ b], 1)
                if (v, i) not in view:
                    return out
                d, e = view[v, i].T
                g = g ^ READ[mul(d, b) ^ mul(e, a) ^ pi ^ mul(a, a) ^ mul(NU, mul(b, b)) ^ mul(d, e) * (const and j == 0)]
    if phase == "z":
        out["out",] = EMB[wires["top"][2, 0::2] | wires["top"][2, 1::2] << 3]
    return out


class Worker(Member):
    def start(s, name):
        s.ses, s.ctxs, s.lie = dict(name=name, dead=False, me=s.name, rest=[j for j in ALL if j != s.name], count=0, marks=set(), d=int(s.net.rng.integers(1, ORD))), {}, {}
        s.net.ideal[name, s.name] = s.ses["d"]

    def once(s, c, what, *after):
        if what in c["done"] or not c["done"] >= set(after):
            raise Refused("order")
        c["done"].add(what)

    def mark(s, items):
        s.need(marks=not s.ses["marks"] & set(items))
        s.ses["marks"] |= set(items)

    def mask(s, c, key, shape, field="L"): return s.net.mask(s.ses, c["name"], key, shape, field)
    def digest(s, c, *end): return H(c["view"], c["roots"], c["log"], {u: k["value"] for u, k in c["coins"].items() if "value" in k}, end)

    def coin(s, c, use):
        rule = dict(w="weights for each pass", r="r for each pass").get(use[0])
        return super().coin(c, (use[0], "a") if rule and not s.form(rule) else use)

    def waits(s, c, use):
        rule, key = {"c": (0, 0), "w": ("lanes before weights", "roots"), "r": ("Q before r", "qroots"), "x": ("sums before weights", "closed"), "p": ("norms before point", "norms"), "s": ("copies before subsets", "closed")}[use[0]]
        if rule:
            s.need(**{rule.replace(" ", "_"): (key, use[1]) in c["done"]})
        if use[0] == "r":
            s.need(lanes_before_r=("roots", use[1]) in c["done"] and "value" in c["coins"].get(("w", use[1]), ()))
        if use[0] == "x":
            s.need(lanes_before_chi=all(("roots", ph) in c["done"] for ph in (s.plan(c) if use[1] == "z" else "a")))
            got = [s.heard(s.ses, j, ("digest", c["name"], use)) for j in c["rest"]] if s.keeps("one digest") else []
            s.check(s.ses, one_digest=all(x == c["digest"] for x in got))

    def give(s, c, label, f, masks):
        """Its share of a linear form f on tagged values, with tags on the links."""
        c["own", label], c["keys", label] = f(s.name, {k: m[0] for k, m in masks.items()}), {j: f(j, {k: m[2].get(j) for k, m in masks.items()}) for j in c["rest"]}
        for j in c["rest"]:
            s.send(s.ses, j, (c["name"], label), f(s.name, {k: m[1].get(j) for k, m in masks.items()}))
        return c["own", label]

    def add(s, c, label, what, shares, sum, own=None):
        if set(shares) != set(c["rest"]):
            raise Refused("fields")
        got = {j: s.heard(s.ses, j, (c["name"], label)) for j in c["rest"]}
        s.fits(np.shape(c["own", label]), *got.values(), *shares.values())
        s.check(s.ses, **{"tags_on_" + what: all((got[j] == c["keys", label][j] ^ mul(s.ses["d"], shares[j])).all() for j in got)})
        mine = own if own is not None and not s.form("own share") else c["own", label]
        c["log"][label] = {**shares, s.name: mine}
        return sum if sum is not None and not s.form("adds " + what) else xor([mine, *shares.values()])

    @step("counts", "kind", "source", "layout?")
    def join(s, counts, kind, source, layout=None):
        ses = s.ses
        if ses["dead"]:
            raise Refused("ended")
        lay, H_, late = layout if layout and not s.form("layout") else SHAPE, {}, set()
        if kind == "stored":
            old = s.ctx(source)
            s.need(helpers_passed="pass" in old["done"])
            H_ = dict(s.held(old, ("helpers", "z")))
            late = {(source, "helper", v) for v in NODES}
            s.need(marks=not ses["marks"] & late)
            if s.keeps("join marks"):
                s.mark(late)
        ses["count"] += 1
        name = H("batch", ses["name"], {**counts, s.name: ses["count"]}, kind, source)
        s.ctxs[name] = dict(name=name, ses=ses, me=s.name, rest=ses["rest"], coins={}, done=set(), lay=lay, H=H_, kind=kind, late=late, view={}, roots={}, log={}, rings=set(), vec={}, inp=s.net.rng.integers(0, 8, (3, ROWS)) * ("zero" not in s.lie))
        return name

    @whole("name", "public?")
    def setup(s, name, public=None):
        c = s.ctx(name)
        coin = s.coin(c, ("c", 0))
        s.once(c, "setup")
        for v in NODES:
            if s.name in NODES[v]:
                C = np.stack([np.eye(N, 1, dtype=np.int64) * [1, 0] + np.zeros((T_, 1, 1), np.int64), public if public is not None and not s.form("c from a coin") else EMB[stream(coin, v).integers(0, 64, (T_, N, 2))]])
                e, sh, M, K = s.net.noise(s.ses, name, v)
                a = xor(conv(C, e ^ s.lie.get("noise", 0)))
                P = conv(a, conj(a))[..., 0] ^ xor(xor(conv(conv(C[:, None], conj(C[None, :])), sh)))[..., 1]
                c["vec"][v], c[v] = dict(a=lanes(a), q=a[:, N:], pi=lanes(P) ^ s.lie.get(("pi", v), 0)), dict(P=P, C=C, M=M, K=K)
        return True

    # Helpers from transfers
    @whole("name")
    def norms_bind(s, name):
        c = s.ctx(name)
        if c["kind"] == "stored":
            raise Refused("order")
        s.once(c, "bind norms", "setup")
        c["f"], c["o"] = s.mask(c, "f", (T_ + 1, 2)), s.mask(c, "o", (len(AT),))
        return s.net.norms(name, s.name) ^ c["o"][0] ^ s.lie.get("norms", 0)

    @whole("name", "sums")
    def norms_hold(s, name, sums):
        c = s.ctx(name)
        s.once(c, ("norms", 0), "bind norms")
        s.fits(AT.shape, sums)
        c["view"]["norms",] = sums
        cut = lambda m, sl: (m[0][sl], {j: x[sl] for j, x in m[1].items()}, {j: x[sl] for j, x in m[2].items()})
        c["made"] = dict(pub=np.zeros((T_, 1, 2), np.int64), pubn=sums[1:T_ + 1, None], m=cut(c["f"], (slice(1, None), None)), mn=cut(c["o"], (slice(1, T_ + 1), None)), lam=np.array([1]), at=lambda x: join(x)[:, None])
        if not s.keeps("helpers checked"):
            c["H"]["top"] = c["made"]
        return True

    @whole("name")
    def norms_open(s, name):
        c = s.ctx(name)
        g = stream(s.coin(c, ("p", 0)))
        s.once(c, "open norms", ("norms", 0))
        r = next(x for x in randL(g, 99) if BITS6[x] < 0)
        w, c["w2"] = lagrange(AT[:T_ + 1], r), lagrange(AT, r)
        return s.give(c, "norms", lambda j, m: np.append(xor(scale(w, m["f"])), xor(mul(c["w2"], m["o"]))), dict(f=c["f"], o=c["o"]))

    @whole("name", "shares", "sum?")
    def norms_test(s, name, shares, sum=None):
        c = s.ctx(name)
        s.once(c, "test norms", "open norms")
        x = s.add(c, "norms", "helper openings", shares, sum)
        s.check(s.ses, helpers_checked=norm(x[:2]) == x[2] ^ xor(mul(c["w2"], c["view"]["norms",])))
        c["H"]["top"] = c["made"]
        return True

    # Steps 2 to 4 on the rings of one phase
    def rings(s, c, ph): return ("top", "low") if c["kind"] == "stored" else dict(a=("top",), b=("low",))[ph]
    def plan(s, c): return dict(a=("top", "low")) if c["kind"] == "stored" else dict(a=("top",), b=("low",))      # the passes with their rings, as the party forms them
    def weight(s, c, ph, v): return randL(stream(s.coin(c, ("w", ph)), v), T_) * np.isin(np.arange(T_), c["lay"]["checked"][v])

    @whole("name", "ph", "what")
    def commit(s, name, ph, what):
        c = s.ctx(name)
        s.need(passes=ph in s.plan(c))
        if what not in ("lanes", "Q"):
            raise Refused("fields")
        mine = [v for v in s.rings(c, ph) if s.name in NODES[v]]
        if what == "lanes":
            s.once(c, ("lanes", ph), "setup")
            return c["roots"].setdefault((ph, what), s.net.commit((name, s.name, ph, what), {v: c["vec"][v] for v in mine}))
        b = {v: xor(mul(c[v]["P"], s.weight(c, ph, v)[:, None])).reshape(4, N) for v in mine}
        s.once(c, ("Q", ph))
        c["Q", ph] = {v: np.concatenate([x[1] ^ x[2] ^ x[3] ^ s.lie.get(("Q", v), 0), x[2] ^ x[3], x[3]]) for v, x in b.items()}
        return c["roots"].setdefault((ph, what), s.net.commit((name, s.name, ph, what), c["Q", ph]))

    @whole("name", "ph", "what", "roots")
    def roots(s, name, ph, what, roots):
        c = s.ctx(name)
        if set(roots) != set(ALL):
            raise Refused("fields")
        own = s.held(c["roots"], (ph, what))
        s.once(c, (dict(lanes="roots", Q="qroots").get(what, what), ph))
        c["roots"][ph, what] = roots | {s.name: own}
        return True

    def maps(s, c, ph, v):
        r, w = int(randL(stream(s.coin(c, ("r", ph))))), s.weight(c, ph, v)
        pw = power(r, np.arange(3 * N))
        Phi, ell = pw[N] ^ 1, xor(mul(Y[-np.arange(N) % N], pw[None, :N]), 1)
        alpha = lambda x: COORD[xor(mul(x["a"], ell[:, None, None])) ^ mul(Phi, xor(mul(x["q"], pw[None, :N, None]), 1))]
        return Phi, pw, dict(A=alpha, R=lambda x: xor(mul(w, xor(mul(x["pi"], ell[:, None])))), Q=lambda x: xor(mul(x, pw)))

    @whole("name", "ph")
    def bind(s, name, ph):
        c, out = s.ctx(name), {}
        maps = {v: s.maps(c, ph, v) for v in s.rings(c, ph)}
        s.once(c, ("bind", ph), ("Q", ph))
        s.mark([(name, "masks", v) for v in maps])
        for v, (_, pw, f) in maps.items():
            m = c["m", v] = dict(A=s.mask(c, ("A", v), (T_, 2, 3), "F"), Q=s.mask(c, ("Q", v), ()), R=s.mask(c, ("R", v), ()))
            if s.name in NODES[v]:
                out[v] = {k: f[k](c["Q", ph][v] if k == "Q" else c["vec"][v]) ^ m[k][0] ^ s.lie.get((k, v, "bound"), 0) for k in "AQR"}
                c["tie", v] = lambda e, pw=pw, v=v: xor(mul(xor(conv(c[v]["C"], e)), pw[None, :2 * N, None]), 1)
                for j, M in c[v]["M"].items():
                    s.send(s.ses, j, (name, "tie", v), c["tie", v](M) ^ join(m["A"][1][j]))
        c["bound", ph] = out
        return out

    @whole("name", "ph", "bound", "sums?")
    def tie(s, name, ph, bound, sums=None):
        c = s.ctx(name)
        s.once(c, ("tie", ph), ("bind", ph), ("roots", ph), ("qroots", ph))
        others = {v: [j for j in NODES[v] if j != s.name] for v in s.rings(c, ph)}
        if any(v not in bound.get(j, ()) for v in others for j in others[v]):
            raise Refused("fields")
        got = {(v, j): s.heard(s.ses, j, (name, "tie", v)) for v in others if s.name in NODES[v] for j in others[v]}
        s.fits((T_, 2), *got.values())
        [s.fits(n, bound[j][v].get(k)) for v in others for j in others[v] for k, n in dict(A=(T_, 2, 3), Q=(), R=()).items()]
        for v, rest in others.items():
            f = s.maps(c, ph, v)[2]
            true = lambda j, k: s.net.proves(c["roots"][ph, "Q" if k == "Q" else "lanes"][j], (name, j, ph, "Q" if k == "Q" else "lanes"), lambda x: (k == "Q" or all((y >= 0).all() and (BITS6[y] >= 0).all() for y in x[v].values())) and (f[k](x[v]) == bound[j][v][k] ^ s.net.ideal[name, (k, v), j][0]).all())
            if s.name in NODES[v] or s.keeps("outsiders test"):
                s.check(s.ses, openings_at_r=lambda: all(true(j, k) for j in rest for k in "AQR"))
            if s.name in NODES[v]:
                s.check(s.ses, tie_to_noise=all((got[v, j] == c["tie", v](c[v]["K"][j]) ^ join(c["m", v]["A"][2][j]) ^ mul(s.ses["d"], join(bound[j][v]["A"]))).all() for j in rest))
            every = c["log"]["bound", ph] = {**bound, s.name: c["bound", ph]}
            c["pub", v] = sums[v] if sums and not s.form("adds bound values") else {k: xor([every[j][v][k] for j in NODES[v]]) for k in "AQR"}
        return True

    @whole("name", "ph", "v")
    def f_open(s, name, ph, v):
        c = s.ctx(name)
        s.need(passes=v in s.plan(c).get(ph, ()))
        H_ = s.held(c["H"], v)
        s.once(c, ("f", v), ("tie", ph))
        c["used", v] = H_
        s.ses["marks"] |= c["late"]
        return s.give(c, ("f", v), lambda j, m: m["b"] ^ (H_["at"](m["A"]) if j in NODES[v] else 0), dict(b=H_["m"], A=c["m", v]["A"]))

    @whole("name", "ph", "v", "shares", "sum?")
    def w_open(s, name, ph, v, shares, sum=None):
        c = s.ctx(name)
        s.need(passes=v in s.plan(c).get(ph, ()))
        s.once(c, ("w", v), ("f", v))
        H_, Phi, pub = c["used", v], s.maps(c, ph, v)[0], c["pub", v]
        f = s.add(c, ("f", v), "f", shares, sum) ^ H_["at"](pub["A"]) ^ H_["pub"]
        wl = mul(s.weight(c, ph, v)[:, None], H_["lam"][None])
        c["W0", v] = xor(mul(wl, norm(f) ^ trace(f, H_["pub"]) ^ H_["pubn"]), None) ^ mul(Phi, pub["Q"]) ^ pub["R"]
        form = lambda j, m: xor(mul(wl, trace(f, m["b"]) ^ m["n"]), None) ^ (mul(Phi, m["Q"]) ^ m["R"] if j in NODES[v] else 0)
        return s.give(c, ("W", v), form, dict(b=H_["m"], n=H_["mn"], Q=c["m", v]["Q"], R=c["m", v]["R"]))

    @whole("name", "v", "shares", "sum?", "own?")
    def w_test(s, name, v, shares, sum=None, own=None):
        c = s.ctx(name)
        s.once(c, ("W", v), ("w", v))
        x = s.add(c, ("W", v), "W", shares, sum, own)
        s.check(s.ses, W_is_zero=x == c["W0", v])
        c["rings"].add(v)
        return True

    # Steps 5 and 6
    @whole("name", "ph", "key")
    def share(s, name, ph, key):
        c = s.ctx(name)
        if ph == "e" and c["kind"] == "stored":
            raise Refused("order")
        s.need(rings_first=c["rings"] >= ({"top"} if ph == "e" else set(NODES)))
        x = s.held(terms(s.name, c["vec"], c["inp"], c["view"], c["lay"], ph, True), key)
        s.need(step_once=("sent", key) not in c["done"])
        c["done"].add(("sent", key))
        s.mark([(name, "top", at) for at in c["lay"]["help"][ph][key[2]]] if key[0] == "h" else [(name, key[0], (y, key[1])) for y in range(ROWS)] if len(key) > 1 else [])
        if key[0] == "h":
            c["hm", key] = s.mask(c, key, (25, 3), "F")
            x = x ^ c["hm", key][0]
        return x ^ s.lie.get(key, 0)

    @whole("name", "key", "sum")
    def hold(s, name, key, sum):
        c = s.ctx(name)
        s.need(step_once=key not in c["view"])
        s.fits((25, 3) if key[0] == "h" else (ROWS, 2) if len(key) > 1 else (ROWS // 2,), sum)
        if (sum < 0).any() or (BITS6[sum] < 0).any():
            raise Refused("form")
        m = s.held(c, ("hm", key)) if key[0] == "h" else None
        c["view"][key] = sum
        if m:
            cut = lambda x, a: x[:, :2].reshape(T_, 5, 2) if a else x[:, 2].reshape(T_, 5)
            part = lambda a: (cut(m[0], a), *({j: cut(x, a) for j, x in t.items()} for t in m[1:]))
            c.setdefault(("helpers", key[1]), {})[key[2]] = made = dict(pub=cut(sum, 1), pubn=cut(sum, 0), m=part(1), mn=part(0), lam=LAM, at=at_points)
            if key[1] == "e" and not s.keeps("early test"):
                c["H"]["low"] = made
        return True

    # Step 7
    def keys(s, c, ph): return [("h", ph, v) for v in c["lay"]["help"][ph]] + ([(v, i) for v in NODES for i in (0, 1)] + [("out",)] if ph == "z" else [])

    @whole("name")
    def inputs(s, name):
        c = s.ctx(name)
        s.once(c, "inputs", "setup")
        bits = np.concatenate([unpack(c["inp"]), s.net.rng.integers(0, 2, 2 * PAR) * s.keeps("mask bits") * ("zero" not in s.lie)])
        c["bits"], c["copy"] = bits, bits ^ s.lie.get("copy", 0)
        return c["roots"].setdefault(("z", "in"), (s.net.commit((name, s.name, "z", "in"), dict(inp=c["inp"], masks=bits[126:])), s.net.commit((name, s.name, "z", "matrix"), c["copy"])))

    @whole("name", "ph")
    def close(s, name, ph):
        c = s.ctx(name)
        if not all(k in c["view"] for k in s.keys(c, ph)) and s.keeps("sums before weights"):
            raise Refused("sums before weights")
        s.once(c, ("closed", ph), *([("in", "z")] if ph == "z" else []))
        c["digest"] = s.digest(c)
        [s.send(s.ses, j, ("digest", name, ("x", ph)), c["digest"]) for j in c["rest"]]
        return True

    def vectors(s, c, ph, j): return [("a", "lanes")] + ([("b", "lanes")] * (c["kind"] != "stored" and j in NODES["low"]) + [("z", "in")] if ph == "z" else [])

    def weigh(s, c, ph, j, vec, inp, const=False):
        t = terms(j, vec, inp, c["view"], c["lay"], ph, const)
        return xor([xor(mul(s.chi(c, ph, k), t[k]), None) for k in s.keys(c, ph) if k in t])

    def chi(s, c, ph, k): return randL(stream(s.coin(c, ("x", ph)), k), *s.held(c["view"], k).shape)
    def part(s, c, ph, j, at, x): return s.weigh(c, ph, j, {}, x["inp"]) if at[1] == "in" else s.weigh(c, ph, j, {v: x[v] for v in s.rings(c, at[0]) if j in NODES[v]}, 0 * c["inp"])

    @whole("name", "ph")
    def v_bind(s, name, ph):
        c = s.ctx(name)
        chi = {k: s.chi(c, ph, k) for k in s.keys(c, ph)}
        s.once(c, ("v", ph))
        m = {at: s.mask(c, ("v", ph, at), ()) for at in (("a", "lanes"), ("b", "lanes"), ("z", "in"))}
        own = lambda at: c if at[1] == "in" else {v: c["vec"][v] for v in s.rings(c, at[0]) if v in c["vec"]}
        c["v", ph] = {at: s.part(c, ph, s.name, at, own(at)) ^ m[at][0] ^ s.lie.get(("v", ph), 0) * (at[0] == "a") for at in s.vectors(c, ph, s.name)}
        c["form", ph] = lambda j, x: xor([x[at] for at in s.vectors(c, ph, j)] + [xor(mul(chi[k], x[k]), None) for k in chi if k[0] == "h"]), m | {k: c["hm", k] for k in chi if k[0] == "h"}
        return c["v", ph]

    @whole("name", "ph", "bound", "bsum?")
    def v_open(s, name, ph, bound, bsum=None):
        c = s.ctx(name)
        s.once(c, ("parts", ph), ("v", ph))
        if any(at not in bound.get(j, ()) for j in c["rest"] for at in s.vectors(c, ph, j)):
            raise Refused("fields")
        s.fits((), *(bound[j][at] for j in c["rest"] for at in s.vectors(c, ph, j)))
        root = lambda j, at: c["roots"][at][j][0] if at[1] == "in" else c["roots"][at][j]
        s.check(s.ses, last_openings=lambda: all(s.net.proves(root(j, at), (name, j, *at), lambda x: s.part(c, ph, j, at, x) == bound[j][at] ^ s.net.ideal[name, ("v", ph, at), j][0]) for j in c["rest"] for at in s.vectors(c, ph, j)))
        every = c["log"]["parts", ph] = {**bound, s.name: c["v", ph]}
        c["parts", ph] = bsum if bsum is not None and not s.form("adds bound values") else xor([x[at] for j, x in every.items() for at in s.vectors(c, ph, j)])
        return s.give(c, ("last", ph), *c["form", ph])

    @whole("name", "ph", "shares", "sum?")
    def v_test(s, name, ph, shares, sum=None):
        c = s.ctx(name)
        s.once(c, ("V", ph), ("parts", ph))
        public = xor([xor(mul(s.chi(c, ph, k), c["view"][k]), None) for k in s.keys(c, ph)]) ^ s.weigh(c, ph, 0, {}, 0 * c["inp"], True)
        x = s.add(c, ("last", ph), "W2", shares, sum)
        s.check(s.ses, W2_is_zero=x ^ c["parts", ph] ^ public == 0)
        if ph == "e":
            c["H"]["low"] = c["helpers", "e"]["low"]
        return True

    # Steps 8 and 9
    def subsets(s, c, j):
        S = np.zeros((2 * PAR, 126 + 2 * PAR), np.int64)
        for g in (0, 1):
            S[g * PAR:(g + 1) * PAR, 63 * g:63 * g + 63] = stream(s.coin(c, ("s", "z")), j, g).integers(0, 2, (PAR, 63))
        return S + np.eye(2 * PAR, 126 + 2 * PAR, 126, dtype=np.int64)

    @whole("name")
    def parity(s, name):
        c = s.ctx(name)
        S = s.subsets(c, s.name)
        s.once(c, "parity", "inputs", ("V", "z"))
        v, count = S @ c["bits"] & 1, S @ c["copy"]
        c["shown"] = dict(v=v, root=s.net.commit((name, s.name, "h"), (count - v + P8 * (count - v & 1)) // 2)) | (dict(other=count & 1, root=s.net.commit((name, s.name, "h"), count // 2)) if "two" in s.lie else {})
        return c["shown"]

    @whole("name", "shown", "h?")
    def parity_test(s, name, shown, h=None):
        c = s.ctx(name)
        s.once(c, "tied", "parity")
        top = 2 ** (h if h and not s.keeps("bits of h") else c["lay"]["h"])
        s.fits((2 * PAR,), *(s.held(shown, j).get("v") for j in c["rest"]))
        for j, x in [(j, s.held(shown, j)) for j in c["rest"]]:
            S, (r1, r2) = s.subsets(c, j), c["roots"]["z", "in"][j]
            v = x["v"] if s.keeps("one parity") else x.get("other", x["v"])
            count = lambda m: np.isin(m, (0, 1)).all() and s.net.proves(x["root"], (name, j, "h"), lambda y: y.shape == v.shape and (y >= 0).all() and (y < top).all() and ((S @ m - v - 2 * y) % P8 == 0).all())
            s.check(s.ses, parities=lambda: s.net.proves(r1, (name, j, "z", "in"), lambda y: np.isin(y["inp"], range(8)).all() and (S @ np.append(unpack(y["inp"]), y["masks"]) & 1 == x["v"]).all()) and s.net.proves(r2, (name, j, "z", "matrix"), count))
        c["log"]["parity"] = {**shown, s.name: c["shown"]}
        c["digest"] = s.digest(c, "end")
        [s.send(s.ses, j, ("pass", name), c["digest"]) for j in c["rest"]]
        return True

    @whole("name")
    def passes(s, name):
        c = s.ctx(name)
        got = [s.heard(s.ses, j, ("pass", name)) for j in c["rest"]] if s.keeps("echo") else []
        s.once(c, "pass", "tied", *[("W", v) for v in NODES])
        s.check(s.ses, echo=all(x == c["digest"] for x in got))
        return True

    @whole("name")
    def drop(s, name):
        s.held(s.ctxs, name)["dropped"] = True
        return True
