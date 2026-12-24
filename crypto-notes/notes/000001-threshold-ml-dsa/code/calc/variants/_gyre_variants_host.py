"""Parts of gyre_variants_inputs.py: a batch, the hand-off and the marks on nonces, as a helper sees them (Tables B and C)."""
from _gyre_variants import *


class Run(Stops):
    """The state of one batch at one helper. The host holds the key and the marks."""

    def __init__(s, host, rec, task, n):
        Party.__init__(s, host.net, ("helper", rec["me"]), host.corrupt)
        s.host, s.rec, s.task, s.n, s.me, s.M, s.h, s.k, s.r = host, rec, task, n, rec["me"], rec["M"], rec["h"], rec["k"], host.net.ring
        s.D, s.peers, s.kind, s.dK, s.entered, s.log, s.out, s.passed = s.h + s.k - 1, [j for j in range(s.M) if j != s.me], rec["form"], wide(rec), [], [], {}, False

    def need(s, **tests):
        try:
            Stops.need(s, **tests)
        except Refused:
            s.fail()
            raise

    def form(s, ok):
        if not ok:
            s.fail()
        Stops.form(s, ok)

    def fail(s):
        """The nonces that the task entered end."""
        for old, new, m in s.entered:
            s.host.marks.pop(new, None)
            if not s.keeps("failed batch ends"):
                s.host.marks[old] = dict(m, free=True)
        s.entered = []

    def counts(s):
        ny, nw, T = s.r.ny, s.r.nw, s.rec["T"]
        kept = {"short": 2 * ny + nw, "one": 2 * ny + nw + T * s.dK, "reuse": 3 * ny + nw, "band": 3 * ny + 2 * nw}[s.kind]
        fresh = {"one": (T + 1) * s.dK, "band": s.rec["e"] + (T + 1) * s.dK}.get(s.kind, 0)
        return [-(-s.n * x // (s.M - s.h)) for x in (kept + fresh, kept + nw)], fresh

    def follow(s, i): return tuple((i + t) % s.M for t in range(1, s.D + 2))
    def solved(s, i): return tuple((i + t) % s.M for t in range(s.k))
    def stream(s, i, j, use, n): return vals(n, s.rec["keys"][i + j - s.me], "deal", s.rid, use, i, j)

    @step("donors")
    def start(s, donors):
        s.turn(0)
        marks, D = s.host.marks, donors
        s.donors = D
        s.form(s.n >= 1 and all(g in range(s.n) and z in range(s.k) for g, z, _ in D))
        s.form(s.kind != "reuse" or forms(s, "later batches") or not s.host.runs)
        s.need(no_donors=not D or s.kind == "reuse")
        s.form(all(d in marks for _, _, d in D))
        s.need(same_key=all(marks[d]["kid"] == s.rec["kid"] for _, _, d in D), donor_free=all(marks[d]["free"] for _, _, d in D), donor_slot=all(d[2] == z for _, z, d in D),
               donors_distinct=len({d for _, _, d in D}) == len(D), one_donor_a_slot=len({x[:2] for x in D}) == len(D))
        s.old = {d: marks[d] for _, _, d in D}
        for g, z, d in D:
            s.entered.append((d, (s.task, g, z), s.old[d]))
            if s.keeps("mark moves"):
                marks.pop(d, None)
        s.nonce = H("nonce", s.rec["keys"][s.me], s.me, s.fresh(), s.task)
        return s.nonce

    @step("nonces")
    def names(s, nonces):
        s.turn(1)
        s.form(len(nonces) == s.M and nonces[s.me] == s.nonce)
        more = s.kind == "reuse" or bool(s.donors)
        s.rid = s.dg = H("batch", s.rec["kid"], s.task, nonces, more and s.n, more and forms(s, "donors in rid") and s.donors)
        s.entered = [(old, (s.rid,) + new[1:], m) for old, new, m in s.entered]
        s.host.marks.update({new: dict(m, free=not s.keeps("new mark"), run=None) for _, new, m in s.entered})
        (a, b), me = s.counts()[0], s.me
        fo, out = s.follow(me), tuple(j for j in range(s.M) if j not in s.solved(me))
        P, Z = [s.stream(me, j, 0, a) for j in fo], [s.stream(me, j, 1, b) for j in out] + [np.zeros(b, np.int64)] * s.k
        r, z = lambda j: mix(lag(at(fo), j + 1), P), lambda j: mix(lag(at(out) + slots(s.k), j + 1), Z)
        s.own = r(me), z(me)
        body = {j: np.concatenate([r(j)[:a * (j not in fo)], z(j)[:b * (j not in out)]]) for j in s.peers}
        return {j: (x + s.stream(me, j, 2, len(x))) % Q for j, x in body.items()}

    def take(s, n, kind):
        x, s.used[kind] = s.pool[kind][s.used[kind]:s.used[kind] + n], s.used[kind] + n
        return x

    def show(s, shows):
        """Each show is a name, pairs of factors, a linear part, whether it is kept, and whether its products are in a field."""
        s.now, out = [], []
        for name, pairs, c, kept, field in shows:
            v = (sum((fmul(a, b) if field else a * b % Q) for a, b in pairs) + c) % Q
            m = s.take(v.size, 0).reshape(v.shape) if kept else 0 * v
            s.now.append((name, pairs, c + 0 * v, m, field))
            out.append(((v - m).ravel() - s.take(v.size, 1)) % Q)
        s.count = sum(len(x) for x in out)
        return np.concatenate(out + [np.zeros(0, np.int64)])

    def hear(s, told):
        s.form(sized(told, (s.k, s.count), Q))
        s.dg, mine, i = H("common", s.dg, told), point(told, s.me), 0
        for name, pairs, c, m, field in s.now:
            s.out[name], s.pub[name] = (mine[i:i + m.size].reshape(m.shape) + m) % Q, told[:, i:i + m.size]
            s.log.append((pairs, c, s.out[name], field))
            i += m.size

    @step("part", "voids")
    def dealt(s, part, voids):
        """voids stands for opened squares that are told as zero. The check finds a false one."""
        s.turn(2)
        (a, b), fresh = s.counts()
        length = lambda i: a * (s.me not in s.follow(i)) + b * (s.me in s.solved(i))
        s.form(all(sized(part.get(i), length(i), Q) for i in s.peers) and sized(voids, (s.n, s.k), 2))
        rs, zs = [], []
        for i in range(s.M):
            got = i != s.me and (part[i] - s.stream(i, s.me, 2, length(i))) % Q
            rs.append(s.own[0] if i == s.me else s.stream(i, s.me, 0, a) if s.me in s.follow(i) else got[:a])
            zs.append(s.own[1] if i == s.me else got[len(got) - b:] if s.me in s.solved(i) else s.stream(i, s.me, 1, b))
        s.pool, s.used = [np.stack([mix([pow(i + 1, o, Q) for i in range(s.M)], X) for o in range(s.M - s.h)], 1).ravel() for X in (rs, zs)], [0, 0]
        s.dg, s.void, s.pub, shows, T, e = H("common", s.dg, voids), voids, {}, [], s.rec["T"], s.rec["e"]
        s.lied = bool((voids != s.net.voids(s.n, s.k)).any())
        for g in range(s.n):
            x = s.take(fresh, 0)
            if fresh:
                first = lambda rule, y: y if g == 0 or forms(s, rule) else s.out[0, rule.split()[0]]
                a_ = x[:T * s.dK].reshape(T, s.dK)
                a_ = a_ if forms(s, "a each") else a_[[0] * T]
                s.out[g, "a"] = a_ if forms(s, "a whole") else a_ * (np.arange(s.dK) == 0)
                s.out[g, "veil"] = first("veil once", x[T * s.dK:(T + 1) * s.dK]) * forms(s, "veil")
                s.out[g, "alpha"] = first("alpha once", x[(T + 1) * s.dK:]) if s.kind == "band" else x[:0]
                y = x if forms(s, "a in degree test") else x[T * s.dK:]
                s.log.append(([], y, y, False))
            (f, d), w = s.net.draw(s.rid, g, s.rec, s.me), lambda on: np.array(point(np.array(on, np.int64), s.me))
            mine = [(z, p) for g2, z, p in s.donors if g2 == g]
            WP = {p[:2]: [any(y == z and q[:2] == p[:2] and (g2 == g or not forms(s, "weight per group")) for g2, y, q in s.donors) for z in range(s.k)] for _, p in mine}
            W, Wf = w(f * (1 - voids[g])), w([f[z] * (1 - voids[g][z]) * (not any(v[z] for v in WP.values()) or not forms(s, "zero weights")) for z in range(s.k)])
            old = lambda y, t: [(t * w(v) % Q, next(s.old[p] for _, p in mine if p[:2] == P)[y]) for P, v in WP.items()]
            new = not mine or forms(s, "new R")
            s.out[g, "drawn"] = (1 - voids[g]) * np.array([new or z not in [y for y, _ in mine] for z in range(s.k)])
            s.out[g, "W"], s.out[g, "d"], s.out[g, "old"] = W, d, [s.old[p]["xi"] for _, p in mine]
            shows += [((g, "xi"), [(Wf, d["xi"])] + old("xi", 1), 0, True, False), ((g, "R"), [(W if new else Wf, d["R"])], 0, True, False)]
            if s.kind == "reuse":
                shows += [((g, "l"), [(Wf, d["l"])] + old("l", 1), 0, True, False), ((g, "m"), [(W, d["m"])], 0, True, False)]
            else:
                y = [(Wf * I8 % Q, d["xi"]), (-Wf * I8 % Q, d["l"])] + old("xi", I8) + old("l", Q - I8)
                shows += [((g, "y"), y + ([] if s.kind == "band" else [(-W % Q, d["m"])]), Q - Y0, True, False)]
            if s.kind == "band":
                shows += [((g, "xim"), [(Wf, d["xi"]), (8 * W % Q, d["m"])] + old("xi", 1), 0, True, False)]
            if s.kind == "one":
                shows += [((g, "aphi"), [(s.out[g, "a"], s.out[g, "veil"][None] + 0 * s.out[g, "a"])], 0, True, True)]
        return s.show(shows)

    @step("told")
    def kept(s, told):
        s.turn(3), s.hear(told)
        o, shows = s.out, []
        for g in range(s.n):
            y, W, d = ((o[g, "xi"] - o[g, "l"]) * I8 - Y0 - o[g, "m"]) % Q if s.kind == "reuse" else o[g, "y"], o[g, "W"], o[g, "d"]
            more = [] if s.kind == "band" else [(16 * W % Q, d["m2"])]
            shows += [((g, "D"), more + [(W, d["u"])], (16 * (s.r.times(s.rec["rho"], y) + (V0 if s.kind == "band" else G2)) - o[g, "R"]) % Q, False, False)]
        return s.show(shows)

    @step("told")
    def opened(s, told):
        s.turn(4), s.hear(told)
        o = s.out
        for g in range(s.n):
            o[g, "x"], o[g, "E"] = (o[g, "R"] + o[g, "D"]) % Q, s.net.digit(s.rid, g, s.rec, s.pub[g, "D"], 1 - s.void[g], o[g, "drawn"], s.me)
        return s.show([((g, "xm"), [(16 * o[g, "W"] % Q, o[g, "d"]["m2"])], o[g, "x"], True, False) for g in range(s.n) if s.kind == "band"])

    def mac(s, a, b): return H("echo", s.rec["keys"][a + b - s.me], s.rid, a, b, s.dg)

    @step("told")
    def last(s, told):
        s.turn(5), s.hear(told)
        if not s.corrupt:
            s.net.logs.setdefault(s.rid, {})[s.me] = dict(log=s.log, lie=s.lied)
        return {j: s.mac(s.me, j) for j in s.peers}

    @step("macs")
    def done(s, macs):
        s.turn(6)
        s.form(all(macs.get(j) == s.mac(j, s.me) for j in s.peers) and s.net.check(s.rid, s.rec))
        s.shown, o, marks = np.stack([np.concatenate([s.void[g][:, None], s.pub[g, "D"] % 1024], 1) for g in range(s.n)]), s.out, s.host.marks
        s.host.runs[s.rid], s.passed, s.entered = s, True, []
        for g in range(s.n) if s.kind == "reuse" or s.kind == "band" and not forms(s, "no marks") else ():
            l = o[g, "l"] if s.kind == "reuse" else (o[g, "xi"] - 8 * (o[g, "y"] + Y0)) % Q
            for z in range(s.k):
                marks[s.rid, g, z] = dict(kid=s.rec["kid"], free=marks.get((s.rid, g, z), {}).get("free", False), xi=o[g, "xi"], l=l, run=s)
                if s.void[g][z] and s.keeps("void ends"):
                    del marks[s.rid, g, z]
        return True

    def values(s, g, S, level):
        """What a sender hands off for one group, by name."""
        o, r, W, d = s.out, s.r, s.out[g, "W"], s.out[g, "d"]
        xi, x, E = o[g, "xi"], o[g, "x"], pack5(o[g, "E"])
        if s.kind == "reuse" and o[g, "old"] and not forms(s, "kept handed"):
            xi = o[g, "old"][0]
        if s.kind == "band":
            xi, x = (o[g, "xim"], o[g, "xm"]) if forms(s, "kept masks") else ((xi + 8 * W % Q * d["m"]) % Q, (x + 16 * W % Q * d["m2"]) % Q)
            nu = np.concatenate([xi - o[g, "xi"], x - o[g, "x"]]) % Q
            out = dict(nu=nu, alpha=o[g, "alpha"], anu=nu[:, None] * o[g, "alpha"] % Q, aphi=fmul(o[g, "a"], o[g, "veil"][None]))
        else:
            m = o[g, "m"] if s.kind == "reuse" else W * d["m"] % Q
            out = dict(m=(m[0::2] + 1024 * m[1::2]) % Q) | (dict(aphi=o[g, "aphi"]) if s.kind == "one" else {})
        K, V = s.rec["points"][level], vec(r, E, xi, x)
        more = dict(veil=o[g, "veil"], a=o[g, "a"]) if "aphi" in out else {}
        return dict(xi=xi, x=x, E=E, tags=np.stack([inner(K[i], V) for i in (["one"] if s.kind == "one" else S)]), **out, **more)


def shapes(rec, r):
    T, dK, n = rec["T"], wide(rec), r.ny + r.nw
    out = dict(xi=(r.ny,), x=(r.nw,), E=(nE(r),), tags=(1 if rec["form"] == "one" else T, 11))
    out |= dict(nu=(n,), alpha=(rec["e"],), anu=(n, rec["e"])) if rec["form"] == "band" else dict(m=(r.ny // 2,))
    return out | (dict(aphi=(T, dK), veil=(dK,), a=(T, dK)) if rec["form"] in ("band", "one") else {})


def label(p, rec, rid, req, shown): return H("label", rec["kid"], rid, {x: v for x, v in req.items() if x != "level" or forms(p, "level in label")}, shown)


def hand_stream(p, rec, a, j, lab, g, name, S):
    """The stream of sender a with holder j. p is one of the two."""
    shape, other = shapes(rec, p.net.ring)[name], party(rec, j) if rec["me"] == a else a
    x = vals(int(np.prod(shape)), rec["keys"][other], "hand", a, j, lab, g if forms(p, "group in stream") else 0, name if forms(p, "output in stream") else 0).reshape(shape)
    return x * (np.arange(len(S)) == list(S).index(j))[:, None] if name == "a" and not forms(p, "a under all") else x


def rules(p, rec, req):
    """The rules on a request, which senders and signers both test. It gives the level whose points serve."""
    S, A, level, L = req["S"], req["senders"], req["level"], rec["levels"]
    p.form(set(req) == {"groups", "S", "nonces", "level", "senders"} and req["groups"] and rising(req["groups"]) and len(S) == len(req["nonces"]) == rec["T"] and rising(S) and set(S) <= set(range(rec["N"]))
           and rising(A) and set(A) <= set(range(rec["M"])) and 2 * len(A) > rec["M"] + rec["h"])
    p.need(level_held=level in L)
    p.form(len(A) > 2 * rec["h"] + rec["k"] + (level if forms(p, "size at level") else min(L)) - 2)
    return level if level in L else min(L)
