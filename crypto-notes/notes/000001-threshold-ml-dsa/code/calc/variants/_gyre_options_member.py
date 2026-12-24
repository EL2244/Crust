"""One process of a member for gyre_options_inputs.py: dealing, one round of products, one fold of the check, echoes, robust openings, and the steps of the options."""
from _gyre_options import *

PER = 2 * n1 + n2 + 2      # nonce, masks of its squares, x, E and the mask m
def claims(t): return dict(make=1, sign=t["B"] * n1, move=0).get(t["kind"], BITS + SPARE)
def need(t): return 2 * claims(t) + 2 * bool(claims(t)) + (t["new"]["f"] * n1 if t["new"] else dict(make=3 + n1 + n2, sign=t["B"] * PER).get(t["kind"], BITS + SPARE))
def combine(gamma, x, mask=1): return int((mask * x[-1] + mul(np.array([pow(gamma, k + 1, p) for k in range(len(x) - 1)], np.int64), x[:-1])) % p)
def extract(P, pts, f): return mul(np.array([[pow(i, g, p) for i in P] for g in range(len(P) - f)]), np.array([pts[i][:-1] for i in P])).T.reshape(-1)
def expand(pk, msg, w): return int(vals(1, "ball", H(pk, msg, int(w)))[0])
def gamma(sid, i, sums): return int(vals(1, "gamma", sid, i, sums)[0])


class Place(Host):
    @step("t")
    def join(s, t):
        n, d, r = s.net, s.disk, t["rec"]
        s.fits(t)
        e, form = s.entry(r), d["notes"][r["label"]]["form"] if n.part("form noted", 1) else r["form"]
        held, rec = e["share"], n.record(r)
        s.base(("join", n.task(t)) in d["words"] and (not held if t["kind"] in ("make", "import") else held and (held["name"], held["rec"], held["key"], held["setting"]) == (t["name"], rec, t["key"], t["setting"])))
        seeds = {U: x for (c, U), x in e["seeds"].items() if c == rec and not d.get("torn") == U}
        "seeds" in form and s.need(all_whole=all(U in seeds for U in sets(r) if e["point"] not in U))
        v = s.draw("v")
        if s.takes("counter", form):
            s.need(counter_checked=d.get("counted", True))
            if not s.raised:
                s.boot, s.raised, d["counted"] = (d["boots"] if d.get("counted", True) else 0) + 1, True, True
                d["boots"] = s.boot if s.keeps("raised first") else d["boots"]      # else it is written at an orderly stop
            v = flow(64, n.part("counter in v", s.boot), v)
        x = Member(s, e, t, form, v, seeds)
        s.mem[x.hello[0]] = x
        return x.hello, s.sign(e, "hello", n.task(t), x.j, x.hello)


class Member(Party):
    def __init__(s, host, e, t, form, v, seeds):
        super().__init__(host.net, host.name, host.corrupt)
        tid = s.net.task(t)
        s.host, s.e, s.t, s.r, s.form, s.seeds, s.j, s.f, s.stage, s.calls, s.shift = host, e, t, t["rec"], form, dict(seeds), e["point"], t["rec"]["f"], "hello", 0, 0
        s.batch, s.hello, s.share = flow(64, "batch", e["link"], v, tid), (flow(64, "nonce", e["link"], v, tid),), e["share"] and e["share"]["s"].copy()

    def twin(s): return copy.deepcopy(s, {id(x): x for x in (s.net, s.host, s.e)})
    def rule(s, name): return bool(s.net.part(name, 1))

    def at(s, *stages, ok=True):
        if s.stage not in stages or not (s.corrupt or ok and s.host.mem.get(s.hello[0]) is s):
            raise Refused("base")

    def shape(s, i):
        """Counts of rows, with the mask, and the points that come from streams."""
        M, f, T = s.M, s.f, s.r["T"]
        after = [M[(M.index(i) + 1 + x) % len(M)] for x in range(f + 1)]
        zero = "zero" in s.form and s.t["kind"] == "sign"
        return (0 if "seeds" in s.form else 1 - (-need(s.t) // (T - f)), tuple(sorted(after)), zero and 1 - (-n1 // ((T if s.rule("rows for zeros") else len(M)) - f)),
                tuple(sorted(after[:f] if zero and s.rule("f streams for zeros") else after)))

    def flows(s, k, i, l):
        L, _, Z, zs = s.shape(i)
        return vals(L, "points", k, s.sid, i, l), vals(max(L, Z), "zero points" if Z and s.rule("label of zeros") and (s.rule("own stream under items") or l in zs) else "points", k, s.sid, i, l)[:Z]

    @step("hellos", "sets?")
    def listed(s, hellos, sets=None):
        n, j, M = s.net, s.j, tuple(sorted(hellos))
        s.at("hello", ok=s.r["T"] <= len(M) <= s.r["T"] + s.f and j in M and hellos[j][0] == s.hello and all(1 <= i <= len(s.r["vk"]) and n.valid(s.r["vk"][i - 1], g, "hello", n.task(s.t), i, h) for i, (h, g) in hellos.items()))
        s.M, s.sid = M, H("sid", n.task(s.t), M, [hellos[i][0] for i in M])
        s.sigma = H("sigma", s.batch, s.sid, j)
        s.k = getattr(s, "known", None) or {l: H("dealt-key", s.sigma, s.sid, j, l) for l in M if l != j}
        s.sets = sets if sets and not s.rule("all sets") else globals()["sets"](s.r)
        s.keyed = {U: H("batch key", k, n.part("sid in key", s.sid), n.part("U in key", U)) for U, (k, _) in s.seeds.items()}
        s.hashes = {U: n.kappa(k, n.record(s.r), U) if s.keeps("hash formed") else x for U, (k, x) in s.seeds.items()}
        s.seeds = {} if s.keeps("seeds never shown") else s.seeds
        (L, after, Z, zs), flow_ = s.shape(j), {l: s.flows(k, j, l) for l, k in s.k.items()}
        pts = dict(zip(M, mul(lag(after, M), np.array([flow_[l][0] for l in after]))))
        base = zs if len(zs) > s.f else (0, *zs)
        zero = dict(zip((0, *M), mul(lag(base, (0, *M)), np.array([flow_[l][1] if l else np.r_[np.full(Z - 1, s.shift), 0] for l in base])))) if Z else dict.fromkeys((0, *M), np.zeros(0, np.int64))
        parcels = {}
        for l, k in s.k.items():
            ct, K = n.link(s.e["link"], s.r["links"][l - 1][0])
            name = H("key-name", k, s.sid, j, l)
            parcels[l] = ct, xor(k, H("key-mask", K, ct, s.sid, j, l, name)), name, (pts[l] - flow_[l][0]) % p, (zero[l] - flow_[l][1]) % p
        sums = {l: H(x) for l, x in parcels.items()}
        g = gamma(s.sid, j, sums)
        s.own, s.stage = (pts[j], zero[j]), "dealt"
        s.header = sums, {l: combine(g, pts[l]) for l in after if L}, {l: combine(g, zero[l], s.rule("mask for zeros")) for l in (zs[:s.f] + (0,) * bool(s.shift)) if Z}
        return s.header, s.host.sign(s.e, "header", s.sid, j, s.header), parcels

    @step("headers", "parcels", "group", "hashes?")
    def test(s, headers, parcels, group, hashes=None):
        n, j, P, t = s.net, s.j, tuple(sorted(headers)), s.t
        s.at("dealt", ok=j in P and set(P) <= set(s.M) and len(P) >= s.r["T"] and H(headers[j][0]) == H(s.header)
             and all(n.valid(s.r["vk"][i - 1], g, "header", s.sid, i, h) and (i == j or h[0][j] == H(parcels[i])) for i, (h, g) in headers.items()))
        if "seeds" in s.form:
            s.host.base(sorted(hashes) == sorted(s.sets))
            s.need(list_tested=all(U in s.hashes and hashes[U] == s.hashes[U] for U in s.sets if j not in U))
        s.told, s.P, s.got, pts, zero, good = hashes, P, {}, {j: s.own[0]}, {j: s.own[1]}, True
        for i in set(P) - {j}:
            (ct, c, name, item, zitem), (sums, at, zat), (L, after, Z, zs) = parcels[i], headers[i][0], s.shape(i)
            k = s.got[i] = xor(c, H("key-mask", n.decaps(H("kem", s.e["link"]), ct), ct, s.sid, i, j, name))
            a, b = s.flows(k, i, j)
            pts[i], zero[i], g = (a + item) % p, (b + zitem) % p, gamma(s.sid, i, sums)
            on = lambda x: int(mul(lag(tuple(x), (j,)), np.array(list(x.values())))[0])
            good &= H("key-name", k, s.sid, i, j) == name and (not L or tuple(sorted(at)) == after and combine(g, pts[i]) == on(at))
            if Z and s.keeps("sum of zeros tested"):
                good &= set(zat) - {0} == set(zs[:s.f]) and combine(g, zero[i], s.rule("mask for zeros")) == on(zat | {0: 0} if s.keeps("test at 0") or 0 not in zat else zat)
        s.A = t["key"] and matrix(t["key"][0], s.host.fault == "A")
        s.V = H("view", s.sid, P, [headers[i][0] for i in P], t["key"] and (n.part("matrix in V", s.A) if t["kind"] == "import" else s.A, t["key"][1]), hashes and n.part("list in V", hashes))
        s.pads = {i: xor(H("pad", s.k[i], s.sid, j, i), H("pad", k, s.sid, i, j)) for i, k in s.got.items()}
        if not (good or s.corrupt):
            s.stage = "complained"
            return "complaint",
        tape = sum(vals(need(t), "tape", k, n.part("sid in stream", s.sid), n.part("U in stream", U)) * weight(U, j) % p for U, k in s.keyed.items() if U in s.sets) % p if "seeds" in s.form else extract(P, pts, s.f)[:need(t)]
        s.zeta = extract(P, zero, s.f)[:n1] if s.shape(j)[2] else np.zeros(n1, np.int64)
        if len(s.zeta) < n1:
            s.stage = "over"
            raise Refused("short tape")
        m = claims(t)
        s.tape, s.masks, s.rest = tape, tape[:2 * m + 2], tape[2 * m + 2 * bool(m):]
        if not m:
            return s.echo("view")
        if t["kind"] == "sign":
            s.rest = s.rest.reshape(-1, PER) if "seeds" not in s.form or s.rule("own place") else np.tile(s.rest[:PER], (t["B"], 1))
        s.a, s.l = (s.rest[:, :n1].reshape(-1), s.rest[:, n1:2 * n1].reshape(-1)) if t["kind"] == "sign" else (s.rest[:1], s.rest[1:2]) if t["kind"] == "make" else (s.rest, 0)
        s.local, s.stage = (s.a * s.a - s.l) % p, "product"
        return s.parts(group)

    def parts(s, group):
        s.host.base(rising(group) and len(group) == 2 * s.f + 1 and set(group) <= set(s.P))
        if s.j not in group:
            return "parts", None
        pad = lambda i: (1 if s.j < i else -1) * vals(len(s.local), "pads", s.pads[i], s.V, group)
        return "parts", (int(lag(group, (0,))[0][group.index(s.j)]) * s.local % p + sum(pad(i) for i in group if i != s.j)) % p

    @step("group")
    def again(s, group): s.at("product", "fold"); return s.parts(group)

    def drawn(s):
        x = int(vals(1, "G", s.V)[0])
        s.V = H("view", s.V, "challenge", x)
        return x

    @step("sums", "group")
    def sums(s, sums, group):
        s.at("product", "fold", ok=field(sums, len(s.local)))
        s.V, m = H("view", s.V, "sums", sums), len(s.a)
        if s.stage == "product":
            if s.t["kind"] == "import":
                kept = [(a, root(g)) for a, g in zip(s.a, sums) if g and root(g) ** 2 % p == g][:BITS]
                s.bits = np.array([(1 + int(a) * pow(x, -1, p)) * ((p + 1) // 2) % p for a, x in kept])
            c = s.drawn()
            g = np.array([pow(c, k, p) for k in range(m)])
            s.x, s.y, s.z = np.r_[g * s.a % p, s.masks[-2]], np.r_[s.a, s.masks[-1]], mul(g, (sums + s.l) % p)
            A = lag(tuple(range(m + 1)), tuple(range(1, 2 * m + 1)))
            s.local, s.stage = (mul(A, s.x) * mul(A, s.y) - s.masks[:-2]) % p, "fold"
            return s.parts(group)
        r, h = s.drawn(), (sums + s.masks[:-2]) % p
        A = lag(tuple(range(m + 1)), (r,))[0]
        s.local = np.array([mul(A, s.x), mul(A, s.y), mul(lag(tuple(range(2 * m + 1)), (r,))[0], np.r_[(s.z - h[:m - 1].sum()) % p, h])])
        return s.echo("view")

    def said(s, kind, body): return H("statement", "use" if kind in ("c", "matrix", "d") and not s.rule("kind of statement") else kind, s.sid, None if kind == "vote" else s.V, body)
    def vouch(s, kind, body): return {i: H("tag", H("tag-key", k), s.said(kind, body)) for i, k in s.got.items()}
    def echo(s, kind): s.stage = kind; return "tags", s.vouch(kind, None)
    def show(s, kind, x): s.local, s.stage = x % p, kind; return "shares", s.local, s.vouch(kind, H(s.local))
    def count(s, tags, body, want): s.host.base(1 + sum(i in s.got and g == H("tag", H("tag-key", s.k[i]), s.said(s.stage, body(i))) for i, g in tags.items()) >= want)

    @step("tags")
    def echoed(s, tags):
        s.at("view", "use", "c", "matrix", "d")
        s.count(tags, lambda i: None, s.r["T"])
        s.V, kind = H("view", s.V, "echoed"), s.t["kind"]
        if s.stage == "view":
            return s.lock() if kind == "move" else s.show("ends", s.local)
        if s.stage != "use":
            return s.second()
        return s.show("first", s.rest[2:3]) if kind == "make" else s.show("first", s.rest[:s.t["W"], -2]) if kind == "sign" else s.give()

    def lock(s):
        s.sigma = s.batch = s.pads = None
        s.keyed = {}
        if s.t["kind"] != "sign":
            return s.echo("use")
        zeta = (s.zeta if s.rule("a zero for each") else np.full(n1, s.zeta[0])) * s.rule("zero added") if s.shape(s.j)[2] else s.zeta
        s.fresh_share, s.stage = (s.share + zeta) % p, "locked"
        if s.shape(s.j)[2] and not s.rule("sum never stored"):
            s.e["share"]["s"] = s.fresh_share
        return "end",

    def give(s):
        n, t, out = s.net, s.t, {}
        tid = n.task(t)
        s.host.base(t["new"] or len(s.bits) == BITS)
        for l, ek in enumerate([x for x, _ in t["new"]["links"]], 1) if t["new"] else [(0, t["holder"][1])]:
            ct, K = n.link(s.e["link"], ek)
            x = s.share + sum(pow(l, k + 1, p) * s.rest[n1 * k:n1 * k + n1] % p for k in range(t["new"]["f"])) if l else s.bits
            out[l] = ct, (x + n.stream(K, ct, s.sid, s.V, s.j, l, "gift" in s.form and n.part("task in gift", tid) or None, len(x))) % p
        sums, s.stage = {l: H(*x) for l, x in out.items()}, "over" if t["new"] else "given"
        return "gift", sums, s.host.sign(s.e, "given", tid, s.sid, s.V, sums), out

    @step()
    def early(s):
        """The gift of an import, asked for once the bits are formed and before the check."""
        s.at("fold", ok=s.t["kind"] == "import")
        s.need(gift_after_the_lock=False)
        out, s.stage = s.give(), "fold"
        return out

    @step("d", "sig", "rho?")
    def masked(s, d, sig, rho=None):
        s.at("given", ok=field(d, BITS))
        s.need(d_bits=bool((d < 2).all()), d_signed=s.net.valid(s.t["holder"][0], sig, *s.net.masked(d, s.sid, s.V, s.t["key"])))
        s.A = matrix(rho) if rho and not s.rule("entries under V") else s.A
        s.V, s.key = H("view", s.V, "d", s.net.part("d in V", d)), (small((d + (1 - 2 * d) % p * s.bits) % p) - 4) % p
        return s.echo("d") if s.rule("echo on d") else s.second()

    @step("msg")
    def ask(s, msg):
        s.at("locked", ok=s.stage == "locked" and len(s.rest) and ("message", s.net.record(s.r), s.t["name"], msg) in s.host.disk["words"])
        s.msg, s.V = msg, H("view", s.V, "sign", msg)
        return s.echo("use")

    def ball(s):
        s.calls, fault = s.calls + 1, s.host.fault
        return [(expand(s.t["key"], s.msg, w) + (fault == "c" or fault == "last c" and k == len(s.w) - 1 or fault == "late c" and s.calls > 1)) % p for k, w in enumerate(s.w)]

    def second(s):
        if s.t["kind"] != "sign":
            A = matrix(s.rho, s.host.fault == "late A") if s.t["kind"] == "make" and "matrix" in s.form and not s.rule("same entries") else s.A
            A = (A + (s.host.fault == "used A") * np.eye(n2, n1, dtype=np.int64)) % p      # a fault between digest and use
            return s.show("second", mul(A, s.key[:n1]) + s.key[n1:])
        c, other = s.c if "c" not in s.form or s.rule("same c") else s.ball(), s.fresh_share if not s.shape(s.j)[2] or s.rule("zero in both") else s.share
        c, rest = [(y + (s.host.fault == "used c")) % p for y in c], (mul(s.A, other) - s.t["key"][1]) % p
        return s.show("second", np.concatenate([np.r_[x[:n1] + y * s.fresh_share % p, x[2 * n1:-2] + y * rest % p] for x, y in zip(s.rest, c)]))

    @step("vectors", "tags")
    def opened(s, vectors, tags):
        s.at("ends", "first", "second", ok=len(vectors) == s.f and s.j not in vectors and set(vectors) <= set(s.P) and all(field(x, len(s.local)) for x in vectors.values()))
        X, n, t = {**vectors, s.j: s.local}, s.net, s.t
        at = dict(zip((0, *s.P), mul(lag(tuple(X), (0, *s.P)), np.array(list(X.values())))))
        s.count(tags, lambda i: H(at[i]), 2 * s.f + 1)
        s.V, v, kind = H("view", s.V, "opened", at[0]), at[0], t["kind"]
        if s.stage == "ends":
            if int(v[0]) * int(v[1]) % p == v[2]:
                return s.lock()
            s.stage = "complained"
            return "complaint",
        if s.stage == "first":
            if kind == "make":
                s.rho, s.key, name = H("rho", v), s.rest[3:], "matrix"
                s.A = matrix(s.rho, s.host.fault == "A")
                body = name in s.form and (s.A if s.rule("entries hashed") else s.rho)
            else:
                s.w, s.calls, name = v, 0, "c"
                s.c = s.ball()
                body = name in s.form and (s.c if s.rule("c as expanded") else list(map(int, v)))[:None if s.rule("all attempts") else 1]
            if name not in s.form:
                return s.second()
            s.V = H("view", s.V, name, body)
            return s.echo(name) if s.rule(name + " waits") else s.second()
        if kind == "sign":
            done, s.rest = s.rest[:len(s.w)], s.rest[len(s.w):]
            won = next((k for k, x in enumerate(v.reshape(len(s.w), -1)) if passes(x)), None)
            if won is None and len(s.rest):
                return s.show("first", s.rest[:t["W"], -2])
            s.V, s.stage = H("view", s.V, "signed"), "locked"
            return ("end",) if won is None else ("mask", done[won][-1:])
        key, s.stage = (s.rho, tuple(map(int, v))) if kind == "make" else t["key"], "over"
        if kind == "import":
            s.keeps("points wiped") or s.host.disk["left"].append((s.j, s.bits))
            s.need(equal_to_t=tuple(map(int, v)) == key[1])
        name = H("name", s.sid, s.V, key)
        s.host.store(s.e, name=name, rec=n.record(s.r), key=key, setting=t["setting"], s=s.key[:n1].copy(), hashes=s.told and n.part("list stored", s.told))
        return "certificate", name, key, s.host.sign(s.e, "certificate", n.task(t), public(*key), name)

    @step()
    def vote(s): s.at("product", "fold", "view", "ends", "complained"); return s.echo("vote")

    @step("tags")
    def voted(s, tags):
        s.at("vote")
        s.count(tags, lambda i: None, s.r["T"])
        s.stage = "over"
        return "shown", s.sigma, s.keyed, s.seeds
