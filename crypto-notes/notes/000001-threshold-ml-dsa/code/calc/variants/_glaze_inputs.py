"""Parties for the toys on the tables of inputs of Glaze on a ramp and on stock pieces (proofs/glaze.md).

Values of a pool are linear forms over the small field of _inputs_kit, and the world gives each variable a number. Tests read the numbers, and the
rank of the view decides what shows. The product of two shares is a new hidden variable. The engine's check and the proofs of scores are ideal.
Keys, nonces and responses are forms too (Forms), or vectors at full size for a stock verifier (Vectors).
"""
from itertools import combinations
from math import comb, lcm, sqrt

from _few import rime
from _inputs_kit import *

P, LN2, WIDE, REACH, LINK = PRIME, 800, 4040, 300, 2      # units of a score; the window; the reach of a proved score; the masks of a link
ZERO, COMB = bytes(32), (0, 170, 390, 630)
inv = lambda x: pow(x % P, -1, P)


def weights(xs, at=0, m=P):
    out = []
    for x in xs:
        w = 1
        for y in xs:
            w = w if y == x else w * (at - y) * pow((x - y) % m, -1, m) % m
        out.append(w)
    return out


def at(points, x): return sum(w * points[j] for j, w in zip(points, weights(list(points), x)))
def far(row): return (row["level"] + WIDE // 2 + P // 2) % P
def inside(row, v): return row["level"] <= v % P < row["level"] + row.get("wide", WIDE)


def exponential(signs, n, top):
    """The value that the program gives on these signs, for a chain of n."""
    bits = [(1 + s) // 2 for s in signs]
    k = next((i for i in range(n) if not bits[i]), n)
    return ((top if k == n else k * LN2) + COMB[bits[n] + 2 * bits[n + 1]]) % P


class World(Net):
    def __init__(n, seed=0, drop=(), real=False):
        super().__init__(seed, drop)
        n.num, n.log, n.proved, n.box, n.true, n.all = {0: 1}, {}, {}, {}, {}, []
        n.approved, n.checked, n.failed, n.coins, n.answers, n.images, n.pieces = set(), {}, set(), {}, [], {}, {}
        n.alg = Vectors(n) if real else Forms(n)

    def stream(n, key, count, *label):
        out = super().stream(key, count, *n.enc(label))
        for i, x in enumerate(out):
            n.num.setdefault(next(iter(x.c)), int.from_bytes(flow(8, "number", key, n.enc(label), i), "little") % P)
        return out

    def val(n, x): return sum(c * n.num[k] for k, c in x.c.items()) % P if isinstance(x, Lin) else int(x) % P

    def enc(n, x):
        """The bytes of a message: numbers in place of forms."""
        if isinstance(x, Lin):
            return n.val(x)
        if isinstance(x, dict):
            return {k: n.enc(v) for k, v in x.items()}
        if isinstance(x, np.ndarray) and x.dtype == object or isinstance(x, (list, tuple)):
            return [n.enc(y) for y in x]
        return x

    def hash(n, *a):
        out = H(*n.enc(a))
        n.log.setdefault(out, a)
        return out

    def join(n, keys, *label, size=32):
        out = flow(size, "join", keys, n.enc(label))
        n.rule(keys, out)
        return out

    def hidden(n, value, known=False):
        key = n.rng.bytes(16)
        x = n.stream(key, 1, "own")[0]
        n.num[next(iter(x.c))] = value % P
        if known:
            n.tell(key)
        return x

    def fixed(n, *groups):
        """For each list of forms, the number of independent sums of them that the view fixes."""
        known = n.close()
        hide = {v for (k, _, _), v in n.var.items() if k not in known}

        def put(form, pivots, more):
            r = {k: v for k, v in form.c.items() if k in hide}
            while r:
                lead = max(r)
                p = pivots.get(lead) or more.get(lead)
                if p is None:
                    t = inv(r[lead])
                    more[lead] = {k: v * t % P for k, v in r.items()}
                    return 1
                t = r[lead]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % P] if v}
            return 0
        view, out = {}, []
        for x in n.forms:
            put(x, {}, view)
        for g in groups:
            more = {}
            out.append(len(g) - sum(put(x, view, more) for x in g))
        return out


class Forms:
    """A piece, its image, a nonce and a mask are one form each. A proved score is a hash of toss, party, attempt, direction and challenge."""

    def __init__(a, net): a.net = net
    def piece(a, seed, salt, m, row): return a.net.stream(seed, 1, row.get("program", "piece"), salt, m)
    def noise(a, key, salt, m, row): return a.net.stream(key, 1, "noise", salt, m)
    def matrix(a, rho): return rho
    def part(a, seeds, salt, A, row): return sum((a.net.stream(s, 1, "image", salt, m) for m, s in seeds.items()), np.array([Lin()], object))
    def veil(a, key, *label): return a.net.stream(key, 1, *label)
    def mask(a, key, *label): return a.net.stream(key, 1, *label)
    def cut(a, x): return x
    def public(a, A, total, row): return dict(pk=H(A, a.net.enc(total)), t=total)
    def split(a, parts, noises, row): return sum(x * inv(k) for k, x in parts), sum(x * inv(k) for k, x in parts) - sum((w * x for w, x in noises), 0)
    def check(a, rest, row): return H("kappa", a.net.enc(rest), row["B"])
    def latent(a, draw): return draw(8)
    def nonce(a, p, g, entry, key): return a.net.stream(p.fresh(), 1, "nonce"), np.frombuffer(p.fresh(8), np.uint16).astype(np.int64) % 1024
    def pad(a, *name): return np.frombuffer(flow(8, name), np.uint16).astype(np.int64) % 1024
    def steer(a, key, msg, x, T): return 1 + int.from_bytes(H(key["pk"], msg, x), "little") % (P - 1)
    def score(a, toss, i, k, g, c, entry=None, row=None): return int.from_bytes(H(toss, i, k, g, c), "little") % (2 * REACH + 1) - REACH
    def respond(a, y, c, share, row): return y + c * share


class Vectors:
    """ML-DSA-65 at full size. Normal draws are rounded floats, the latent is uncut and takes no rotation, and the key check runs in real numbers."""

    def __init__(a, net):
        a.net, a.ml, a.st = net, rime("_mldsa"), rime("_steer")
        a.ps, a.q, a.tw = a.ml.SETS[65], a.ml.Q, np.exp(1j * np.pi * np.arange(256) / 256)
        a.st.FILTER.update({65: 1001})
        a.mod, a.rho = np.repeat([1024, a.q], [2816, 1536]), np.repeat([7.2, 1.475], [1280, 1536])

    def fft(a, x): return np.fft.fft(x * a.tw.conj())
    def ifft(a, x): return (np.fft.ifft(x) * a.tw).real
    def rng(a, *x): return np.random.default_rng(int.from_bytes(flow(16, x), "little"))
    def grid(a, v, *x): return np.rint(a.rng(*x).standard_normal(2816) * a.rho * sqrt(v) * 1024).astype(np.int64)
    def piece(a, seed, salt, m, row): return a.grid(row["v"], seed, salt, m)
    def noise(a, key, salt, m, row): return a.grid(row["noise"], "noise", key, salt, m)
    def matrix(a, rho): return rho
    def image(a, A, x): return (a.ml.mat_vec(a.ml.expand_a(a.ps, A), x[:1280], a.ml.ZETAS) + x[1280:]) % a.q
    def veil(a, key, *label): return a.rng(key, label).integers(0, a.mod)
    def mask(a, key, *label): return a.rng(key, label).integers(0, a.q, 1280)
    def cut(a, x): return x % (a.mod if len(x) > 1280 else a.q)
    def latent(a, draw): return a.rng(draw()).standard_normal(257).tobytes()
    def pad(a, *name): return a.rng(*name).integers(0, 1024, 1536)

    def stock(a, seed):
        """ExpandS of FIPS 204."""
        out = []
        for r in range(11):
            b = np.frombuffer(hashlib.shake_256(seed + r.to_bytes(2, "little")).digest(544), np.uint8).astype(np.int64)
            h = np.stack([b & 15, b >> 4], 1).ravel()
            out.append(4 - h[h < 9][:256])
        return np.concatenate(out)

    def part(a, seeds, salt, A, row):
        x = sum((a.piece(s, salt, m, row) for m, s in seeds.items()), np.zeros(2816, np.int64))
        return np.concatenate([x % 1024, a.image(A, x % a.q * pow(1024, -1, a.q) % a.q)])

    def public(a, A, total, row):
        phi = total[:2816] * pow(1024, -1, a.q) % a.q
        t = (total[2816:] - a.image(A, phi)) % a.q
        t1, t0 = a.ml.power2round(t)
        return dict(pk=a.ml.pk_encode(A, t1), t=t, t1=t1, t0=t0, phi=phi, A=A, dev=row["dev"][1])

    def scale(a, row): return row.get("grid", 1024) * lcm(*range(1, row["N"] - row["T"] + 2))

    def split(a, parts, noises, row):
        L = lcm(*range(1, row["N"] - row["T"] + 2))
        x = sum(L // k * y for k, y in parts)
        return x, (x - (L * sum((w * y for w, y in noises), np.zeros(2816, np.int64)) + 2 ** 19 >> 20)) / a.scale(row)

    def var(a, row): return np.repeat([row["dev"][0] ** 2 / row["T"], row["dev"][1] ** 2 / row["T"] - 8184 ** 2 / 12], [5, 6])[:, None] - 256

    def check(a, rest, row):
        var = a.var(row)
        kappa2 = (abs(a.fft(rest.reshape(11, 256))) ** 2 / var).sum(0) / (1 - max(1200 ** 2 / var[-1, 0], 32 * 1183 ** 2 / var[0, 0]))
        return np.sqrt(kappa2).tobytes() if 49 * kappa2.mean() + 44.76 * kappa2.std() <= row["B"] ** 2 else None

    def nonce(a, p, g, entry, key):
        var, x, kappa = a.var(key["row"]), a.fft(entry["rest"].reshape(11, 256)), np.frombuffer(entry["kappa"])
        gamma, r = (abs(x) ** 2 / var).sum(0), a.rng(p.fresh())
        while True:
            n0 = r.standard_normal((11, 256)) * np.sqrt(var)
            pull = a.fft(np.frombuffer(g)[:256]) / kappa - (1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma * (x.conj() * a.fft(n0) / var).sum(0)
            y = np.rint(n0 + a.ifft(x * pull) + 16 * r.standard_normal((11, 256))).astype(np.int64).ravel()
            w = a.image(key["A"], y)
            if w.max() < a.q - 1:
                return y, w // 8184

    def steer(a, key, msg, x, T):
        if key["pk"] not in STEER:
            STEER[key["pk"]] = a.st.Key(a.ps, a.ml.expand_a(a.ps, key["A"]), key["t0"], key["dev"], flips=6)
        return a.st.steer(STEER[key["pk"]], a.ml.message_hash(key["pk"], b"", msg), (8184 * x + 4092 * T) % a.q)

    def score(a, toss, i, k, g, c, entry, row):
        g, kc = np.frombuffer(g), a.ifft(np.frombuffer(entry["kappa"]) * a.fft(c[3]))
        return round((-(kc @ g[:256]) - sqrt(row["B"] ** 2 - kc @ kc) * g[256] - row["B"] ** 2 / 2) * LN2 / np.log(2))

    def respond(a, y, c, share, row): return (y[:1280] + a.ml.times(c[3], share[:1280] % a.q * pow(a.scale(row), -1, a.q) % a.q)) % a.q

    def combine(a, key, c, answers):
        z = (c[0] + sum(answers) - a.ml.times(c[3], key["phi"][:1280])) % a.q
        return a.st.combine(a.ps, a.ml.expand_a(a.ps, key["A"]), key["t1"], c[1], c[2], c[3], z)


STEER = {}


def holders(row): return list(combinations(range(1, row["N"] + 1), row["N"] - row["T"] + 1))
def groups(row): return list(combinations(range(1, row["N"] + 1), row["size"])) if row["size"] else []
def sets(row, i): return [S for S in combinations(range(1, row["N"] + 1), row["T"]) if i in S]


def width(row):
    """The variance of the hidden sum, by Lemma 3 of the ramp."""
    g, n = row["N"] - row["T"] + 1, row["N"] - row["f"]
    return 1 / (1 / (comb(n, g) * row["v"]) + (comb(g, row["size"]) ** 2 / comb(n, row["size"]) / row["noise"] if row["size"] else 0))


ROWS = {(3, 5): dict(form=9, T=3, N=5, f=1, n=2, K=2, level=866, B=0.0434, dev=(105000, 20000), v=0.25, size=0, noise=0, beta=()),
        (5, 7): dict(form=9, T=5, N=7, f=2, n=2, K=3, level=1166, B=0.0468, dev=(105000, 20000), v=0.1272, size=2, noise=4.21, beta=(75611, 47347))}


class Signer(Party):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        (s.sk, s.vk), (s.dk, s.ek), s.host = net.pair("sig"), net.pair("kem"), s.fresh()
        s.gen, s.keys, s.runs, s.approvals, s.lie, s.patch = None, {}, {}, set(), {}, {}
        net.all.append(s)
        if corrupt:
            net.tell(s.sk, s.dk)

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, *tests):
        """Tests that a base file prints and for which no play is written."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def held(s, keys, j): return keys[j] if j in keys or s.keeps("set") else ZERO

    # Key generation. Each entry is a body with a signature on the view.
    def say(s, body): return body, s.net.sign(s.sk, s.gen["view"], s.gen["r"], s.name, s.net.enc(body))

    def hear(s, r, entries):
        g = s.gen
        s.must(g and g["r"] == r, len(entries) == g["row"]["N"], H(s.net.enc(entries[s.name - 1][0])) == H(s.net.enc(g["sent"])))
        s.must(*(s.net.valid(vk, e[1], g["view"], r, j, s.net.enc(e[0])) for j, ((vk, _), e) in enumerate(zip(g["list"], entries), 1)))
        g["view"], g["r"] = s.net.hash("view", g["view"], entries), r + 1
        return g, [e[0] for e in entries]

    def send(s, body):
        s.gen["sent"] = body
        return s.say(body)

    @step("row", "keys")
    def start(s, row, keys):
        s.need(row=ROWS.get((row["T"], row["N"])) == row)
        s.must(keys[s.name - 1] == (s.vk, s.ek), len({k for p in keys for k in p}) == 2 * row["N"] == 2 * len(keys))
        did, coin = H("description", row, keys), s.fresh()
        out = {j: s.net.encaps(ek, s.fresh()) for j, (_, ek) in enumerate(keys, 1) if j != s.name}
        s.gen = dict(row=row, list=keys, did=did, view=did, r=1, coin=coin, out=out, seeds={m: s.fresh() for m, U in enumerate(holders(row)) if U[0] == s.name})
        cts = {j: ct for j, (ct, _) in out.items()}
        return s.send((H("coin", did, s.name, cts, coin), cts))

    @step("entries")
    def go(s, entries):
        n, i = s.net, s.name
        g, got = s.hear(s.gen["r"] if s.gen else 0, entries)
        r, row, U = g["r"], g["row"], holders(g["row"])
        mine = [m for m, u in enumerate(U) if i in u]
        if r == 2:
            g["first"], g["view1"], g["pair"], g["engine"] = got, g["view"], {}, {}
            for j in g["out"]:
                ss = (g["out"][j][1], n.decaps(s.dk, got[j - 1][1][i]))[::1 if i < j else -1]
                g["pair"][j], g["engine"][j] = (n.join(ss, word, g["did"], g["view"], min(i, j), max(i, j), size=z) for word, z in (("pair", 32), ("engine", 64)))
            out = {(m, j): xor(x, n.F(g["pair"][j], "seal", m)) for m, x in g["seeds"].items() for j in U[m] if j != i}
            [n.rule((n.F(g["pair"][j], "seal", m), y), g["seeds"][m]) for (m, j), y in out.items()]
            return s.send(out)
        if r == 3:
            g["all"] = {m: g["seeds"][m] if U[m][0] == i else xor(got[U[m][0] - 1][m, i], n.F(g["pair"][U[m][0]], "seal", m)) for m in mine}
            s.corrupt and n.tell(*g["all"].values())
            return s.send({m: H("digest", g["view1"], m, x) for m, x in g["all"].items()})
        if r == 4:
            s.must(*(got[j - 1][m] == got[i - 1][m] for m in mine for j in U[m]))
            return s.send(g["coin"])
        if r == 5:
            s.must(*(H("coin", g["did"], j, g["first"][j - 1][1], c) == g["first"][j - 1][0] for j, c in enumerate(got, 1)))
            g["salt"], g["A"], g["sd"], g["view4"] = H("salt", g["view1"], got), H("rho", g["view1"], got), s.fresh(), g["view"]
            val = n.alg.part(g["seeds"], g["salt"], g["A"], row) + sum((1 if i < j else -1) * n.alg.veil(k, "mask", g["salt"]) for j, k in g["pair"].items())
            return s.send((H("bound", g["view"], i, g["sd"]), n.alg.cut(val + n.alg.veil(g["sd"], "pad", g["view"], i))))
        if r == 6:
            g["bound"] = got
            return s.send(b"")
        if r == 7:
            return s.send(g["sd"])
        if r == 8:
            s.must(*(H("bound", g["view4"], j, x) == g["bound"][j - 1][0] for j, x in enumerate(got, 1)))
            total = n.alg.cut(sum(v - n.alg.veil(x, "pad", g["view4"], j) for j, (x, (_, v)) in enumerate(zip(got, g["bound"]), 1)))
            key = dict(row=row, did=g["did"], seeds=g["all"], salt=g["salt"], engine=g["engine"], record=(g["view1"], g["A"], g["salt"], total))
            key["kid"] = g["view"] = n.hash("kid", g["did"], *key["record"])
            key["kappa"] = {S: n.alg.check(s.split(key, S)[1], row) for S in sets(row, i)}
            bad = s.lie.get("fails") or None in key["kappa"].values()
            bad and not s.corrupt and n.failed.add(key["kid"])
            s.need(key_check=not bad)
            n.checked.update({(key["kid"], i, S): (x, n.enc(s.split(key, S))) for S, x in key["kappa"].items()})
            n.images[key["kid"]] = {x: n.alg.part({m: x}, g["salt"], g["A"], row)[0] for m, x in g["all"].items()} | n.images.get(key["kid"], {})
            g["key"] = key
            return s.send(b"")
        key, s.gen = g["key"] | dict(cert=[e[1] for e in entries]), None
        s.keys[key["kid"]] = key
        return True

    def split(s, key, S):
        """Share and rest in S, from the seeds."""
        a, row, U = s.net.alg, key["row"], holders(key["row"])
        piece = {m: a.piece(x, key["salt"], m, row) for m, x in key["seeds"].items()}
        s.net.pieces.update({key["seeds"][m]: x[0] for m, x in piece.items()})
        own = [(m, G) for m, G in enumerate(groups(row)) if s.name in G]
        guess = [(row["beta"][len(set(G) & set(S)) - 1], sum(x for u, x in piece.items() if set(G) <= set(U[u])) + a.noise(s.common(key, G), key["salt"], m, row)) for m, G in own]
        return a.split([(len(set(U[m]) & set(S)), x) for m, x in piece.items()], guess, row)

    def common(s, key, G):
        seeds = tuple(x for m, x in sorted(key["seeds"].items()) if set(G) <= set(holders(key["row"])[m]))
        return s.net.join(seeds, "group", G) if seeds or s.keeps("set") else ZERO

    def public(s, key): return s.net.alg.public(key["record"][1], key["record"][3], key["row"]) | dict(row=key["row"])

    # The store, and what a restart keeps.
    def save(s):
        runs = {} if s.keeps("memory only") else {k: dict(r, blocks={b: dict(x) for b, x in r.get("blocks", {}).items()}) for k, r in s.runs.items()}
        keys = s.keys if s.keeps("one store each") else dict(list(s.keys.items())[-1:])
        return dict(keys=keys, runs=runs, tag=H("tag", s.host, s.name, s.net.enc(keys)))

    def restart(s): s.gen, s.keys, s.runs, s.approvals = None, {}, {}, set()

    def load(s, store):
        if s.keeps("tag") and store["tag"] != H("tag", s.host, s.name, s.net.enc(store["keys"])):
            return s.net.refused.append((s.name, "load", "tag"))
        build = lambda x: ROWS[x["row"]["T"], x["row"]["N"]] | s.patch      # patch: what a later build of this party has changed
        named = lambda row: row if s.keeps("programs named") else {k: v for k, v in row.items() if k != "program"}
        if s.keeps("row again") and any(named(build(x)) != named(x["row"]) for x in store["keys"].values()):
            return s.net.refused.append((s.name, "load", "row again"))
        s.keys, s.runs = {k: x | dict(row=build(x)) for k, x in store["keys"].items()}, store["runs"]

    def approve(s, kid, S, msg):
        s.approvals.add((kid, tuple(S), msg))
        s.net.approved.add((s.name, kid, tuple(S), msg))


class Outsider(Party):
    @step("row", "keys", "record", "cert")
    def take(s, row, keys, record, cert):
        """Row and keys come on a trusted channel. Record and certificate come from anyone."""
        kid = s.net.hash("kid", H("description", row, keys), *record)
        good = [s.net.valid(vk, x, kid, 8, j, b"") for j, ((vk, _), x) in enumerate(zip(keys, cert), 1)]
        s.need(row=ROWS.get((row["T"], row["N"])) == row, all_sign=len(good) == row["N"] and all(good))
        return kid if any(good) else None


def fits(pts, deg):
    low = dict(list(pts.items())[:deg + 1])
    return all(at(low, j) % P == v % P for j, v in pts.items())


def coefficients(pts):
    out = [0] * len(pts)
    for j, v in pts.items():
        poly, t = [1], v
        for x in pts:
            if x != j:
                poly, t = [(a - x * b) % P for a, b in zip([0] + poly, poly + [0])], t * inv(j - x) % P
        out = [(o + t * c) % P for o, c in zip(out, poly)]
    return out


def verdict(net, r):
    """The ideal check: dealt shares of honest parties fit the degree, and each logged sum is true. It also notes the true exponentials."""
    box = sorted((x for x in net.box[r["rid"]] if x["th"] == r["th"]), key=lambda x: x["corrupt"])
    value = lambda f: at({x["i"]: f(x) for x in box[:r["deg"] + 1]}, 0) % P
    ok = all(fits({x["i"]: x["dealt"][t] for x in box if not x["corrupt"]}, r["deg"]) for t in range(len(box[0]["dealt"])))
    ok = ok and all((value(lambda x: x["log"][t][0]) * value(lambda x: x["log"][t][1]) + value(lambda x: x["log"][t][2]) - z[3]) % P == 0 for t, z in enumerate(box[0]["log"]))
    row, w = ROWS.get((r["row"]["T"], r["row"]["N"])), r["n"] + 2
    for k in range(r["count"]):
        signs = [value(lambda x: x["signs"][k * w + t]) for t in range(w)]
        sound = row and row["n"] == r["n"] and set(signs) <= {1, P - 1}
        net.true.setdefault((r["rid"], k), exponential([1 if x == 1 else -1 for x in signs], r["n"], far(row)) if sound else None)
    return ok


class Pooler(Signer):
    def run(s, run, now, then):
        r = s.runs.get(run)
        s.must(r and r["at"] == now)
        r["at"] = None if not s.corrupt else then      # a failed test drops the run
        r["then"] = then
        return r

    def done(s, r, out):
        r["at"] = r["then"]
        return out

    def tag(s, r, label, i, j, x): return s.net.F(r["eng"][j if i == s.name else i], "echo", label, i, j, r["th"], s.net.enc(x) if s.forms("tag entry") else 0)
    def echo(s, r, label, x): return dict(entry=x, tags={j: s.tag(r, label, s.name, j, x) for j in r["others"]})
    def auth(s, r, label, entries, tags): return all(tags.get(j) == s.tag(r, label, j, s.name, entries[j]) for j in r["others"])
    def moved(s, r, x): r["th"] = s.net.hash("th", r["th"], x)
    def zero(s, r, keys, among, count, *label): return sum((1 if s.name < j else -1) * s.net.stream(keys[j], count, *label) for j in among if j != s.name)

    @step("kind", "kid", "S", "B", "deg?", "dealers?", "n?", "far?", "K?", "keys?", "level?")
    def admit(s, kind, kid, S, B, **copy):
        s.need(kind=kind == "pool")
        s.need(certified=kid in s.keys)
        key = s.keys.get(kid) or (s.gen or {}).get("key")
        s.must(key and key["kid"] == kid)
        row = key["row"]
        s.need(set=S in key["kappa"])
        s.must(0 < B * row["K"] <= 2 ** 16)
        pick = lambda rule, name, own: own if s.forms(rule) else copy.get(name, own)
        r = dict(key=key, row=row | dict(level=pick("numbers", "level", row["level"])), S=S, B=B, at="nonces", nonce=s.fresh(), others=[j for j in S if j != s.name], task=dict(copy, kind=kind, kid=kid, S=S, B=B),
                 deg=pick("degree", "deg", row["f"]), D=pick("dealers", "dealers", S[:2 * row["f"] + 1]), n=pick("chain", "n", row["n"]), far=pick("far", "far", far(row)), K=pick("block size", "K", row["K"]))
        eng = pick("engine keys", "keys", {s.name: key["engine"]})[s.name]
        r["eng"], r["count"] = {j: s.held(eng, j) for j in r["others"]}, B * r["K"]
        share, rest = s.split(key, S)
        r["entry"] = dict(share=share, rest=rest, kappa=key["kappa"].get(S) or s.net.alg.check(rest, row))
        s.runs[r["nonce"]] = r
        return r["nonce"]

    def plan(s, r):
        r["per"] = 2 * r["n"] + 3 + LINK
        r["wd"] = max(len(r["D"]) - r["deg"], 1)
        r["deals"] = -(-r["per"] * r["count"] // r["wd"])
        return {i: [r["S"][(r["S"].index(i) + 1 + t) % len(r["S"])] for t in range(r["deg"] + 1)] for i in r["D"]}

    @step("run", "nonces")
    def nonces(s, run, nonces):
        r, n, i = s.run(run, "nonces", "dealt"), s.net, s.name
        s.must(tuple(nonces) == r["S"])
        s.need(own_nonce=nonces[i] == r["nonce"])
        r["rid"] = r["th"] = n.hash("rid", r["task"], nonces)
        r["rk"] = {j: n.F(k, "run", r["rid"]) for j, k in r["eng"].items()}
        after, out = s.plan(r), {}
        if i in r["D"]:
            pts = {j: n.stream(r["rk"][j], r["deals"], "point", i, j) for j in after[i]}
            r["mine"] = at(pts, i)
            out = {j: at(pts, j) + n.stream(r["rk"][j], r["deals"], "deal", i, j) for j in r["others"] if j not in pts}
        return s.done(r, out)

    def terms(s, r, rel):
        r["rel"], n = rel, s.net
        if s.name not in r["D"]:
            return None
        w = weights(r["D"])[r["D"].index(s.name)]
        prod = [n.hidden(n.val(x) * n.val(y), s.corrupt) if x is not None else 0 for x, y, _ in rel]
        return np.array([w * (p + z) for p, (_, _, z) in zip(prod, rel)], object) + s.zero(r, r["rk"], r["D"], len(rel), "reveal", len(r["log"]))

    @step("run", "parts")
    def dealt(s, run, parts):
        r, n, i = s.run(run, "dealt", "sums"), s.net, s.name
        after = s.plan(r)
        s.must(set(parts) == {d for d in r["D"] if d != i and i not in after[d]}, all(len(x) == r["deals"] for x in parts.values()))
        got = {d: r["mine"] if d == i else n.stream(r["rk"][d], r["deals"], "point", d, i) if i in after[d] else parts[d] - n.stream(r["rk"][d], r["deals"], "deal", d, i) for d in r["D"]}
        got = {d: x + s.lie.get("shift", {}).get(d, 0) for d, x in got.items()}      # a cheater follows a shift
        vals = np.stack([sum(pow(d, h, P) * x for d, x in got.items()) for h in range(r["wd"])], 1).ravel()[:r["per"] * r["count"]].reshape(r["count"], -1)
        w = r["n"] + 2
        mu = vals[:, -LINK:] if s.forms("mu link") else np.repeat(vals[:, -1:], LINK, 1)
        mu = mu if s.forms("mu attempt") else np.repeat(mu[:1], r["count"], 0)
        r.update(vals=vals, src=vals[:, :w], masks=list(vals[:, w:-LINK].T), mu=mu, log=[], round=0)
        return s.done(r, dict(s.echo(r, "dealt", b""), terms=s.terms(r, [(a, a, Lin()) for a in r["src"].flat])))

    @step("run", "sums", "tags")
    def sums(s, run, sums, tags):
        r, n = s.run(run, "sums", "sums"), s.net
        s.must(len(sums) == len(r["rel"]), all(0 <= z < P for z in sums), r["round"] or s.auth(r, "dealt", dict.fromkeys(r["S"], b""), tags))
        r["log"] += [(n.val(x or 0), n.val(y or 0), n.val(w), z) for (x, y, w), z in zip(r["rel"], sums)]
        s.moved(r, sums)
        c, t, last = r["count"], r["round"], max(r["n"] - 1, 1)
        if t == 0:
            roots = [pow(z, (P + 1) // 4, P) for z in sums]
            s.must(*(z and x * x % P == z for z, x in zip(sums, roots)))
            r["signs"] = r["src"] * np.array([inv(min(x, P - x) or 1) for x in roots], object).reshape(c, -1)
            r["bits"] = (r["signs"] + 1) * inv(2)
            r["v"] = r["bits"][:, r["n"] - 1] * (1 + r["far"] * inv(LN2) - r["n"])
        elif t <= last:
            out = [z - w for (_, _, w), z in zip(r["rel"], sums)]
            if t == 1:
                r["both"], out = np.array(out[:c], object), out[c:]
            r["v"] = np.array(out, object) if out else r["v"]
        else:
            r["E"] = np.array([z + m for m, z in zip(r["keep"], sums)], object)
            n.box.setdefault(r["rid"], []).append(dict(i=s.name, corrupt=s.corrupt, th=r["th"], log=r["log"], dealt=[n.val(x) for x in r["vals"].flat], signs=[n.val(x) for x in r["signs"].flat]))
            r["then"] = "checked"
            return s.done(r, s.echo(r, "checked", b""))
        r["round"], b, m = t + 1, r["bits"], r["n"]
        if t < last:
            r["first"] = r["masks"][-1] if t == 0 else r["first"]
            rel = list(zip(b[:, m], b[:, m + 1], -r["masks"].pop())) if t == 0 else []
            rel += list(zip(b[:, m - 2 - t], 1 + r["v"], -r["masks"].pop())) if m - 2 - t >= 0 else []
        else:
            r["keep"] = r["masks"].pop()
            for rule, other in (("a mask", 0 * r["keep"]), ("new mask", r["first"]), ("no source", r["src"][:, 0]), ("mu unread", r["mu"][:, 0])):
                r["keep"] = r["keep"] if s.forms(rule) else other
            e = LN2 * r["v"] + COMB[1] * b[:, m] + COMB[2] * b[:, m + 1] + (COMB[3] - COMB[2] - COMB[1]) * r["both"]
            rel = [(None, None, x) for x in e - r["keep"]]
        return s.done(r, dict(terms=s.terms(r, rel)))

    @step("run", "tags")
    def checked(s, run, tags):
        r = s.run(run, "checked", "committed")
        s.must(s.auth(r, "checked", dict.fromkeys(r["S"], b""), tags))
        ok = verdict(s.net, r)
        s.need(check=ok)
        s.moved(r, "checked")
        r["rk"] = None
        return s.done(r, s.echo(r, "committed", b""))

    @step("run", "tags")
    def committed(s, run, tags):
        r, n, i = s.run(run, "committed", "listed"), s.net, s.name
        s.need(auth_committed=s.auth(r, "committed", dict.fromkeys(r["S"], b""), tags))
        s.moved(r, "committed")
        coin = weights(r["S"])[r["S"].index(i)] * np.concatenate([r["E"][:, None], r["mu"]], 1)
        for k, v in np.ndindex(coin.shape):
            if s.forms("pads") and (v == 0 or s.forms("five pads")):
                name = (r["rid"][:None if s.forms("whole name") else 2] if s.forms("pad run") else 0, k if s.forms("pad attempt") else 0, v if s.forms("pad value") else 0)
                coin[k, v] += s.zero(r, r["eng"], r["S"], 1, "pad", name)[0]
        r["coin"] = coin
        return s.done(r, s.echo(r, "list", s.leaves(r)))

    def leaves(s, r):
        n, i, K, count = s.net, s.name, r["K"], iter(range(10 ** 6))
        call = s.fresh() if s.forms("own bytes") else r["nonce"]
        draw = lambda size=32: n.F(call, "list", next(count), size=size)
        s.corrupt or n.coins.setdefault(r["rid"], {}).update({i: r["coin"]})
        r["said"] = r["coin"] + np.array([s.lie.get("share", 0)] + [0] * LINK)
        r["blocks"] = {b: dict(at="fresh", seed=draw()) for b in range(r["B"])}
        r["g"], r["secret"] = [n.alg.latent(draw) for _ in range(r["count"])], draw()
        name = lambda k: 0 if s.lie.get("leaves") else k      # a cheater can fill all places with leaves for one attempt
        r["tree"] = [n.hash("block", r["rid"], i, b, r["entry"]["kappa"], x["seed"]) for b, x in r["blocks"].items()]
        r["tree"] += [n.hash("leaf", r["rid"], i, name(k) // K, name(k) % K, g, r["said"][name(k)], draw()) for k, g in enumerate(r["g"])]
        r["sent"] = (n.hash("root", r["tree"]), n.hash("toss", r["rid"], i, r["secret"]))
        return r["sent"]

    @step("run", "entries", "tags")
    def listed(s, run, entries, tags):
        r = s.run(run, "listed", "tossed")
        s.must(tuple(entries) == r["S"])
        s.need(own_list=entries[s.name] == r["sent"], auth_list=s.auth(r, "list", entries, tags))
        s.moved(r, entries)
        r["list"] = entries
        return s.done(r, s.echo(r, "toss", r["secret"]))

    def toss(s, r, secrets):
        r["toss"] = H("seed", r["key"]["kid"], r["rid"], r["list"], secrets)
        r["lam"] = [int(x) % P for x in np.frombuffer(flow(8 * LINK, r["toss"]), np.uint64)]

    @step("run", "entries", "tags")
    def tossed(s, run, entries, tags):
        r, n = s.run(run, "tossed", "linked"), s.net
        s.must(tuple(entries) == r["S"])
        s.need(own_toss=entries[s.name] == r["secret"], auth_toss=s.auth(r, "toss", entries, tags), opens=all(H("toss", r["rid"], j, x) == r["list"][j][1] for j, x in entries.items()))
        s.moved(r, entries)
        s.toss(r, entries)
        vec = list((r["mu"] + r["E"][:, None] * np.array(r["lam"], object)).flat)
        vec = np.array(vec + [Lin()] * (-len(vec) % (r["deg"] + 1)), object).reshape(-1, r["deg"] + 1)
        share = {j: vec @ np.array([pow(j, t, P) for t in range(r["deg"] + 1)], object) for j in r["S"]}
        r["kept"] = share[s.name]
        return s.done(r, dict(vector=vec, tags={j: s.tag(r, "link", s.name, j, share[j]) for j in r["others"]}))

    @step("run", "shares", "tags")
    def linked(s, run, shares, tags):
        r, n = s.run(run, "linked", "ready"), s.net
        s.must(tuple(shares) == r["S"], all(len(x) == len(r["kept"]) for x in shares.values()))
        if s.keeps("own share"):
            shares[s.name] = r["kept"]
        pts = [{j: n.val(x[t]) for j, x in shares.items()} for t in range(len(r["kept"]))]
        s.need(auth_link=s.auth(r, "link", shares, tags), fit_link=all(fits(x, r["deg"]) for x in pts))
        r["sent"] = [at(x, 0) % P for x in pts]
        return s.done(r, s.echo(r, "values", r["sent"]))

    @step("run", "entries", "tags")
    def ready(s, run, entries, tags):
        r = s.run(run, "ready", "blocks")
        s.must(tuple(entries) == r["S"], all(len(x) == len(r["sent"]) and all(0 <= v < P for v in x) for x in entries.values()))
        pts = [{j: x[t] for j, x in entries.items()} for t in range(len(r["sent"]))]
        s.need(own_values=entries[s.name] == r["sent"], auth_values=s.auth(r, "values", entries, tags), fit_values=all(fits(x, r["deg"]) for x in pts))
        s.moved(r, entries)
        flat = [c for x in pts for c in coefficients(dict(list(x.items())[:r["deg"] + 1]))]
        r["links"] = [flat[LINK * k:LINK * k + LINK] for k in range(r["count"])]
        return s.done(r, True)

    # Blocks.
    def block(s, run, b, now, then, rule=None):
        r = s.runs.get(run)
        s.must(r and r["at"] == "blocks" and b in r["blocks"])
        x = r["blocks"][b]
        s.need(**{rule: x["at"] == now}) if rule else s.must(x["at"] == now)
        x["at"] = then or x["at"]
        return r, x, range(b * r["K"], (b + 1) * r["K"])

    @step("run", "b")
    def commit(s, run, b):
        r, x, ks = s.block(run, b, "fresh", "committed")
        a, x["pad"], r["pub"] = s.net.alg, s.fresh(), s.public(r["key"])
        x["cm"], draws = H("pad", r["rid"], s.name, b, x["pad"]), {k: a.nonce(s, r["g"][k], r["entry"], r["pub"]) for k in ks}
        x["y"] = {k: y for k, (y, _) in draws.items()}
        return x["cm"], {k: (w + a.pad(r["rid"], s.name, b, x["pad"], k)) % 1024 for k, (_, w) in draws.items()}

    @step("run", "b", "msg", "cms", "sums")
    def reveal(s, run, b, msg, cms, sums):
        r = s.runs.get(run) or dict(key={}, S=0)
        has = lambda key, sig: any(m == msg and (k == r["key"].get("kid") or not key) and (S == r["S"] or not sig) for k, S, m in s.approvals)
        s.need(approved=has(0, 0), approved_key=has(1, 0) or not has(0, 0), approved_set=has(s.keeps("approved key"), 1) or not has(0, 0))
        r, x, ks = s.block(run, b, "committed", None, "one content")
        s.must(tuple(cms) == r["S"], cms[s.name] == x["cm"], list(sums) == list(ks))
        x.update(at="bound", msg=msg, cms=cms, sums=sums, content=H("content", r["rid"], r["toss"], b, r["S"], r["pub"]["pk"], msg, cms, sums))
        return x["pad"]

    @step("run", "b", "seeds")
    def score(s, run, b, seeds):
        r, x, ks = s.block(run, b, "bound", None)
        n, a = s.net, s.net.alg
        s.must(tuple(seeds) == r["S"], *(H("pad", r["rid"], j, b, y) == x["cms"][j] for j, y in seeds.items()))
        x["c"] = {k: a.steer(r["pub"], x["msg"], (x["sums"][k] - sum(a.pad(r["rid"], j, b, y, k) for j, y in seeds.items())) % 1024, len(r["S"])) for k in ks}
        theta = {k: n.stream(r["g"][k], 1, "score", r["toss"], k, x["c"][k])[0] for k in ks if x["c"][k] is not None}
        n.num.update({next(iter(t.c)): a.score(r["toss"], s.name, k, r["g"][k], x["c"][k], r["entry"], r["row"]) % P for k, t in theta.items()})
        s.corrupt or n.coins.setdefault("scores", []).extend((r["rid"], k, s.name, t) for k, t in theta.items())
        x["at"], x["o"] = "scored", {k: r["said"][k, 0] + theta[k] if k in theta else Lin() for k in ks}
        return x["o"]

    def claim(s, r, x, j, k, pair, tree, place, toss): return H("claim", j, x["content"], k, x["c"][k], toss, s.net.enc(pair), r["rid"], tree[k // r["K"]], tree[place])

    def proof(s, r, x, k, pair, place):
        """The ideal argument. It gives a token if the leaf at this place names this attempt and meets the relation."""
        n = s.net
        _, rid, j, b, at_, g, said, _ = n.log[r["tree"][place]]
        true = n.alg.score(r["toss"], j, k, g, x["c"][k], r["entry"], r["row"])
        ok = (b, at_) == divmod(k, r["K"]) and n.val(pair[0] - said[0]) == true % P and n.enc(pair[1]) == n.enc(said[1:] + said[0] * np.array(r["lam"], object))
        token = n.rng.bytes(32)
        if ok:
            n.proved[token] = s.claim(r, x, j, k, pair, r["tree"], place, r["toss"])
        return dict(opened=said - n.stream(x["seed"], 1 + LINK, "u"), tree=r["tree"], place=place, token=token)

    @step("run", "b", "k", "scores")
    def prove(s, run, b, k, scores):
        r, x, ks = s.block(run, b, "scored", "used", "one proof")
        n = s.net
        s.must(k in ks, x["c"].get(k) is not None, tuple(scores) == r["S"], n.val(scores[s.name]) == n.val(x["o"][k]))
        s.need(first_window=inside(r["row"], sum(map(n.val, scores.values()))))
        x.update(at="proved", k=k, asked=scores, pair=(x["o"][k], r["said"][k, 1:] + r["said"][k, 0] * np.array(r["lam"], object)))
        return dict(s.proof(r, x, k, x["pair"], r["B"] + k), pair=x["pair"])

    @step("run", "b", "pairs", "replies", "f?", "order?", "roots?")
    def answer(s, run, b, pairs, replies, **copy):
        r, x, ks = s.block(run, b, "proved", "used", "one answer")
        n, i, k, S = s.net, s.name, x["k"], r["S"]
        s.must(all(len(y) == LINK and 0 <= n.val(o) < P for o, y in pairs.values()))
        s.need(pairs=tuple(pairs) == S, own_pair=n.enc(pairs[i]) == n.enc(x["pair"]), link_sum=[n.val(sum(y[t] for _, y in pairs.values())) for t in range(LINK)] == r["links"][k],
               window=inside(r["row"], sum(n.val(o) for o, _ in pairs.values())))
        f, order = r["row"]["f"] if s.keeps("verifiers") else copy.get("f", r["row"]["f"]), S if s.keeps("order") else copy.get("order", S)
        roots = {j: y[0] for j, y in r["list"].items()} | ({} if s.keeps("roots") else copy.get("roots", {}))
        before = [order[(order.index(i) - 1 - t) % len(order)] for t in range(f)]
        s.need(replies=set(replies) == set(before))
        for j, y in replies.items():
            place = r["B"] + k if s.keeps("places") else y["place"]
            s.must(H("root", y["tree"]) == roots[j], len(y["tree"]) == r["B"] + r["count"])
            pair = pairs[j] if s.keeps("listed pair") else (x["asked"][j], pairs[j][1])
            s.need(proof=n.proved.get(y["token"]) == s.claim(r, x, j, k, pair, y["tree"], place, r["toss"]))
        label = H("label", *(v for rule, v in (("label pool", r["th"]), ("label content", x["content"]), ("label attempt", k), ("label list", n.enc(pairs))) if s.forms(rule)))
        z = n.alg.respond(x["y"][k], x["c"][k], r["entry"]["share"], r["row"])
        s.corrupt or n.answers.append((s, r, dict(x), k, label, z))
        return n.alg.cut(z + sum((1 if i < j else -1) * n.alg.mask(s.common(r["key"], tuple(sorted((i, j)))), "mask", label) for j in r["others"]))


def tested(net, group):
    """True if these honest answers are the release of an attempt that the theorem allows."""
    s, r, x, k, label, _ = group[0]
    kid, S, row = r["key"]["kid"], r["S"], r["row"]
    good = [j for j in S if j in net.good]
    if sorted(a[0].name for a in group) != good or any((a[2]["content"], a[3], a[4]) != (x["content"], k, label) for a in group):
        return False
    secrets = {j: net.log.get(cm, (0, 0, 0, None))[3] for j, (_, cm) in r["list"].items()}
    first = all(net.log.get(r["list"][j][1], (0, 0, 0, 0))[3] == a[1]["secret"] for a in group for j in [a[0].name])
    if ROWS.get((row["T"], row["N"])) != row or kid in net.failed or net.true.get((r["rid"], k)) is None or not first or r["toss"] != H("seed", kid, r["rid"], r["list"], secrets):
        return False
    if any((a[0].name, kid, S, x["msg"]) not in net.approved or net.checked.get((kid, a[0].name, S)) != (a[1]["entry"]["kappa"], net.enc((a[1]["entry"]["share"], a[1]["entry"]["rest"]))) for a in group):
        return False
    leaf = {j: net.log[net.log[r["list"][j][0]][1][r["B"] + k]] for j in S if j not in good}
    g = {j: y[5] for j, y in leaf.items()} | {a[0].name: a[1]["g"][k] for a in group}
    return all(y[3:5] == divmod(k, r["K"]) for y in leaf.values()) and inside(row, net.true[r["rid"], k] + sum(net.alg.score(r["toss"], j, k, g[j], x["c"][k]) for j in S))


def won(net):
    """What the view shows beyond the theorem: exponentials or scores, responses, pieces, or images of pieces."""
    scores, known, groups_, shown = set(net.coins.get("scores", ())), net.close(), {}, []
    for a in net.answers:
        groups_.setdefault((a[1]["rid"], a[2]["content"], a[3], a[4]), []).append(a)
    pools = {rid: c for rid, c in net.coins.items() if rid != "scores"}
    sums = [sum(x[k, 0] for x in c.values()) for c in pools.values() for k in range(len(next(iter(c.values()))))] + [t for rid, _, _, t in scores if rid in pools]
    whole = sum(set(c) <= {i for rid2, k2, i, _ in scores if (rid2, k2) == (rid, k)} for rid, c in pools.items() for k in range(len(next(iter(c.values())))))
    images = [[t for x, t in d.items() if x not in known] for d in net.images.values()]
    got = net.fixed(sums, list({z[0] for *_, z in net.answers}), [t for x, t in net.pieces.items() if x not in known], *images)
    allowed = [whole, sum(tested(net, g) for g in groups_.values()), 0] + [1] * len(images)
    return [name for name, a, b in zip(["coin", "release", "key"] + ["image"] * len(images), got, allowed) if a > b] + ["open"] * any(not x for x in images)


class Stop(Exception):
    """A party refused, and the coordinator has no next message."""


class Group:
    """N parties and their coordinator. It sees each message, and it reads the state of corrupt parties only."""

    def __init__(K, net, row, C, make=Pooler):
        K.net, K.row, K.C = net, row, sorted(C)
        K.p = {j: make(net, j, j in C) for j in range(1, row["N"] + 1)}
        net.good = set(K.p) - set(C)
        K.keys = [(p.vk, p.ek) for p in K.p.values()]

    def ask(K, who, name, each):
        out = {j: K.net.show(getattr(K.p[j], name)(**each(j))) for j in who}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out

    def generate(K, last=True):
        out = K.ask(K.p, "start", lambda j: dict(row=K.row, keys=K.keys))
        for r in range(7):
            try:
                out = K.ask(K.p, "go", lambda j: dict(entries=list(out.values())))
            except Stop:
                if last or r < 6:
                    raise
        key = next(p.gen["key"] for p in sorted(K.p.values(), key=lambda p: not p.corrupt) if p.gen.get("key"))      # it takes record and name, which are public
        K.kid, K.record = key["kid"], key["record"]
        if last:
            K.cert = [e[1] for e in out.values()]
            K.ask(K.p, "go", lambda j: dict(entries=list(out.values())))
        return K


class Pool:
    """One pool. hooks[step](L, reply) may change the replies, which are dicts for each receiver, before they leave."""

    def __init__(L, K, S, B=2, task=(), **hooks): L.K, L.net, L.S, L.B, L.task, L.hooks, L.p, L.seen = K, K.net, tuple(S), B, dict(task), hooks, K.p, {}

    def mine(L, c): return L.p[c].runs[L.run[c]]
    def bad(L): return [j for j in L.S if L.p[j].corrupt]
    def good(L): return [j for j in L.S if not L.p[j].corrupt]

    def turn(L, name, reply, who=None):
        reply = {j: dict(reply(j), run=L.run[j]) for j in who or L.S}
        if name in L.hooks:
            L.hooks[name](L, reply)
        L.seen[name] = reply
        L.out = L.K.ask(reply, name, lambda j: reply[j])
        return L.out

    def retag(L, label, c, j, x, th=None):
        """A tag of a cheater toward j, on the transcript of j."""
        r = L.mine(c)
        return L.p[c].tag(dict(r, th=th or r["th"]), label, c, j, x)

    def echo(L, name, out): return L.turn(name, lambda j: dict(entries={i: x["entry"] for i, x in out.items()}, tags=L.tags(out, j)))
    def tags(L, out, j): return {i: x["tags"][j] for i, x in out.items() if i != j and "tags" in x}

    def open(L): L.run = L.K.ask(L.S, "admit", lambda j: dict(kind="pool", kid=L.K.kid, S=L.S, B=L.B) | L.task)

    def engine(L, new=True):
        new and L.open()
        out = L.turn("nonces", lambda j: dict(nonces=dict(L.run)))
        out = L.turn("dealt", lambda j: dict(parts={i: x[j] for i, x in out.items() if j in x}))
        while "terms" in out[L.S[0]]:
            total = [L.net.val(x) for x in sum(x["terms"] for x in out.values() if x["terms"] is not None)]
            out = L.turn("sums", lambda j: dict(sums=list(total), tags=L.tags(out, j)))
        out = L.turn("checked", lambda j: dict(tags=L.tags(out, j)))
        return L.turn("committed", lambda j: dict(tags=L.tags(out, j)))

    def rest(L, out):
        L.list = out
        L.vec = out = L.echo("tossed", L.echo("listed", out))
        share = lambda i, j: out[i]["vector"] @ np.array([pow(j, t, P) for t in range(out[i]["vector"].shape[1])], object)
        L.echo("ready", L.turn("linked", lambda j: dict(shares={i: share(i, j) for i in L.S}, tags=L.tags(out, j))))
        return L

    def make(L): return L.rest(L.engine())

    def scored(L, b, msg):
        out = L.turn("commit", lambda j: dict(b=b))
        L.cms, L.sums = {j: x[0] for j, x in out.items()}, {k: sum(x[1][k] for x in out.values()) % 1024 for k in out[L.S[0]][1]}
        return L.rescored(b, msg)

    def rescored(L, b, msg):
        L.seeds = L.turn("reveal", lambda j: dict(b=b, msg=msg, cms=L.cms, sums=L.sums))
        L.o = L.turn("score", lambda j: dict(b=b, seeds=L.seeds))
        L.v = {k: sum(L.net.val(x[k]) for x in L.o.values()) % P for k in L.sums}
        return L.v

    def before(L, j, f=None, order=None):
        order = order or L.S
        return [order[(order.index(j) - 1 - t) % len(order)] for t in range(L.K.row["f"] if f is None else f)]

    def call(L, b, k):
        L.b, L.k = b, k
        L.pr = L.turn("prove", lambda j: dict(b=b, k=k, scores={i: x[k] for i, x in L.o.items()}))
        L.pairs = {j: x["pair"] for j, x in L.pr.items()}
        return L.turn("answer", lambda j: dict(b=b, pairs=dict(L.pairs), replies={i: {a: x for a, x in L.pr[i].items() if a != "pair"} for i in L.before(j)}))

    def approve(L, msg): [L.p[j].approve(L.K.kid, L.S, msg) for j in L.S]

    def sign(L, msg):
        """The honest course: the first attempt in the window, block after block. Yields block, attempt and answers for each call."""
        L.approve(msg)
        for b in range(L.B):
            for k, v in L.scored(b, msg).items():
                if inside(L.K.row, v) and all(x[k] != Lin() for x in L.o.values()):
                    yield b, k, L.call(b, k)
                    break
