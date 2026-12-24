"""Parts for glaze_shaped_inputs.py, the toy on Table A of proofs/glaze-shaped.md, and for glaze_shaped_signs.py: numbers of rows, algebra, dealer, hosts and signers."""
from functools import lru_cache
from math import ceil, log, sqrt

from scipy.stats import chi

from _glaze_inputs import Vectors
from _inputs_kit import *

Q, ZERO, LN2W = 8380417, bytes(32), 58966440806378323534486035691038621100
rng_of = lambda *x: np.random.default_rng(int.from_bytes(flow(16, x), "little"))
pad = lambda count, *name: np.frombuffer(flow(2 * count, name), np.uint16).astype(np.int64) % 1024
shift = lru_cache(None)(lambda toss, i, k: flow(1, "shift", toss, i, k)[0])


def follow(B, m1):
    """Follow of specs/glaze-joined.md on Glaze's scale, for B in units of 10^-5. Gives m0, b and C_t in units."""
    one, ln2, ms = 2 ** 120, 12786308645202655660, lambda x, y, s: (x * y + 2 ** (s - 1)) >> s
    m0 = -(-702 * B // 10 ** 6)
    S, inv = 6 * 9 ** 6 * 2 ** 128 // (m0 * ln2), LN2W * m0 // (6 * 9 ** 6)
    b, t = (S * B // 10 ** 5) >> 64, LN2W * m1 // (3 * 2 ** 22)
    B2, L, p = ms(b * inv >> 6, b * inv >> 6, 120), 0, t
    for i in range(1, 17):
        L, p = L + (-1) ** (i + 1) * (p // i), ms(p, t, 120)
    x = (257 * (L // 2) - B2 * one // (one + t) // 2 + 2 ** 55) >> 56
    y = abs(x) * 6 * 2 ** 37 // ln2
    return m0, b, (y + 1) // 2 * (1 if x >= 0 else -1), b * inv / 2 ** 126


class Small:
    """Four polynomials of degree 8, a latent of 9 values and a widening near 0.45, so that a few hundred releases show what a dropped rule leaks.
    omega^2 lies over t / (1 + t), as on the rows of Table 1, so the covariance of a nonce stays valid on a kappa that was formed at t = 0."""
    n, L, tau, spread, P, s, width, fine = 8, 4, 3, 2.0, 1000003, 6, 56.0, 16
    unit = 27.7 / 1000003

    def __init__(a):
        a.tw, a.ends = np.exp(1j * np.pi * np.arange(a.n) / a.n), np.concatenate([[2.0 ** -20], np.arange(1, 8) / 8, [1 - 2.0 ** -20]])
        e = chi.ppf(a.ends, a.n + 1) * 2 ** a.s
        a.low, a.high = np.floor(e[:-1]).astype(int), np.ceil(e[1:]).astype(int)

    def fft(a, x): return np.fft.fft(x * a.tw.conj())
    def ifft(a, x): return (np.fft.ifft(x) * a.tw).real
    def t(a, m1): return 2 ** (2 * a.s + 1) * a.unit * m1
    def var(a, row): return np.full((a.L, 1), row["dev"][0] ** 2 / row["T"] - 256.0)
    def omega(a, row): return 0.35
    def piece(a, seed, program=0): return (1 - 2 * program) * np.rint(rng_of(seed).standard_normal((a.L, a.n)) * a.width).astype(np.int64)
    def image(a, rho, x): return np.frombuffer(flow(64, "image", rho, x), np.uint32).astype(np.int64) % Q
    def public(a, rho, t): return dict(pk=H(rho, t))
    def cells(a, key, y): return a.image(key["rho"], y)[:4] % 1024, True
    def gamma(a, x, row): return (abs(a.fft(x)) ** 2 / a.var(row)).sum(0)

    def ball(a, ct):
        c = np.zeros(a.n, np.int64)
        c[np.argsort(np.frombuffer(ct, np.uint16)[:a.n], kind="stable")[:a.tau]] = [1 - 2 * (ct[31] >> i & 1) for i in range(a.tau)]
        return c

    def steer(a, key, msg, x, T): return a.pick(key["pk"], msg, x.tobytes())

    @lru_cache(4096)
    def pick(a, pk, msg, x):
        for i in range(64):
            c = a.ball(H(pk, msg, x, i))
            if sqrt(((abs(a.fft(c)) ** 2 - a.tau) ** 2).mean()) <= a.spread:
                return (None, None, None, c)

    def times(a, c, x): return np.rint(a.ifft(a.fft(c) * a.fft(x))).astype(np.int64)
    def respond(a, y, c, share): return y + a.times(c, share)

    def check(a, x, row, t, D0):
        """The key check in real numbers. Gives kappa at the roots, or None."""
        g = (1 + t) * a.gamma(x, row)
        k2 = np.maximum(g / (1 - a.omega(row)), 2.0 ** -20 * (1 + t)) * (1 + 1e-9)
        ok = a.tau * k2.mean() + a.spread * k2.std() <= row["B"] ** 2 and a.tau * g.mean() + a.spread * g.std() <= row["B"] ** 2 - D0 ** 2
        return np.sqrt(k2).tobytes() if ok else None

    def nonces(a, seed, g, rest, kappa, row, tc, tv):
        """Glaze's sampler on kappa / sqrt(1 + t). tc is the t of the centre, and tv that of the covariance."""
        r, var, x, gam = rng_of(seed), a.var(row), a.fft(rest), a.gamma(rest, row)
        n0 = r.standard_normal((len(g), a.L, a.n)) * np.sqrt(var)
        v = 1 - (1 + tv) * gam / kappa ** 2
        assert v.min() > 0
        phi = (1 - np.sqrt(v)) / np.maximum(gam, 1e-30)
        pull = (1 + tc) * a.fft(g[:, :a.n]) / kappa - phi * (x.conj() * a.fft(n0) / var).sum(1)
        return np.rint(n0 + a.ifft(x * pull[:, None]) + a.fine * r.standard_normal(n0.shape)).astype(np.int64)

    @lru_cache(64)
    def turn(a, toss, i): return np.linalg.qr(rng_of(toss, i).standard_normal((a.n + 1, a.n + 1)))[0]

    def reach(a, kappa, c): return np.linalg.norm(a.ifft(np.frombuffer(kappa) * a.fft(c)))

    def inner(a, kappa, c, u, B):
        kc = a.ifft(np.frombuffer(kappa) * a.fft(c))
        return kc @ u[:a.n] + sqrt(max(B ** 2 - kc @ kc, 0)) * u[a.n]


class Full(Small):
    """ML-DSA-65 at full size, on the modulus, unit and scale of the radius of Glaze's proof."""
    n, L, tau, spread, P, s = 256, 11, 49, 44.76, 240 * Q * 2 ** 13 + 1, 10
    unit = log(2) / (3 * 2 ** 37)

    def __init__(a, net):
        super().__init__()
        a.v = Vectors(net)

    def var(a, row): return a.v.var(row)
    def omega(a, row): return max(1200 ** 2 / a.var(row)[-1, 0], 32 * 1183 ** 2 / a.var(row)[0, 0])
    def piece(a, seed, program=0): return np.rint(rng_of(seed).standard_normal(2816) * a.v.rho).astype(np.int64).reshape(11, 256)
    def image(a, rho, x): return a.v.image(rho, x.ravel() % Q)
    def public(a, rho, t): return a.v.public(rho, np.concatenate([np.zeros(2816, np.int64), t]), dict(dev=(0, 20500)))
    def cells(a, key, y): return (w := a.image(key["rho"], y)) // 8184, w.max() < Q - 1
    def steer(a, key, msg, x, T): return a.v.steer(key["pub"], msg, x, T)
    def respond(a, y, c, share): return y[:5] + np.stack([a.v.ml.times(c, x) for x in share[:5]])


def row(a, name, word, T, dev, m1, B, D0, level, n, K, slack, m0=1, C=None, **more):
    t, P = a.t(m1), a.P
    C = round(((a.n + 1) / 2 * log(1 + t) - B ** 2 / 2 / (1 + t)) / a.unit) if C is None else C
    level, wide = round(level / a.unit), round(3.5 / a.unit)
    return dict(name=name, word=word, T=T, N=T, dev=dev, m1=m1, B=B, D0=D0, level=level, wide=wide, far=(level + wide // 2 + P // 2) % P, n=n, K=K, slack=slack, m0=m0, C=C, **more)


# The widened rows have a larger D0 and no further rise of B. So they refuse some rests that pass on Glaze's rows, which the rule on rows leaves to the rounding of kappa.
SMALL = Small()
ROWS = {(w, T): row(SMALL, (w, T), w, T, (1000 * sqrt(T),), *x) for T in (2, 3) for w, x in (("wide", (2, 0.95, 0.6, 1.5 * T, 12, 16, 1100)), ("plain", (0, 0.95 / sqrt(1 + SMALL.t(2)), 0.05, 1.6 * T, 12, 16, 1000)))}
for T in (2, 3):      # a row of Table 2, and the centred row that it changes: a load runs the check again
    ROWS["listed", T] = ROWS["wide", T] | dict(name=("listed", T), number=40 + T, again=True)
    ROWS["centred", T] = ROWS["plain", T] | dict(name=("centred", T), number=T, again=True)
inside = lambda r, v, P: r["level"] <= v % P < r["level"] + r["wide"]
mid = lambda x, m: (x + m // 2) % m - m // 2


class World(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.alg = Full(n) if full else SMALL
        n.leaves, n.proved, n.true, n.answers, n.checked, n.good, n.told = {}, {}, {}, [], {}, set(), []

    def range(n, leaf, st):
        """The proved scores of a leaf, less its share of E, at each radius of its shell."""
        a, (toss, i, k, u, j, E, kappa) = n.alg, n.leaves[leaf]
        shell = (j + shift(st["toss"], i, k)) % 8
        n1 = round(a.inner(kappa, st["c"], a.turn(st["toss"], i) @ u, st["B"]) / (2 ** a.s * a.unit * st["m0"]))
        return shell, n1, E

    def argue(n, leaf, st, r, r2):
        """The ideal argument. It gives a token if the witness meets the relation on this statement. r2 is the entry that the square reads."""
        shell, n1, E = n.range(leaf, st)
        kc = n.alg.ifft(np.frombuffer(n.leaves[leaf][6]) * n.alg.fft(st["c"]))
        if kc @ kc <= st["B"] ** 2 and n.alg.low[shell] <= r <= n.alg.high[shell] and abs(mid(st["o"] - E - st["C"] + st["m0"] * r * n1 + st["m1"] * r2 * r2, n.alg.P)) <= st["slack"]:
            n.proved[token := n.rng.bytes(32)] = (H(leaf, st), r == r2)
            return token


class Base(Party):
    build, program, platform = None, 0, 0

    def must(s, *tests):
        """Tests of a base file, which no play drops."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def rows(s): return list(ROWS.values()) if s.build is None else s.build
    def digest(s, r, share, kappa): return H("entry", r if s.forms("record in digest") else r["number"], share, kappa)

    def look(s, r, rule):
        """The row is picked from the build. With the test on all numbers dropped, it is found by its name, or by its number in a list."""
        if not s.keeps(rule) and r not in s.rows():
            same = (lambda x: x.get("number") == r["number"]) if "number" in r else lambda x: x["name"][1] == r["name"][1] and "number" not in x
            r = next((x for x in s.rows() if same(x)), r)
        s.need(row=r in s.rows())
        return r


class Dealer(Base):
    @step("row", "seed")
    def deal(s, row, seed):
        n, a = s.net, s.net.alg
        s.need(row_at_dealer=row in s.rows())
        key = flow(32, "deal", seed, row if s.forms("numbers in seed") else row["T"])
        piece, rho = {i: a.piece(flow(32, key, i)) for i in range(1, row["N"] + 1)}, flow(32, key, "rho")
        kappa = {i: a.check(x, row, a.t(row["m1"]) if s.forms("t in check") else 0, row["D0"]) for i, x in piece.items()}
        s.must(None not in kappa.values())
        t = sum(a.image(rho, x) for x in piece.values()) % Q
        return {i: dict(row=row, rho=rho, t=t, share=x, kappa=kappa[i], pair={j: flow(32, key, "pair", min(i, j), max(i, j)) for j in piece if j != i},
                        digest=s.digest(row, x, kappa[i]) if row.get("again") else None) for i, x in piece.items()}


class Host(Base):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.host, s.seed, s.store, s.desc = s.fresh(), s.fresh(), None, None
        s.restart()

    def restart(s): s.key, s.runs, s.approved = None, {}, set()
    def tag(s, e): return H("tag", s.host, s.name, e if s.forms("tag numbers") else {k: v for k, v in e.items() if k != "row"})

    def serve(s, e, r, under):
        """What a load or Recover forms. under holds the numbers under which the rest was checked. Under a list the digest of the entry is formed on the record of the build.
        Then the check runs again and must give the kappa of the deal. A failure of the check or of this comparison is a stop that shows."""
        a = s.net.alg
        if r.get("again"):
            if not s.corrupt and e["digest"] != s.digest(r, e["share"], e["kappa"]):
                raise Refused("record in digest")
            kappa = a.check(e["share"], r, a.t(r["m1"]) * s.forms("t at a load"), r["D0"])
            if not s.corrupt and kappa is None:
                raise Refused("check")
            s.need(equal_kappa=kappa == e["kappa"])
            e, under = e | dict(kappa=kappa), r
        s.key = dict(S=tuple(range(1, under["N"] + 1))) | e | dict(row=r, under=under, pub=a.public(e["rho"], e["t"]))
        s.key["pk"] = s.key["pub"]["pk"]
        return s.key["pk"]

    @step("row", "rho", "t", "share", "kappa", "pair", "digest")
    def take(s, **e):
        pk = s.serve(e, s.look(e["row"], "all numbers"), e["row"])
        s.store = dict(entry=e, tag=s.tag(e))      # the entry keeps the numbers of the dealer's check
        return pk

    @step()
    def load(s):
        s.must(s.store and s.store["tag"] == s.tag(s.store["entry"]))
        e = s.store["entry"]
        return s.serve(e, s.look(e["row"], "numbers at load"), e["row"])

    @step()
    def drop(s):
        """A drop on the word of the coordinator."""
        s.need(caller=False)
        s.store = None
        s.restart()

    @step("row", "how")
    def move(s, row, how):
        """A call that names a widened row for a key with no such word."""
        a, e = s.net.alg, s.key
        s.need(no_move=False)
        s.must(row in s.rows())
        kappa = a.check(e["share"], row, a.t(row["m1"]), row["D0"]) if how == "check" else e["kappa"]
        s.must(kappa is not None)
        return s.serve(e | dict(kappa=kappa), row, row if how == "check" else e["under"])

    # Rime's key generation. Its rounds are ideal: each party draws a piece on the description and the coin, and publishes its image.
    def draw(s, desc, r, coin):
        a, pid = s.net.alg, H("pid", desc)
        s.must("number" not in r)      # no key generation on a row of a list
        s.need(suite=desc["suite"] == r["word"])
        s.need(head=desc["N"] == r["N"])
        s.need(programs=desc["programs"] == (s.program, s.platform * s.forms("platform")))
        for i in range(99):
            x = a.piece(flow(32, s.seed, pid, coin, i), s.program // 2)
            kappa = a.check(x, r, a.t(r["m1"]) * s.forms("t in made check"), r["D0"] + 0.1 * (s.program % 2 + s.platform))
            if kappa or not (s.corrupt or s.keeps("redraw")):
                return x, kappa

    @step("desc", "coin")
    def first(s, desc, coin):
        r = s.look(desc["row"], "all numbers")
        s.must(s.desc in (None, desc), r["N"] == r["T"] <= 16)
        s.desc, (x, kappa) = desc, s.draw(desc, r, coin)
        s.need(V9=kappa is not None)
        s.corrupt or s.net.checked.setdefault(s.name, x)
        return s.net.alg.image(coin, x)

    @step("desc", "coin", "images", "pair")
    def recover(s, desc, coin, images, pair):
        s.must(desc == s.desc)
        r = s.look(desc["row"], "numbers at load")
        x, kappa = s.draw(desc, r, coin)
        s.must((s.net.alg.image(coin, x) == images[s.name]).all())
        s.need(V9=kappa is not None)
        kappa = kappa or s.net.alg.check(x, r | dict(B=np.inf), s.net.alg.t(r["m1"]), 0)      # with no test, kappa as the check forms it
        return s.serve(dict(rho=coin, t=sum(images.values()) % Q, share=x, kappa=kappa, pair=pair, S=tuple(range(1, desc["N"] + 1))), r, r)

    # Pools and blocks.
    def nums(s, r, rule, copy): return r["row"] if s.forms(rule) else r["row"] | copy

    @step("S", "B", "level?", "far?", "m1?", "C?")
    def start(s, S, B, **copy):
        s.must(s.key)
        r = dict(key=s.key, row=s.key["row"], S=S, B=B)
        r["row"] = s.nums(r, "numbers at start", copy)
        s.must(len(S) == r["row"]["T"], S == s.key["S"], B > 0)
        s.need(V1=r["row"] == s.key["under"])
        s.runs[name := s.fresh()] = r
        return name, (s.key["pk"], S, B * r["row"]["K"], r["row"]["n"], r["row"]["far"])

    def listed(s, run, pool, task, E):
        """Pool1 on coins of the ideal engine, which name the task."""
        r, a = s.runs[run], s.net.alg
        g = rng_of(s.fresh())
        u = g.standard_normal((len(E), a.n + 1))
        r.update(id=pool, E=E, u=u / np.linalg.norm(u, axis=1)[:, None], j=g.integers(0, 8, len(E)), blocks={b: dict(at="fresh") for b in range(r["B"])})
        r["leaves"] = [s.fresh() for _ in E]
        s.net.leaves.update({x: (pool, s.name, k, r["u"][k], int(r["j"][k]), E[k], r["key"]["kappa"]) for k, x in enumerate(r["leaves"])})
        return r["leaves"]

    def block(s, run, b, now, then):
        r = s.runs.get(run)
        s.must(r and b in r["blocks"] and r["blocks"][b]["at"] == now)
        r["blocks"][b]["at"] = then
        return r, r["blocks"][b], range(b * r["row"]["K"], (b + 1) * r["row"]["K"])

    @step("run", "b", "m1?")
    def commit(s, run, b, **copy):
        r, x, ks = s.block(run, b, "fresh", "committed")
        a, e, w = s.net.alg, r["key"], s.nums(r, "pool keeps", copy)
        t, d = a.t(w["m1"]), rng_of(s.fresh())
        shell = np.array([(r["j"][k] + shift(r["toss"], s.name, k)) % 8 for k in ks])
        x["rho"] = chi.ppf(a.ends[shell] + d.random(len(ks)) * (a.ends[shell + 1] - a.ends[shell]), a.n + 1)
        x["g"] = x["rho"][:, None] * (r["u"][ks.start:ks.stop] @ a.turn(r["toss"], s.name).T)
        while True:
            x["y"] = a.nonces(s.fresh(), x["g"], e["share"], np.frombuffer(e["kappa"]), w, t * s.forms("t in centre"), t * s.forms("t in covariance"))
            cells = [a.cells(e, y) for y in x["y"]]
            if all(ok for _, ok in cells):
                break
        x["pad"] = s.fresh()
        x["cm"] = H("pad", r["id"], s.name, b, x["pad"])
        return x["cm"], [(c + pad(len(c), r["id"], s.name, b, x["pad"], k)) % 1024 for k, (c, _) in enumerate(cells)]

    @step("run", "b", "msg", "cms", "sums")
    def reveal(s, run, b, msg, cms, sums):
        s.must(msg in s.approved)
        r, x, ks = s.block(run, b, "committed", "committed")
        s.must(tuple(cms) == r["S"], cms[s.name] == x["cm"], len(sums) == len(ks))
        x.update(at="bound", msg=msg, cms=cms, sums=sums, content=H("content", r["id"], r["toss"], b, r["S"], msg, cms, sums))
        return x["pad"]

    @step("run", "b", "seeds", "m1?", "C?")
    def score(s, run, b, seeds, **copy):
        r, x, ks = s.block(run, b, "bound", "bound")
        a, w = s.net.alg, s.nums(r, "pool keeps", copy)
        s.must(tuple(seeds) == r["S"], *(H("pad", r["id"], j, b, y) == x["cms"][j] for j, y in seeds.items()))
        x["c"] = [a.steer(r["key"], x["msg"], (v - sum(pad(len(v), r["id"], j, b, y, k) for j, y in seeds.items())) % 1024, len(r["S"])) for k, v in enumerate(x["sums"])]
        s.must(*(a.reach(r["key"]["kappa"], c[3]) <= w["B"] for c in x["c"] if c))
        w = w if s.forms("square in score") else w | dict(m1=0)
        theta = [c and round((-a.inner(r["key"]["kappa"], c[3], g, w["B"]) - a.t(w["m1"]) / 2 * p * p) / a.unit) + w["C"] for c, g, p in zip(x["c"], x["g"], x["rho"])]
        x["at"], x["o"] = "scored", [(r["E"][k] + v) % a.P if c else 0 for k, c, v in zip(ks, x["c"], theta)]
        return x["o"]

    def statement(s, r, x, j, o, w): return dict(party=j, content=x["content"], k=x["k"], c=x["c"][x["k"]][3], toss=r["toss"], o=o, **{f: w[f] for f in ("B", "m0", "m1", "C", "slack")})

    @step("run", "b", "k", "scores", "m1?", "C?")
    def prove(s, run, b, k, scores, **copy):
        r, x, ks = s.block(run, b, "scored", "used")
        w = s.nums(r, "pool keeps", copy)
        s.must(0 <= k < len(ks), x["c"][k] is not None, tuple(scores) == r["S"], scores[s.name] == x["o"][k], inside(w, sum(scores.values()), s.net.alg.P))
        x.update(k=k, asked=scores, leaf=r["leaves"][ks[k]], w=w)
        w = w if s.forms("square in relation") else w | dict(m1=0)
        rad = round(x["rho"][k] * 2 ** s.net.alg.s)
        token = s.net.argue(x["leaf"], s.statement(r, x, s.name, scores[s.name], w), rad, rad)
        s.must(token)
        x["at"] = "proved"
        x["y"], x["g"], x["rho"] = {k: x["y"][k]}, None, None
        return dict(token=token)

    @step("run", "b", "replies")
    def answer(s, run, b, replies):
        r, x, ks = s.block(run, b, "proved", "used")
        n, k, w = s.net, x["k"], x["w"]
        s.must(tuple(replies) == tuple(j for j in r["S"] if j != s.name))
        for j, y in replies.items():
            own = w | {f: y[f] for f, rule in (("B", "b formed"), ("m1", "m1 formed"), ("C", "C formed"), ("slack", "slack formed")) if f in y and not s.keeps(rule)}
            own = own if s.forms("square in relation") else own | dict(m1=0)
            both = [own] if s.keeps("one relation") else [own, own | dict(m1=0, C=round(-own["B"] ** 2 / 2 / n.alg.unit))]
            got = n.proved.get(y["token"], (0, 0))
            s.must(any(got[0] == H(r["list"][j][ks[k]], s.statement(r, x, j, x["asked"][j], v)) for v in both))
            s.need(one_radius=got[1])
        z = n.alg.respond(x["y"][k], x["c"][k][3], r["key"]["share"])
        s.corrupt or n.answers.append((s, r, x, ks[k]))
        x["y"] = None
        return (z + sum((1 if s.name < j else -1) * mask(r["key"]["pair"][j], x["content"], ks[k], z.shape) for j in replies)) % Q

    @step("run", "b")
    def audit(s, run, b):
        """A call of another kind, which spends a committed block and opens its nonces."""
        s.need(kind=False)
        return list(s.block(run, b, "committed", "used")[1]["y"])


def mask(key, content, k, shape): return rng_of("mask", key, content, k).integers(0, Q, shape)


class Stop(Exception):
    """A party refused, and the coordinator has no next message."""


class Group:
    """N = T parties and their coordinator, which sees each message and reads the state of corrupt parties only."""

    def __init__(K, net, T, C, build=None):
        K.net, K.T, K.C, K.p = net, T, C, {j: Host(net, j, j in C) for j in range(1, T + 1)}
        net.good = set(K.p) - set(C)
        for p in K.p.values():
            p.build = build

    def ask(K, name, each, who=None):
        out = {j: getattr(K.p[j], name)(**each(j)) for j in who or K.p}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out

    def deal(K, row, seed=None, build=None, serve=None):
        """The caller starts a new deal on a new seed after a failed check. serve is the row that the coordinator uses."""
        D = Dealer(K.net, 0)
        D.build = build
        for _ in range(1 if seed else 200):
            if (out := D.deal(row=row, seed=seed or K.net.rng.bytes(32))) or K.net.refused.pop()[2] != "base":
                break
        if out is None:
            K.net.refused.append((0, "deal", "base" if row in D.rows() else "row at dealer"))
            raise Stop("deal")
        K.row, K.truth, K.pair = serve or row, out[1]["share"], {j: out[j]["pair"] for j in K.C}
        K.pk = K.ask("take", lambda j: out[j])[1]
        return K

    def generate(K, row):
        K.desc, K.coin = dict(N=K.T, row=row, suite=row["word"], programs=(0, 0)), K.net.rng.bytes(32)
        K.images = K.ask("first", lambda j: dict(desc=K.desc, coin=K.coin))
        K.pairs = {i: {j: flow(32, K.coin, min(i, j), max(i, j)) for j in K.p if j != i} for i in K.p}
        K.row, K.truth, K.pair = row, K.net.checked.pop(1, None), {j: K.pairs[j] for j in K.C}
        return K

    def recover(K, who=None):
        K.pk = K.ask("recover", lambda j: dict(desc=K.desc, coin=K.coin, images=K.images, pair=K.pairs[j]), who)[1]
        return K


class Pool:
    """One pool on the ideal engine and toss. copy[step] holds fields that the coordinator adds, and lie makes the replies of cheaters to Prove."""

    def __init__(L, K, B=8, lie=None, **copy):
        L.K, L.net, L.S, L.copy, L.lie, n = K, K.net, tuple(K.p), copy, lie, K.net
        L.row = K.row | copy.get("start", {})
        out = K.ask("start", lambda j: dict(S=L.S, B=B, **copy.get("start", {})))
        L.run, tasks = {j: x[0] for j, x in out.items()}, {out[j][1] for j in n.good}
        if len(tasks) > 1:
            raise Stop("engine")
        (task,), a, L.id = tasks, n.alg, n.rng.bytes(32)
        ones, comb = n.rng.geometric(0.5, task[2]) - 1, -np.log(1 - n.rng.random(task[2]) / 2)
        E = [(task[4] if k >= task[3] else round(k * log(2) / a.unit)) + round(c / a.unit) for k, c in zip(ones, comb)]
        part = {j: [int(v) for v in n.rng.integers(0, a.P, task[2])] for j in L.S[1:]}
        part[1] = [(e - sum(x[k] for x in part.values())) % a.P for k, e in enumerate(E)]
        leaves, toss = {j: K.p[j].listed(L.run[j], L.id, task, part[j]) for j in L.S}, n.rng.bytes(32)
        for j in L.S:
            K.p[j].runs[L.run[j]].update(list=leaves, toss=toss)
        L.B = B

    def turn(L, name, who=None, **m): return L.K.ask(name, lambda j: dict(run=L.run[j], b=L.b, **m, **L.copy.get(name, {})), who)
    def mine(L, c): return L.K.p[c].runs[L.run[c]]

    def scored(L, b, msg):
        L.b, out = b, None
        out = L.turn("commit")
        seeds = L.turn("reveal", msg=msg, cms={j: x[0] for j, x in out.items()}, sums=[sum(v) % 1024 for v in zip(*(x[1] for x in out.values()))])
        L.o = L.turn("score", seeds=seeds)
        return [sum(v) % L.net.alg.P for v in zip(*L.o.values())]

    def sign(L, msg=b"m"):
        """Block after block, the first attempt in the window. With a lie, the last attempt under the level, on false scores of the cheaters."""
        P = L.net.alg.P
        [p.approved.add(msg) for p in L.K.p.values()]
        for b in range(L.B):
            v = L.scored(b, msg)
            ks = [k for k, x in enumerate(v) if (inside(L.row, x, P) if not L.lie else mid(x, P) < L.row["level"] - 3 * L.row["slack"] - 0.3 / L.net.alg.unit)]
            ks = sorted(ks, key=lambda k: mid(v[k], P))[-1:] if L.lie else ks[:1]
            for k in ks:
                scores = {j: x[k] for j, x in L.o.items()}
                pr = L.lie(L, k, scores, L.row["level"] + 9 - mid(v[k], P)) if L.lie else {}
                if pr is None:
                    continue
                pr = L.turn("prove", [j for j in L.S if j not in pr], k=k, scores=scores) | pr
                z = L.K.ask("answer", lambda j: dict(run=L.run[j], b=b, replies={i: pr[i] for i in L.S if i != j}), [j for j in L.S if not L.lie or j in L.net.good])
                c = L.mine(L.K.C[0])["blocks"][b] if L.K.C else L.K.p[1].runs[L.run[1]]["blocks"][b]      # content and pick are public
                yield c["c"][k], z, c["content"], b * L.row["K"] + k


def outside(net, true):
    """True if an honest party answered on an attempt whose total misses the window of the true row at each radius and slack that the relation allows the cheaters."""
    a = net.alg
    for s, r, x, k in net.answers:
        lo = hi = x["asked"][s.name]
        for j in set(r["S"]) - net.good:
            shell, n1, E = net.range(r["list"][j][k], dict(toss=r["toss"], c=x["c"][x["k"]][3], B=true["B"], m0=true["m0"]))
            v = [E + true["C"] - true["m0"] * q * n1 - true["m1"] * q * q for q in range(a.low[shell], a.high[shell] + 1)]
            lo, hi = lo + min(v) - true["slack"], hi + max(v) + true["slack"]
        if (true["level"] + true["wide"] - 1 - lo) % a.P > hi - lo + true["wide"] - 1:
            return True


def thin(net):
    """True if an honest party answered on a kappa under which some v_j lies below omega^2, at the t of its pool."""
    a = net.alg
    return any((1 - (1 + a.t(r["row"]["m1"])) * a.gamma(r["key"]["share"], r["row"]) / np.frombuffer(r["key"]["kappa"]) ** 2).min() < a.omega(r["row"]) for _, r, _, _ in net.answers)


def shows(net, K, vectors):
    """True if these vectors give the line of the honest rest: at each root the eigenvector of their covariance with the largest or the least value."""
    a = net.alg
    Z, x, best = a.fft(np.array(vectors, float))[:, :, :a.n // 2], a.fft(K.truth)[:, :a.n // 2], []
    for end in (0, -1):
        lines = [np.linalg.eigh(Z[:, :, r].T @ Z[:, :, r].conj())[1][:, end] for r in range(a.n // 2)]
        best.append(np.mean([abs(v.conj() @ x[:, r]) ** 2 / (abs(x[:, r]) ** 2).sum() for r, v in enumerate(lines)]))
    return max(best) > 0.6


def released(K, count=300, **copy):
    """The honest responses with the masks of the cheaters taken off."""
    out = []
    while len(out) < count:
        for c, z, content, k in Pool(K, 32, **copy).sign():
            out.append(mid(z[1] - sum(mask(K.pair[j][1], content, k, z[1].shape) for j in K.C), Q))
    return out
