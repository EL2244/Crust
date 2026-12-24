"""Hosts for the toys on the tables of inputs of proofs/glaze-joined.md and proofs/glaze-keygen.md: descriptions, draws, rests, stores, deals, approvals and signing.

All values have ML-DSA-87's full size. Draws are rounded normals, and the key check is one inequality in real numbers. Pools and proofs are one ideal gate:
a signer answers an attempt only if all scores on one pick, with a hidden exponential, lie in the window. Responses are taken modulo p' = 2^20 - 3.
The world also keeps each share and rest as a real sum of the normal values behind the draws, so a judge can read what releases show in the long run.
"""
from _glaze_inputs import *

PP, N1, N2 = 2 ** 20 - 3, 1792, 2048
mid = lambda x, m: (x + m // 2) % m - m // 2


def squares(T, N, size, alpha, noise):
    """Least-squares weights of a share on the estimates, one for each pair (size of the group, further signers in it), in units of 2^-30."""
    m, S = N - T + 1, set(range(1, size + 1))
    Hs, Gs = [set(x) for x in combinations(range(1, N + 1), m) if 1 in x], [set(x) for s in noise for x in combinations(range(1, N + 1), s) if 1 in x]
    kinds = sorted({(len(G), len(G & S) - 1) for G in Gs})
    if not kinds:
        return {}
    M = np.array([[(len(G), len(G & S) - 1) == k for G in Gs] for k in kinds], float)
    X = M @ np.array([[G <= U for U in Hs] for G in Gs], float)
    w = np.linalg.solve(alpha * X @ X.T + np.diag(M @ [noise[len(G)] for G in Gs]), alpha * X @ [1 / len(U & S) for U in Hs])
    return {k: int(round(x * 2 ** 30)) for k, x in zip(kinds, w)}


def klass(T, N, alpha, noise, centre, rows, rho=(1.0, 0.663)):
    """A class: variances in units of rho^2, weights for each size, and a row (deviations, B, level in nats, block, mean square of a rest) for each size."""
    var, beta = dict(alpha=alpha, noise=noise, centre=centre, rho=rho), {z: squares(T, N, z, alpha, noise) for z in rows}
    return dict(T=T, N=N, var=var, beta=beta, rows={z: dict(T=z, dev=x[:2], B=x[2], level=x[3], K=x[4], v=x[5]) for z, x in rows.items()})


BUILD = {"3/5": klass(3, 5, 3.703, {1: 11.53, 2: 6.393}, 0, {3: (95000, 18000, 0.040, 0.7, 3, 1.65), 5: (95000, 18500, 0.027, 0.7, 3, 0.40)}),
         "3/5c": klass(3, 5, 3.741, {1: 11.65, 2: 6.458}, 100, {3: (95000, 18000, 0.040, 0.7, 3, 1.66)}),
         "3/5t": klass(3, 5, 3.703, {1: 11.53, 2: 6.393}, 0, {3: (95000, 18000, 0.0352, 0.7, 3, 1.65)}),      # a row on which many keys fail
         "7/10": klass(7, 10, 5.026, {1: 20.09, 2: 15.13, 3: 19.52}, 0, {7: (100000, 18500, 0.068, 1.3, 5, 1.856)}),
         "3/3": klass(3, 3, 1, {}, 0, {3: (95000, 18000, 0.033, 0.7, 3, 1.0)}), "5/5": klass(5, 5, 1, {}, 0, {5: (95000, 18500, 0.043, 0.9, 4, 1.0)})}
FURTHER = {"": lambda x: True, "sign": lambda x: x[0] >= 0}      # further tests on a scaled rest, by name


class Full(Vectors):
    rate = 0      # the share of streams on which the sampler fails

    def __init__(a, net):
        super().__init__(net)
        a.ps, a.memo = a.ml.SETS[87], MEMO
        a.st.FILTER.update({87: 1507})

    def kept(a, name, make):
        if name not in a.memo:
            len(a.memo) < 4000 or a.memo.clear()
            a.memo[name] = make()
        return a.memo[name]

    def draw(a, key, label, var, rho):
        """A vector, and its real sum. Holders of one key make equal draws."""
        wide = np.sqrt(np.rint(var * np.repeat(rho, [N1, N2]) ** 2 * 2 ** 16) / 2 ** 16)
        return np.rint(a.kept((key, repr(label)), lambda: a.rng(key, label).standard_normal(N1 + N2)) * wide).astype(np.int64), {(key, repr(label)): sqrt(var) * rho[1] / 0.663}

    def fails(a, key, label): return H("fails", key, label)[0] < 256 * a.rate
    def below(a, key, label, count): return a.rng(key, label).integers(0, a.q, count)
    def matrix(a, A): return a.kept(A, lambda: a.ml.expand_a(a.ps, A))
    def image(a, A, x): return (a.ml.mat_vec(a.matrix(A), x[:N1] % a.q, a.ml.ZETAS) + x[N1:]) % a.q
    def var(a, row): return np.repeat([row["dev"][0] ** 2 / row["T"], row["dev"][1] ** 2 / row["T"] - 4092 ** 2 / 12], [7, 8])[:, None] - 256

    def public(a, key):
        t1, t0 = a.ml.power2round(key["t"])
        return dict(pk=a.ml.pk_encode(key["A"], t1), A=key["A"], t1=t1, t0=t0)

    def check(a, rest, D, row, rho):
        """kappa at the roots, and whether the key check and the test on short rests pass."""
        var, x = a.var(row), rest.reshape(15, 256) / D
        k2 = np.maximum((abs(a.fft(x)) ** 2 / var).sum(0) / (1 - max(1200 ** 2 / var[-1, 0], 32 * 941 ** 2 / var[0, 0])), 2.0 ** -20)
        long = (x[:7] ** 2).mean() >= row["v"] * rho[0] ** 2 / 2 and (x[7:] ** 2).mean() >= row["v"] * rho[1] ** 2 / 2
        return np.sqrt(k2).tobytes(), bool(60 * k2.mean() + 54.9 * k2.std() <= row["B"] ** 2), bool(long)

    def coins(a, seed, k, row):
        """What an attempt draws: the latent, the first nonce and the rounding."""
        r = a.rng(seed, k)
        return r.standard_normal(257), r.standard_normal((15, 256)) * np.sqrt(a.var(row)), 16 * r.standard_normal((15, 256))

    def nonce(a, seed, k, e, A):
        (g, n0, fine), var, x, kappa = a.coins(seed, k, e["row"]), a.var(e["row"]), a.fft(e["rest"].reshape(15, 256) / e["D"]), np.frombuffer(e["kappa"])
        gamma = np.maximum((abs(x) ** 2 / var).sum(0), 1e-30)
        pull = a.fft(g[:256]) / kappa - (1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma * (x.conj() * a.fft(n0) / var).sum(0)
        y = np.rint(n0 + a.ifft(x * pull) + fine).astype(np.int64).ravel()
        return g, y, np.minimum(a.image(A, y), a.q - 2) // 4092

    def pad(a, *name): return a.rng(*name).integers(0, 2048, N2)

    def steer(a, pub, mu, x, row):
        key = a.kept(H(pub["pk"], pub["t0"], row["dev"]), lambda: a.st.Key(a.ps, a.matrix(pub["A"]), pub["t0"], row["dev"][1], outer=2, flips=4))
        return a.kept(H(pub["pk"], pub["t0"], mu, x), lambda: a.st.steer(key, mu, (4092 * x + 2046 * row["T"]) % a.q))

    def score(a, g, c, e):
        kc, B = a.ifft(np.frombuffer(e["kappa"]) * a.fft(c)), e["row"]["B"]
        return -(kc @ g[:256]) - sqrt(max(B * B - kc @ kc, 0)) * g[256] - B * B / 2


MEMO = {}


class Land(World):
    base = set()      # rules whose plays lie in the other toy, or in a crate

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.alg, n.gate, n.cuts, n.sums, n.verdicts, n.released = Full(n), {}, {}, {}, [], []

    def passes(n, sid, k, S, row):
        """The ideal pool and proofs."""
        x = n.gate.get((sid, k), {})
        got = [x.get(j) for j in S]
        if None in got or len({c for c, _ in got}) > 1:
            return False
        return row["level"] <= x.setdefault("E", n.rng.exponential()) + sum(t for _, t in got) < row["level"] + 3.5


class Plan:
    def __init__(p, d):
        c = BUILD[d["cls"]]
        p.d, p.T, p.N, p.m = d, c["T"], c["N"], c["N"] - c["T"] + 1
        p.D, p.all = lcm(*range(1, p.m + 1)) * c.get("wide", 1), range(1, p.N + 1)      # wide: a larger scale, at which shares pass p'/2
        p.holders, p.groups = list(combinations(p.all, p.m)), [G for s in d["var"]["noise"] for G in combinations(p.all, s)]
        p.sets = list(d["sets"]) or [S for z in d["rows"] for S in combinations(p.all, z)]

    def mine(p, i): return [U for U in p.holders if i in U]
    def listed(p, i): return [S for S in p.sets if i in S]


def describe(cls, form, sizes=None, sets=(), keys=(), other="", further="", **change):
    c = BUILD[cls]
    sizes = sizes or [c["T"]]
    return dict(form=form, cls=cls, level=192, programs=H("programs", other, further), sets=tuple(sets), keys=list(keys), var=c["var"],
                rows={z: c["rows"][z] for z in sizes}, beta={z: c["beta"][z] for z in sizes}) | change


def add(*parts):
    out = {}
    for w, x in parts:
        for v, t in x.items():
            out[v] = out.get(v, 0) + w * t
    return out


class Host(Party):
    """A machine. form names its key generation. other and further name what its build changes, and whole and drawn are its two choices."""
    form, other, further, whole, drawn = "", "", "", False, False
    must = Signer.must

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        (s.sk, s.vk), (s.dk, s.ek), s.tagkey, s.lie = net.pair("sig"), net.pair("kem"), s.fresh(), {}
        s.stores, s.names, s.starts, s.approvals, s.going, s.stopped = {}, {}, {}, set(), set(), set()      # the disk
        corrupt and net.tell(s.sk, s.dk)
        s.restart()

    def restart(s): s.gen, s.keys, s.values, s.pools = None, {}, {}, {}

    def keeps(s, rule): return not s.corrupt if rule in s.net.base else super().keeps(rule)

    def forms(s, rule):
        """A rule on how all parties form a value."""
        rule in s.net.base or s.net.met.add(rule)
        return rule in s.net.base or rule not in s.net.drop

    def test(s, d, programs=True):
        """The test of a description."""
        c = BUILD.get(d["cls"])
        s.must(c, d["level"] == 192, d["rows"] and set(d["rows"]) <= set(c["rows"]), all(rising(S) and len(S) in d["rows"] and 1 <= S[0] and S[-1] <= c["N"] for S in d["sets"]))
        s.need(form=d["form"] == s.form, records=all(c["rows"][z] == x for z, x in d["rows"].items()), variances=d["var"] == c["var"],
               weights=d["beta"] == {z: c["beta"][z] for z in d["rows"]}, programs=not programs or d["programs"] == H("programs", s.other, s.further))
        return Plan(d)

    # Draws, shares and rests. A key holds the seeds of its party, the salt and the scope that its roots name.
    def root(s, key, G): return s.net.join(tuple(x for U, x in sorted(key["seeds"].items()) if set(G) <= set(U)), "root", key["scope"], G)

    def draw(s, key, kind, G, var, root=None):
        at = root or s.root(key, G), (key["salt"], kind, G)
        x, real = s.net.alg.draw(*at, var, key["desc"]["var"]["rho"])
        if s.net.alg.rate and s.net.alg.fails(*at):      # it fails at all holders of the stream, and counts as zero where the step goes on
            s.need(draws=False)
            x, real = 0 * x, {}
        return (-x, add((-1, real))) if s.other == "sign" else (x, real)

    def split(s, key, sets):
        """Lines 1 to 4 of ShareAndRest."""
        p, i, v = Plan(key["desc"]), key["i"], key["desc"]["var"]
        piece = {U: s.draw(key, "piece", U, v["alpha"]) for U in key["seeds"]}
        guess = {}
        for G in p.groups:
            if i in G:
                parts = [s.draw(key, "noise", G, v["noise"][len(G)])] + [x for U, x in piece.items() if set(G) <= set(U)]
                guess[G] = sum(x for x, _ in parts), add(*((1, r) for _, r in parts))
        s.corrupt or s.net.sums.setdefault(key["salt"], {}).update({G: r for G, (_, r) in guess.items()})
        out = {}
        for S in sets:
            w, b = {U: p.D // len(set(U) & set(S)) for U in piece}, {G: key["desc"]["beta"][len(S)][len(G), len(set(G) & set(S)) - 1] for G in guess}
            share, acc = sum(w[U] * x for U, (x, _) in piece.items()), sum((b[G] * x for G, (x, _) in guess.items()), np.zeros(N1 + N2, np.int64))
            out[S] = dict(share=share, rest=share - (p.D * acc + 2 ** 29 >> 30), cut=add(*((b[G] / 2 ** 30, r) for G, (_, r) in guess.items())))
        return out

    def verdict(s, key, S, e, late=False):
        d = key["desc"]
        kappa, ok, long = s.net.alg.check(e["rest"], Plan(d).D, d["rows"][len(S)], BUILD[d["cls"]]["var"]["rho"])      # the widths of the record
        more = FURTHER[s.further](e["rest"]) if late or s.keeps("further first") else True
        return kappa, ok and long, more

    def checks(s, key):
        """The key check and the further tests on all listed sets, before the key stands."""
        n, p = s.net, Plan(key["desc"])
        got = s.split(key, p.listed(key["i"]))
        seen = {S: s.verdict(key, S, e) for S, e in got.items()}
        bad = {len(S) for S, (_, ok, _) in seen.items() if not ok}
        if not s.corrupt:
            bad and n.failed.add(key["salt"])
            n.checked.update({(key["salt"], key["i"], S): H(e["share"][:N1] % PP, e["rest"]) for S, e in got.items() if seen[S][1]})
        s.need(key_check=not bad & {p.T}, check_all=not bad - {p.T}, further_first=all(x[2] for x in seen.values()))
        return got

    # The store.
    def own(s, key, among=None): return s.net.join(tuple(x for j, x in sorted(key["pair"].items()) if not among or j in among), "own", key["name"], key["i"])
    def pack(s, x): return (x if s.whole else mid(x, PP)) if s.forms("no q") else x % s.net.alg.q
    def seal(s, x): return H("tag", s.tagkey, {k: v for k, v in x.items() if k not in ("tag", "cut")})

    def record(s, key):
        """The test and the write on g, before a signature on the name leaves."""
        key["g"] = g = H("g", s.net.alg.public(key)["pk"])
        s.need(g_free=s.names.get(g, key["name"]) == key["name"], no_drop=g not in s.going)
        if s.forms("g recorded"):
            s.hold(g, key["name"])

    def hold(s, g, name):
        """A new write of g ends the approvals, loaded keys, tested values and pools that a lost name or entry has left."""
        old = s.names.get(g)
        if old != name and s.keeps("write ends"):
            live = old if any(y == old and x["g"] == g for (y, _), x in s.stores.items()) else None
            s.approvals, s.keys = {x for x in s.approvals if x[0] != g or x[1] == live}, {y: x for y, x in s.keys.items() if x["g"] != g or y == live}
            s.values, s.pools = {k: x for k, x in s.values.items() if x["g"] != g or k[0] == live}, {k: x for k, x in s.pools.items() if x["key"]["g"] != g or x["key"]["name"] == live}
        s.names[g] = name

    def write(s, key, got):
        """One store for each name and party. A key for listed sets keeps entries, and a key for all sets keeps seeds."""
        if "own" not in key:
            key["own"] = (s.fresh() if s.forms("own draw") else min(key["seeds"].items())[1]) if s.drawn else s.own(key)
        x = {k: v for k, v in key.items() if k not in ("seeds", "tag")} | dict(whole=s.whole, drawn=s.drawn)
        if key["desc"]["sets"] or "seeds" not in key:
            x |= dict(body={S: (s.pack(e["share"]), e["rest"]) for S, e in got.items()}, cut={S: e["cut"] for S, e in got.items()})
        else:
            x["seeds"] = key["seeds"]
        x["tag"] = s.seal(x)
        if not s.forms("one store"):
            s.stores = {}
        s.must((key["name"], key["i"]) not in s.stores)
        s.stores[key["name"], key["i"]] = x

    def claim(s, x):
        """What a load does on a host with no record of this name."""

    def remains(s, g, name):
        """The other names under g that have lost their record or their entry, and still have an approval, a loaded key or a pool in this process."""
        held = {x[1] for x in s.approvals if x[0] == g} | {y for y, x in s.keys.items() if x["g"] == g} | {x["key"]["name"] for x in s.pools.values() if x["key"]["g"] == g}
        return {y for y in held - {name} if s.names.get(g) != y or not any(z == y and x["g"] == g for (z, _), x in s.stores.items())}

    @step("name", "i")
    def load(s, name, i):
        x = s.stores.get((name, i))
        if not x:
            raise Refused("base")
        s.need(drop_at_load=x["g"] not in s.going, tag=x["tag"] == s.seal(x))
        if s.keeps("test at load"):
            s.test(x["desc"] | dict(form=s.form) if name[0] == "deal" else x["desc"])
        s.claim(x)
        s.need(name_at_load=s.names.get(x["g"]) == name, none_left=not s.remains(x["g"], name))
        shares = x.get("body", {}).values()
        s.need(range=all(abs(a).max() < (2 ** 41 if x["whole"] else PP // 2 + 1) for a, _ in shares), share_is_rest=Plan(x["desc"]).m > 1 or all((a == b).all() for a, b in shares))
        s.must(len({x["own"], ZERO, *x["pair"].values()}) == len(x["pair"]) + 2)
        s.keys[name] = x
        return True

    @step("name", "S")
    def tested(s, name, S):
        """Tested values, on the approval of the set by the application."""
        key = s.keys.get(name)
        s.must(key and name not in s.stopped and S in Plan(key["desc"]).listed(key["i"]))
        e = s.split(key, [S])[S] if "seeds" in key else dict(share=key["body"][S][0], rest=key["body"][S][1], cut=key["cut"][S])
        kappa, ok, more = s.verdict(key, S, e, True)
        s.corrupt or s.net.verdicts.append((key["salt"], key["i"], S, more, int(e["rest"][0]), ok))
        if not s.corrupt and not (more and (ok or not s.keeps("check again"))):
            s.stopped.add(name)
            raise Refused("fault")
        own = key["own"] if key["drawn"] or s.forms("all pair keys") else s.own(key, S)
        s.values[name, S] = e | dict(g=key["g"], kappa=kappa, row=key["desc"]["rows"][len(S)], D=Plan(key["desc"]).D, own=own)
        return True

    @step("dealer", "key", "tag")
    def take(s, dealer, key, tag):
        """A dealt key, on the private link of its dealer. The reservation does not run."""
        s.test(key["desc"] | dict(form=s.form))
        key |= dict(name=("deal", dealer), g=H("g", s.net.alg.public(key)["pk"]))
        s.must(tag == H("link", dealer, s.name), key["g"] not in s.going)
        s.need(one_key=key["g"] not in s.names)
        s.hold(key["g"], key["name"])
        s.write(key, key.pop("got"))
        return s.load(name=key["name"], i=key["i"])

    def approve(s, name, S, msg, told=None):
        """The application means the key of this name. told holds g and the number, for an approval that comes after the drop of its key."""
        key = next((x for (y, _), x in s.stores.items() if y == name), told)
        s.net.approved.add((s.name, name, msg))
        if key and (s.names.get(key["g"]) == name or not s.keeps("approval held")) and (key["g"] not in s.going or not s.keeps("drop at approval")):
            s.approvals.add((key["g"], name, key["i"], S, msg))

    def drop(s, name, whole=True, during=None):
        """during is a call that comes when the mark is written and the approvals have ended, before name and entry go."""
        g = next(x["g"] for (y, _), x in s.stores.items() if y == name)
        if during:
            s.going, s.approvals = s.going | {g}, {x for x in s.approvals if x[0] != g}
            during()
            s.going = s.going - {g}
        s.stores = {k: x for k, x in s.stores.items() if k[0] != name}
        s.keys.pop(name, 0)
        s.values, s.pools = {k: x for k, x in s.values.items() if k[0] != name}, {k: x for k, x in s.pools.items() if x["key"]["name"] != name}
        if name[0] == "deal" or not s.keeps("record stays"):
            s.names.get(g) != name or s.names.pop(g)
        if during:
            return
        if whole:
            s.approvals = {x for x in s.approvals if x[0] != g}
        else:      # the drop has begun, and approvals are still there
            s.going.add(g)

    @step("name", "t0?")
    def install(s, name, t0=None):
        s.must(name in s.keys)
        s.keys[name] = s.keys[name] | dict(tables={} if s.forms("t0 formed") or t0 is None else dict(t0=t0))
        return True

    @step("name")
    def told(s, name):
        """The coordinator asks for a drop."""
        s.need(drop_caller=False)
        s.drop(name)
        return True

    # Signing. One call stands for the four that take bytes.
    @step("name", "S")
    def start(s, name, S):
        key, e, a = s.keys.get(name), s.values.get((name, S)), s.net.alg
        s.must(key and e)
        count = s.starts[key["g"], key["i"]] = s.starts.get((key["g"], key["i"]), 0) + 1
        seed = hedge(e["own"], key["g"], key["i"], S, count, s.fresh(64) if s.keeps("fresh bytes") else None)
        x = dict(key=key, e=e, S=S, at="made", pad=flow(32, seed, "pad"), draws=[a.nonce(seed, k, e, key["A"]) for k in range(e["row"]["K"])])
        x["cm"] = H("pad", x["pad"])
        s.pools[x["cm"]] = x
        return x["cm"], [(w + a.pad(x["pad"], k)) % 2048 for k, (_, _, w) in enumerate(x["draws"])]

    def pool(s, run, now, then):
        x = s.pools.get(run)
        s.must(x and x["at"] == now)
        x["at"] = then
        return x

    @step("run", "msg", "cms", "sums")
    def reveal(s, run, msg, cms, sums):
        x = s.pools.get(run)
        s.must(x)
        key = x["key"]
        fit = [y for y in s.approvals if (y[0], *y[2:]) == (key["g"], key["i"], x["S"], msg)]
        s.must(fit, tuple(cms) == x["S"], cms[key["i"]] == x["cm"], len(sums) == len(x["draws"]))
        s.need(pick_by_name=any(y[1] == key["name"] for y in fit))
        s.pool(run, "made", "bound").update(msg=msg, cms=cms, sums=sums, pub=s.net.alg.public(key) | key.get("tables", {}))
        x["mu"] = s.net.alg.ml.message_hash(x["pub"]["pk"], b"", msg)
        x["sid"] = H(cms, sums, x["mu"])
        return x["pad"]

    @step("run", "seeds")
    def score(s, run, seeds):
        x, a = s.pool(run, "bound", "scored"), s.net.alg
        s.must(tuple(seeds) == x["S"], *(H("pad", y) == x["cms"][j] for j, y in seeds.items()))
        x["c"] = [a.steer(x["pub"], x["mu"], (w - sum(a.pad(y, k) for y in seeds.values())) % 2048, x["e"]["row"]) for k, w in enumerate(x["sums"])]
        for k, c in enumerate(x["c"]):
            c is None or s.net.gate.setdefault((x["sid"], k), {}).update({x["key"]["i"]: (c[2], a.score(x["draws"][k][0], c[3], x["e"]))})
        return True

    @step("run", "k")
    def answer(s, run, k):
        x, n = s.pool(run, "scored", "spent"), s.net
        e, key = x["e"], x["key"]
        s.must(n.passes(x["sid"], k, x["S"], e["row"]))
        s.corrupt or n.released.append((s.name, key, x["S"], x["msg"], e))
        s.corrupt or n.cuts.setdefault(key["salt"], {}).setdefault(x["S"], {}).update({key["i"]: e["cut"]})
        return (x["draws"][k][1][:N1] + n.alg.ml.times(x["c"][k][3], e["share"][:N1] % PP * pow(e["D"], -1, PP) % PP) + masks(n, key["i"], key["pair"], x["S"], x["sid"], k)) % PP


def hedge(own, g, i, S, count, fresh): return flow(64, "hedge", own, g, i, S, count, fresh or count)
def masks(n, i, pair, S, *label): return sum(((1 if i < j else -1) * n.alg.rng(pair[j], label).integers(0, PP, N1) for j in S if j != i), np.zeros(N1, np.int64))


class Crowd:
    """The places of one description, and their coordinator. It sees each message, and it reads the state of corrupt parties only."""

    def __init__(K, net, make, desc, C=(), hosts=()):
        K.net, K.C, N = net, sorted(C), BUILD[desc["cls"]]["N"]
        K.p = {j: dict(hosts).get(j) or make(net, (len(net.all), j), j in C) for j in range(1, N + 1)}
        net.all.append(K)
        net.good = set(K.p) - set(C)
        K.desc = desc | dict(keys=[(p.vk, p.ek) for p in K.p.values()])
        K.plan = Plan(K.desc)

    def ask(K, who, name, each):
        out = {j: K.net.show(getattr(K.p[j], name)(**each(j))) for j in who}
        if any(x is None for x in out.values()):
            raise Stop(name)
        return out

    def deal(K, dealer="D", copy=None, to=None):
        """A trusted dealer, or one that copies the public values of a key and knows all that it hands out."""
        n, p, D = K.net, K.plan, type(K.p[1])(K.net, dealer, bool(copy))
        D.whole, D.further = K.p[1].whole, K.p[1].further
        while True:
            seeds, salt, pair = {U: D.fresh() for U in p.holders}, D.fresh(64), {x: D.fresh() for x in combinations(p.all, 2)}
            keys = {i: dict(i=i, desc=K.desc, salt=salt, scope=0, seeds={U: seeds[U] for U in p.mine(i)}, pair={sum(x) - i: k for x, k in pair.items() if i in x}, own=D.fresh()) for i in p.all}
            try:
                got = {i: D.checks(x) for i, x in keys.items()}
                break
            except Refused:
                pass
        total = sum(D.draw(keys[U[0]], "piece", U, K.desc["var"]["alpha"])[0] for U in p.holders)
        noise = D.draw(keys[1], "centre", (), K.desc["var"]["centre"], D.fresh())[0]
        A = D.fresh()
        K.key = copy or dict(A=A, u0=(total + noise) % n.alg.q * bool(K.desc["var"]["centre"]), t=n.alg.image(A, -noise if K.desc["var"]["centre"] else total))
        K.key, K.name = {x: K.key[x] for x in ("A", "u0", "t")} | dict(salt=salt), ("deal", dealer)
        K.ask(to or K.p, "take", lambda j: dict(dealer=dealer, tag=H("link", dealer, K.p[j].name), key={k: v for k, v in keys[j].items() if k != "seeds"} | K.key | dict(got=got[j])))
        return K

    def near(K, *good): return tuple(sorted(set(good) | set(K.C[:K.plan.T - len(good)])))

    def releases(K, S, msg, count, ask=True, tries=12):
        """Answered attempts: the pick, the answers, the label of the masks and the attempt."""
        [K.p[j].approve(K.name, S, msg) for j in S if ask or j in K.C]
        K.ask([j for j in S if (K.name, S) not in K.p[j].values], "tested", lambda j: dict(name=K.name, S=S))
        row = K.p[S[0]].values[K.name, S]["row"]
        for _ in range(count * tries):
            out = K.ask(S, "start", lambda j: dict(name=K.name, S=S))
            cms, sums = {j: x[0] for j, x in out.items()}, [sum(x[1][k] for x in out.values()) % 2048 for k in range(row["K"])]
            seeds = K.ask(S, "reveal", lambda j: dict(run=cms[j], msg=msg, cms=cms, sums=sums))
            K.ask(S, "score", lambda j: dict(run=cms[j], seeds=seeds))
            x = K.p[S[0]].pools[cms[S[0]]]      # picks and label are public
            for k in range(row["K"]):
                if K.net.passes(x["sid"], k, S, row):
                    yield x["c"][k], K.ask(S, "answer", lambda j: dict(run=cms[j], k=k)), cms, (x["sid"], k)
                    count -= 1
                    break
            [K.p[j].pools.pop(cms[j]) for j in S]
            if not count:
                return

    def combine(K, c, z):
        a, u0 = K.net.alg, K.key["u0"][:N1]
        K.net.met.add("centre") if "centre" not in K.net.base else 0
        u0 = u0 if "centre" in K.net.drop else mid(u0, a.q)
        return a.st.combine(a.ps, a.matrix(K.key["A"]), a.public(K.key)["t1"], c[1], c[2], c[3], mid(c[0] + sum(z.values()) - a.ml.times(c[3], u0), PP))

    def signs(K, S, msg=b"m", count=8, **more):
        """True if a stock verifier accepts a signature on this message."""
        a = K.net.alg
        return any(a.ml.stock_verify(a.ps, a.public(K.key)["pk"], b"", msg, sig) for c, z, *_ in K.releases(S, msg, count, **more) for sig in [K.combine(c, z)] if sig)

    def forged(K, s1, key=None):
        """True if this first part gives a short second part and a signature that a stock verifier accepts, on a message that nobody approved."""
        a, key = K.net.alg, key or K.key
        s1, pub = mid(s1, a.q), a.public(key)
        if abs(mid(key["t"] - a.image(key["A"], np.concatenate([s1, np.zeros(N2, np.int64)])), a.q)).max() > 600:
            return False
        for _ in range(400):
            y = K.net.rng.integers(-2 ** 18, 2 ** 18, N1)
            w1 = a.ml.decompose(a.ps, a.ml.mat_vec(a.matrix(key["A"]), y % a.q, a.ml.ZETAS))[0]
            ct = hashlib.shake_256(a.ml.message_hash(pub["pk"], b"", b"forged") + a.ml.w1_encode(a.ps, w1)).digest(64)
            c = a.ml.sample_in_ball(a.ps, ct)
            sig = a.st.combine(a.ps, a.matrix(key["A"]), pub["t1"], w1, ct, c, y + a.ml.times(c, s1))
            if sig:
                return a.ml.stock_verify(a.ps, pub["pk"], b"", b"forged", sig)
        return False

    def width(K, hidden, *shown, every=False):
        """The variance of the real sum hidden, in units of rho^2, given these sums and the cuts of released sets, or all estimates as the proof hands them out."""
        n, salt = K.net, K.key["salt"]
        rows = [*shown, *(n.sums.get(salt, {}).values() if every else (add(*((1, x) for x in c.values())) for c in n.cuts.get(salt, {}).values()))]
        hide = sorted({v for x in (hidden, *rows) for v in x if v[0] not in n.close()})
        y, M = np.array([hidden.get(v, 0) for v in hide]), np.array([[x.get(v, 0) for v in hide] for x in rows]).reshape(len(rows), len(hide)).T
        return float(np.linalg.norm(y - M @ np.linalg.lstsq(M, y, rcond=1e-10)[0] if rows and hide else y) ** 2)


def stray(net):
    """Releases that the theorem does not allow: on values that no check passed, on a key that failed, on the tables of another record or numbers of no row, or with no approval for this key."""
    return [why for who, key, S, msg, e in net.released for why, bad in (
        ("values", net.checked.get((key["salt"], key["i"], S)) != H(e["share"][:N1] % PP, e["rest"])), ("failed", key["salt"] in net.failed),
        ("tables", bool(key.get("tables"))), ("row", BUILD[key["desc"]["cls"]]["rows"][len(S)] != e["row"]), ("approval", (who, key["name"], msg) not in net.approved)) if bad]


def play(body, *a, **b):
    def run(net):
        try:
            return body(net, *a, **b)
        except Stop:
            return False
    return run
