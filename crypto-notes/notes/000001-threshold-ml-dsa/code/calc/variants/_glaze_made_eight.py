"""The eight steps, Rime's key generation and outsiders for glaze_joined_inputs.py (Tables A to C of proofs/glaze-joined.md).

The KEM and the identity signatures are ideal. So are the rounds of Rime, which give a matrix, a name and pair keys, and show all images at once.
"""
import copy

from _glaze_made import *


def identify(s, did, view, salt, A, u0, t): return H("kid", did, view, salt, A, u0 if s.forms("kid u0") else 0, t)


class Joined(Host):
    def sound(s, x): return False

    def claim(s, x):
        """The certificate is tested. Then a free g is recorded, or another key under g drops and g is recorded."""
        s.keeps("test at load") or s.test(x["desc"] | dict(form=s.form) if x["name"][0] == "deal" else x["desc"], False)      # only the test of the name of the programs drops
        other = s.names.get(x["g"])
        if x["name"][0] == "run" and other != x["name"] and s.keeps("load drops" if other else "load records") and (s.sound(x) or not s.keeps("load certificate")):
            other and any(y == other for y, _ in s.stores) and s.drop(other)
            s.hold(x["g"], x["name"])

    @step("name")
    def report(s, name): return (s.keys[name]["i"], name) if name in s.keys else None


class Namer(Party):
    @step("desc", "name", "words")
    def pick(s, desc, name, words):
        """The group names a key. Reports come on its channel, and acknowledgements from anyone."""
        if desc["form"] == "rime":
            s.need(acks=len(words) == len(desc["keys"]) and all(s.net.valid(vk, x, "ack", name) for (vk, _), x in zip(desc["keys"], words)))
        else:
            s.need(reports=len({i for i, x in words if x == name or not s.keeps("one name")}) == len(desc["keys"]))
        return True


class Eight(Joined):
    form, first = "eight", None

    def sound(s, x): return len(x.get("cert", ())) == len(x["desc"]["keys"]) and all(s.net.valid(vk, y, x["name"][1], 8, j, b"") for j, ((vk, _), y) in enumerate(zip(x["desc"]["keys"], x["cert"]), 1))

    def signed(s, g): return g["view"] if g["r"] == 8 or s.forms("view signed") else g["did"]
    def bound(s, g, j, parts, sd): return H("bound", g["view4"] if s.forms("bound view") else 0, j, sd, [x for x, rule in zip(parts, ("bound image", "bound first")) if s.forms(rule)])
    def cover(s, g, j, U): return s.net.F(g["step1"][j], "seal", U)

    def send(s, g, body):
        s.gen, g["sent"] = g, body
        return body, s.net.sign(s.sk, s.signed(g), g["r"], g["i"], body)

    @step("desc")
    def begin(s, desc):
        n, p, keys = s.net, s.test(desc), desc["keys"]
        s.must(p.m > 1, (s.vk, s.ek) in keys, len({k for x in keys for k in x}) == 2 * p.N == 2 * len(keys), s.first in (None, H(desc)))
        s.first, i, run = H(desc), keys.index((s.vk, s.ek)) + 1, s.fresh()
        out = {j: n.encaps(ek, n.F(run, "kem", j) if s.forms("kem name") else n.F(run, "coin")) for j, (_, ek) in enumerate(keys, 1) if j != i}
        g = dict(p=p, i=i, r=1, run=run, did=H("eight", desc), view=H("eight", desc), out=out, coin=n.F(run, "coin"),
                 seeds={U: n.F(run, "seed", U if s.forms("seed place") else 0) for U in p.mine(i) if U[0] == i} | s.lie.get("seeds", {}))
        return s.send(g, (H("coin", g["did"], i, [x for x, _ in out.values()], g["coin"]), {j: x for j, (x, _) in out.items()}))

    def fits(s, g, j, x):
        p, parts = g["p"], [N2] + [N1 + N2] * bool(g["p"].d["var"]["centre"])
        return {1: lambda: set(x[1]) == set(p.all) - {j}, 2: lambda: set(x) == {(l, U) for U in p.mine(j) if U[0] == j for l in U[1:]}, 3: lambda: list(x) == p.mine(j),
                7: lambda: [len(y) for y in x[0]] == parts}.get(g["r"], lambda: True)()

    @step("entries")
    def go(s, entries):
        n, a, g = s.net, s.net.alg, s.gen
        s.must(g and len(entries) == g["p"].N)
        p, i, got = g["p"], g["i"], [e[0] for e in entries]
        s.must(H(got[i - 1]) == H(g["sent"]), *(s.fits(g, j, x) for j, x in enumerate(got, 1)))      # (V2), after whose refusal the run waits on
        s.must(*(n.valid(vk, e[1], s.signed(g), g["r"], j, e[0]) for j, ((vk, _), e) in enumerate(zip(p.d["keys"], entries), 1)))
        s.gen, g["view"], g["r"] = None, H("view", g["view"], entries), g["r"] + 1      # any other refusal closes it
        r, v = g["r"], p.d["var"]
        if r == 2:
            g.update(first=got, view1=g["view"], step1={})
            for j in g["out"]:
                ss = (g["out"][j][1], n.decaps(s.dk, got[j - 1][1][i]))[::1 if i < j else -1]
                g["step1"][j] = n.join(ss, "step 1", g["did"], g["view"], min(i, j), max(i, j))
            out = {(j, U): xor(x, s.cover(g, j, U)) for U, x in g["seeds"].items() for j in U[1:]}
            [n.rule((s.cover(g, j, U), y), g["seeds"][U]) for (j, U), y in out.items()]
            return s.send(g, out)
        if r == 3:
            g["all"] = {U: g["seeds"][U] if U[0] == i else xor(got[U[0] - 1][i, U], s.cover(g, U[0], U)) for U in p.mine(i)}
            s.corrupt and n.tell(*g["all"].values())
            return s.send(g, {U: H("digest", g["view1"], U, x) for U, x in g["all"].items()})
        if r == 4:
            s.must(*(got[j - 1][U] == got[i - 1][U] for U in p.mine(i) for j in U))
            return s.send(g, g["coin"])
        if r == 5:
            s.must(*(H("coin", g["did"], j, list(g["first"][j - 1][1].values()), c) == g["first"][j - 1][0] for j, c in enumerate(got, 1)))
            key = g["key"] = dict(i=i, desc=p.d, view=g["view1"], salt=flow(64, "salt", g["view1"], got), A=H("rho", g["view1"], got), scope=0, seeds=g["all"])
            both = lambda j: [U for U in p.mine(i) if j in U]
            key["pair"] = {j: n.join(tuple(g["all"][U] for U in both(j)), "pair", key["salt"], (min(i, j), max(i, j), both(j)) if s.forms("pair named") else 0) for j in g["out"]}
            dealt = sum((s.draw(key, "piece", U, v["alpha"])[0] for U in g["seeds"]), np.zeros(N1 + N2, np.int64))
            parts = [a.image(key["A"], dealt)]
            if v["centre"]:
                var = v["centre"] / (p.m if s.forms("noise width") else p.N) if s.forms("noise each") else v["centre"] * (i == 1)
                g["psi"] = s.draw(key, "centre", (i,), var, n.F(g["run"], "noise") if s.forms("noise key") else g["coin"])
                parts.append(dealt + g["psi"][0])
            a.rate and s.split(key, [])      # all draws come before the commitment
            g["parts"] = [(x + sum((1 if i < j else -1) * s.mask(y, key["salt"], k) for j, y in g["step1"].items())) % a.q for k, x in enumerate(parts)]
            g["sd"], g["view4"] = n.F(g["run"], "commit"), g["view"]
            return s.send(g, s.bound(g, i, g["parts"], g["sd"]))
        if r == 6:
            g["bound"] = got
            if s.forms("echo"):
                return s.send(g, b"")
            r = g["r"] = 7
        if r == 7:
            return s.send(g, (g["parts"], g["sd"]))
        if r == 8:
            s.need(opens=all(s.bound(g, j, *x) == g["bound"][j - 1] for j, x in enumerate(got, 1)), below_q=all(0 <= y.min() and y.max() < a.q for x, _ in got for y in x))
            key = g["key"]
            key["u0"] = sum(x[1] for x, _ in got) % a.q if v["centre"] else np.zeros(N1 + N2, np.int64)
            key["t"] = (sum(x[0] for x, _ in got) - a.image(key["A"], key["u0"])) % a.q
            g["view"] = identify(s, g["did"], *(key[x] for x in ("view", "salt", "A", "u0", "t")))
            key["name"] = ("run", g["view"])
            g["got"] = s.checks(key)
            s.record(key)
            if not s.keeps("certified"):
                s.finish(g)
            return s.send(g, b"")
        key = g["key"]
        key["cert"] = [e[1] for e in entries]
        return (key["name"], i) in s.stores or s.finish(g)

    def finish(s, g):
        key = g["key"]
        s.write(key, g["got"])
        return s.load(name=key["name"], i=key["i"])

    def mask(s, key, salt, k):
        """The masks of the image (0) and of the first contribution (1)."""
        size, short = (N2, N1 + N2)[k], (1536, 2816)[k]
        x = s.net.alg.below(key, (salt, k if s.forms("mask apart") else 0), size) * s.forms(("mask image", "mask first")[k])
        return x if s.forms("mask count") else x * (np.arange(size) < short)


class Outsider(Host):
    form = "eight"

    @step("desc", "named", "view", "salt", "A", "u0", "t", "cert")
    def accept(s, desc, named, cert, **x):
        """The description and the name come on a trusted channel, and all else from anyone."""
        s.test(desc, False)
        s.must(len(x["u0"]) == N1 + N2, len(x["t"]) == N2, *(0 <= x[y].min() and x[y].max() < s.net.alg.q for y in ("u0", "t")))
        kid = identify(s, H("eight", desc), *(x[y] for y in ("view", "salt", "A", "u0", "t")))
        good = [s.net.valid(vk, y, kid, 8, j, b"") for j, ((vk, _), y) in enumerate(zip(desc["keys"], cert), 1)]
        s.need(all_sign=len(cert) == len(desc["keys"]) and all(good), trusted_name=named == kid)
        return kid if any(good) else None


class Rime(Joined):
    form = "rime"

    def sound(s, x): return True      # Recover has run Check

    def restart(s):
        """Only the recovery data are on disk, and Recover is the only way to a share."""
        super().restart()
        s.stores, s.data = {k: x for k, x in s.stores.items() if k[0][0] == "deal"}, getattr(s, "data", {})

    @step("name")
    def resume(s, name): return s.recover(**s.data[name]) if name in s.data else None

    @step("name")
    def report(s, name): return s.net.sign(s.sk, "ack", name) if name in s.keys else None

    def draw(s, key, kind, G, var, root=None): return super().draw(key | dict(salt=(key["salt"], key.get("turn"))), kind, G, var, root)

    def piece(s, key):
        """Piece, with its redraw."""
        S = tuple(Plan(key["desc"]).all)
        for key["turn"] in range(64):
            e = s.split(key, [S])[S]
            if not s.forms("no scale"):
                e["rest"] = e["rest"] * np.repeat([1, 4], [N1, N2])
            _, ok, more = s.verdict(key, S, e)
            if more and (ok or not s.keeps("key check")):
                return e["share"]
        raise Refused("no piece")

    @step("desc", "A", "salt", "pair")
    def begin(s, desc, A, salt, pair):
        p = s.test(desc)
        s.must(p.m == 1, p.N <= 16)
        i = desc["keys"].index((s.vk, s.ek)) + 1
        s.pid = H(desc)
        s.gen = dict(i=i, desc=desc, A=A, salt=salt, pair=pair, scope=0, seeds={(i,): s.fresh()}, u0=np.zeros(N1 + N2, np.int64))
        return s.net.alg.image(A, s.piece(s.gen))

    @step("images")
    def certify(s, images):
        key, s.gen = s.gen, None
        key.update(t=sum(images) % s.net.alg.q, name=("run", H("gid", key["desc"], key["A"], key["salt"], images)))
        s.checks(key)
        s.record(key)
        box = s.net.rng.bytes(32)
        s.net.box[box] = (s.sk, {x: key[x] for x in ("seeds", "pair")})      # only its party opens it
        return box, s.net.sign(s.sk, key["name"], key["i"], box)

    @step("desc", "A", "salt", "images", "cert")
    def recover(s, desc, A, salt, images, cert):
        """The data come from anyone."""
        n, name = s.net, ("run", H("gid", desc, A, salt, images))
        s.test(desc, s.keeps("test at load"))
        s.must(name not in s.stopped, H(desc) == s.pid, len(cert) == len(desc["keys"]), *(n.valid(vk, x[1], name, j, x[0]) for j, ((vk, _), x) in enumerate(zip(desc["keys"], cert), 1)))
        i = desc["keys"].index((s.vk, s.ek)) + 1
        s.must(n.box[cert[i - 1][0]][0] == s.sk)
        key = dict(i=i, desc=desc, A=A, salt=salt, scope=0, name=name, t=sum(images) % n.alg.q, u0=np.zeros(N1 + N2, np.int64)) | copy.deepcopy(n.box[cert[i - 1][0]][1])
        if not (n.alg.image(A, s.piece(key)) == images[i - 1]).all() and not s.corrupt:      # (V8) fails, which is a fault, so the stop is written
            s.stopped.add(name)
            raise Refused("fault")
        key["g"] = H("g", n.alg.public(key)["pk"])
        s.stores.pop((name, i), 0)
        s.write(key, {})
        if s.load(name=name, i=i):
            s.keeps("data stored") and not s.corrupt and s.data.setdefault(name, dict(desc=desc, A=A, salt=salt, images=images, cert=cert))
            return True


class Made(Crowd):
    def rounds(K, out, first, last=9, **hooks):
        """Rounds first to last on these entries. hooks r5 to r8 may change the entries of cheaters after they have seen all others."""
        for r in range(first, last + 1):
            if r == 7 and "echo" in K.net.drop:
                continue
            out = K.ask(K.p, "go", lambda j: dict(entries=list(out.values())))
            if r == 8:
                K.note(out)
            hooks.get("r%d" % (7 if r == 6 and "echo" in K.net.drop else r), lambda *a: 0)(K, out)
        return out

    def note(K, out):
        key = next(p.gen["key"] for j, p in K.p.items() if j in K.net.good and p.gen and "name" in p.gen["key"])      # it reads the public record only
        K.key, K.name = {x: key[x] for x in ("view", "salt", "A", "u0", "t")} | dict(cert=[e[1] for e in out.values()]), key["name"]

    def eight(K, last=9, **hooks):
        K.out = K.rounds(K.ask(K.p, "begin", lambda j: dict(desc=K.desc)), 2, last, **hooks)
        return K

    def say(K, out, c, body): out[c] = K.net.show(K.p[c].send(K.p[c].gen, body))

    def twin(K, j):
        """A copy of a party with its run and its disk."""
        if K.p[j].keeps("never copied"):
            K.net.refused.append((j, "copy", "never copied"))
            raise Stop
        x = copy.copy(K.p[j])
        x.__dict__.update(copy.deepcopy({k: v for k, v in x.__dict__.items() if k != "net"}))
        return x

    def rime(K, hand=True):
        n = K.net
        A, salt, pair = n.rng.bytes(32), n.rng.bytes(64), {x: n.rng.bytes(32) for x in combinations(K.p, 2)}
        n.tell(*(k for x, k in pair.items() if set(x) & set(K.C)))
        images = list(K.ask(K.p, "begin", lambda j: dict(desc=K.desc, A=A, salt=salt, pair={sum(x) - j: k for x, k in pair.items() if j in x})).values())
        K.data = dict(desc=K.desc, A=A, salt=salt, images=images, cert=list(K.ask(K.p, "certify", lambda j: dict(images=images)).values()))
        K.key, K.name = dict(A=A, salt=salt, t=sum(images) % n.alg.q, u0=np.zeros(N1 + N2, np.int64)), ("run", H("gid", K.desc, A, salt, images))
        K.ask(K.p if hand else (), "recover", lambda j: K.data)
        return K

    def named(K, *names): return Namer(K.net, "group").pick(desc=K.desc, name=K.name, words=[x for y in names or [K.name] for p in K.p.values() for x in [p.report(name=y)] if x])

    def again(K, who=None, **build):
        """A restart and a load, with these changes to the build."""
        for j in who or K.p:
            K.p[j].restart()
            K.p[j].__dict__.update(build)
        K.ask(who or K.p, *(("recover", lambda j: K.data) if K.desc["form"] == "rime" else ("load", lambda j: dict(name=K.name, i=j))))
        return K
