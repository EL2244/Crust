"""Values, ideal parts and part A for stateless_keygen_toy.py (proofs/stateless-keygen.md, Tables 1 to 3).

A purpose lists, for each side, pairs (point, identity key). A name is (side, number). Values are residues modulo q, or linear forms over a small field.
A test that a play drops has a rule name. The other tests, of the base or of Tables 2 and 3, cannot be dropped.
Some moves depend on how a step is written once its rule is gone. World.form names a second way to write it, and a row that gives a form runs on that one.
"""
from functools import lru_cache
from itertools import combinations

import _fips204 as FI
from _inputs_kit import *

Q, DRAWS, SPARE = 8380417, 4, 3
FULL, SMALL = (1280, 1536), (2, 2)


@lru_cache(maxsize=20000)
def _draw(seed, count):
    v = (np.frombuffer(hashlib.shake_256(seed).digest(8 * count), "<u8") % Q).astype(np.int64)
    v.flags.writeable = False
    return v


def power(v, e):
    out = np.ones_like(v)
    while e:
        out, v, e = (out * v % Q if e & 1 else out), v * v % Q, e >> 1
    return out


def same(a, b): return H(a) == H(b)
def refuse(why): raise Refused(why)
def must(t, why): return t or refuse(why)
def quorum(N, f): return (N + f) // 2 + 1
def names(p, side="new"): return [(side, k) for k in range(1, len(p[side]) + 1)]
def point(p, name): return p[name[0]][name[1] - 1][0]
def placed(p, name, sides): return isinstance(name, tuple) and len(name) == 2 and name[0] in sides and name[0] in p and 1 <= name[1] <= len(p[name[0]])
def sets(p): return list(combinations(range(1, len(p["new"]) + 1), len(p["new"]) - p["f"]))
def entry(pid, i, A, b): return H("entry", pid, i, A, b)
def digest(pid, lst): return H("list", pid, [(h["i"], h["T"]) for h in lst])


class World(Net):
    def __init__(n, seed=0, drop=(), forms=False, z=SMALL):
        super().__init__(seed, drop)
        n.forms_on, n.z, n.p, n.width = forms, z, PRIME if forms else Q, 2 if forms else z[0]
        n.count = 2 * sum(z) + SPARE
        n.pre, n.pads, n.voids, n.opened, n.purposes, n.key = {}, {}, set(), {}, {}, None
        n.form, n.sums, n.leads = None, [], []      # sums and leads are records for the judges, which no party reads

    def has(n, rule):
        n.met.add(rule)
        return rule not in n.drop

    def inv(n, x): return pow(int(x) % n.p, n.p - 2, n.p)

    def values(n, key, count, *label):
        if n.forms_on:
            return n.stream(key, count, *label)
        v = _draw(flow(32, "F", key, label), count)
        return np.concatenate([np.zeros(SPARE + 1, np.int64), v[SPARE + 1:]]) if label[0] == "a" and {label[1:], (None, label[2])} & n.voids else v      # planted zeros make an index void

    def rand(n, p, seeds, x, count, *label):
        """The point at x of the sharing that the seeds give under this label."""
        out = 0
        for A, k in seeds.items():
            w = 1
            for l, (y, _) in enumerate(p["new"], 1):
                w = w if l in A else w * (y - x) * n.inv(y) % n.p
            out = (out + n.values(k, count, *label) * w) % n.p
        return out

    def read(n, pts, x):
        """The value at x of the polynomial through pairs (point, vector)."""
        out = 0
        for a, (u, v) in enumerate(pts):
            w = 1
            for b, (y, _) in enumerate(pts):
                w = w if y == u else w * (x - y) * n.inv(u - y) % n.p
            out = (out + v * (w if all(y != u for y, _ in pts[:a]) else 0)) % n.p
        return out

    def fit(n, pts, count, degree):
        """A subset of count pairs on one polynomial of this degree, or None."""
        return next((S for S in combinations(pts, count) if all(same(n.read(S[:degree + 1], y), v) for y, v in S[degree + 1:])), None)

    def ranged(n, v, count): return isinstance(v, np.ndarray) and v.shape == (count,) and (n.forms_on or v.dtype != object and bool(((0 <= v) & (v < Q)).all()))

    def public(n, seed):
        n.sks[flow(32, "kem", seed)] = seed
        return flow(32, "kem", seed)

    def seal(n, ss, body, *label):
        """Strings of 32 bytes, each under a pad of its own, or values under one pad. The masked text is public, so pad and text give each other."""
        if isinstance(body, list):
            pads = [n.F(ss, label, k) for k in range(len(body))]
            for a, b in zip(pads, body):
                n.rule((a,), b), n.rule((b,), a)
            return [xor(a, b) for a, b in zip(pads, body)]
        n.pads.setdefault(H(ss, label), set()).add(H(body))
        if n.forms_on:
            return body + n.stream(ss, len(body), "pad", label)
        raw = np.asarray(body, "<u4").reshape(-1, 1).view(np.uint8)[:, :3].tobytes()
        return xor(raw, flow(len(raw), ss, label))

    def unseal(n, ss, box, *label):
        if isinstance(box, list):
            return [xor(n.F(ss, label, k), b) for k, b in enumerate(box)]
        if n.forms_on:
            return box - n.stream(ss, len(box), "pad", label)
        return np.frombuffer(xor(box, flow(len(box), ss, label)), np.uint8).reshape(-1, 3).astype(np.int64) @ np.array([1, 256, 65536])

    def word(n, pid, name, kind, *body): return (pid, name, kind if kind not in ("accept", "final") or n.has("kinds") else None, body)

    def signed(n, p, name, sig, kind, *body, sides=("new",)): return placed(p, name, sides) and n.valid(p[name[0]][name[1] - 1][1], sig, n.word(H(p), name, kind, *body))

    def hashed(n, label, parts):
        out = H(label, parts)
        n.rule(parts, out)
        return out

    def seeds(n, p, lst, held, kd0, who=None): return {A: n.hashed((kd0, A), [held[h["i"], A] for h in lst if h["i"][1] in A]) for A in sets(p) if who is None or who in A}

    def truth(n, p, lst):
        """All seeds of a list, from the values that hash to its tables."""
        held = {(h["i"], A): n.pre[v] for h in lst for A, v in h["T"].items()}
        return n.seeds(p, lst, held, H("kd0", H(p), digest(H(p), lst)))

    def matrix(n, rho, s1):
        if n.z is FULL:
            return FI.intt(FI.mat(FI.expand_a(rho), FI.ntt(s1.reshape(5, 256)))).reshape(-1) % Q
        return (_draw(rho, n.z[0] * n.z[1]).reshape(n.z[1], n.z[0]) * s1 % Q).sum(1) % Q


class Base(Party):
    """One place of a purpose: part A, step 8, marks and the disk. A machine is a dict of disks, and it may carry several places."""

    def __init__(s, net, corrupt=False, machine=None):
        super().__init__(net, None, corrupt)
        s.machine, s.ver, s.lie, s.out = {} if machine is None else machine, 1, {}, []
        sk, s.vk = net.pair("sig")
        s.machine[s.vk] = s.disk = dict(sk=sk)
        s.forget()
        if corrupt:
            net.tell(sk)

    def forget(s): s.view, s.served, s.value, s.joined = None, {}, None, {}

    def fits(s, p):
        keys = [k for side in ("old", "new") for _, k in p.get(side, ())]
        s.need(nonzero=all(x % s.net.p for side in ("old", "new") for x, _ in p.get(side, ())), points=all(len({x % s.net.p for x, _ in p.get(side, ())}) == len(p.get(side, ())) for side in ("old", "new")),
               keys_once=len(set(keys)) == len(keys))
        must(len(p["new"]) >= 3 * p["f"] + 1, "size")

    @step("p", "k")
    def join(s, p, k):
        """Its caller's word."""
        s.fits(p)
        must(p["new"][k - 1][1] == s.vk, "own key")
        s.p, s.pid, s.name = p, H(p), ("new", k)
        s.net.purposes[s.pid] = p
        s.disk.update(sigma=s.fresh(), d=1, lost=False, parts={}, leads=[])
        return True

    def report(s, leads, **m): s.out += [(c, s.net.show(wire(m))) for c in leads]

    @step("lead")
    def appoint(s, lead):
        """Its caller names a coordinator."""
        s.disk["leads"].append(lead)
        if s.keeps("named later"):
            s.tell([lead])

    def tell(s, leads):
        """A report of a join or a restart."""
        fin = s.disk.get("final")
        more = dict(hello=s.hello()) if not fin and s.keeps("report hello") else dict(given=s.given()) if fin and "delta" in fin and s.keeps("show delta") else {}
        s.report(leads, restart=True, commits=s.shown("commits", "sigs"), **more)

    def lose(s, redraw=False):
        """All writes but the purpose seed are lost, or the seed too."""
        keep = {k: s.disk[k] for k in ("sk", "sigma", "d", "leads")}
        s.disk.clear(), s.disk.update(keep, lost=True, parts={})
        s.forget()
        if redraw:
            s.draw()

    def draw(s):
        """Its caller gives the next draw number."""
        s.disk.update(sigma=s.fresh(), d=s.disk["d"] + 1)
        if s.keeps("draw report"):
            s.tell(s.disk["leads"])

    def sign(s, kind, *body, p=None, name=None): return s.net.sign(must(s.disk.get("sk"), "erased"), s.net.word(H(p) if p else s.pid, name or s.name, kind, *body))
    def F(s, *label): return s.net.F(must(s.disk.get("sigma"), "erased"), *label)
    def seed(s, peer): return s.F("kem", peer if s.net.has("kem names") else point(s.p, peer))
    def b(s, A): return s.F("b", A)
    def bound(s): return (s.disk.get("commits") or {}).get("L")

    def table(s):
        T = {A: entry(s.pid, s.name, A, s.b(A)) for A in sets(s.p) if s.name[1] in A}
        s.net.pre.update({v: s.b(A) for A, v in T.items()})
        return T

    @step()
    def hello(s):
        must("closed" not in s.disk or not s.keeps("closed"), "closed")
        keys = {l: s.net.public(s.seed(l)) for side in ("old", "new") if side in s.p for l in names(s.p, side) if l != s.name}
        pairs = {l: H(k) for l, k in keys.items()}
        return dict(j=s.name, d=s.disk["d"], pairs=pairs, sig=s.sign("hello", s.disk["d"], pairs), keys=keys)

    def serves(s, p, me, hello, ek, rule):
        """The tests on a hello and on the key that is shown, at the place me of p. rule names the step, or is None where the tests are those of the base."""
        j, n = hello["j"], s.net
        old = not s.keeps("new hello" if rule is None else "r1 new")
        must(placed(p, j, ("new", "old") if old else ("new",)) and j != me and 1 <= hello["d"] <= DRAWS, "hello")
        ok = n.signed(p, j, hello["sig"], "hello", hello["d"], hello["pairs"], sides=("new", "old"))
        own = hello["pairs"].get(me) == H(ek)
        if rule:
            s.need(**{rule + "_hello": ok, rule + "_key": H(ek) in hello["pairs"].values(), rule + "_own": own or H(ek) not in hello["pairs"].values()})
        else:
            must(ok and own, "hello")
        seen = s.served.setdefault((H(p), j), set())
        seen.add(H(hello["d"], hello["pairs"]))
        must(len(seen) <= DRAWS, "cap")
        return j

    def item(s, pid, me, j, ek, body, *label, coins=True, pad=True):
        ct, ss = s.net.encaps(ek, s.F("coins", pid, me, j if coins else None, H(ek)))
        return dict(j=j, hk=H(ek), ct=ct, box=s.net.seal(ss, body, pid, me, j if pad else None, H(ek), *label))

    def within(s, j, A): return j[1] in A and (j[0] == "new" or s.net.form != "sets of names")      # a set holds numbers, so an old name passes for the new place of its number
    def layout(s, lst, i, j): return [(h["i"], A) for A in sets(s.p) if i[1] in A and s.within(j, A) for h in lst if h["i"][1] in A]

    @step("hello", "ek")
    def deal(s, hello, ek):
        j, T = s.serves(s.p, s.name, hello, ek, None), s.table()
        body = s.lie.get("deal", lambda j, v: v)(j, [s.b(A) for A in T if s.within(j, A)] + [s.F("part", j)])
        it = s.item(s.pid, s.name, j, ek, body, "deal", H(T))
        return dict(kind="deal", i=s.name, d=s.disk["d"], T=T, item=it, sig=s.sign("deal", s.disk["d"], H(T), H(it)), head=dict(i=s.name, T=T, sig=s.sign("table", H(T))))

    def listed(s, lst):
        p, who = s.p, [h["i"] for h in lst]
        old = "old" in p and not s.keeps("new dealers")
        must(rising(who) and all(s.net.signed(p, h["i"], h["sig"], "table", H(h["T"]), sides=("new", "old") if old else ("new",)) for h in lst), "list")
        must(all(h["i"][0] == "old" and not h["T"] or h["T"].keys() == {A for A in sets(p) if h["i"][1] in A} for h in lst), "list")
        must(s.corrupt or len(lst) >= (p["f"] if "old" not in p or s.keeps("list size") else p["fo"]) + 1, "list size")
        return digest(s.pid, lst), [h for h in lst if h["T"]]

    def gather(s, lst, items):
        """The list's hash, the bytes that it holds, and a complaint if one is due. It writes the parts that step 6 keeps."""
        n, (L, live) = s.net, s.listed(lst)
        T, held, grief = {h["i"]: h["T"] for h in live}, {}, None
        true = lambda i, A, b: entry(s.pid, i, A, b) == T[i][A]
        for w in ("mark", "commits"):
            held.update({k: b for k, b in s.disk.get(w, {}).get("held", {}).items() if k[0] in T and k[1] in T[k[0]] and true(*k, b)})
        for m in items:
            i, it = m["i"], m["item"]
            if not placed(s.p, i, ("new",)) or i == s.name or it["j"] != s.name or it["hk"] != H(n.public(s.seed(i))):
                continue
            ss = n.decaps(s.seed(i), it["ct"])
            if m["kind"] == "deal" and n.signed(s.p, i, m["sig"], "deal", m["d"], H(m["T"]), H(it)) and 1 <= m["d"] <= DRAWS:
                body, at = n.unseal(ss, it["box"], s.pid, i, s.name, it["hk"], "deal", H(m["T"])), [(i, A) for A in sets(s.p) if i[1] in A and s.name[1] in A]
                tested = same(T.get(i), m["T"])
                if len(body) != len(at) + 1 or tested and not all(true(*k, b) for k, b in zip(at, body)):
                    grief = grief or tested and dict(m=m, seed=s.seed(i))
                    continue
                held.update(zip(at, body) if tested else ())
                if s.disk["parts"].get(i, (0,))[0] < m["d"]:
                    s.disk["parts"][i] = (m["d"], body[-1])
            elif m["kind"] == "forward" and m["L"] == L and n.signed(s.p, i, m["sig"], "forward", L, H(it)):
                body, at = n.unseal(ss, it["box"], s.pid, i, s.name, it["hk"], "forward", L), s.layout(live, i, s.name)
                if len(body) == len(at) and all(true(*k, b) for k, b in zip(at, body)):
                    held.update(zip(at, body))
                else:
                    grief = grief or dict(m=m, seed=s.seed(i))
        for A in T.get(s.name, ()):
            if (s.name, A) not in held and (true(s.name, A, s.b(A)) or not s.keeps("own bytes")):
                held[s.name, A] = s.b(A)
        whole = all(k in held for k in s.layout(live, s.name, s.name))
        return L, live, held if whole else None, grief

    def holds(s, lst, items):
        L, live, held, _ = s.gather(lst, items)
        must(s.bound() in (None, L), "bound"), must(held is not None, "lacks")
        kd0 = H("kd0", s.pid, L)
        return L, kd0, held, s.net.seeds(s.p, live, held, kd0, s.name[1])

    def pair(s, kd0, j):
        if j not in s.disk["parts"]:
            return None
        mine, theirs = s.F("part", j), s.disk["parts"][j][1]
        return s.net.hashed(("pair", kd0), [mine, theirs] if s.name < j else [theirs, mine])

    def tags(s, kd0, *on): return {j: flow(32, "mac", k, kd0, s.name, j, on) for j in names(s.p) if j != s.name for k in [s.pair(kd0, j)] if k}
    def tagged(s, kd0, i, tag, *on): return placed(s.p, i, ("new",)) and i != s.name and s.pair(kd0, i) is not None and tag == flow(32, "mac", s.pair(kd0, i), kd0, i, s.name, on)
    def free(s): return s.corrupt or s.disk["d"] == 1 and not s.disk["lost"]

    def counted(s, p, sigs, count, kind, *body, rule=None):
        """Signatures of count distinct new places. With a rule, the three tests have names."""
        sides = ("new", "old") if rule and "old" in p and not s.keeps(rule + " new") else ("new",)
        good = [i for i, v in sigs if s.net.signed(p, i, v, kind, *body, sides=sides)]
        return len(good if rule and not s.keeps(rule + " distinct") else set(good)) >= count

    @step("lst", "items")
    def accept(s, lst, items):
        L, _, held, grief = s.gather(lst, items)
        if grief:
            return dict(complaint=grief)
        must(s.bound() in (None, L), "bound"), must(held is not None, "lacks"), must(s.free(), "no accept")
        return dict(sig=s.sign("accept", L))

    @step("lst", "items", "hello", "ek")
    def forward(s, lst, items, hello, ek):
        j, (L, _, held, _) = s.serves(s.p, s.name, hello, ek, None), s.holds(lst, items)
        it = s.item(s.pid, s.name, j, ek, [held[k] for k in s.layout([h for h in lst if h["T"]], s.name, j)], "forward", L)
        return dict(kind="forward", i=s.name, L=L, item=it, sig=s.sign("forward", L, H(it)))

    def certified(s, L, cert): return cert["lead"] in s.disk["leads"] and s.net.valid(cert["lead"], cert["sig"], s.pid, "certificate", L) and s.counted(s.p, cert["accepts"], 2 * s.p["f"] + 1, "accept", L)

    @step("lst", "items", "cert")
    def commit(s, lst, items, cert):
        L, _, held, _ = s.holds(lst, items)
        must(s.certified(L, cert), "certificate"), s.need(ban=s.free())
        must(s.disk.setdefault("mark", dict(L=L, lst=lst, held=held, cert=cert))["L"] == L, "marked")
        return s.sign("commit", L)

    def shown(s, w, field):
        r = s.disk.get(w)
        return r and dict(lst=r["lst"], **{field: r[field]}, **({} if s.keeps("no bytes") or s.corrupt else dict(held=list(r["held"].values()))))

    @step()
    def marks(s): return dict(mark=s.shown("mark", "cert"), commits=s.shown("commits", "sigs"))

    def bind(s, L, lst, held, sigs, ok):
        """It writes the commits, and shows them to the named coordinators."""
        if ok and "commits" not in s.disk:
            s.disk["commits"] = dict(L=L, lst=lst, held=held, sigs=sigs)
            if s.keeps("report commits"):
                s.report(s.disk["leads"], commits=s.shown("commits", "sigs"))

    def read(s):
        """The adversary reads the machine."""
        s.net.show([{k: v for k, v in d.items()} for d in s.machine.values()])
        s.net.show([s.value, s.view])


def judge(net, p, lst, hello, grief):
    """The name that a complaint proves false, or None (Table 1)."""
    m, j, L = grief["m"], hello["j"], digest(H(p), lst)
    i, it, T = m["i"], m["item"], {h["i"]: h["T"] for h in lst}
    if not (net.signed(p, j, hello["sig"], "hello", hello["d"], hello["pairs"]) and it["j"] == j and it["hk"] == H(net.public(grief["seed"])) == hello["pairs"].get(i)):
        return None
    ss = net.decaps(grief["seed"], it["ct"])
    if m["kind"] == "deal" and same(T.get(i), m["T"]) and net.signed(p, i, m["sig"], "deal", m["d"], H(m["T"]), H(it)):
        body, at = net.unseal(ss, it["box"], H(p), i, j, it["hk"], "deal", H(m["T"]))[:-1], [(i, A) for A in sets(p) if i[1] in A and j[1] in A]
    elif m["kind"] == "forward" and m["L"] == L and net.signed(p, i, m["sig"], "forward", L, H(it)):
        body, at = net.unseal(ss, it["box"], H(p), i, j, it["hk"], "forward", L), [(h["i"], A) for A in sets(p) if i[1] in A and j[1] in A for h in lst if h["i"][1] in A]
    else:
        return None
    return i if len(body) != len(at) or any(entry(H(p), k[0], k[1], b) != T[k[0]][k[1]] for k, b in zip(at, body)) else None
