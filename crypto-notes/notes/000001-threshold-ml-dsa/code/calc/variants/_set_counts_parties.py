"""Parties for set_counts_inputs.py: Tables A and B of proofs/glaze-set-counts.md and the first check on a set as steps on messages.

A Host is the state of one process under one name, on a Disk. A Dealer deals once. Ideal parts: key generation up to step 12, the seal, links, signatures of parties,
the engine, steps 3 and 4 of a pool and proofs. Disks, locks and crashes are Python values. A drop reaches one process, and there is no clock.
The mark under g by which a new process goes on with a drop (specs/glaze.md, section 11) is written only where a World asks for it, and it bars no step.
Forms are small keys whose values are linear forms, and Vectors are keys at full size.
The World also judges: from the steps of honest parties it tests the claims of Lemma 3, and it counts the verdicts.
"""
import copy
from collections import Counter, defaultdict
from contextlib import contextmanager
from functools import cache
from itertools import combinations
from math import cos, log, pi, sqrt

from _few import rime
from _inputs_kit import *
from _set_counts_rows import ROWS, Counted, variances

_steer, _mldsa = rime("_steer"), rime("_mldsa")
_steer.FILTER.update({65: 1001, 87: 1507})
Q, TWIST, ZERO = _mldsa.Q, np.exp(1j * np.pi * np.arange(256) / 256), bytes(32)
P, UNIT = 240 * Q * 2 ** 13 + 1, log(2) / (3 * 2 ** 37)
COS = np.array([[round(cos(pi * (t * (2 * z + 1) % 512) / 256) * 2 ** 48) for t in range(1, 128)] for z in range(128)], np.int64)
fft, ifft = (lambda x: np.fft.fft(x * TWIST.conj())), (lambda x: (np.fft.ifft(x) * TWIST).real)
rng_of = lambda *a: np.random.default_rng(list(H(*a)))


def charge(c):
    """The charge of (N2), in integers."""
    u = _mldsa.times(c, np.concatenate([c[:1], -c[:0:-1]]))
    return ((int(u[0]) << 48) + 2 * (COS @ u[1:128]) + 2 ** 15 + 2 ** 32 - 1) >> 32


def weight(S, i, m):
    out = 1
    for j in S:
        if j != i:
            out = out * (j + 1) * pow(j - i, -1, m) % m
    return out


class Table:
    """Rows and classes of a build. At 3 of 6 (rows 11 to 21) and 4 of 7 (31 to 41) copies go up to pairs. A level is 'early' if it counts on the early mark."""

    def __init__(t, **other):
        t.rows, t.classes, t.keys = {}, {}, {}
        for at, T, N in ((10, 3, 6), (30, 4, 7)):
            count, none = dict(T=T, N=N, top=2, pools=1, lanes=2, U=600, cap=32, late=False), dict(T=T, N=N, top=N - T + 1, form=None, late=False)
            kinds = dict(early=count | dict(form="early"), late=count | dict(form="late"), narrow=count | dict(form="early", U=300), lasting=none, first=none | dict(late=True))
            for kind, c in kinds.items():
                t.classes[kind, T], t.keys[kind, T] = c | (other if c["form"] else {}), Counted(T, N, 2, "9 9", (2, 2), (2 ** 20,))
            for no, (kind, size, var) in enumerate((("early", T, 2), ("late", T, 2), ("narrow", T, 1), ("early", N - 1, 2), ("early", N, 2), ("late", N, 2), ("lasting", T + 1, 2),
                                                    ("early", T, 2), ("first", T, 2), ("first", T, 2), ("lasting", T, 2)), start=at + 1):
                t.rows[no] = dict(cls=(kind, T), size=size, var=var, K=2, early=t.classes[kind, T]["form"] == "early" and size == T, level=0, window=P // 2)
        for no, e, form, K in ((111, ROWS[10], "early", 28), (112, ROWS[11], "early", 7), (113, ROWS[11], "late", 7)):
            t.classes[no, 17], t.keys[no, 17] = dict(T=17, N=25, top=3, pools=1, lanes=2, U=e.ledger, cap=2 ** 14, late=False, form=form), e.key
            t.rows[no] = dict(cls=(no, 17), size=17, var=1, K=K, early=form == "early", level=round(e.line.row.level / 1e3 / UNIT), window=round(3.5 / UNIT))

    def digest(t, rows):
        c = t.classes[t.rows[rows[0]]["cls"]]
        return H([t.rows[r] for r in rows], c["T"], c["N"], c["top"]), H(c)


TABLE = Table()


class Forms:
    """A key of two values, and a check on a rest is a coin. A form has no size, so at each release the judge hands out the sum of the honest nonces plus c times the key.
    On a sound set the responses show this sum anyway. On another set it stands for the shortness of nonces, which Vectors have."""

    tau, small = 49, True

    def make(a, net, d, key, kind):
        c = TABLE.classes[TABLE.rows[d["rows"][0]]["cls"]]
        s = net.secret(2) if kind == "protected" else net.stream(key, 2, "key")
        co, salt = [net.stream(key, 2, "f", e) for e in range(1, c["T"])], flow(32, "salt", key)
        net.whole.setdefault(salt, s)
        held = lambda i, x: dict(rests={S: H(x, S) for S in d["sets"] if i in S}) if d["sets"] else dict(seeds=x)      # on listed sets, rests and no seeds
        body = lambda i: dict(share=s + sum(x * pow(i + 1, e, PRIME) for e, x in enumerate(co, start=1)), **held(i, net.F(key, "own", i)),
                              pair={j: net.F(key, "pair", min(i, j), max(i, j)) for j in range(c["N"]) if j != i})
        return dict(salt=salt, pk=flow(32, "pk", key)), {i: body(i) for i in range(c["N"])}

    def passes(a, net, rec, i, body, S, row): return rec["salt"] not in net.unchecked or i not in net.weak or H(body["rests"][S] if "rests" in body else body["seeds"], S, row)[0] % 3 > 0
    def tested(a, rec, i, body, S, row, w): return dict(share=body["share"] * weight(S, i, PRIME))
    def coin(a, rng): return int(rng.integers(P))
    def nonce(a, net, rec, t, key, k): return dict(y=net.stream(key, 2, "y", k), theta=int(rng_of(key, k).integers(P))), rng_of(key, k, 1).integers(0, 2048, 8)
    def score(a, t, x, c): return x["theta"]
    def digest(a, rec, msg): return H(rec["pk"], msg)
    def scalar(a, pick): return int.from_bytes(pick[2][:4], "little") % (PRIME - 1) + 1
    def answer(a, net, t, x, pick, masks): return x["y"] + t["share"] * a.scalar(pick) + sum(net.stream(k, 2, label) * sign for sign, k, label in masks)

    def steer(a, rec, size, mu, x):
        for j in range(64):
            c = _mldsa.sample_in_ball(_mldsa.SETS[65], ct := flow(48, mu, x, j))
            if _steer.admissible(_mldsa.SETS[65], c):
                return None, None, ct, c

    def combine(a, net, rec, msg, pick, zs, name):
        return all(sum(zs) == sum(net.nonces[name].values()) + net.whole[rec["salt"]] * a.scalar(pick))


class Vectors:
    """A key on triples at 17 of 25, with exact rests, Shamir shares and masks modulo q. Normal values stand for the samplers, and the check is in floating point."""

    small = False

    def __init__(a, e):
        row = e.line.row
        a.key, a.row, a.ps, (a.n1, a.n2), a.tau, a.picks = e.key, row, _mldsa.SETS[int(row.fmt.name)], row.sizes, row.fmt.tau, {}
        a.var, a.rho = np.repeat([float(x) for x in variances(e.line)[0]], [row.fmt.l, row.fmt.k])[:, None], np.repeat(np.array(row.widths) / 1000, row.sizes)
        a.copy, a.public = cache(a.copy), cache(a.public)

    def copy(a, salt, Z, root): return np.rint(rng_of("copy", salt, Z, root).standard_normal(a.n1 + a.n2) * a.rho * sqrt(a.key.alpha[len(Z)]) * 32).astype(np.int64)
    def root(a, seeds, Z): return H(Z, [x for G, x in sorted(seeds.items()) if (G == Z if len(Z) == 1 else len(G) == 3 and set(Z) <= set(G))])
    def image(a, ahat, y): return (_mldsa.mat_vec(ahat, y[:a.n1], _mldsa.ZETAS) + y[a.n1:]) % Q

    def public(a, seed, t):
        ahat, (t1, t0) = _mldsa.expand_a(a.ps, seed), _mldsa.power2round(np.frombuffer(t, np.int64))
        return ahat, t1, _steer.Key(a.ps, ahat, t0, a.row.dev2, flips=6)

    def make(a, net, d, key, kind):
        N, T, m, r, salt, seed = 25, 17, 9, rng_of(key), flow(32, "salt", key), flow(32, "rho", key)
        seeds = {G: flow(32, key, G) for g in (1, 3) for G in combinations(range(N), g)}
        s = sum((a.copy(salt, (i,), a.root({(i,): seeds[i,]}, (i,))) + np.rint(r.standard_normal(a.n1 + a.n2) * 32 * m * sqrt(8)).astype(np.int64) + 16 * m) // (32 * m) for i in range(N))
        co, t = r.integers(0, Q, (T - 1, a.n1)), a.image(_mldsa.expand_a(a.ps, seed), s)
        net.whole.setdefault(salt, s)
        held = lambda i: dict(rests={S: a.rest(salt, i, seeds, S, a.key.weights(T)) for S in d["sets"] if i in S}) if d["sets"] else dict(seeds={G: x for G, x in seeds.items() if i in G})
        body = lambda i: dict(share=(s[:a.n1] + sum(x * pow(i + 1, e, Q) % Q for e, x in enumerate(co, start=1))) % Q, **held(i),
                              pair={j: flow(32, key, "pair", min(i, j), max(i, j)) for j in range(N) if j != i})
        return dict(salt=salt, seed=seed, t=t.tobytes(), pk=_mldsa.pk_encode(seed, _mldsa.power2round(t)[0])), {i: body(i) for i in range(N)}

    def rest(a, salt, i, seeds, S, w):
        sets, own = [Z for z in (1, 2, 3) for Z in combinations(range(25), z) if i in Z and (z, len(set(Z) & set(S))) in w], {G: x for G, x in seeds.items() if i in G}
        return (sum(int(w[len(Z), len(set(Z) & set(S))] * 2 ** 24 * 2520) * a.copy(salt, Z, a.root(own, Z)) for Z in sets) + 2 ** 28) >> 29

    def tested(a, rec, i, body, S, row, w):
        x = fft((body["rests"][S] if "rests" in body else a.rest(rec["salt"], i, body["seeds"], S, w)).reshape(-1, 256) / 2520)
        gamma = (abs(x) ** 2 / a.var).sum(0)
        kappa = np.sqrt(gamma / (1 - float(a.row.omega2)))
        return dict(share=body["share"] * weight(S, i, Q) % Q, x=x, gamma=gamma, kappa=kappa, phi=(1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma)

    def passes(a, net, rec, i, body, S, row):
        g = a.tested(rec, i, body, S, row, a.key.weights(17))["gamma"]
        return a.tau * g.mean() + a.row.fmt.spread * g.std() <= a.row.big_b ** 2 * (1 - float(a.row.omega2)) / 1.005

    def coin(a, rng): return round(rng.exponential() / UNIT)

    def nonce(a, net, rec, t, key, k):
        r = rng_of(key, k)
        g, n0 = r.standard_normal(257), r.standard_normal(t["x"].shape) * np.sqrt(a.var)
        pull = fft(g[:256]) / t["kappa"] - t["phi"] * (t["x"].conj() * fft(n0) / a.var).sum(0)
        y = np.rint(n0 + ifft(t["x"] * pull) + 16 * r.standard_normal(n0.shape)).astype(np.int64).ravel()
        return dict(y=y[:a.n1], g=g), a.image(a.public(rec["seed"], rec["t"])[0], y) // 4092

    def score(a, t, x, c):
        kc, b = ifft(t["kappa"] * fft(c)), a.row.big_b
        return round((-(kc @ x["g"][:256] + sqrt(b * b - kc @ kc) * x["g"][256]) - b * b / 2) / UNIT)

    def digest(a, rec, msg): return _mldsa.message_hash(rec["pk"], b"", msg)

    def steer(a, rec, size, mu, x):
        if (name := H(mu, x)) not in a.picks:
            a.picks[name] = _steer.steer(a.public(rec["seed"], rec["t"])[2], mu, (x * 4092 + size * 2046) % Q)
        return a.picks[name]

    def answer(a, net, t, x, pick, masks): return (x["y"] + _mldsa.times(pick[3], t["share"]) + sum(sign * rng_of(k, label).integers(0, Q, a.n1) for sign, k, label in masks)) % Q

    def combine(a, net, rec, msg, pick, zs, name):
        ahat, t1, _ = a.public(rec["seed"], rec["t"])
        return _steer.combine(a.ps, ahat, t1, *pick[1:], (pick[0] + sum(zs)) % Q)


class Crash(Exception):
    """The process ends inside a step."""


class World(Net):
    """The net, with the ideal parts of this file, a point at which a step of an honest process can be interrupted, and the judge."""

    def __init__(n, seed=0, drop=(), alg=None):
        super().__init__(seed, drop)
        n.alg, n.hook, n.sent, n.trap, n.sealed, n.whole, n.unchecked, n.weak = alg or Forms(), None, None, n.rng.bytes(32), {}, {}, set(), set()
        n.bad, n.main, n.good, n.cls, n.sets, n.views, n.coins, n.nonces, n.scores, n.share = set(), None, set(), None, (), {}, {}, defaultdict(dict), defaultdict(dict), {}
        n.lists, n.tossed, n.bound, n.full, n.done, n.answers, n.gone, n.out, n.sums = defaultdict(set), Counter(), defaultdict(dict), set(), defaultdict(set), defaultdict(dict), set(), set(), {}
        n.verdicts, n.members, n.marked = defaultdict(dict), {}, False

    def on(n, rule):
        """False if the rule is dropped. For rules that fix a string which two parties form alike."""
        n.met.add(rule)
        return rule not in n.drop

    def keys(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def pause(n, p, point):
        if n.hook and n.hook[:2] == (p, point):
            f, n.hook = n.hook[2], None
            f()

    def seal(n, ek, coins, x):
        ct, ss = n.encaps(ek, coins)
        n.sealed[ct] = ss, wire(x)
        return ct

    def unseal(n, dk, ct): return wire(n.sealed[ct][1]) if ct in n.sealed and n.decaps(dk, ct) == n.sealed[ct][0] else None

    def shows(n):
        """The number of sums on the key that the view fixes. Two give the key."""
        [n.show(x) for ss, x in n.sealed.values() if ss in n.close()]
        return n.fixes()

    def engine(n, procs):
        """One session among processes that hold one task. Each gets its coins from its own session."""
        tasks = [p.task for p in procs if not p.corrupt]
        if any(p.task is None for p in procs) or any(t[:4] != tasks[0][:4] for t in tasks):
            return None
        pid, count = n.rng.bytes(32), tasks[0][2]
        n.coins[pid] = [n.alg.coin(n.rng) for _ in range(count)]
        parts = [n.rng.integers(0, P, count) for _ in procs[1:]]
        for p, x in zip(procs, [(np.array(n.coins[pid]) - sum(parts)) % P] + parts):
            p.coins[pid], p.task = (p.task, x), None
        return pid

    def proof(n, *statement): return H(n.trap, statement)

    def waits(n, name):
        return name in n.full and name not in n.out and name not in n.gone and len(set(n.answers[name].values())) < 2

    def note(n, p, kind, pid=None, b=None, x=None):
        """The judge. It reads steps of honest parties under the protected key."""
        if p.i not in n.good or (n.members[pid, p.i] if pid else p.rec)["salt"] != n.main:
            return
        if kind == "verdict":
            S, ok = x
            seen = n.verdicts[p.i]
            n.bad |= {"two verdicts"} if seen.get(S, ok) != ok else {"unlisted"} if S not in n.sets else set()
            seen[S] = ok
            count = [list(v.values()).count(False) for v in n.verdicts.values()]
            n.bad |= {"two refusals"} if max(count) > 1 or sum(count) > 1 else set()
            return
        pool, c, name = n.members[pid, p.i], n.cls, (pid, b)
        S, row = pool["set"], TABLE.rows[pool["row"]]
        honest, counted = n.good & set(S), c["form"] and len(S) == c["T"]
        if kind == "list":
            n.lists[pid, x].add(p.i)
            if n.lists[pid, x] == honest and row["early"]:
                n.tossed[frozenset(S)] += len(pool["coins"])
                n.bad |= {"lists"} if n.tossed[frozenset(S)] > c["pools"] * c["cap"] else set()
        elif kind == "bind":
            n.bound[name][p.i] = x
            if n.bound[name].keys() == honest and len(set(n.bound[name].values())) == 1:
                n.full.add(name)
                n.done[frozenset(S)].add(pid)
                n.bad |= {"pools"} if counted and len(n.done[frozenset(S)]) > c["pools"] else set()
        elif kind == "drop":
            n.gone.add(name)
        elif kind == "answer":
            before, (label, pick) = n.waits(name), x
            n.answers[name][p.i] = label
            if n.answers[name].keys() == honest and len(set(n.answers[name].values())) == 1:
                n.out.add(name)
                k, inner = label[1], [Z for z in (1, 2) for Z in combinations(sorted(n.good), z) if p.i in Z]
                total = (n.coins[pid][k] + sum(n.scores[pid, k].values())) % P
                n.bad |= set() if row["level"] <= total < row["level"] + row["window"] else {"untested"}
                if counted:
                    n.sums[pid] = n.sums.get(pid, 0) + abs(fft(pick[3])) ** 2 * TABLE.rows[n.first]["var"] / row["var"]
                    n.bad |= ({"sum"} if n.sums[pid].max() > c["U"] else set()) | (set() if before else {"late"})
                elif c["form"] and len(honest) * sum(pool["weights"].get((len(Z), len(set(Z) & set(S))), 0) for Z in inner) != 1:
                    n.bad.add("uncounted")
                if isinstance(n.alg, Forms):
                    n.show(sum(n.nonces[pid, k][i] for i in honest) + n.whole[n.main] * n.alg.scalar(pick))
        if counted and max(Counter(y % c["lanes"] for x, y in n.full if x == pid and n.waits((x, y))).values(), default=0) > 1:
            n.bad.add("lanes")


class Disk:
    def __init__(d, key): d.key, d.files, d.locks, d.procs = key, {}, {}, []

    def copy(d, *kinds):
        """A new disk with these files, and a key of its own for the tag on marks."""
        out = Disk(H(d.key))
        out.files = {k: copy.deepcopy(v) for k, v in d.files.items() if k[0] in kinds}
        return out


class Reader(Party):
    table = TABLE

    def base(s, *tests):
        """Tests that the base files print. They are never dropped."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def held(s, store, key):
        if key not in store:
            raise Refused("held")
        return store[key]

    def read(s, d):
        rows = [s.held(s.table.rows, r) for r in d["rows"]]
        s.need(one_class=len({r["cls"] for r in rows}) == 1)
        mine, c = s.table.digest(d["rows"]), s.table.classes[rows[0]["cls"]]
        s.base(rising(d["rows"]), rising(d["sets"]), len(set(d["keys"])) == len(d["keys"]) == c["N"], d["cd"][0] == mine[0])
        s.need(digest=d["cd"][1] == mine[1])
        return c if s.keeps("own numbers") else c | d.get("numbers", {})

    def said(s, did, dealer, digest, i, half):
        on = s.net.on
        return ("confirm", on("names did") and did, on("names dealer") and dealer, on("names digest") and digest, on("names number") and i, half)


class Every:
    """All rising sets of these sizes."""

    def __init__(e, n, sizes): e.n, e.sizes = n, sizes
    def __iter__(e): return (S for z in e.sizes for S in combinations(range(e.n), z))
    def __contains__(e, S): return len(S) in e.sizes and rising(S)


def sets_of(d, table):
    c, sizes = table.classes[table.rows[d["rows"][0]]["cls"]], {table.rows[r]["size"] for r in d["rows"]}
    return d["sets"] or Every(c["N"], sizes)


def made(net, d, key, kind, skip=False):
    """Seeds, shares and the record, drawn again until all listed rests pass. This is step (G5), for a dealer or for a run up to step 12.
    Where all sets serve at full size, only Keys checks a rest."""
    while True:
        rec, bodies = net.alg.make(net, d, key, kind)
        rec |= dict(did=H(d), lst=ZERO)
        if skip:
            net.unchecked.add(rec["salt"])
        if skip or not (d["sets"] or net.alg.small) or all(net.alg.passes(net, rec, i, bodies[i], S, r) for S in sets_of(d, TABLE) for i in S for r in d["rows"] if TABLE.rows[r]["size"] == len(S)):
            return rec, bodies
        key = H(key)


class Dealer(Reader):
    def __init__(s, net, d, sk=None, key=None, corrupt=False, kind="protected", record=None):
        super().__init__(net, "dealer", corrupt)
        s.d, s.key, s.halves, s.out = d, key or s.fresh(), defaultdict(list), None
        s.sk, s.vk = net.keys("sig", sk or s.fresh())
        s.rec, s.bodies = made(net, d, s.key, kind, s.read(d)["late"])
        s.rec |= record or {}
        s.digest = H("reserve", s.vk, s.rec["pk"])

    def link(s, **m): return s.net.show(m | dict(dealer=s.vk, tag=s.net.sign(s.sk, "link", m)))
    def reserve(s, digest=None): return s.link(did=H(s.d), digest=digest or s.digest)

    @step("i", "half", "sig", "vk?")
    def confirm(s, i, half, sig, vk=None):
        s.base(s.out is None, 0 <= i < len(s.d["keys"]))
        key = s.d["keys"][i] if s.keeps("listed key") or vk is None else vk
        s.need(signed_half=s.net.valid(key, sig, *s.said(H(s.d), s.vk, s.digest, i, half)), seal_once=not s.halves[i])
        s.halves[i].append(half)
        return True

    def hand(s):
        """After all have confirmed, or at the first time. The bodies are erased, and the sealed entries stay."""
        s.out = {(i, h): s.link(ct=s.net.seal(h, s.fresh(), dict(rec=s.rec, i=i, body=s.bodies[i]))) for i, hs in s.halves.items() for h in hs}
        s.bodies = None
        return s.out


class Host(Reader):
    """One process of one party. Words of its application (descriptions, dealers, sets and messages that it approves) come by calls that are no steps."""

    def __init__(s, net, disk, seed, corrupt=False, table=TABLE):
        super().__init__(net, seed.hex()[:6], corrupt)
        s.disk, s.seed, s.table, (s.sk, s.vk) = disk, seed, table, net.keys("sig", flow(32, "identity", seed))
        s.run = s.rec = s.last = s.task = s.marks = None
        s.taken, s.checking, s.keying, s.process = set(), False, 0, id(s)
        s.ok, s.tested, s.names, s.coins, s.pools, s.marking = set(), {}, set(), {}, {}, False
        disk.procs.append(s)
        [s.free(k[1]) for k in list(disk.files) if k[0] == "drop"]
        if corrupt:
            net.tell(seed, s.sk)

    def approve(s, d, use, *dealers):
        s.disk.files["desc", H(d)], s.disk.files["desc", H(d), use] = d, d
        s.disk.files.setdefault(("dealers",), set()).update(dealers)

    def mine(s, did, use=None):
        d = s.held(s.disk.files, ("desc", did))
        s.need(approved_for=not use or ("desc", did, use) in s.disk.files)
        c = s.read(d)
        s.base(s.vk in d["keys"])
        return d, c, d["keys"].index(s.vk)

    def shut(s):
        for pid, pool in s.pools.items():
            [s.net.note(s, "drop", pid, b) for b, x in pool["blocks"].items() if x["state"] != "used"]
        s.pools = {}

    def end(s):
        s.shut()
        s.disk.locks = {k: v for k, v in s.disk.locks.items() if v is not s}

    def busy(s): return s.keying or any(pool["busy"] for pool in s.pools.values())
    def clear(s): s.rec, s.body, s.task, s.ok, s.tested, s.names, s.coins = None, None, None, set(), {}, set(), {}

    def sweep(s, g):
        """A duty of specs/glaze.md, section 11: a taking ends, in each process, all that a lost name or entry has left under g, as the disk shows them before the write. It finds a process by the record that it last loaded, also after a drop. It is one act, and waits for steps in flight."""
        f = s.disk.files
        left = [x for x in s.disk.procs if s.keeps("taking ends") and x.last and H("g", x.last["pk"]) == g and (f.get(("g", g)) != x.stop[2] or ("store", x.kid, x.i) not in f)]
        s.need(serial=not any(x.busy() for x in left))
        [(x.shut(), x.clear()) for x in left]

    def called(s, rec, i):
        key = H("g", rec["pk"]) if rec["lst"] == ZERO else H("id", rec)
        return s.net.on("name key") and key, s.net.on("name party") and i

    def tag(s, name, rec, i, body, marks): return H(s.disk.key, name, s.net.on("bound marks") and H("store", rec, i, body), marks)
    def write(s, name, rec, i, body, marks, version): s.disk.files["marks", name] = dict(n=dict(marks), tag=s.tag(name, rec, i, body, marks), version=version)

    @contextmanager
    def alone(s):
        """The lock of the host for reserve, import, step 13, Load, a drop and a copy. A step that finds it held is sent again."""
        s.need(host_lock=("host",) not in s.disk.locks)
        s.disk.locks["host",] = s
        try:
            yield
        finally:
            s.disk.locks.pop(("host",), None)

    def free(s, g, holder=None, last=True):
        """Frees g once no string and no process holds it. Refuses while a process holds the lock on g under another deal or kid."""
        f, live = s.disk.files, {k[2] for k in s.disk.locks if k[:2] == ("g", g)}
        if not live and (holder is None or s.keeps("free first")) and not (last and any(k[0] == "store" and H("g", v["rec"]["pk"]) == g for k, v in f.items())):
            f.pop(("g", g), None)
        s.need(g_lock=holder is None or live <= {holder})

    @step("files")
    def bring(s, files):
        """A word of the caller: the sound copy of the store comes."""
        with s.alone():
            for k in [k for k in files if k[0] == "g"]:
                s.free(k[1], files[k])
                s.need(one_g=s.disk.files.get(k, files[k]) == files[k])
            [s.sweep(k[1]) for k in files if k[0] == "g"]
            s.disk.files.update(files)
            return True

    def birth(s, rec, i, body, holder, last=lambda: None):
        """The act that stores a key: step 13, or the import of a deal."""
        f, name, g = s.disk.files, s.called(rec, i), H("g", rec["pk"])
        s.free(g, holder)
        s.need(one_g=f.get(("g", g), holder) == holder, no_marks=("marks", name) not in f, no_trace=name not in f.get(("trace",), ()))
        if not s.keeps("whole birth"):
            f.setdefault(("trace",), set()).add(name)
        s.net.pause(s, "birth")
        s.sweep(g)
        f.setdefault(("trace",), set()).add(name)
        s.write(name, rec, i, body, {}, 0)
        f["g", g], f["store", H("id", rec), i] = holder, dict(rec=rec, body=body, holder=holder)
        last()
        if s.corrupt:
            s.net.show(body)

    @step("did", "skip?")
    def start(s, did, skip=None):
        d, c, i = s.mine(did, "run")
        s.run = dict(i=i, skip=c["late"] if s.keeps("late form") or skip is None else skip)
        return True

    @step("rec")
    def finish(s, rec):
        with s.alone():
            run, s.run = s.run, None
            s.base(run and rec == run.get("rec"))
            s.birth(rec, run["i"], run["body"], H("id", rec))
        return s.net.sign(s.sk, "certify", H("id", rec), run["i"])

    @step("dealer", "did", "digest", "tag")
    def reserve(s, dealer, did, digest, tag):
        f = s.disk.files
        s.base(dealer in s.held(f, ("dealers",)))
        s.need(reserve_link=s.net.valid(dealer, tag, "link", dict(did=did, digest=digest)))
        d, c, i = s.mine(did, "deal")
        at = "half", dealer, digest, s.net.on("half for each") and i
        said = lambda pk: s.net.show(dict(i=i, half=pk, sig=s.net.sign(s.sk, *s.said(did, dealer, digest, i, pk))))
        with s.alone():
            if at not in f or not s.keeps("same half"):
                sk, pk = s.net.keys("kem", s.fresh() if s.keeps("fresh half") else s.net.F(s.seed, "half", digest))
                s.net.pause(s, "draw")
                x = dict(sk=sk, pk=pk, did=did, order=1 + max((v["order"] for k, v in f.items() if k[0] == "half"), default=0))
                if s.keeps("half stored"):
                    f[at] = x
                s.net.sent = said(pk)
                s.net.pause(s, "half")
                f[at] = x
            s.base(f[at]["sk"])
            return said(f[at]["pk"])

    @step("dealer", "ct", "tag")
    def take(s, dealer, ct, tag):
        f = s.disk.files
        s.need(link=s.net.valid(dealer, tag, "link", dict(ct=ct)))
        with s.alone():
            keys = [k for k, v in f.items() if k[0] == "half" and (k[1] == dealer or not s.keeps("link name")) and v["sk"] and (k[3] is False or f["desc", v["did"]]["keys"][k[3]] == s.vk)]
            at, x = next(((k, x) for k in keys if (x := s.net.unseal(f[k]["sk"], ct))), (None, None))
            if not x:
                raise Refused("held")
            try:
                rec, (d, c, i) = x["rec"], s.mine(f[at]["did"])
                fits = lambda k: k[2] == H("reserve", k[1], rec["pk"])
                s.need(same_did=rec["did"] == H(d), own_number=x["i"] == i, lst_zero=rec["lst"] == ZERO, fits=fits(at),
                       oldest=not any(k[0] == "half" and k[1] != dealer and fits(k) and v["order"] < f[at]["order"] for k, v in f.items()), no_string=("store", H("id", rec), i) not in f)
                s.birth(rec, i, x["body"], at[1:3] if s.net.on("deal name") else rec["did"], lambda: s.keeps("erase half") and f[at].update(sk=None))
                return True
            except Refused:
                if not s.keeps("refusal keeps"):
                    f[at]["sk"] = None
                raise

    @step("kid", "cert")
    def load(s, kid, cert):
        f = s.disk.files
        with s.alone():
            x = next((v for k, v in f.items() if k[:2] == ("store", kid) and s.held(f, ("desc", v["rec"]["did"]))["keys"][k[2]] == s.vk), None)
            s.base(x)
            d, c, i = s.mine(x["rec"]["did"])
            s.base(x["rec"]["lst"] == ZERO or all(s.net.valid(vk, cert[l], "certify", kid, l) for l, vk in enumerate(d["keys"])))
            s.need(load_once=s.called(x["rec"], i) not in s.taken, one_name=s.taken <= {s.called(x["rec"], i)})      # a Host holds the state under one name
            g = H("g", x["rec"]["pk"])
            s.base(x["rec"]["lst"] != ZERO or f.get(("g", g)) == x["holder"])      # a dealt key loads only under the name of its deal
            s.net.pause(s, "read")
            s.free(g, x["holder"])
            if s.keeps("g lock"):
                s.disk.locks["g", g, x["holder"], id(s) if s.keeps("lock each") else s.process] = s
        first = s.rec and s.at != s.called(x["rec"], i) and (s.d, s.c, s.i, s.kid, s.rec, s.body, s.stop, s.value)
        s.d, s.c, s.i, s.kid, s.rec, s.body, s.at, s.stop = d, c, i, kid, x["rec"], x["body"], s.called(x["rec"], i), ("stop", i, x["holder"])
        s.taken.add(s.at)
        s.last = s.rec
        s.marks, s.value = None, H("store", s.rec, i, s.body)
        if ("marks", s.at) not in f and not s.keeps("load writes none"):
            s.write(s.at, s.rec, i, s.body, {}, 0)
        m = f.get(("marks", s.at))
        lock = ("marks", s.at) + (() if s.keeps("lock object") or not m else (m["version"],))
        s.net.pause(s, "start")
        if s.disk.locks.get(lock, s) is s or not s.keeps("lock"):
            s.disk.locks[lock] = s
            m = f.get(("marks", s.at)) if s.keeps("lock first") else m
            if m and (m["tag"] == s.tag(s.at, s.rec, i, s.body, m["n"]) or not s.keeps("whole marks")):
                s.marks = dict(m["n"])
        if first:      # with no state for each name the first key goes on serving, and the marks are those of the last Load
            s.d, s.c, s.i, s.kid, s.rec, s.body, s.stop, s.value = first
            s.last = s.rec
        return True

    @step()
    def drop(s):
        """A word of the caller, to this process."""
        with s.alone():
            s.base(s.rec)
            s.need(serial=not s.busy())
            f, locks = s.disk.files, {k: v for k, v in s.disk.locks.items() if v is not s or k[0] != "g"}
            s.end()
            if s.keeps("lock stays"):
                s.disk.locks = locks
            f.pop(("store", s.kid, s.i), None)
            if s.net.marked:
                f["drop", H("g", s.rec["pk"])] = True
            s.free(H("g", s.rec["pk"]), last=s.keeps("g stays"))
            if not s.keeps("drop keeps"):
                del f["marks", s.at]
                f["trace",].discard(s.at)
            if s.keeps("drop clears"):
                s.clear()
            return True

    @step("row", "file")
    def install(s, row, file):
        s.base(s.rec and row in s.d["rows"])
        s.names.add(sn := (row, H(file)))
        return sn

    def save(s): s.write(s.at, s.rec, s.i, s.body, s.marks, s.disk.files.get(("marks", s.at), dict(version=0))["version"] + 1)

    def check(s, S, row, body):
        """KeyCheck in step 14. On a class with a check when a set first meets, it is the first check on this rest, and a failure erases the entry. There the marks hold the pending set. A failure also writes the stop of the base."""
        late = s.c["late"]
        if late:
            s.need(check_marks=s.marks is not None, one_check=not s.checking)
            s.marks, s.checking = s.marks or {}, True
        try:
            for S, row in ([s.marks["pending"]] if late and "pending" in s.marks and s.keeps("pending first") else []) + [(S, row)]:
                rows = [r for r in s.d["rows"] if s.table.rows[r]["size"] == len(S)] if late and s.keeps("one verdict") else [row]
                s.net.pause(s, "begin")
                if late and s.keeps("pending"):
                    s.marks["pending"] = S, row
                    s.save()
                ok = all([s.net.alg.passes(s.net, s.rec, s.i, body, S, r) for r in rows])
                s.net.note(s, "verdict", x=(S, ok))      # a pass replies now, so the time shows the verdict
                s.net.pause(s, "check")
                if not ok:
                    s.net.pause(s, "failed")
                if late and (ok or not s.keeps("pending stays")):
                    s.marks.pop("pending", None)
                    s.save()
                if late and not ok:
                    s.disk.files.pop(("store", s.kid, s.i), None)
                if not ok:
                    s.net.pause(s, "stop")
                    s.disk.files[s.stop] = True
                s.base(ok)
        finally:
            s.checking = False

    @step("row", "set", "size?")
    def keys(s, row, set, size=None):
        s.base(s.rec and s.stop not in s.disk.files)
        listed = not s.d["sets"] or set in s.d["sets"]
        s.base(row in s.d["rows"], s.i in set, 0 <= min(set) and max(set) < s.c["N"], listed or not s.keeps("listed first"))
        s.need(rises=rising(set), size=len(set) == s.table.rows[row]["size"])
        body = s.held(s.disk.files, ("store", s.kid, s.i))["body"]
        s.need(same_string=H("store", s.rec, s.i, body) == s.value)
        size, key = len(set) if s.keeps("own weights") or size is None else size, s.table.keys[s.table.rows[s.d["rows"][0]]["cls"]]
        w = key.weights(s.held({z: z for z in (s.c["T"], *range(s.c["N"] - s.c["top"] + 1, s.c["N"] + 1))}, size))      # the class holds no weights for other sizes
        "rests" in body and s.held(body["rests"], set)      # step 14 reads the rest first
        rec = s.rec
        s.keying += 1
        try:
            s.check(set, row, body)
        finally:
            s.keying -= 1
        s.base(listed)
        s.tested[row, set] = s.net.alg.tested(rec, s.i, body, set, row, w) | dict(weights=w, pair=body["pair"], pk=rec["pk"])
        return True

    @step("set", "count", "sn", "large?", "form?")
    def request(s, set, count, sn, large=None, form=None):
        s.base(s.rec and s.stop not in s.disk.files, sn in s.names, (sn[0], set) in s.tested, count > 0)
        s.need(approved_pool=(set, count, sn) in s.ok, rises=rising(set), size=len(set) == s.table.rows[sn[0]]["size"])
        counted = bool(s.c["form"]) and (len(set) == s.c["T"] if s.keeps("own kind") or large is None else not large)
        count *= s.table.rows[sn[0]]["K"]
        if counted:
            s.need(pool_size=count <= s.c["cap"], marks_held=s.marks is not None, unspent=lambda: s.seen(s.place(set, sn)) < s.c["pools"])
            s.marks = s.marks or {}
        s.task = set, sn, count, s.rec["pk"], counted and (s.c["form"] if s.keeps("own form") or form is None else form)
        return True

    def place(s, S, sn): return S if s.keeps("by set") else (S, sn)

    def seen(s, at):
        if s.keeps("read once"):
            return (s.marks or {}).get(at, 0)
        m = s.disk.files.get(("marks", s.at))      # a later read makes the tests of the first
        whole = m and (not s.keeps("whole marks") or m["tag"] == s.tag(s.at, s.rec, s.i, s.body, m["n"]))
        s.need(marks_held=bool(whole))
        return m["n"].get(at, 0) if whole else 0

    @contextmanager
    def turn(s, pid, after=None):
        pool = s.held(s.pools, pid)
        s.need(serial=not pool["busy"])
        s.base(after is None or pool["step"] == after, s.stop not in s.disk.files)
        was, pool["busy"] = pool["busy"], True
        try:
            yield pool
        finally:
            pool["busy"] = was

    def mark(s, pid, send):
        pool = s.pools[pid]
        s.need(one_act=not s.marking)
        at, s.marking = s.place(pool["set"], pool["sn"]), True
        try:
            seen = s.seen(at)
            if s.keeps("mark") and seen >= s.c["pools"]:
                [s.kill(pid, b) for b in pool["blocks"]]
                pool["step"] = None
                raise Refused("mark")
            if not s.keeps("mark first"):
                send()
            s.net.pause(s, "mark")
            s.marks[at] = seen + 1
            s.save()
        finally:
            s.marking = False
        pool["marked"] = True
        if s.keeps("mark first"):
            send()

    def kill(s, pid, b):
        if s.pools[pid]["blocks"][b]["state"] != "used":
            s.pools[pid]["blocks"][b]["state"] = "used"
            s.net.note(s, "drop", pid, b)

    @step("pid", "set", "count")
    def pool1(s, pid, set, count):
        (S, sn, n, pk, form), coins = s.held(s.coins, pid)
        t = s.tested[sn[0], S]
        pairs = [t["pair"][l] for l in S if l != s.i]
        s.base(set == S, count * s.table.rows[sn[0]]["K"] == n, pk == s.rec["pk"] == t["pk"], len({*pairs}) == len(pairs))
        s.need(rises=rising(S), size=len(S) == s.table.rows[sn[0]]["size"])
        del s.coins[pid]
        secret = s.fresh()
        s.pools[pid] = dict(salt=s.rec["salt"], set=S, sn=sn, row=sn[0], coins=coins, form=form, tested=t, weights=t["weights"], secret=secret, own=(s.fresh(), H(pid, s.i, secret)), step=1, busy=False,
                            marked=False, ledger=np.zeros(128, np.int64), blocks={b: dict(state="fresh") for b in range(count)})
        s.net.members[pid, s.i] = s.pools[pid]      # for the judge, who still reads a pool that was dropped
        return s.pools[pid]["own"]

    @step("pid", "entries")
    def pool2(s, pid, entries):
        with s.turn(pid, 1) as pool:
            s.base(len(entries) == len(pool["set"]), entries[pool["set"].index(s.i)] == pool["own"])

            def send():
                pool["entries"], pool["step"], s.net.sent = entries, 2, pool["secret"]
                s.net.note(s, "list", pid, x=H(entries))
            s.mark(pid, send) if pool["form"] == "early" else send()
            return pool["secret"]

    @step("pid", "secrets")
    def pool3(s, pid, secrets):
        with s.turn(pid, 2) as pool:
            s.base(len(secrets) == len(pool["set"]), *(H(pid, l, x) == e[1] for l, x, e in zip(pool["set"], secrets, pool["entries"])))
            pool["toss"], pool["step"] = H(s.rec["pk"], pool["sn"], pid, pool["entries"], secrets), 3
            s.net.views[pid, s.i] = pool["toss"], pool["tested"]["pair"]
            return True

    @step("pid")
    def ready(s, pid):
        """The ideal check: all honest members hold this view, on equal pair keys."""
        with s.turn(pid, 3) as pool:
            views = {l: s.net.views.get((pid, l), (0, {})) for l in s.net.good & set(pool["set"]) - {s.i}}
            s.base(*(v == pool["toss"] and k.get(s.i) == pool["tested"]["pair"][l] for l, (v, k) in views.items()))
            pool["step"] = 4
            return True

    def pad(s, pid, l, b, seed, shape): return rng_of(pid, l, b, seed).integers(0, 2048, shape)

    @step("pid", "b")
    def commit(s, pid, b):
        with s.turn(pid, 4) as pool:
            x, K, key, seed = s.held(pool["blocks"], b), s.table.rows[pool["row"]]["K"], s.fresh(), s.fresh()
            s.base(x["state"] == "fresh")
            nonces, cells = zip(*(s.net.alg.nonce(s.net, s.rec, pool["tested"], key, k) for k in range(K)))
            for k, y in enumerate(nonces):
                s.net.nonces[pid, b * K + k][s.i] = y["y"]
            x.update(state="committed", nonces=nonces, seed=seed, cm=H(pid, s.i, b, seed))
            return x["cm"], (np.array(cells) + s.pad(pid, s.i, b, seed, np.shape(cells))) % 2048

    @step("pid", "b", "msg", "cms", "sums", "lane?")
    def reveal(s, pid, b, msg, cms, sums, lane=None):
        with s.turn(pid, 4) as pool:
            x, S = s.held(pool["blocks"], b), pool["set"]
            lane = b % s.c.get("lanes", 1) if s.keeps("own lane") or lane is None else lane
            states = ("bound", "scored") + ("proved",) * s.keeps("drop proved")
            clear = lambda: pool["form"] and s.keeps("lanes") and [s.kill(pid, y) for y, o in pool["blocks"].items() if y != b and o["state"] in states and o["lane"] == lane]
            late = pool["form"] == "late" and not (pool["marked"] and s.keeps("mark once"))
            if late and not s.keeps("approval first"):
                s.mark(pid, lambda: None)
                late = False
            if not s.keeps("drop last"):
                clear()
            s.base((S, msg) in s.ok, x["state"] == "committed", len(cms) == len(S), cms[S.index(s.i)] == x["cm"])

            def send():
                mu = s.net.alg.digest(s.rec, msg)
                clear()
                x.update(state="bound", lane=lane, mu=mu, cms=cms, sums=sums, content=H(pid, pool["toss"], b, S, mu, cms, sums))
                s.net.sent = x["seed"]
                s.net.note(s, "bind", pid, b, x["content"])
            s.mark(pid, send) if late else send()
            return x["seed"]

    @step("pid", "b", "seeds")
    def score(s, pid, b, seeds):
        with s.turn(pid, 4) as pool:
            x, S, alg = s.held(pool["blocks"], b), pool["set"], s.net.alg
            s.base(x["state"] == "bound", len(seeds) == len(S), *(H(pid, l, b, y) == cm for l, y, cm in zip(S, seeds, x["cms"])))
            opened, K = (x["sums"] - sum(s.pad(pid, l, b, y, x["sums"].shape) for l, y in zip(S, seeds))) % 2048, len(x["nonces"])
            picks = [alg.steer(s.rec, len(S), x["mu"], w) for w in opened]
            theta = [alg.score(pool["tested"], y, p[3]) if p else 0 for y, p in zip(x["nonces"], picks)]
            for k, v in enumerate(theta):
                s.net.scores[pid, b * K + k][s.i] = v
            x.update(state="scored", picks=picks, o=[(int(pool["coins"][b * K + k]) + v) % P for k, v in enumerate(theta)])
            return x["o"]

    @contextmanager
    def spend(s, pid, b, state):
        """The step takes the block. A refusal drops it."""
        with s.turn(pid, 4) as pool:
            x = s.held(pool["blocks"], b)
            s.base(x["state"] == state)
            x["state"] = "taken"
            try:
                yield pool, x
            except Refused:
                s.kill(pid, b)
                raise

    @step("pid", "b", "k", "scores")
    def prove(s, pid, b, k, scores):
        with s.spend(pid, b, "scored") as (pool, x):
            row, S = s.table.rows[pool["row"]], pool["set"]
            s.base(0 <= k < row["K"] and x["picks"][k], len(scores) == len(S) and scores[S.index(s.i)] == x["o"][k], row["level"] <= sum(scores) % P < row["level"] + row["window"])
            s.net.pause(s, "prove")
            x.update(state="proved", k=k, scores=scores, view=H(x["content"], x["picks"][k][2]))
            return dict(view=(x["view"], k, x["o"][k]), proof=s.net.proof(s.i, pool["own"][0], x["view"], k, x["o"][k]))

    @step("pid", "b", "replies", "c?")
    def answer(s, pid, b, replies, c=None):
        with s.spend(pid, b, "proved") as (pool, x):
            S, k, fits = pool["set"], x["k"], True
            others, me, pick = [a for a, l in enumerate(S) if l != s.i], S.index(s.i), x["picks"][k]
            s.base(len(replies) == len(others))
            for a, r in zip(others, replies):
                s.base(r["view"] == (x["view"], k, x["scores"][a]))
                valid = r["proof"] == s.net.proof(S[a], pool["entries"][a][0], x["view"], k, x["scores"][a])
                if len(S) == s.c["T"]:
                    s.need(proofs=valid)
                elif (me - a) % len(S) < s.c["T"]:
                    s.base(valid)
                else:
                    s.need(proofs_large=valid)
            if pool["form"]:
                new = pool["ledger"] + (charge(pick[3] if s.keeps("own pick") or c is None else c) if s.keeps("each root") else s.net.alg.tau << 16)
                fits = (new <= s.c["U"] << 16).all()
            s.net.pause(s, "answer")
            if pool["form"] and (fits or s.keeps("charge stays")):
                pool["ledger"] = new
            s.need(ledger=fits)
            label, x["state"] = (x["content"], b * len(x["picks"]) + k), "used"
            z = s.net.alg.answer(s.net, pool["tested"], x["nonces"][k], pick, [(1 if S[a] > s.i else -1, pool["tested"]["pair"][S[a]], label) for a in others])
            s.net.show(z)
            s.net.note(s, "answer", pid, b, (label, pick))
            return z

    @step("pid", "b")
    def retire(s, pid, b):
        """A word of the caller."""
        with s.turn(pid, 4) as pool:
            s.held(pool["blocks"], b)
            s.kill(pid, b)
            return True
