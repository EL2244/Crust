"""Key generation for pingo_variants_inputs.py: the bound form on stock pieces with masked sums, at full size, and its variants.

ML-KEM and identity signatures are ideal, and decapsulation also shows the coins of a ciphertext to the holder of the key, as in ML-KEM. The key check is left out.
A copy is a deep copy of a process. A read gives the store of a party and the memory of all its processes.
"""
import copy
import importlib
import sys
from collections import Counter
from functools import reduce
from itertools import combinations
from pathlib import Path

from _inputs_kit import *

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "security"))
ml = importlib.import_module("_mldsa65")
Q, F, ZERO = ml.Q, 2, bytes(64)
h = lambda *a, size=64: flow(size, *a)
xors = lambda xs: reduce(xor, xs)
rng = lambda *a: np.random.default_rng(int.from_bytes(flow(32, *a), "little"))
image = lambda A, x: (ml.apply(A, x[:5] % Q) + x[5:]) % Q
stock = lambda *a: rng("piece", *a).integers(-4, 5, (11, 256))


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.coins, n.hold, n.names, n.copied, n.truth, n.proved = {}, Counter(), {}, set(), {}, set()

    def keys(n, kind, seed):
        sk = h(kind, seed, size=32)
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def encaps(n, ek, coins):
        ct, ss = super().encaps(ek, coins)
        n.coins[ek, ct] = coins
        return ct, ss

    def opens(n, dk, ct): return n.coins.get((flow(32, "kem", dk), ct))

    def covered(n):
        """Each name on which an honest process went on has an honest party whose string has at most one holder."""
        return all(any(n.hold[x] <= 1 for x in places) for places in n.names.values())


class Host:
    """One party: its store, its processes and its source of bytes. supply holds bytes that a play gives to the next draws."""

    def __init__(s, net, i, store, corrupt=False): s.net, s.i, s.store, s.corrupt, s.live, s.supply = net, i, store, corrupt, [], []
    def draw(s, size): return s.supply.pop(0) if s.supply else s.net.rng.bytes(size)
    def read(s): return dict(i=s.i, store=copy.deepcopy(s.store), memory=[copy.deepcopy(p.mem) for p in s.live])


class Process(Party):
    def __init__(s, host, mem=None):
        super().__init__(host.net, host.i, host.corrupt)
        s.host, s.mem = host, mem or {}
        host.live.append(s)

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, *tests):
        """Tests with no name, which stay in each row."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def holds(s, x):
        if not s.corrupt:
            s.net.hold[s.name, x] += 1
        return x

    def twin(s):
        t = type(s)(s.host, copy.deepcopy(s.mem))
        s.corrupt or s.net.copied.add(s.name)
        "string" in s.mem and t.holds(s.mem["string"])
        return t

    def turn(s, now, then, at="at"):
        """A step takes its state at once and uses it up. None is the state before the first step."""
        was, s.mem[at] = s.mem.get(at), "spent" if s.forms("refusal uses up") else None
        s.must(was == now)
        s.then = at, then

    def done(s, out):
        s.mem[s.then[0]] = s.then[1]
        return out


def held(n): return list(combinations(range(1, n + 1), n - F))
def dealer(n): return {u: u[m % len(u)] for m, u in enumerate(held(n))}
def root(n, sid, seeds, *G): return h("root", sid, sorted(G), [seeds[u] for u in held(n) if set(G) <= set(u)])
def rank(j, i): return i - 1 - (i > j)
def depth(n): return (n - 2).bit_length()
def veil(*a): return h("veil", *a)
def opened(sid, j, sd): return h("commit", sid, j, sd, size=64 + 4416)


def tree(nodes):
    """nodes maps positions to leaves, where 1 is the root and q has the children 2q and 2q + 1. Gives all nodes."""
    nodes = dict(nodes)
    for q in range(max(nodes) // 2, 0, -1):
        if q not in nodes and (2 * q in nodes or 2 * q + 1 in nodes):
            nodes[q] = h("node", nodes.setdefault(2 * q, ZERO), nodes.setdefault(2 * q + 1, ZERO))
    return nodes


def path(nodes, q): return [nodes.get(q >> l ^ 1, ZERO) for l in range(q.bit_length() - 1)]


def climb(leaf, place, nodes):
    for l, other in enumerate(nodes):
        leaf = h("node", other, leaf) if place >> l & 1 else h("node", leaf, other)
    return leaf if place < 2 ** len(nodes) else None


def leaf(net, did, j, i, parcel):
    net.met.update(("leaf names", "leaf whole"))
    return h("leaf", () if "leaf names" in net.drop else (did, j, i), parcel[0] if "leaf whole" in net.drop else parcel)


def listed(net, did, n, j, parcels):
    d = depth(n)
    return tree({2 ** d + k: ZERO for k in range(2 ** d)} | {2 ** d + rank(j, i): leaf(net, did, j, i, x) for i, x in parcels.items()})


def parcel(net, did, n, i, j, cm, seeds, coins, ek):
    ct, ss = net.encaps(ek, coins)
    plain = b"".join(seeds[u] for u in held(n) if dealer(n)[u] == i and j in u)
    box = xor(plain, h("pad", did, i, j, cm, ct, ss, size=len(plain)))
    return (ct, box, h("tag", did, i, j, cm, ct, ss, box, size=32)), ss


def gate(lst, j, i, pair, secret): return h("gate", lst, j, i, pair, secret, size=32)
def view(net, did, cms, roots): return h("view", did, cms, roots if "roots in sid" not in net.drop else None)


def record(did, sid, lst, toss, ops):
    t = sum(ml.unpack(op, 23) for op in ops).reshape(6, 256) % Q
    return (did, sid, lst, toss, t.tobytes()), toss[:32] + ml.pack(ml.power2round(t)[0], 10)


def certified(net, desc, rec, sigs):
    """(V9) at a verifier."""
    return rec[0] == h("did", desc) and len(sigs) == desc["n"] and all(net.valid(vk, sigs.get(j), h("id", rec), j) for j, (vk, _) in enumerate(desc["keys"], 1))


def ending(f):
    """A failed test ends the run."""
    def run(s, **msg):
        out = f(s, **msg)
        if out is None:
            s.end("erase at failure")
        return out
    return run


class Run(Process):
    def root(s, *G): return root(s.mem["n"], s.mem["sid"], s.mem["seeds"], *G)
    def same(s, a, b, ct, ss): return h("same", s.mem["sid"], a, b, ct, ss, s.root(a, b), size=64 if "long" in s.mem["use"] else 32)
    def others(s): return [j for j in range(1, s.mem["n"] + 1) if j != s.name]

    def secret(s, j, i):
        """What the gate from j to i hashes beside the root."""
        if "secret" not in s.mem["use"] or not s.forms("gate secret"):
            return None
        mine = (j == s.name) == s.forms("gate direction")
        return s.mem["out" if mine else "got"][i + j - s.name]

    def toward(s): return [gate(s.mem["lst"], j, s.name, s.root(j, s.name), s.secret(j, s.name)) for j in s.others()]

    def end(s, rule=None):
        """The end of a run. rule names an end that is no pass."""
        if rule and not s.forms(rule):
            return
        keep = {k for k, r in (("bytes", "erase bytes"), ("run", "erase strings"), ("coins", "erase coins"), ("coin", "erase coin"), ("out", "erase secrets"), ("got", "erase secrets")) if not s.forms(r)}
        s.mem = {k: v for k, v in s.mem.items() if k in keep}

    @ending
    @step("use?")
    def one(s, use=None):
        m, n, i, desc = s.mem, s.net, s.name, s.host.store["desc"]
        s.turn(None, 2)
        m.update(n=desc["n"], did=h("did", desc), use=desc["use"] if s.forms("variant keys") or use is None else use, bytes=s.host.draw(64))
        s.need(beside_listed="secret" not in m["use"] or "listed" in m["use"])
        m["run"] = h("run", s.host.store["lasting"], m["did"], i, h("build", s.host.store["lasting"], m["bytes"]))
        m["coin"], m["seeds"] = h("draw", m["run"], 0), {u: h("draw", m["run"], 1, u, size=32) for u, d in dealer(m["n"]).items() if d == i}
        m["string"] = s.holds(h("coin", m["did"], i, m["coin"]))
        m["coins"] = {j: h("draw", m["run"], 2, j, size=32) for j in s.others()}
        made = {j: parcel(n, m["did"], m["n"], i, j, m["string"], m["seeds"], c, desc["keys"][j - 1][1]) for j, c in m["coins"].items()}
        m["out"], m["sent"] = {j: x[1] for j, x in made.items()}, {j: x[0] for j, x in made.items()}
        m["root"] = listed(n, m["did"], m["n"], i, m["sent"])[1] if "listed" in m["use"] else None
        return s.done(dict(cm=m["string"], parcels=m["sent"], root=m["root"]))

    @ending
    @step("cms", "parcels", "roots?", "paths?", "places?", "at?")
    def two(s, cms, parcels, roots=None, paths=None, places=None, at=None):
        m, n, i = s.mem, s.net, s.name
        s.turn(2, 3)
        s.must(len(cms) == m["n"], cms[i - 1] == m["string"], sorted(parcels) == s.others(), ("listed" in m["use"]) == (roots is not None) == (paths is not None))
        if roots is not None:
            s.must(len(roots) == m["n"], all(len(r) == 64 for r in roots), sorted(paths) == s.others())
            s.need(own_root=roots[i - 1] == m["root"])
            for j, x in parcels.items():
                place = rank(j, i) if s.forms("place formed") else (places or {}).get(j, rank(j, i))
                goal = roots[j - 1] if s.forms("root of dealer") else roots[(at or {}).get(j, j) - 1]
                s.need(depth_formed=len(paths[j]) == depth(m["n"]), path=climb(leaf(n, m["did"], j, i, x), place, paths[j]) == goal)
            n.met.add("roots in sid")
        dk, m["got"], m["cms"], m["cts"] = n.keys("kem", s.host.store["lasting"])[0], {}, cms, {j: x[0] for j, x in parcels.items()}
        for j, (ct, box, tag) in parcels.items():
            mine, ss = [u for u in held(m["n"]) if dealer(m["n"])[u] == j and i in u], n.decaps(dk, ct)
            s.must(len(box) == 32 * len(mine), tag == h("tag", m["did"], j, i, cms[j - 1], ct, ss, box, size=32))
            plain, m["got"][j] = xor(box, h("pad", m["did"], j, i, cms[j - 1], ct, ss, size=len(box))), ss
            m["seeds"].update((u, plain[32 * k:32 * k + 32]) for k, u in enumerate(mine))
        m["sid"] = view(n, m["did"], cms, roots)
        if not s.corrupt:
            n.names[m["sid"]] = [(j, x) for j, x in enumerate(cms, 1) if j in n.good]
            n.truth.setdefault(("states", i, m["sid"]), set()).add(s.root(i))
        want = [s.same(j, i, m["sent"][j][0], m["out"][j]) for j in s.others()]
        cut = None if "long" not in m["use"] or s.forms("veil whole") else 32
        cover = veil(0, m["sid"], i, h("parcels", m["sid"], i, parcels), [x[:cut] for x in want])
        return s.done(dict(coin=xor(m["coin"], cover), same={j: s.same(i, j, m["cts"][j], m["got"][j]) for j in s.others()}))

    @ending
    @step("coins", "same")
    def three(s, coins, same):
        m, i = s.mem, s.name
        s.turn(3, 4)
        s.must(len(coins) == m["n"], sorted(same) == s.others(), *(h("coin", m["did"], j, c) == m["cms"][j - 1] for j, c in enumerate(coins, 1)))
        want = {j: s.same(j, i, m["sent"][j][0], m["out"][j]) for j in s.others()}
        s.must(*(len(same[j]) == len(x) and same[j][:32] == x[:32] for j, x in want.items()))
        if "long" in m["use"]:
            s.need(same_whole=same == want)
        m["toss"] = h("toss", m["sid"], coins, size=96)
        pieces = {u: stock(m["toss"], u, s.root(*u)) for u, d in dealer(m["n"]).items() if d == i}
        s.net.truth.setdefault(("pieces", m["sid"]), {}).update(pieces)
        img = image(ml.expand_a(m["toss"][:32]), sum(pieces.values(), np.zeros((11, 256), np.int64)))
        img = (img + sum((1 if j > i else -1) * rng("mask", m["toss"], s.root(i, j)).integers(0, Q, (6, 256)) for j in s.others())) % Q
        m["sd"] = h("draw", m["run"], 3, h("state", s.root(i), img))
        x = opened(m["sid"], i, m["sd"])
        m["entry"] = (x[:64], xor(ml.pack(img, 23), x[64:]))
        return s.done(m["entry"])

    @ending
    @step("entries")
    def four(s, entries):
        m, i = s.mem, s.name
        s.turn(4, 5)
        s.must(len(entries) == m["n"], entries[i - 1] == m["entry"], all(len(a) == 64 and len(b) == 4416 for a, b in entries))
        m["entries"], m["lst"] = entries, h("list", m["sid"], entries)
        gates = {j: gate(m["lst"], i, j, s.root(i, j), s.secret(i, j)) for j in s.others()}
        return s.done(dict(sd=xor(m["sd"], veil(1, m["lst"], i, s.toward())), gates=gates))

    @ending
    @step("sds", "gates")
    def five(s, sds, gates):
        m, n, i = s.mem, s.net, s.name
        s.turn(5, None)
        s.need(test_of_gates=gates == xors(s.toward()))
        xs = [opened(m["sid"], j, sd) for j, sd in enumerate(sds, 1)]
        s.must(len(sds) == m["n"], *(x[:64] == e[0] for x, e in zip(xs, m["entries"])))
        ops = [xor(e[1], x[64:]) for x, e in zip(xs, m["entries"])]
        s.must(*(ml.unpack(op, 23).max() < Q for op in ops))
        rec = record(m["did"], m["sid"], m["lst"], m["toss"], ops)[0]
        s.host.store.setdefault("strings", []).append(dict(record=rec, seeds=m["seeds"]) | ({} if s.forms("none in store") else dict(out=m["out"], got=m["got"])))
        sig = n.sign(n.keys("sig", s.host.store["lasting"])[0], h("id", rec), i)
        s.end()
        return sig


class Stop(Exception):
    pass


def sure(x):
    if x is None or isinstance(x, dict) and None in x.values():
        raise Stop
    return x


class Keys:
    """The parties of one description and a coordinator, which reads messages only."""

    def __init__(k, net, n, use, corrupt=(), ask=None):
        k.net, k.n, k.all, k.use = net, n, range(1, n + 1), use if ask is None or "variant keys" not in net.drop else ask
        lasting = {i: net.rng.bytes(64) for i in k.all}
        k.desc = dict(n=n, use=use, keys=[(net.keys("sig", x)[1], net.keys("kem", x)[1]) for x in lasting.values()])
        k.host, k.did, k.ask = {i: Host(net, i, dict(lasting=x, desc=k.desc), i in corrupt) for i, x in lasting.items()}, h("did", k.desc), ask
        net.good = set(k.all) - set(corrupt)

    def start(k, i):
        r = Run(k.host[i])
        return r, r.one(**({} if k.ask is None else dict(use=k.ask)))

    def begin(k):
        k.p, k.first = map(dict, zip(*(((i, r), (i, x)) for i in k.all for r, x in [k.start(i)])))
        sure(k.first)

    def second(k, i, first=None):
        first = first or k.first
        msg = dict(cms=[x["cm"] for x in first.values()], parcels={j: x["parcels"][i] for j, x in first.items() if j != i})
        if "listed" in k.use:
            msg["roots"] = [x["root"] for x in first.values()]
            msg["paths"] = {j: path(listed(k.net, k.did, k.n, j, x["parcels"]), 2 ** depth(k.n) + rank(j, i)) for j, x in first.items() if j != i}
        return msg

    def upto3(k, between=lambda: None):
        """Rounds 2 and 3 for all. Gives the list of entries."""
        msgs = {i: k.second(i) for i in k.all}
        got = {i: k.p[i].two(**x) for i, x in msgs.items()}
        between()
        k.sid, cut = view(k.net, k.did, msgs[1]["cms"], msgs[1].get("roots")), 32 if "veil whole" in k.net.drop else None
        toward = lambda i: {j: x["same"][i] for j, x in got.items() if j != i}
        coins = [xor(x["coin"], veil(0, k.sid, i, h("parcels", k.sid, i, msgs[i]["parcels"]), [y[:cut] for y in toward(i).values()])) for i, x in got.items()]
        k.toss, k.coins, k.toward = h("toss", k.sid, coins, size=96), coins, toward
        return [k.p[i].three(coins=coins, same=toward(i)) for i in k.all]

    def upto4(k, entries):
        got, lst = {i: k.p[i].four(entries=entries) for i in k.all}, h("list", k.sid, entries)
        gates = {i: [x["gates"][i] for j, x in got.items() if j != i] for i in k.all}
        return lst, [xor(x["sd"], veil(1, lst, i, gates[i])) for i, x in got.items()], {i: xors(x) for i, x in gates.items()}

    def ops(k, entries, sds): return [xor(e[1], opened(k.sid, j, sd)[64:]) for j, (e, sd) in enumerate(zip(entries, sds), 1)]
