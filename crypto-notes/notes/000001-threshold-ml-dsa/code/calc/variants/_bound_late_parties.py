"""The full form of proofs/glaze-bound-late.md as signers that take messages (Tables B and C), five signers, at most two corrupt, three active in turns.

Key and seeds are dealt, and the engine is ideal. Directions, scores and shares are unknowns, and masks, seals, nonces and locks are forms on streams, so a rank decides what shows.
A process has one pool. There is no kappa, cell, veil, relation, window or signature: locks open once all signers have answered under one view.
A nonce is one form, with no latent behind it. What known draws give away depends on the latent, so bound_late_draws.py plays it.
A process can be copied. A comparison with an early exit puts the place of the first false byte into net.time, and a value that a step treats as public counts as shown.
The tests of the base and those that the crate plays always run. Each named rule can be dropped.
"""
import copy
from functools import reduce
from itertools import combinations

import numpy as np

from _inputs_kit import PRIME, H, Lin, Net, Party, Refused, step, xor

ALL, F, ACTIVE, OPEN = (0, 1, 2, 3, 4), 2, 3, bytes(32)
SETS = [frozenset(ALL) - set(u) for u in combinations(ALL, F)]


def turn(b): return [(b + a) % 5 for a in range(ACTIVE)]
def number(x): return int.from_bytes(x[:8], "little") % PRIME
def value(poly, x): return sum(c * x**e for e, c in enumerate(poly)) % PRIME
def total(xs): return reduce(xor, xs, bytes(32))
def short(x): return isinstance(x, bytes) and len(x) == 32


def through(points):
    """The coefficients of the polynomial of least degree through the points."""
    out = np.zeros(len(points), object)
    for x, y in points:
        p = np.array([y], object)
        for u, _ in points:
            if u != x:
                p = np.convolve(p, np.array([-u, 1], object)) * pow(x - u, -1, PRIME) % PRIME
        out = (out + p) % PRIME
    return [int(c) for c in out]


class World(Net):
    def __init__(n, *a):
        super().__init__(*a)
        n.time, n.cells, n.started, n.coin = [], {}, {}, n.rng.bytes(32)

    def unknown(n, i, count, *name):
        """Values of party i that must not show, unless it is corrupt. Equal inputs give equal values."""
        if name not in n.cells:
            n.cells[name] = n.secret(count) * (i not in n.corrupt)
        return n.cells[name]

    def named(n, kind, i, *at):
        """The unknowns of this kind that party i has formed for a block, or for an attempt."""
        return [x for name, x in n.cells.items() if name[:2] == (kind, n.seeds[frozenset([i])]) and name[3:3 + len(at)] == at]

    def reduced(n, last=()):
        """The view in echelon form, with the variables in last eliminated last. It gives the pivots, and the map to what is left of a form."""
        known, pivots = n.close(), {}
        shut, lead = {v for (k, _, _), v in n.var.items() if k not in known} | set(n.keyvars), lambda r: max(r, key=lambda k: (k not in last, k))

        def left(form):
            r = {k: v for k, v in form.c.items() if k in shut}
            while r and lead(r) in pivots:
                t, p = r[lead(r)], pivots[lead(r)]
                r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            return r
        for r in map(left, n.forms):
            if r:
                pivots[lead(r)] = {k: v * pow(r[lead(r)], -1, PRIME) % PRIME for k, v in r.items()}
        return pivots, left

    def reads(n, *sums):
        """True if the view fixes each of these sums, and none of them is void. It serves the judges of plays."""
        left = n.reduced()[1]
        return bool(sums) and all(x.c and not left(x) for x in sums)

    def nonces(n):
        """The number of independent sums on hidden nonces of one attempt alone that the view fixes."""
        at = {}
        for (_, label, _), v in n.var.items():
            at.setdefault(label, set()).add(v)
        return sum(len(these & n.reduced(these)[0].keys()) for label, these in at.items() if label.startswith("['nonce'"))

    def deal(n, corrupt, **version):
        n.corrupt, n.version = set(corrupt), dict(dict(form="full", tags="sum", seal="bare", cm="test"), **version)
        n.kid, groups = H("kid", n.version), SETS + [frozenset(p) for p in combinations(ALL, 2)] + [frozenset([i]) for i in ALL]
        n.seeds = {g: n.rng.bytes(32) for g in groups}
        n.tell(OPEN, *(v for g, v in n.seeds.items() if g & n.corrupt))
        return {i: dict(i=i, kid=n.kid, version=n.version, seeds={g: v for g, v in n.seeds.items() if i in g}, share=n.unknown(i, 1, "share", i), digest="one") for i in ALL}

    def mask(n, seeds, i, count, *label): return sum(n.stream(seeds[g], count, *label, i) for g in SETS if i in g)

    def lock(n, i, vw):
        """The ideal check on true scores: the key of keeper i follows from the parts of all signers under one view."""
        key = n.F(n.seeds[frozenset([i])], "key", vw)
        n.rule([n.F(n.seeds[frozenset([j])], "part", vw) for j in ALL], key)
        return key

    def coins(n, pid, sizes):
        """The ideal engine: d is a hidden coin plus the masks of the scores. It passes once all honest signers have started."""
        if not set(ALL) - n.corrupt <= n.started.get(pid, set()):
            return None
        n.met.add("a number for each attempt")
        at = (lambda b: b * sizes[b]) if "a number for each attempt" in n.drop else lambda b: sum(sizes[:b])
        return n.show({(b, k): n.stream(n.coin, 1, pid, at(b) + k)[0] + sum(n.mask(n.seeds, i, 1, "bit", pid, b, k)[0] for i in turn(b)) for b, K in enumerate(sizes) for k in range(K)})


class Signer(Party):
    """A process on a store. build names its program, which fixes how a score is rounded."""

    def __init__(s, net, store, build="one", source=None):
        super().__init__(net, store["i"], store["i"] in net.corrupt)
        s.store, s.i, s.build, s.source, s.stage, s.blocks = store, store["i"], build, source, "loaded", {}
        s.digest = build if s.keeps("digest from the host") else store["digest"]
        s.own, s.v, s.stop = store["seeds"][frozenset([s.i])], store["version"], False
        s.nonce, s.cells = {}, {}
        if "pool" in store and not s.keeps("a start holds no pool"):
            s.__dict__.update(copy.deepcopy(store["pool"], {id(net): net}))

    def keeps(s, rule):
        """Corrupt signers run this code too, and a play adds what they do beside it."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def copy(s): return copy.deepcopy(s, {id(s.net): s.net, id(s.store): s.store})
    def save(s): s.store["pool"] = {k: v for k, v in s.copy().__dict__.items() if k in ("stage", "blocks", "form", "sizes", "pid", "d", "tr", "roots")}
    def bytes(s, size): return s.source(size) if s.source else s.fresh(size)
    def pair(s, j, *label): return s.net.F(s.store["seeds"][frozenset([s.i, j])] if s.keeps(label[0] + " under the pair key") else OPEN, *label)
    def others(s): return [j for j in ALL if j != s.i]
    def mask(s, count, *label): return s.net.mask(s.store["seeds"], s.i, count, *label)
    def tag(s, tr, j, l): return s.pair(j + l - s.i, "echo", tr, *((j, l) if s.keeps("both ends in order") else sorted((j, l))))
    def ends(s, kind, j): return (j, s.i) if s.keeps(kind + " toward it") else (s.i, j)
    def leaf(s, b, k, i, salt, masked): return H("leaf", s.pid, b, k, i, salt, masked)
    def masked(s, b, k): return s.net.unknown(s.i, 2, "direction", s.own, s.pid, b, k) + s.mask(2, "early", s.pid, b)
    def salt(s, b, k): return s.net.F(s.own, "draw", s.pid, b, 4, k)

    def equal(s, rule, want, got):
        if not s.keeps(rule):
            s.net.time.append(next((x for x in range(32) if want[x] != got[x]), 32))
        return want == got

    def at(s, stage, then):
        now, s.stage = s.stage, "ended"
        if now != stage:
            raise Refused("turn")
        s.then = then

    def take(s, b, *states):
        """A block of a ready pool. The act uses the state up."""
        ready = s.stage == "ready" or s.stage == "waits" and s.i not in turn(b) and not s.keeps("an idle signer is ready")
        if not ready or b not in range(len(s.sizes)):
            raise Refused("no block")
        state, s.blocks[b] = s.blocks[b], ("used",)
        if state[0] not in states:
            raise Refused("turn")
        return state

    def must(s, holds, why):
        if not holds:
            raise Refused(why)

    @step("kid", "sizes", "more", "form?")
    def begin(s, kid, sizes, more, form=None):
        s.at("loaded", "named")
        s.must(kid == s.store["kid"] and sum(sizes) and all(K >= 0 for K in sizes) and short(more), "C1")
        s.need(each_size_from_one=all(sizes))
        s.form = s.v["form"] if s.keeps("form from the description") or form is None else form
        s.request, s.sizes, s.string = (kid, sizes, more), sizes, s.net.F(s.own, "fresh", s.i, s.digest, s.bytes(64))
        s.stage = s.then
        return s.string

    @step("strings")
    def start(s, strings):
        s.at("named", "started")
        s.must(len(strings) == 5 and all(map(short, strings)) and strings[s.i] == s.string, "C2")
        s.pid = H("pool", s.request, strings)
        s.net.started.setdefault(s.pid, set()).add(s.i)
        s.stage = s.then
        return True

    @step()
    def plant(s):
        s.at("started", "rooted")
        s.d = s.net.coins(s.pid, s.sizes)
        s.must(s.d, "N3")
        s.sent = {b: H("root", [s.leaf(b, k, s.i, s.salt(b, k), s.masked(b, k)) for k in range(K)]) for b, K in enumerate(s.sizes) if s.i in turn(b)}
        s.blocks = {b: ("rooted" if b in s.sent else "idle",) for b in range(len(s.sizes))}
        s.stage = s.then
        return s.sent

    @step("roots")
    def toss(s, roots):
        s.at("rooted", "tossed")
        s.must(len(roots) == 5 and roots[s.i] == s.sent, "C4")
        s.roots, s.lst, s.point = roots, H("list", s.pid, roots), 0
        for g, seed in s.store["seeds"].items():
            if len(g) == 5 - F:
                s.point += number(H("toss", seed, s.lst)) * value(through([(0, 1)] + [(u + 1, 0) for u in ALL if u not in g]), s.i + 1)
        s.stage, s.point = s.then, s.point % PRIME
        return s.point

    @step("poly")
    def ready(s, poly):
        s.at("tossed", "waits" if s.form == "full" else "ready")
        s.must(len(poly) == F + 1 and all(0 <= c < PRIME for c in poly) and value(poly, s.i + 1) == s.point, "C5")
        s.tr, s.stage = H("turn", s.lst, s.d, poly), s.then
        return {l: s.tag(s.tr, s.i, l) for l in s.others()} if s.form == "full" else {}

    @step("tags", "tr?", "senders?")
    def echo(s, tags, tr=None, senders=None):
        s.at("waits", "ready")
        if not s.keeps("a refused echo ends the pool"):
            s.stage = "waits"
        tr = s.tr if s.keeps("the own tr") or tr is None else tr
        if s.v["tags"] == "sum":
            s.must(short(tags) and s.equal("no early exit on tags", total(s.tag(tr, *s.ends("tags", j)) for j in s.others()), tags), "E2")
        else:
            senders = s.others() if s.keeps("senders by place") or senders is None else senders
            s.must(len(senders) == 4 and set(senders) <= set(s.others()) and all(map(short, tags)), "E1")
            s.need(a_tag_from_each_place=len(tags) == 4)
            s.must(all([s.equal("no early exit on tags", s.tag(tr, *s.ends("tags", j)), x) for j, x in zip(senders, tags)]), "E2")
        s.stage = s.then
        return True

    @step("b")
    def commit(s, b):
        s.take(b, "rooted")
        s.nonce[b] = s.net.F(s.own, "draw", s.pid, b, s.i, 5, s.tr, s.bytes(32))
        sd = s.net.F(s.nonce[b], "sd")
        s.blocks[b] = ("committed", sd, H("commit", s.pid, b, s.i, s.tr, sd))
        return s.blocks[b][2]

    @step("b", "cms", "digest", "cells?", "approval")
    def reveal(s, b, cms, digest, approval, cells=None):
        """approval comes from the caller. cells stands for the padded sum, which only an active signer gets."""
        s.must(approval[:3] == (s.store["kid"], ALL, s.i), "C14")
        state = s.take(b, "committed", "idle")
        s.must(len(cms) == ACTIVE and short(digest) and (cells is None) == (state[0] == "idle"), "C6")
        if state[0] != "idle":
            if s.v["cm"] == "copy" and s.keeps("the own cm stands"):
                cms[turn(b).index(s.i)] = state[2]
            s.need(the_own_cm_stands=cms[turn(b).index(s.i)] == state[2])
            s.cells[b], digest = cells, H("sum", s.pid, b, cells) if s.keeps("the digest of the sum is formed") else digest
        ct, plain = H("content", s.tr, b, approval[3], cms, digest), s.form == "plain"
        out = dict(gates={i: s.pair(i, "gate", ct, s.i, i) for i in turn(b) if i != s.i and not (plain and state[0] != "idle")})
        if state[0] != "idle":
            covers = {j: H("cover", ct, j, s.i, s.pair(j, "gate", ct, j, s.i)) for j in s.others() if not (plain and j in turn(b))}
            out["sd"] = total([state[1], *covers.values()])
            s.net.rule([out["sd"]] + [s.pair(j, "gate", ct, j, s.i) for j in covers], state[1])
        s.blocks[b] = ("bound", ct, cms, *state[1:2])
        return out

    @step("b", "sds", "gates")
    def score(s, b, sds, gates):
        _, ct, cms, *sd = s.take(b, "bound")
        s.must(sd and len(sds) == ACTIVE and short(gates), "turn")
        if s.form != "plain":
            s.must(s.equal("no early exit on gates", total(s.pair(j, "gate", ct, *s.ends("gates", j)) for j in s.others()), gates), "B1")
        s.must(all(H("commit", s.pid, b, i, s.tr, x) == cm for i, x, cm in zip(turn(b), sds, cms)), "C7")
        radius = s.form == "full" or sd[0]
        n = [s.net.unknown(s.i, 1, "score", s.own, s.pid, b, k, ct, s.cells[b], radius, s.build)[0] for k in range(s.sizes[b])]
        o = [n[k] - s.mask(1, "bit", s.pid, b, k)[0] for k in range(s.sizes[b])]
        s.blocks[b] = ("scored", ct, sd[0], n, o)
        return o

    @step("b", "k", "scores?")
    def prove(s, b, k, scores=None):
        """All sums lie in the window. stop is an event of the host, such as a timeout, in the middle of the step."""
        state = s.take(b, "scored", "bound")
        ct, active = state[1], s.i in turn(b)
        s.must(k in range(s.sizes[b]) and active == (state[0] == "scored") and active == (scores is not None), "C8")
        s.must(not active or len(scores) == ACTIVE and scores[turn(b).index(s.i)] == state[4][k], "C8")
        out = dict(passes={i: s.pair(i, "pass", ct, k, s.i, i) for i in turn(b) if i != s.i and s.form != "plain"})
        s.blocks[b] = ("passed", ct, k)
        if active:
            proof = np.concatenate([s.masked(b, k), state[3][k] + s.mask(1, "late", ct, k)])
            salt, leaves, good = s.salt(b, k), [s.leaf(b, x, s.i, s.salt(b, x), s.masked(b, x)) for x in range(s.sizes[b])], not s.stop
            if s.stop:
                s.blocks[b] = ("used",)
                s.need(a_stop_sends_nothing=False)
            passes = [s.pair(j, "pass", ct, k, *s.ends("passes", j)) for j in s.others()]
            key = H("seal", ct, k, s.i, passes, *((state[4][k], good or not s.keeps("the byte says zeros")) if s.v["seal"] == "full" else ()))
            if s.form == "plain":
                s.net.tell(key)
            s.net.rule(passes, key)
            out.update(salt=xor(salt if good else bytes(32), s.net.F(key, "salt")), entries=proof * good + s.net.stream(key, 3, "seal"), leaves=leaves)
            if not s.keeps("a proof leaves under its seal only"):
                out["bare"] = proof
            if good:
                s.net.rule((out["salt"], key), salt)
                s.blocks[b] = ("passed", ct, k, state[2], state[4][k], proof)
        return out

    @step("b", "k", "scores", "proofs")
    def answer(s, b, k, scores, proofs):
        _, ct, passed, *own = s.take(b, "passed")
        s.must(len(scores) == len(proofs) == ACTIVE, "C11")
        if own:
            mine = proofs[turn(b).index(s.i)]
            if not s.keeps("the salt comes first"):
                s.net.show(own[2])
            s.must(s.leaf(b, passed, s.i, mine["salt"], own[2][:2]) == s.leaf(b, passed, s.i, s.salt(b, passed), own[2][:2]), "B4")
            s.must(scores[turn(b).index(s.i)] == own[1] and list(mine["entries"]) == list(own[2]), "C12")
        s.must(k == passed, "B3")
        for i, p in zip(turn(b), proofs):
            s.must(H("root", p["leaves"]) == s.roots[i][b] and p["leaves"][k] == s.leaf(b, k, i, p["salt"], p["entries"][:2]), "C13")
        vw = H("view", ct, k, scores, proofs)
        out = dict(part=s.net.F(s.own, "part", vw))
        if own:
            masks = sum((1 if j > s.i else -1) * s.net.stream(s.store["seeds"][frozenset([s.i, j])], 1, "mask", vw) for j in turn(b) if j != s.i)
            if not s.keeps("a block that ends is never shown"):
                out["state"] = s.nonce[b]
            out["z"] = s.net.stream(s.nonce[b], 1, "nonce", b, k) + number(H(ct, k)) * s.store["share"] + masks + s.net.stream(s.net.lock(s.i, vw), 1, "lock")
        return out

    def drop(s, b):
        """A word of the caller."""
        if s.stage == "ready":
            s.blocks[b] = ("used",) if s.keeps("a dropped block stays used up") else ("rooted" if s.i in turn(b) else "idle",)


class Lead:
    """The coordinator. It shows all replies to the adversary, and each step can go to other processes than the usual ones."""

    def __init__(c, net, corrupt=(), sizes=(2, 2), supplied=(), **version):
        c.net, c.stores, c.sizes = net, net.deal(corrupt, **version), list(sizes)
        c.who, c.log = {i: Signer(net, c.stores[i], source=bytes if i in supplied else None) for i in ALL}, {i: [] for i in ALL}

    def ask(c, name, each, who=None):
        out = {}
        for i, msg in each.items():
            out[i] = c.net.show(getattr((who or c.who)[i], name)(**msg))
            if not who:
                c.log[i].append((name, msg))
        return out if None not in out.values() else None

    def all(c, name, **msg): return c.ask(name, {i: msg for i in ALL})

    def tossed(c, **more):
        c.request = dict(kid=c.net.kid, sizes=c.sizes, more=c.net.rng.bytes(32), **more)
        c.strings = list(c.all("begin", **c.request).values())
        c.pid = H("pool", tuple(c.request[x] for x in ("kid", "sizes", "more")), c.strings)
        c.all("start", strings=c.strings)
        c.roots = list(c.all("plant").values())
        c.points = c.all("toss", roots=c.roots)
        c.poly = through([(i + 1, c.points[i]) for i in ALL[:F + 1]])
        return c

    def echoes(c, tags): return {l: dict(tags=(total if c.net.version["tags"] == "sum" else list)([tags[j][l] for j in ALL if j != l])) for l in ALL}

    def ready(c, **more):
        tags = c.tossed(**more).all("ready", poly=c.poly)
        return c if not tags[0] or c.ask("echo", c.echoes(tags)) else None

    def scored(c, b, m="m", who=None):
        cms = c.ask("commit", {i: dict(b=b) for i in turn(b)}, who)
        return cms and c.bound(b, list(cms.values()), m, who)

    def told(c, b, i, cms, m, cells=b""): return dict(b=b, cms=cms, digest=H("sum", c.pid, b, cells), approval=(c.net.kid, ALL, i, m), **(dict(cells=cells) if i in turn(b) else {}))

    def bound(c, b, cms, m, who=None):
        c.cms, c.sent = cms, c.ask("reveal", {i: c.told(b, i, cms, m) for i in ALL}, who)
        if not c.sent:
            return None
        c.ct, toward = H("content", c.who[1].tr, b, m, cms, H("sum", c.pid, b, b"")), lambda i: {j: r["gates"][i] for j, r in c.sent.items() if i in r["gates"]}
        c.sds = [total([c.sent[i]["sd"], *(H("cover", c.ct, j, i, g) for j, g in toward(i).items())]) for i in turn(b)]
        c.o = c.ask("score", {i: dict(b=b, sds=c.sds, gates=total((c.sent[i]["gates"] if "gates toward it" in c.net.drop else toward(i)).values())) for i in turn(b)}, who)
        return c.o

    def call(c, b, k): return {i: dict(b=b, k=k, **(dict(scores=[c.o[j][k] for j in turn(b)]) if i in turn(b) else {})) for i in ALL}

    def signed(c, b, k):
        """Prove and Answer. True if all locks open and the sum of the responses is that of nonces and shares."""
        sent, proofs = c.ask("prove", c.call(b, k)), []
        for i in turn(b) if sent else ():
            more = (c.o[i][k], True) if c.net.version["seal"] == "full" else ()
            key = H("seal", c.ct, k, i, [sent[j]["passes"][i] for j in ALL if j != i], *more)
            proofs.append(dict(salt=xor(sent[i]["salt"], c.net.F(key, "salt")), entries=sent[i]["entries"] - c.net.stream(key, 3, "seal"), leaves=sent[i]["leaves"]))
        scores = [c.o[j][k] for j in turn(b)]
        out = sent and c.all("answer", b=b, k=k, scores=scores, proofs=proofs)
        if not out:
            return False
        vw = H("view", c.ct, k, scores, proofs)
        locks = [c.net.lock(i, vw) for i in turn(b)]
        z = sum(out[i]["z"] - c.net.stream(x, 1, "lock") for i, x in zip(turn(b), locks))[0]
        want = sum(c.net.stream(c.who[i].nonce[b], 1, "nonce", b, k) + number(H(c.ct, k)) * c.stores[i]["share"] for i in turn(b))[0]
        return all(x in c.net.close() for x in locks) and z == want
