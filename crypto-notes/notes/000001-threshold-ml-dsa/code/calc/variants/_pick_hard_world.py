"""A key among T signers, and the moves of a coordinator, for pick_hard_toy.py. A branch maps each signer to one of its processes."""
import _fips204 as ML
from _pick_hard_core import Core
from _pick_hard_ideal import Ideal
from _pick_hard_signer import *

CORES = {}


class Lead(Party):
    """An honest coordinator at Reveal."""

    @step("sid", "n", "cms", "vectors")
    def add(s, sid, n, cms, vectors):
        seeds = {h: xors(v[h] for v in vectors.values()) for h in cms}
        s.need(vectors=set(vectors) == set(cms) and all(H("pad-commit", sid, h, n, seeds[h]) == cms[h] for h in cms))
        return seeds


class World:
    def __init__(w, net, T=3, cheat=(0,), form="bound", lever=False, wide=False, keep=100, full=False, counts=(3, 3, 2), key=0):
        w.net, w.S, w.judge, w.approved, w.all, w.log = net, tuple(range(T)), Judge(not full), set(), [], []
        w.core = CORES.setdefault((full, T, key), None) or CORES.__setitem__((full, T, key), Core(full, T, key)) or CORES[full, T, key]
        w.ideal = Ideal(net, w.judge, w.core, counts, 3 + wide)
        g = H("group", w.core.pk, form, lever, wide, keep)
        w.rec = dict(g=g, task=H("task", g, w.S, counts), form=form, lever=lever, wide=wide, keep=keep, counts=counts)
        pair = {(i, j): net.rng.bytes(32) for i in w.S for j in w.S if i < j}
        w.store = {i: dict(x=w.core.x[i], own=net.rng.bytes(32), pair={j: pair[min(i, j), max(i, j)] for j in w.S if j != i}) for i in w.S}
        w.judge.held |= set(cheat)

    def new(w, i, bytes_=None, build=0):
        p = Signer(w, i, i in w.judge.held, build); w.all.append(p); p.approved = {m for j, m in w.approved if j == i}
        p.bytes = bytes_ or w.net.rng.bytes(64); p.open(task=w.rec["task"], count=0, bytes=p.bytes)
        return p

    def fork(w, br, who):
        """Copies of the named processes and of all corrupt ones."""
        out = {i: p.twin() for i, p in br.items() if i in who or p.corrupt}
        w.all += out.values()
        return out

    def fall(w, i):
        w.judge.held.add(i)
        for p in w.all:
            p.corrupt = p.corrupt or p.i == i

    def approve(w, msg, who=None):
        """The callers approve at all processes of these parties, also at later ones."""
        w.approved |= {(i, msg) for i in (w.S if who is None else who)}
        [w.tell(p, msg) for p in w.all if (p.i, msg) in w.approved]
        w.judge.words |= {x for x in w.approved if x[0] not in w.judge.held}

    def tell(w, p, msg):
        p.approved.add(msg); w.judge.words |= {(p.i, msg)} if p.i not in w.judge.held else set()

    def keys(w, br, node, i):
        """Sums of gates that the adversary can form for i: from gates that it has seen on this node, on an earlier one or from i itself, and from keys that it holds."""
        seen, out = w.judge.gates, []
        for how in range(3):
            gs = []
            for j in br[i].others():
                old = [g for (_, a, b), g in seen.items() if (a, b) == (j, i)]
                gs.append(br[i].gate(node, j, i) if {i, j} & w.judge.held else seen.get((node, j, i)) or (None, old[-1] if old else None, seen.get((node, i, j)))[how])
            out += [xors(gs)] if None not in gs else []
        return out

    def passes(w, br, node):
        out = {}
        for i, p in br.items():
            for key in w.keys(br, node[i], i) if node.get(i) else ():
                out[i] = out.get(i) or p.go(key=key)
        return {i: r["reply"] for i, r in out.items() if r}

    def deliver(w, br, common, private=None, go=True):
        private = private or {i: None for i in w.S}; w.log.append((common, private)); digests = {i: H("part", i, private[i]) for i in w.S}
        node = {i: (p.take(common=common, digests=digests, private=private[i]) or {}).get("node") for i, p in br.items()}
        return w.passes(br, node) if go else node

    def begin(w, br=None):
        br = br or {i: w.new(i) for i in w.S}
        node = {i: (p.strings(strings={j: q.u for j, q in br.items()}) or {}).get("node") for i, p in br.items()}
        return br, w.passes(br, node)

    def replay(w, old, strings, log):
        """A new process on the bytes of an old one follows the recorded requests and gates."""
        p = w.new(old.i, old.bytes); w.passes({p.i: p}, {p.i: (p.strings(strings=strings) or {}).get("node")})
        [w.deliver({p.i: p}, *x) for x in list(log)]
        return p

    def request(w, name, r):
        """The request of a step from the replies to the step before."""
        add = lambda xs: [sum(x) % P for x in zip(*xs)]
        if name == "slot":
            return r, {i: 5 + i for i in w.S}
        if name == "delivery":
            return b"", {i: {j: r[j][i] for j in r if j != i} for i in w.S}
        if name == "prove":
            return ({i: r[i][0] for i in r}, add(r[i][1] for i in r)), None
        if name == "check":
            return {i: r[i][0] for i in r}, {i: {j: r[j][1] for j in r if j != i} for i in w.S}
        return (add(r.values()) if name in ("echo", "pledge") else r), None

    def pool(w, br=None, r=None, to="finish", since="nonces"):
        """Runs the steps from since up to to, and gives the branch and the last replies."""
        if r is None:
            br, r = w.begin(br)
        for name in STEPS[STEPS.index(since):STEPS.index(to) + 1]:
            if len(r) < len(w.S):
                return br, {}
            r = w.deliver(br, *w.request(name, r))
        return br, r

    def commit(w, br, n):
        r = {i: p.commit(n=n) for i, p in br.items()}
        return None if None in r.values() else ({i: x["cm"] for i, x in r.items()}, sum(x["cells"] for x in r.values()) % CELLS)

    def reveal(w, br, n, msg, cms, cells, search=0, spare=0, drop=None):
        r = {i: p.reveal(n=n, msg=msg, cms=cms, sum=cells, search=search, spare=spare, drop=drop) for i, p in br.items()}
        return {i: x["vector"] for i, x in r.items() if x}

    seeds = lambda w, vectors: {h: xors(v[h] for v in vectors.values()) for h in w.S}

    def picks(w, sid, n, msg, cells, seeds):
        for h in w.S:
            cells = (cells - uniform(len(cells), CELLS, "cell-pad", sid, h, n, seeds[h])) % CELLS
        return w.core.rule(w.core.mu(msg), cells)

    def rounds(w, br, n, r, lie=None, stop=None, most=99):
        """Reports sums until the nonce ends or reaches the stage stop. lie(stage, sums) may change a report. A missing member makes the sums a guess."""
        for turn in range(most + 1):
            live = {i: x for i, x in r.items() if x and x["values"] is not None}
            if not live or turn == most or any("z" in x for x in live.values()):
                return live
            one = br[next(iter(live))].p["nonce"][n]
            if one["at"] == stop:
                return live
            sums = [sum(x) % P for x in zip(*(x["values"] for x in live.values()))]
            sums = lie(one, sums) if lie else sums
            r = {i: br[i].later(n=n, round=br[i].p["nonce"][n]["round"], sums=sums) for i in live}

    def unlock(w, sid, n, live):
        size = 3 + w.rec["wide"]; v = [sum(x) % P for x in zip(*(x["values"] for x in live.values()))]
        return ML.centre(sum(x["z"] for x in live.values()) - sum(lock(sid, h, n, v[size * m:size * m + size], w.core) for m, h in enumerate(w.S)), MOD)

    def start(w, br, n, msg, search=0, spare=0):
        """Commit, Reveal and step 8. Gives the replies, the picks, the sum and the seeds."""
        cms, cells = w.commit(br, n); seeds = w.seeds(w.reveal(br, n, msg, cms, cells, search, spare))
        r = {i: p.scores(n=n, round=2, seeds=seeds) for i, p in br.items()}
        return r, w.picks(br[w.S[0]].p["sid"], n, msg, cells, seeds), cells, seeds

    def sign(w, br, n, msg, search=0, spare=0, lie=None):
        """One nonce. Gives a signature, False if an answer came and did not fit, or None if the nonce ended before."""
        r, picked, _, _ = w.start(br, n, msg, search, spare)
        live = w.rounds(br, n, r, lie)
        if len(live) < len(w.S):
            return None
        z = w.unlock(br[w.S[0]].p["sid"], n, live) + picked[0]
        return next((s for s in (w.core.combine(w1, ct, c, z) for w1, ct, c, _ in picked[1]) if s), False)

    def free(w, br, kind): return next((m for m, x in enumerate(br[w.S[-1]].p[kind]) if x == "free"), None)
