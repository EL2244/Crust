"""The stores of glaze_vole_inputs.py: set-ups, links, runs, starts and batches (proofs/glaze-vole.md, Tables A, B and E).

Each method marked as a step takes one message. Base transfers are ideal. Trees, columns and checks run as written, at small sizes:
a run has 8 trees of depth 4 over GF(16), a start 30 columns, and a batch 8 trees of depth 6 on four polynomials of length 113.
"""
import copy

from _glaze_vole_base import *

U8 = np.uint8
NT, DP, NW, SLOTS = 8, 4, 8, 4                    # trees of a run, their depth, weighted sums, slots
NX, TREES, DEPTH, N1, W = NT * DP, 8, 6, 113, 16  # base transfers; trees of a batch, their depth, n', bytes of a node
SLOT, UNDER, COLS = TREES * DEPTH, TREES * (1 + E), E * BITS
USED = SLOTS * SLOT + NX
ROWS, SIZE = USED + NW * DP, [N1 // 2, N1 - N1 // 2] * 4
TREE = DP * 2 * W + 2 * W
GAD = np.array([[(1 << a) * (b == c) for c in range(E)] for b in range(E) for a in range(BITS)], I8)
MUL = np.zeros((16, 16), U8)
for _a in range(16):
    for _b in range(16):
        _x = functools.reduce(lambda r, i: r ^ (_a << i) * (_b >> i & 1), range(4), 0)
        for _i in (6, 5, 4):
            _x ^= (0b10011 << _i - 4) * (_x >> _i & 1)
        MUL[_a, _b] = _x
BASIS = np.array([[(1 << j % DP) * (j // DP == w) for j in range(NW * DP)] for w in range(NW)], U8)


def hs(size, *a): return hashlib.shake_256(repr(a).encode()).digest(size)
def xr(a, b): return (int.from_bytes(a, "little") ^ int.from_bytes(b, "little")).to_bytes(len(a), "little")
def xall(xs): return functools.reduce(xr, xs, bytes(W))
def bits(count, *a): return np.unpackbits(np.frombuffer(hs(-(-count // 8), *a), U8))[:count]
def field(count, *a): return below(count * E, *a)[0].reshape(count, E)
def blob(*a): return b"".join(x if isinstance(x, bytes) else np.ascontiguousarray(x).tobytes() for x in a)
def bar(w, x): return np.bitwise_xor.reduce(MUL[w, x[None]], axis=1)
def dot(chi, x): return (kmul(chi, x) if x.ndim == 2 else scal(x, chi)).sum(0) % P
def keybits(delta): return np.array([delta[b] >> a & 1 for b in range(E) for a in range(BITS)], U8)
def sides(alpha): return np.array([1 - (a >> DEPTH - 1 - l & 1) for a in alpha for l in range(DEPTH)], U8)


def size(spec): return sum(n if k == "b" else int(np.prod(n)) * np.dtype(k).itemsize for k, n in spec)


def cut(data, spec):
    out = []
    for k, n in spec:
        z = size([(k, n)])
        out.append(data[:z] if k == "b" else np.frombuffer(data[:z], k).reshape(n).copy())
        data = data[z:]
    return out


# Trees. tw(use, ...) gives a tweak.
def levels(tw, b, root, depth):
    out = [[root]]
    for l in range(depth):
        out.append([h[i:i + W] for x, node in enumerate(out[-1]) for h in [hs(2 * W, tw("node", b, l, x), node)] for i in (0, W)])
    return out


def rebuild(tw, b, sums, choice, depth):
    """All nodes of the last level but one place, from the sums of the chosen sides."""
    known, gap = {}, 0
    for l in range(depth):
        known = {2 * x + c: h[c * W:c * W + W] for x, node in known.items() for h in [hs(2 * W, tw("node", b, l, x), node)] for c in (0, 1)}
        c = int(choice[l])
        known[2 * gap + c] = xall([sums[l]] + [y for x, y in known.items() if x % 2 == c])
        gap = 2 * gap + 1 - c
    return known, gap


def marks(tw, b, leaves): return {x: hs(W, tw("mark", b, x), y) for x, y in leaves.items()}


def plant(tw, roots, seeds):
    out, leaves = b"", []
    for b, root in enumerate(roots):
        lv = levels(tw, b, root, DP)
        out += b"".join(xr(xall(lv[l + 1][c::2]), hs(W, tw("pad", b, l, c), seeds[b * DP + l][c])) for l in range(DP) for c in (0, 1))
        m = list(marks(tw, b, dict(enumerate(lv[-1]))).values())
        out += xall(m) + hs(W, tw("marks", b), m)
        leaves.append(dict(enumerate(lv[-1])))
    return out, leaves


def prune(tw, b, data, choice, seeds):
    d = data[b * TREE:(b + 1) * TREE]
    known, gap = rebuild(tw, b, [xr(d[(2 * l + int(choice[l])) * W:][:W], hs(W, tw("pad", b, l, int(choice[l])), seeds[l])) for l in range(DP)], choice, DP)
    m = marks(tw, b, known)
    m[gap] = xall([d[-2 * W:-W]] + list(m.values()))
    return known, gap, hs(W, tw("marks", b), [m[x] for x in range(16)]) == d[-W:]


def columns(tw, leaves, gaps=None):
    """For each tree the bytes of all rows, and for a party with all leaves the bits."""
    r, y = np.zeros((NT, ROWS), U8), np.zeros((NT, ROWS), U8)
    for b, ls in enumerate(leaves):
        for x, leaf in ls.items():
            g = bits(ROWS, tw("row", b, x), leaf)
            r[b] ^= g * U8(x ^ (gaps[b] if gaps else 0))
            y[b] ^= g
    return r, y


def out(tw, j, string): return hs(W, tw("out", int(j)), bytes(string))


def spread(tw, b, nodes):
    """The leaves in K under the nodes of the level before."""
    return {2 * x + c: v[c] for x, y in nodes.items() for v in [field(2, tw("leaf", b, x), y)] for c in (0, 1)}


CIRC = (np.arange(N1)[:, None] - np.arange(N1)[None]) % N1
def fold(h, e): return ((e[:N1] + sum(h[b][CIRC] @ e[(b + 1) * N1:(b + 2) * N1] for b in range(3))) % P)[:-1]
def polys(tweak, seed): return below(3 * N1, tweak, seed)[0].reshape(3, N1)


def noisy(alpha, beta):
    e, at = np.zeros(4 * N1, I8), 0
    for a, b, z in zip(alpha, beta, SIZE):
        if a < z:
            e[at + a] = b
        at += z
    return e


class World(Net):
    """Ideal base transfers, the pads in use, and the counts that time may show."""

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tokens, n.locks, n.pads, n.counts = {}, {}, {}, []

    def token(n, x, both):
        t = n.rng.bytes(W)
        n.tokens[t] = x, both
        return t

    def lock(n, t, seeds):
        c = n.rng.bytes(W)
        n.locks[t, c] = seeds
        return c

    def unlock(n, t, c):
        x, both = n.tokens[t]
        seeds = n.locks.get((t, c)) or [(hs(W, t, c, k),) * 2 for k in range(NX)]
        return [y[b] for y, b in zip(seeds, x)], seeds if both else None

    def twice(n): return any(len(x) > 1 for x in n.pads.values())


SPEC = dict(base2=[("b", W)], base3=[("b", W)], prune=[("b", NT * TREE), (U8, (NT - 1, ROWS // 8))], answer=[("b", W)], check=[(U8, NW), (U8, (NT, NW))],
            start=[(U8, COLS)], batch=[(U8, SLOT), (I8, 2), (I8, (UNDER, 3)), (I8, TREES)], cols=[(I8, (COLS, UNDER + E))], sums=[("b", W)], test=[(I8, E), (I8, (COLS, E))],
            trees=[("b", TREES * (DEPTH - 1) * 2 * W), (I8, (TREES, 2, E)), (I8, (TREES, E))], commit=[("b", W), ("b", W), (I8, (TREES, E))], bound=[("b", W)],
            compare=[(I8, (TREES, E))], opened=[("b", W)])
SPEC["shared"] = SPEC["batch"] + [("b", W)]


def act(*fields, role=None, link=None, before=None, order="order", once="once"):
    """A step on the chain with one partner. link names the step that a message on the link is for, before the step that comes first in its job, and once the rule that bars a repeat."""
    def mark(f):
        @step(*(("msg",) if link else ("to",)), *fields)
        @functools.wraps(f)
        def run(s, **a):
            j = a["msg"]["frm"] if link else a.pop("to")
            c = s.chains.get(j)
            if c is None:
                raise Refused("no chain")
            try:
                if link:
                    a["number"], a["msg"] = s.unseal(c, j, a["msg"], link)
                job = c.jobs.get((role, a.get("number"))) if before else None
                if before:
                    if job is None:
                        raise Refused("no job")
                    s.need(**{"open job": not job.dropped, order: before in job.done, once: f.__name__ not in job.done})
                    a["job"] = job
                got = f(s, c, j, **a)
            except (KeyError, AttributeError, IndexError) as e:
                raise Refused("not held: %r" % e)
            if job:
                job.done.add(f.__name__)
            return got
        return run
    return mark


def new_job(**a): return NS(done=set(), dropped=False, ended=False, **a)


class Stores(Base):
    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.waiting = {}

    def save(s): return None if s.keeps("restart") else copy.deepcopy((s.chains, s.shared))

    def restart(s, disk=None):
        s.waiting, s.pools = {}, {}
        s.chains, s.shared = copy.deepcopy(disk) if disk else ({}, {})

    def closes(s, j, **tests):
        """Tests of rule S2."""
        try:
            s.need(**tests)
        except Refused:
            s.end(j, "ends")
            raise

    def tweak(s, c, chooser, holder, kind, number):
        named = s.forms("tweaks")
        return lambda use, *at: (c.sid, chooser, holder, kind, number, use, at) if named else use

    def draws(s, tw, x=None):
        x, index = x or s.fresh(), s.forms("draw index")
        return lambda use, i=0: (x, tw("draw"), s.name, use, i if index else 0)

    # Set-up and links.
    @step("to")
    def open(s, to):
        keys = s.key["pairs"]
        if to not in keys or not s.corrupt and (keys[to] == bytes(32) or list(keys.values()).count(keys[to]) > 1):
            raise Refused("pair key")
        s.end(to, "ends older")
        s.waiting[to] = s.fresh()
        return s.waiting[to]

    @step("to", "value", "own?")
    def call(s, to, value, own=None):
        if to not in s.waiting:
            raise Refused("no set-up")
        mine = s.waiting.pop(to) if s.keeps("value once") else s.waiting[to]
        mine = mine if s.forms("own value") or own is None else own
        old = s.chains.get(to)
        c = s.chains[to] = chain(hs(64, "sid", s.key["pk"], *sorted([(s.name, mine), (to, value)])))
        c.jobs, c.sent, c.got, c.runs, c.used, c.older, c.last = {}, 0, set(), 0, set(), old, None
        lo, hi = sorted((s.name, to))
        c.first = lo if (lo + hi) % 2 else hi
        return True

    def channel(s, c, a, b, num, at, n):
        key, way = s.key["pairs"][b if a == s.name else a], (a, b) if s.forms("direction") else ()
        return hs(n, key, "link pad", c.sid, way, num), lambda ct: hs(W, key, "link tag", c.sid, way, num, at if s.forms("tag step") else 0, ct), (key, c.sid, way, num)

    def seal(s, c, j, word, number, *data, num=None):
        c.sent += 1
        data, num = blob(*data), c.sent if s.forms("number") or num is None else num
        pad, tag, use = s.channel(c, s.name, j, num, (word, number), len(data))
        s.corrupt or s.net.pads.setdefault(use, set()).add(data)
        ct = xr(pad, data)
        return dict(frm=s.name, num=num, step=(word, number), ct=ct, tag=tag(ct))

    def unseal(s, c, j, msg, link):
        word, number = msg["step"]
        spec = SPEC[word] + [(I8, (TREES, E))] * (word == "opened" and not s.forms("hide values"))
        if word not in link.split() or len(msg["ct"]) != size(spec):
            raise Refused("length")
        pad, tag, _ = s.channel(c, j, s.name, msg["num"], msg["step"], len(msg["ct"]))
        s.need(tag=msg["tag"] == tag(msg["ct"]), number_once=msg["num"] not in c.got)
        c.got.add(msg["num"])
        c.word, c.heard = word, cut(xr(pad, msg["ct"]), spec)
        return number, c.heard

    def holder(s, c, j, r): return c.first if r % 2 else s.name + j - c.first

    # Base transfers, which are ideal.
    @act("num?")
    def base1(s, c, j, num=None):
        s.need(roles=c.first == s.name, once=("holder", (0, 0)) not in c.jobs)
        d = s.draws(s.tweak(c, j, s.name, "base", 0))
        job = c.jobs["holder", (0, 0)] = new_job(x=np.array([bits(1, d("choice", k))[0] for k in range(NX)], U8))
        job.done.add("base1")
        job.token = s.net.token(job.x, s.bend("both", False))
        return s.seal(c, j, "base2", (0, 0), job.token, num=num)

    @act(link="base2")
    def base2(s, c, j, number, msg):
        s.need(roles=c.first == j, once=("chooser", (0, 0)) not in c.jobs)
        s.closes(j, base_proof=msg[0] in s.net.tokens and not s.net.tokens[msg[0]][1])
        d = s.draws(s.tweak(c, s.name, j, "base", 0))
        job = c.jobs["chooser", (0, 0)] = new_job(seeds=[[hs(W, d("seed", (k, b))) for b in (0, 1)] for k in range(NX)])
        job.ended = True
        return s.seal(c, j, "base3", (0, 0), s.net.lock(msg[0], job.seeds))

    @act(role="holder", link="base3", before="base1")
    def base3(s, c, j, number, msg, job):
        (job.seeds, job.both), job.ended = s.net.unlock(job.token, msg[0]), True
        return True

    # Runs.
    def pairs(s, run, at): return [[out(run.tw, k, run.q[:, k] ^ d) for d in (0 * run.key, run.key)] for k in at]
    def known(s, run, at): return [out(run.tw, k, run.r[:, k]) for k in at]

    @act("num?")
    def grow(s, c, j, num=None):
        r = c.runs + 1
        s.need(roles=s.holder(c, j, r) == j)
        prev = c.jobs["chooser", (0, 0)] if r == 1 else c.jobs["holder", (r - 1, -1)]
        s.need(trees_wait=prev.ended)
        tw = s.tweak(c, s.name, j, "run", r)
        d = s.draws(tw)
        data, leaves = plant(tw, s.bend("roots", [hs(W, d("root", b)) for b in range(NT)]), prev.seeds if r == 1 else s.pairs(prev, range(SLOTS * SLOT, USED)))
        job = c.jobs["chooser", (r, -1)] = new_job(tw=tw, slot=0, leaves=leaves, trees=data)
        job.done.add("grow")
        job.r, y = columns(tw, leaves)
        job.y, job.z, c.runs = y[0], s.bend("columns", np.repeat(y[:1], NT, 0), job), r
        return s.seal(c, j, "prune", (r, -1), s.bend("trees", data, job), np.packbits(y[1:] ^ job.z[1:], axis=1), num=num)

    @act(link="prune")
    def prune(s, c, j, number, msg):
        r = number[0]
        s.need(roles=s.holder(c, j, r) == s.name)
        s.need(once=r > c.runs, order=r - c.runs in (0, 1))
        prev = c.jobs["holder", (0, 0)] if r == 1 else c.jobs["chooser", (r - 1, -1)]
        s.need(choices_ended=prev.ended)
        tw, at = s.tweak(c, j, s.name, "run", r), range(SLOTS * SLOT, USED)
        x, seeds = (prev.x, prev.seeds) if r == 1 else (prev.y[at], s.known(prev, at))
        got = [prune(tw, b, msg[0], x[b * DP:], seeds[b * DP:]) for b in range(NT)]
        s.closes(j, trees=all(g[2] for g in got))
        job = c.jobs.setdefault(("holder", number), new_job())
        job.tw, job.key, c.runs = tw, np.array([g[1] for g in got], U8), r
        job.q = columns(tw, [g[0] for g in got], list(job.key))[0]
        job.q[1:] ^= np.unpackbits(msg[1], axis=1) * job.key[1:, None]
        job.done.add("prune")
        return True

    @act("number")
    def seed(s, c, j, number):
        job = c.jobs.get(("holder", number))
        s.need(seed_waits=job is not None and "prune" in job.done)
        job = job or c.jobs.setdefault(("holder", number), new_job())
        s.need(open_job=not job.dropped, once="seed" not in job.done)
        job.seed = s.bend("run seed", hs(W, s.draws(s.tweak(c, j, s.name, "run", number[0]))("seed")))
        job.done.add("seed")
        return s.seal(c, j, "answer", number, job.seed)

    def weights(s, tw, seed):
        w = np.frombuffer(hs(NW * USED, tw("weights"), seed), U8).reshape(NW, USED) % 16
        return np.concatenate([w, BASIS * U8(s.forms("run masks"))], 1)

    @act(role="chooser", link="answer", before="grow", once="answer once")
    def answer(s, c, j, number, msg, job):
        job.w, job.ended = s.weights(job.tw, msg[0]), True
        return s.seal(c, j, "check", number, *s.bend("run sums", (bar(job.w, job.y), np.array([bar(job.w, x) for x in job.r])), job))

    @act(role="holder", link="check", before="seed")
    def check(s, c, j, number, msg, job):
        w = s.weights(job.tw, job.seed)
        s.closes(j, run_check=all((bar(w, job.q[b]) == msg[1][b] ^ MUL[msg[0] % 16, job.key[b]]).all() for b in range(NT)))
        job.ended = True
        return True

    # The first message of a start or a batch.
    def slot(s, c, named):
        ended = s.keeps("chooser ended")
        for (role, (r, t)), run in c.jobs.items():
            if role == "chooser" and t == -1 and (run.ended or not ended) and (named and named[0] == r or not named and run.slot < SLOTS):
                run.slot += not named
                return run, named or (r, run.slot - 1)
        raise Refused("no slot")

    def under(s, store, kind):
        ended, loose = s.keeps("steps ended"), kind == "batch" and not s.forms("private trees")
        for number, x in store.steps.items():
            if (x.ended or not ended) and (x.kind != "shared" or loose) and x.next + UNDER <= len(x.u):
                x.next += UNDER
                return number, x, x.next - UNDER
        raise Refused("no positions")

    def noise(s, d): return s.bend("noise", ([int(below(1, d("place", b))[0][0]) % z for b, z in enumerate(SIZE)], [1 + int(below(1, d("value", b))[0][0]) % (P - 1) for b in range(TREES)]))

    @act("kind", "store?", "name?", "slot?")
    def begin(s, c, j, kind, store=None, name=None, slot=None):
        x = s.shared[name] if kind == "shared" else None
        if x:
            s.need(add_open=not x.closed and not x.dropped, add_once=j not in x.toward)
        mine = None if kind == "start" else c.mine[store]
        if kind not in ("start", "batch", "shared") or (kind == "shared") != (name is not None):
            raise Refused("kind")
        run, number = s.slot(c, None if s.keeps("slot once") else slot)
        tw, at = s.tweak(c, s.name, j, kind, number), number[1] * SLOT + np.arange(SLOT)
        job = c.jobs["chooser", number] = new_job(tw=tw, kind=kind, seeds=s.known(run, at), y=run.y[at], store=store, name=name)
        job.done.add("begin")
        d = s.draws(tw)
        if kind == "start":
            job.delta = c.delta = s.bend("delta", np.array([below(1, d("key", b))[0][0] for b in range(E)]) if s.keeps("new key") or not hasattr(c, "delta") else c.delta)
            c.theirs[number] = their_store(job.delta)
            return s.seal(c, j, kind, number, job.y[:COLS] ^ keybits(job.delta))
        if x and getattr(x, "on", None) and not s.forms("private under trees"):
            old, first = x.on
            source, u, m = old.toward[j].number, old.u[first:first + UNDER], old.toward[j].m[first:first + UNDER]
        else:
            source, step_, first = s.under(mine, kind)
            u, m, job.took = step_.u[first:first + UNDER], step_.m[first:first + UNDER], (step_, first)
        names = np.array([[*source, first + t] for t in range(UNDER)], I8)
        names, u, m = s.bend("positions", (names, u, m), c)
        job.u, job.m = u.reshape(TREES, 1 + E), m.reshape(TREES, 1 + E, E)
        job.alpha, job.beta = x.noise if x else c.last if c.last and not s.keeps("new noise") else s.noise(d)
        if x:
            x.toward[j] = NS(sid=c.sid, store=store, number=number, m=None, sent=False, opened=False, late=True)
        return s.seal(c, j, kind, number, job.y ^ sides(job.alpha), np.array(store, I8), names, (np.array(job.beta) - job.u[:, 0]) % P, name or b"")

    def look(s, c, store, names):
        """The keys of positions under trees."""
        every, found = [c.theirs[store]] if s.keeps("one store") else list(c.theirs.values()), []
        for r, t, at in names.tolist():
            x = next(y.steps[r, t] for y in every if (r, t) in y.steps) if any((r, t) in y.steps for y in every) else None
            if x is None or not 0 <= at < len(x.k):
                raise Refused("one store" if x is None else "not held")
            s.need(positions_ended=x.ended or x.kind == "start", private_names=x.kind != "shared", never_named=at not in x.named and at not in x.tree and (x, at) not in found)
            found.append((x, at))
        for x, at in found:
            x.tree.add(at)
        return np.array([x.k[at] for x, at in found]).reshape(TREES, 1 + E, E)

    @act(link="start batch shared")
    def first(s, c, j, number, msg):
        kind, run = c.word, c.jobs["holder", (number[0], -1)]
        if kind == "shared" != s.key["form"]:
            raise Refused("kind")
        s.need(form=0 <= number[1] < SLOTS and msg[0].max() < 2 and (kind == "start" or residues(msg[3], (TREES,))))
        s.need(holder_ended=run.ended, number_unused=number not in c.used)
        tw = s.tweak(c, j, s.name, kind, number)
        if kind != "start":
            store = tuple(msg[1].tolist())
            s.need(store_ended=c.theirs[store].steps[store].ended, name_new=kind == "batch" or msg[4] not in c.names)
            keys = s.look(c, store, msg[2])
        c.used.add(number)
        seeds = [(p[e], p[1 - e]) for p, e in zip(s.pairs(run, number[1] * SLOT + np.arange(len(msg[0]))), msg[0].tolist())]
        job = c.jobs["holder", number] = new_job(tw=tw, kind=kind, seeds=seeds)
        job.done.add("first")
        d = s.draws(tw)
        if kind == "start":
            job.r = np.array([[below(UNDER + E, tw("column", i), x)[0] for x in p] for i, p in enumerate(seeds)])
            job.u = s.bend("u", np.array([below(1, d("u", v))[0][0] for v in range(UNDER + E)]), job)
            job.cols = s.bend("u columns", np.repeat(job.u[None], COLS, 0), job)
            c.mine[number] = own_store()
            c.mine[number].steps[number] = own_step(kind, job.u[:UNDER], job.r[:, 0, :UNDER].T @ GAD % P)
            return s.seal(c, j, "cols", number, (job.r[:, 0] - job.r[:, 1] + job.cols) % P)
        if kind == "shared":
            c.names[msg[4]] = number, store
        job.store, job.keys, job.delta, job.name, job.bits, job.d = store, keys, c.theirs[store].delta, msg[4] if kind == "shared" else None, msg[0], msg[3]
        inner, last, total, job.v = b"", [], [], []
        for b in range(TREES):
            lv = levels(tw, b, hs(W, d("root", b if s.forms("fresh roots") else 0)), DEPTH - 1)
            v = np.array(list(spread(tw, b, dict(enumerate(lv[-1]))).values()))
            inner += b"".join(xr(xall(lv[l + 1][e::2]), hs(W, tw("pad", b, l, e), seeds[b * DEPTH + l][e])) for l in range(DEPTH - 1) for e in (0, 1))
            last.append([s.padded(tw, b, e, seeds[b * DEPTH + DEPTH - 1][e], v[e::2].sum(0) % P, 1) for e in (0, 1)])
            total.append((keys[b, 0] + msg[3][b] * job.delta - v[:None if s.forms("all leaves") else SIZE[b]].sum(0)) % P)
            job.v.append(v)
        return s.seal(c, j, "trees", number, *s.bend("sums", (inner, np.array(last), np.array(total)), job))

    def padded(s, tw, b, e, seed, x, sign):
        if s.forms("last pads"):
            return (x + sign * field(1, tw("pad", b, DEPTH - 1, e), seed)[0]) % P
        return x ^ np.frombuffer(hs(2 * E, tw("pad", b, DEPTH - 1, e), seed), np.uint16).astype(I8)

    # The rest of a start.
    @act(role="chooser", link="cols", before="begin")
    def cols(s, c, j, number, msg, job):
        s.need(form=residues(msg[0], (COLS, UNDER + E)))
        got = [below(UNDER + E, job.tw("column", i), x) for i, x in enumerate(job.seeds[:COLS])]
        if not s.keeps("counts hidden"):
            s.net.counts.append([n for _, n in got])
        job.c, job.q = msg[0], (np.array([x for x, _ in got]) + keybits(job.delta)[:, None] * msg[0]) % P
        c.theirs[number].steps[number] = their_step("start", job.q[:, :UNDER].T @ GAD % P)
        return True

    @act("number", role="chooser", before="cols", order="start seed waits")
    def toss(s, c, j, number, job):
        job.seed = s.bend("start seed", hs(W, s.draws(job.tw)("seed")))
        return s.seal(c, j, "sums", number, job.seed)

    def chis(s, tw, seed): return np.concatenate([field(UNDER, tw("weights"), seed), np.eye(E, dtype=I8) * s.forms("start masks")])

    @act(role="holder", link="sums", before="first", once="start once")
    def sums(s, c, j, number, msg, job):
        job.chi = s.chis(job.tw, msg[0])
        c.mine[number].steps[number].ended = True
        return s.seal(c, j, "test", number, *s.bend("start sums", (dot(job.chi, job.u), job.r[:, 0] @ job.chi % P), job))

    @act(role="chooser", link="test", before="toss")
    def test(s, c, j, number, msg, job):
        s.need(form=residues(msg[0], (E,)) and residues(msg[1], (COLS, E)))
        s.closes(j, column_test=(job.q @ s.chis(job.tw, job.seed) % P == (msg[1] + keybits(job.delta)[:, None] * msg[0]) % P).all())
        c.theirs[number].steps[number].ended = True
        return True

    # The rest of a batch.
    @act(role="chooser", link="trees", before="begin")
    def trees(s, c, j, number, msg, job):
        tw, side, whole, v = job.tw, sides(job.alpha).reshape(TREES, DEPTH), s.forms("all leaves"), []
        s.need(form=residues(msg[2], (TREES, E)) and (not s.forms("last pads") or residues(msg[1], (TREES, 2, E))))
        for b in range(TREES):
            sums = [xr(msg[0][((b * (DEPTH - 1) + l) * 2 + e) * W:][:W], hs(W, tw("pad", b, l, e), job.seeds[b * DEPTH + l])) for l, e in enumerate(side[b, :-1].tolist())]
            leaves, a, e = spread(tw, b, rebuild(tw, b, sums, side[b], DEPTH - 1)[0]), job.alpha[b], int(side[b, -1])
            x = s.padded(tw, b, e, job.seeds[b * DEPTH + DEPTH - 1], msg[1][b, e], -1)
            if x.max() >= P:
                raise Refused("range")
            leaves[a ^ 1] = (x - sum(y for l, y in leaves.items() if l % 2 == e)) % P
            leaves[a] = (job.m[b, 0] - msg[2][b] - sum(y for l, y in leaves.items() if whole or l < SIZE[b])) % P
            v.append(np.array([leaves[l] for l in range(2 ** DEPTH)]))
        job.v, job.got = v, msg
        return True

    def chi(s, tw, seed): return [field(z, tw("chi", b), seed) for b, z in enumerate(SIZE)]
    def map(s, job, seed): return polys(job.name or job.tw("map"), seed)
    def cutoff(s, v): return np.concatenate([x[:z] for x, z in zip(v, SIZE)])

    @act("number", role="chooser", before="trees", order="seeds wait")
    def seeds(s, c, j, number, job):
        d, x = s.draws(job.tw), s.shared.get(job.name)
        a, b = hs(W, d("weights")), x.seed if x else hs(W, d("map"))
        if x and not s.keeps("new weights"):
            a = x.weights = getattr(x, "weights", a)
        job.seed, job.hseed = s.bend("batch seeds", (a, b))
        job.chi = s.chi(job.tw, job.seed)
        star = [(t * (w[a] if a < len(w) else np.zeros(E, I8)) - u[1:]) % P for a, t, w, u in zip(job.alpha, job.beta, job.chi, job.u)]
        return s.seal(c, j, "commit", number, job.seed, job.hseed, s.bend("star", np.array(star), job))

    @act(role="holder", link="commit", before="first")
    def pledge(s, c, j, number, msg, job):
        s.need(form=residues(msg[2], (TREES, E)))
        job.chi, job.hseed, job.star = s.chi(job.tw, msg[0]), msg[1], msg[2]
        job.Y = pack((job.keys[:, 1:] + scal(msg[2], job.delta)) % P)
        job.V = (np.array([dot(w, v[:len(w)]) for w, v in zip(job.chi, job.v)]) - job.Y) % P
        job.salt = hs(W, s.draws(job.tw)("salt"))
        c.theirs[job.store].steps[number] = their_step(job.kind, fold(s.map(job, msg[1]), s.cutoff(job.v)))
        return s.seal(c, j, "bound", number, hs(W, job.tw("commit"), job.salt, blob(s.bend("V'", job.V, job))))

    @act(role="chooser", link="bound", before="seeds", once="commit once")
    def bound(s, c, j, number, msg, job):
        job.cm = msg[0]
        return True

    @act("number", role="chooser", before="bound", order="V waits")
    def values(s, c, j, number, job):
        x = s.shared.get(job.name)
        if x:
            s.need(close_ends=not x.closed and not x.dropped or x.toward[j].late)
        job.V = (np.array([dot(w, v[:len(w)]) for w, v in zip(job.chi, job.v)]) - pack(job.m[:, 1:])) % P
        h = s.map(job, job.hseed)
        y = c.mine[job.store].steps[number] = own_step(job.kind, fold(h, noisy(job.alpha, job.beta)), fold(h, s.cutoff(job.v)))
        if x:
            x.toward[j].m, x.toward[j].sent = y.m, True
        return s.seal(c, j, "compare", number, s.bend("V", job.V, job))

    @act(role="holder", link="compare", before="pledge")
    def compare(s, c, j, number, msg, job):
        job.seen = msg[0]
        s.closes(j, V_equal=(msg[0] == job.V).all())
        c.theirs[job.store].steps[number].ended = True
        return s.seal(c, j, "opened", number, job.salt, b"" if s.forms("hide values") else job.V)

    @act(role="chooser", link="opened", before="values")
    def opened(s, c, j, number, msg, job):
        x, ok = s.shared.get(job.name), job.cm == hs(W, job.tw("commit"), msg[0], blob(job.V))
        if x and not ok and s.keeps("fail drops") and s.keeps("opening"):
            x.dropped = not x.closed
            for y in x.toward.values():
                y.late = False
        s.closes(j, opening=ok)
        c.mine[job.store].steps[number].ended = True
        if x:
            x.toward[j].opened = True
        return True

    @act("number")
    def drop(s, c, j, number):
        """From the caller. What the step took stays taken, and a dropped run ends the chain."""
        job = c.jobs.get(("chooser", number)) or c.jobs["holder", number]
        job.dropped = True
        if number[1] < 0:
            s.end(j)
        elif getattr(job, "took", None):
            c.last = job.alpha, job.beta
            if not s.keeps("new positions"):
                job.took[0].next = job.took[1]
        return True

    # Shared batches.
    @step()
    def share(s):
        if s.key["form"] != "shared":
            raise Refused("form")
        name, x = s.bend("name", s.fresh(W)), s.bend("short bytes", None)
        d = s.draws(lambda use: ("shared", s.key["pk"], name if s.forms("draws named") else 0, use), x)
        noise, seed = s.noise(d), s.bend("map seed", hs(W, d("map")))
        x = s.shared[name] = shared_batch(fold(polys(name, seed), noisy(*noise)))
        x.noise, x.seed = noise, seed
        old = next((y for y in s.shared.values() if y.closed), None)
        if old and not s.forms("private under trees"):
            x.on, old.next = (old, old.next), old.next + UNDER
        return name

    @step("name", "drop?")
    def close(s, name, drop=False):
        x = s.shared.get(name)
        if x is None or x.closed or x.dropped:
            raise Refused("no batch")
        live = lambda j, y: s.keeps("ended counts") or j in s.chains and s.chains[j].sid == y.sid
        drop = drop or s.keeps("all opened") and not all(y.opened for j, y in x.toward.items() if y.sent and live(j, y))
        x.closed, x.dropped = not drop, drop
        for y in x.toward.values():
            y.late = False
        return True


class Stop(Exception):
    """A party refused, and the network has no next message."""


class Wire:
    """Parties and the network. hooks[step](message) may change a message on its way."""

    def __init__(w, net, count=2, bad=(), form="pairwise", make=Stores, parties=None):
        w.net, w.hooks, w.seen = net, {}, []
        w.p = parties or {j: make(net, j, j in bad) for j in range(1, count + 1)}
        if not parties:
            keys = {(a, b): net.rng.bytes(32) for a in w.p for b in w.p if a < b}
            for j, x in w.p.items():
                x.key = dict(pk=b"key", form=form, pairs={l: keys[min(j, l), max(j, l)] for l in w.p if l != j})

    def ask(w, j, name, /, **msg):
        if name in w.hooks and "msg" in msg:
            msg["msg"] = w.hooks[name](msg["msg"])
        got = getattr(w.p[j], name)(**msg)
        if got is None:
            raise Stop(name)
        w.seen.append((j, name, msg, got))
        return got

    def walk(w, plan, until, msg=None, number=None):
        """plan holds (party, step, partner). A step with a partner is a request, and the others take the last message."""
        for j, name, to in plan:
            if name == until:
                break
            got = w.ask(j, name, to=to, number=number) if to else w.ask(j, name, msg=msg)
            msg = got if isinstance(got, dict) else None
        w.msg = msg
        return number

    def named(w, a, b):
        x, y = w.ask(a, "open", to=b), w.ask(b, "open", to=a)
        w.ask(a, "call", to=b, value=y), w.ask(b, "call", to=a, value=x)

    def base(w, a, b):
        r = w.p[a].chains[b].first
        w.ask(r, "base3", msg=w.ask(a + b - r, "base2", msg=w.ask(r, "base1", to=a + b - r)))

    def run(w, a, b, until=None):
        """The next run of the pair."""
        c = w.p[a].chains[b]
        h = w.p[a].holder(c, b, c.runs + 1)
        g = a + b - h
        msg = w.ask(g, "grow", to=h)
        return w.walk([(h, "prune", 0), (h, "seed", g), (g, "answer", 0), (h, "check", 0)], until, msg, msg["step"][1])

    def setup(w, a, b, runs=2):
        w.named(a, b), w.base(a, b)
        for _ in range(runs):
            w.run(a, b)

    def room(w, chooser, holder):
        """Runs until the chooser has a free slot."""
        if holder not in w.p[chooser].chains or chooser not in w.p[holder].chains:
            raise Stop("no chain")
        while not any(k[0] == "chooser" and k[1][1] == -1 and x.slot < SLOTS for k, x in w.p[chooser].chains[holder].jobs.items()):
            w.run(chooser, holder)

    def start(w, i, j, until=None, **more):
        """A store of prover i and verifier j. Gives its number."""
        w.room(j, i)
        msg = w.ask(j, "begin", to=i, kind="start", **more)
        return w.walk(w.rest("start", i, j), until, msg, msg["step"][1])

    def rest(w, kind, i, j, at=None):
        plan = [(i, "first", 0), (j, "cols", 0), (j, "toss", i), (i, "sums", 0), (j, "test", 0)] if kind == "start" else \
            [(j, "first", 0), (i, "trees", 0), (i, "seeds", j), (j, "pledge", 0), (i, "bound", 0), (i, "values", j), (j, "compare", 0), (i, "opened", 0)]
        return plan[[x[1] for x in plan].index(at) if at else 0:]

    def batch(w, i, j, store, until=None, name=None, **more):
        """A batch on a store of prover i toward verifier j, or with a name a run on a shared batch. Gives its number."""
        w.room(i, j)
        msg = w.ask(i, "begin", to=j, store=store, **(dict(kind="shared", name=name) if name else dict(kind="batch")), **more)
        return w.walk(w.rest("batch", i, j), until, msg, msg["step"][1])

    def shared(w, i, stores):
        """A closed shared batch of prover i. stores gives the private store toward each verifier. Gives its name."""
        name = w.ask(i, "share")
        for j, store in stores.items():
            w.batch(i, j, store, name=name)
        w.ask(i, "close", name=name)
        return name


def true(w, i, j):
    """True if all steps that have ended at both ends hold k = m + u Delta."""
    a, b = w.p[i].chains[j].mine, w.p[j].chains[i].theirs
    return all(((x.m + scal(x.u, b[t].delta) - b[t].steps[n].k) % P == 0).all() for t in a for n, x in a[t].steps.items() if x.ended and b[t].steps[n].ended)
