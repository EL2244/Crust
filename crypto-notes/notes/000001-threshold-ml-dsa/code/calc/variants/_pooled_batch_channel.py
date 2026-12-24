"""The transcript, the fractions and the levels for the toy of the batch proof (specs/glaze-pooled-proof.md, section 5). net.has(rule) is false if the rule is dropped.
A cheating prover runs the same code. It carries the gap between a claim and the truth from step to step, and tries to close it at one site."""
import numpy as np

from _pooled_batch_field import E, arr, coefficients, dot, encode, eq_table, fdot, fold, horner, mul, p, points, power_pairs, powers, tensor, total
from _pooled_batch_relation import LEN, LEVELS, TB, Draw, Tree, climb, pack

HALF = E(pow(2, p - 2, p))


class Lin:
    """A constant plus a sum of pads."""

    def __init__(a, const=0, terms=None): a.const, a.terms = E(const) if not isinstance(const, E) else const, terms or {}

    def plus(a, k, b):
        terms = dict(a.terms)
        for i, x in b.terms.items():
            terms[i] = terms.get(i, 0) + k * x
        return Lin(a.const + k * b.const, terms)

    def __add__(a, b): return a.plus(1, b) if isinstance(b, Lin) else Lin(a.const + b, a.terms)
    def __sub__(a, b): return a.plus(-1, b) if isinstance(b, Lin) else Lin(a.const - b, a.terms)
    def __mul__(a, k): return Lin().plus(k, a)
    def toward(a, b, r): return (a * (1 - r)).plus(r, b)


class Channel:
    """A prover has pads and writes, a verifier reads, a simulator writes draws, and a learner reads and sets the pads that fit its values."""

    def __init__(ch, net, state, s, pads=None, given=None, draws=None, site=None):
        ch.net, ch.o, ch.state, ch.s, ch.pads, ch.given, ch.draws, ch.site = net, net.o, state, s, pads, given, draws, site
        ch.bytes, ch.hashed, ch.used, ch.conditions, ch.good, ch.why, ch.seen = bytearray(), 0, [0, 0], [], True, [], {}

    def test(ch, rule, holds):
        if ch.net.has(rule) and not holds:
            ch.good = False
            ch.why.append(rule)

    def raw(ch, count, value=None):
        if ch.given is not None:
            value = ch.given[len(ch.bytes):len(ch.bytes) + count]
            ch.test("no byte short or left", len(value) == count)
            value = value.ljust(count, b"\0")
        ch.bytes += value
        return value

    def base(ch, count, values=None):
        raw = ch.raw(4 * count, None if ch.given is not None else pack(ch.draws.fs(count) if values is None else values))
        ch.test("values below p", count == 0 or np.frombuffer(raw, "<u4").max() < p)
        return np.frombuffer(raw, "<u4").astype(np.int64) % p, raw

    def clear(ch, value=None): return E(ch.base(4, None if value is None else value.v)[0])
    def vector(ch, count, values=None): return ch.base(4 * count, None if values is None else values.reshape(-1))[0].reshape(count, 4)

    def under(ch, pad, value):
        sent = ch.clear(value + ch.pads[pad] if value is not None and ch.given is None else None)
        if value is not None and ch.given is not None:
            ch.pads[pad] = sent - value
        return sent

    def padded(ch, value=None):
        pad = ch.used[0] if ch.net.has("one pad a message") else 0
        ch.used[0] += 1
        return Lin(ch.under(pad, value), {pad: E(-1)})

    def value(ch, x): return None if ch.pads is None else sum((k * ch.pads[i] for i, k in x.terms.items()), x.const)

    def zero(ch, rule, x): ch.conditions.append(x if ch.net.has(rule) else Lin())

    def product(ch, x, y, dx=0, dy=0):
        at = ch.s.messages + 4 * ch.used[1]
        ch.used[1] += 1
        a, b = (ch.under(at + i, None if ch.pads is None else ch.value(v) + d) for i, (v, d) in enumerate(((x, dx), (y, dy))))
        if ch.pads is not None and ch.given is not None:
            ch.pads[at + 2] = ch.pads[at] * ch.pads[at + 1]
        ch.seen.setdefault("X", []).append(a)
        ch.zero("X tied", x + Lin(-a, {at: E(1)}))
        ch.zero("Y tied", y + Lin(-b, {at + 1: E(1)}))
        return Lin(a * b, {at: -b, at + 1: -a, at + 2: E(1)})

    def step(ch, rule=None, only=b""):
        """The next state. If the rule is dropped, the bytes since the last state wait for a later one."""
        if rule is None or ch.net.has(rule):
            only, ch.hashed = bytes(ch.bytes[ch.hashed:]), len(ch.bytes)
        ch.state = ch.o("transcript", ch.state, only)
        return ch.state

    def stream(ch, rule=None): return ch.o.stream("challenge", ch.step(rule))
    def challenge(ch, rule=None): return ch.stream(rule).e()

    def ahead(ch, steps=1):
        """The state that comes after these steps if no byte enters."""
        state = ch.state
        for _ in range(steps):
            state = ch.o("transcript", state, b"")
        return state

    def guess(ch): return ch.o.stream("challenge", ch.ahead())

    def round(ch, rule, base, mean, degree, a=None, clear=False):
        """A round with the true coefficients a. It gives the challenge and the new claim."""
        if a is not None and ch.site == rule:
            now = base if clear else ch.value(base)
            a = [a[0], a[1] - (now - a[0] - mean * sum(a[1:], E(0))) / (ch.guess().e() - mean)] + a[2:]
        sent = [(ch.clear if clear else ch.padded)(None if a is None else a[k]) for k in range(1, degree + 1)]
        r = ch.challenge(rule)
        for k, x in enumerate(sent):
            base = base + x * (r ** (k + 1) - mean)
        return r, base

    def close(ch):
        s, d = ch.s, ch.stream("eta binds")
        top = s.messages + 4 * s.products
        last, eta, start = Lin(0, {top: E(-1)}), d.es(s.products), len(ch.conditions)
        opened = [None if ch.pads is None or ch.given is not None else eta[i] * ch.pads[s.messages + 4 * i] - ch.pads[s.messages + 4 * i + 3] for i in range(s.products)]
        if ch.site in ("o tied", "sigma binds"):
            y, pads = ch.pads[s.messages + 1], ch.pads
            miss = sum((eta[i] * pads[s.messages + 4 * i + 2] - opened[i] * pads[s.messages + 4 * i + 1] for i in range(s.products)), -pads[top])
            if ch.site == "sigma binds":
                sigma = ch.guess().e()
                miss, y = sum((sigma**i * ch.value(c) for i, c in enumerate(ch.conditions)), E(0)), sigma**start + sigma ** (start + s.products) * y
            opened[0] = opened[0] + miss / y
        for i in range(s.products):
            at, o = s.messages + 4 * i, ch.clear(opened[i])
            if ch.pads is not None and ch.given is not None:
                ch.pads[at + 3] = eta[i] * ch.pads[at] - o
                ch.pads[top] = (ch.pads[top] if i else 0) + ch.pads[at + 3] * ch.pads[at + 1]
            ch.zero("o tied", Lin(-o, {at: eta[i], at + 3: E(-1)}))
            last.terms.update({at + 2: eta[i], at + 1: -o})
            ch.seen.setdefault("o", []).append((eta[i], o))
        ch.zero("sacrifice", last)
        sigma, joint, power = ch.challenge("sigma binds"), {}, E(1)
        value = E(0)
        for c in ch.conditions:
            value = value - power * c.const
            for i, x in c.terms.items():
                joint[i] = joint.get(i, 0) + power * x
            power = power * sigma
        ch.seen["sigma"] = sigma
        return arr([joint.get(i, 0) for i in range(s.pads)]), value


def sweep(tables, f, degree):
    """The coefficients of the round on the top bit, for the sum of f over the tables."""
    h, t = len(tables[0]) // 2, np.arange(degree + 1)[:, None, None]
    out = f([(x[:h] + t * ((x[h:] - x[:h]) % p)) % p for x in tables])
    return coefficients([total(x) for x in out])


def fractions(ch, leaves):
    """Step 2. It gives a point and the values of p and q of the leaves there."""
    layers = [leaves]
    while leaves and len(layers[-1][0]) > 2:
        a, b = layers[-1]
        h = len(a) // 2
        layers.append(((mul(a[:h], b[h:]) + mul(a[h:], b[:h])) % p, mul(b[:h], b[h:])))
    point, x, y = [], Lin(), Lin()
    for k in range(TB + 1):
        lam = ch.challenge() if k else E(0)
        claim, new, t = x.plus(lam, y), [None] * (k + 1), None
        if leaves:
            (a, b), h = layers.pop(), 1 << k
            t = [(a[:h] + mul(b[:h], lam)) % p, a[h:], b[:h], b[h:]]
        for i in reversed(range(k)):
            e = eq_table(point[:i])
            new[i], claim = ch.round("layer rounds bind", claim, point[i], 2, t and sweep(t, lambda u: mul(mul(u[0], u[3]) + mul(u[1], u[2]), e), 2))
            t = t and [fold(u, new[i]) for u in t]
        rule, v = "layer condition" if k else "root numerator", t and [E(u[0]) for u in t]
        if ch.site and ch.site != rule:
            gap, r = ch.value(claim) - v[0] * v[3] - v[1] * v[2], ch.guess().e() if ch.site == "layer values bind" else E(1)
            d = gap * r / (r * v[3] - (1 - r) * v[2])
            v[0], v[1] = v[0] + d, v[1] - d * (1 - r) / r
        sent = [ch.padded(v and v[j]) for j in range(4)]
        ch.zero(rule, claim - ch.product(sent[0], sent[3]) - ch.product(sent[1], sent[2]))
        new[k] = ch.challenge("layer values bind")
        x, y, point = sent[0].plus(-lam, sent[2]).toward(sent[1], new[k]), sent[2].toward(sent[3], new[k]), new
    return point, x, y


def places(ch, rule, prover, depth, count, work, want=None, budget=0):
    """The work and the positions. A cheater searches for positions in the set that it wants."""
    ctx, (counter, stride) = ch.step(rule), (0, 1) if ch.net.has("least counter") else (getattr(ch, "low", 0), 16)
    draw = lambda state: sorted({d.bits(depth) for d in [Draw(ch.o.raw(("challenge", state)))] for _ in range(count)})
    worked = lambda c, ask: ask("work", ctx, c, size=48)[0] % (1 << work) == 0
    start = ch.o.ground
    while prover:
        c = counter.to_bytes(4, "little")
        if not ch.net.has("work") or worked(c, ch.o.peek):
            if want is None or want[draw(ch.o.peek("transcript", ctx, c))].all() or ch.o.ground - start > budget:
                break
        counter += stride
    c = ch.raw(4, counter.to_bytes(4, "little"))
    ch.seen.setdefault("counters", []).append(int.from_bytes(c, "little"))
    ch.test("work", worked(c, ch.o))
    ch.o("challenge", ch.step(rule, c))
    return draw(ch.state)


def foresee(ch, rule, steps, depth, count, work):
    """The positions that come if no byte enters."""
    twin = Channel(ch.net, ch.ahead(steps), ch.s)
    twin.step = lambda rule=None, only=b"": Channel.step(twin) if not only else setattr(twin, "state", ch.o("transcript", twin.state, only)) or twin.state
    return places(twin, rule, True, depth, count, work)


def vanish(xs, size):
    z = np.array([1], object)
    for x in xs:
        z = (np.append(0, z) - int(x) * np.append(z, 0)) % p
    return np.pad(z.astype(np.int64), (0, size - len(z)))


def opening(ch, ctx, root, depth, at, width, tree=None, leaves=None):
    """Step 8 for one tree: the leaves at these places, tested against the root."""
    got = [ch.base(width, None if tree is None else np.frombuffer((leaves or tree.leaves)[x], "<u4")) for x in at]
    path = iter(tree.path(at)) if tree else None
    top = climb(ch.o, ctx, depth, at, [ch.o("leaf", ctx, raw, size=48) for _, raw in got], lambda: ch.raw(48, path and next(path)))
    ch.test("paths", top == root or not at)
    return np.array([v for v, _ in got], np.int64).reshape(len(at), width)


def levels(ch, h, pairs, claim, first, ahead):
    """Step 7. first(h) opens trees 1 and 2, and ahead() foresees their points."""
    weights, bits, before, names = [[E(1), pairs]], LEN, None, ("first", "second", "last")
    table = lambda: sum(tensor(w[1], w[0]) for w in weights) % p
    for at in range(len(LEVELS) + 1):
        rule, old = names[at] + " positions bind", h
        if h is not None and ch.site in (rule, names[at] + " values", names[at] + " paths"):
            xs = [] if ch.site != rule else ahead() if at == 0 else points(*before[0])[foresee(ch, rule, 2 if at < 2 else 0, sum(before[0]), *LEVELS[at - 1][2:])]
            z = vanish(xs, len(h))
            h = (h + z[:, None] * ((claim - dot(h, table())) / fdot(table(), z)).v % p) % p
        if at < len(LEVELS):
            cut, rate = LEVELS[at][:2]
            ctx, tree = ch.step(rule), None
            if h is not None:
                words = encode(bits - cut, rate, [c for part in h.reshape(1 << cut, -1, 4) for c in part.T])
                tree = Tree(ch.o, ctx, [pack(r) for r in words])
            root, z = ch.raw(48, tree and tree.root), ch.challenge(rule)
            value = ch.clear(None if h is None else dot(h, powers(z, len(h))))
        else:
            last = ch.vector(1 << bits, h)
        if before:
            shape, c, r, folds, t = before
            spots, leaves = places(ch, rule, h is not None, sum(shape), *LEVELS[at - 1][2:]), None
            xs = points(*shape)[spots]
            if ch.site == names[at] + " paths":
                leaves = {x: np.frombuffer(t.leaves[x], "<u4").astype(np.int64).reshape(-1, 4) for x in spots}
                for x, a, b in zip(spots, horner(h, xs), horner(old, xs)):
                    leaves[x][0] = (E(leaves[x][0]) + (E(a) - E(b)) / E(folds[0])).v
                leaves = {x: pack(v) for x, v in leaves.items()}
            got = opening(ch, c, r, sum(shape), spots, 4 * len(folds), t, leaves)
            ch.seen["level", at] = (xs, got)
            tests = (xs, mul(got.reshape(len(xs), -1, 4), folds).sum(1) % p)
        else:
            tests = first(h)
        if at == len(LEVELS):
            ch.test("last values", (horner(last, tests[0]) == tests[1]).all())
            ch.test("last claim", dot(last, table()) == claim)
            return
        xi = ch.challenge("xi binds")
        new = [(xi if ch.net.has("value of a level at z") else E(0), z, value)]
        new += [(xi ** (i + 2) if ch.net.has(names[at] + " values") else E(0), int(x), E(v)) for i, (x, v) in enumerate(zip(*tests))]
        for k, x, v in new:
            claim = claim + k * v
            weights.append([k, power_pairs(x, bits)])
        r = [None] * cut
        for i in reversed(range(cut)):
            a = None if h is None else sweep([h, table()], lambda u: mul(u[0], u[1]), 2)
            r[i], claim = ch.round("level rounds bind", claim * HALF, HALF, 2, a, clear=True)
            bits, h = bits - 1, None if h is None else fold(h, r[i])
            for w in weights:
                a, b = w[1][-1]
                w[0], w[1] = w[0] * (a + r[i] * (b - a)), w[1][:-1]
        before = ((bits, rate), ctx, root, eq_table(r), tree)
