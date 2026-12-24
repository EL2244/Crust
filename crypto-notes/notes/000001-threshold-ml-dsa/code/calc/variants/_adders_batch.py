"""Parts of helped_adders_inputs.py: dealing, adders and the first half of a batch."""
from _adders_rows import *

NR, LT, RA, ELL, CAP = 2, 20, 5, 290, 6      # rows of the link, bits of a trace claim, weights of (a) on bits, the exponent's field, the cap on attempts


def forms(p, rule):
    """A rule on how a value is formed, which corrupt parties follow too."""
    p.net.met.add(rule)
    return rule not in p.net.drop


def xor_all(xs): return functools.reduce(xor, xs, bytes(32))
def draw(kind, n, *a): return vals(n, *a) if kind == "q" else IN[raw(n, *a) & 7] if kind == "w" else ZERO[raw(n, *a) & 15] if kind == "z" else els(n, *a)
def plus(kind, a, b, sign=1): return (a + sign * b) % Q if kind == "q" else a ^ b


class Dealer(Party):
    """Dealings on streams under the keys s.keys and the name s.rid. A party stops at its first refusal and takes its steps once, in order."""
    at, lie, rules = 0, {}, ("stream name", "stream use", "told pad")

    def need(s, **tests):
        try:
            Party.need(s, **tests)
        except Refused:
            s.at = -1
            raise

    def form(s, ok):
        if not ok:
            s.at = -1
            raise Refused("form")

    def turn(s, k):
        s.form(s.at == k)
        s.at = k + 1

    def follow(s, i, n): return tuple((i + t) % s.M for t in range(1, n + 1))
    def st(s, j, kind, n, name, use, a, b): return draw("q" if kind == "q" else "e", n, s.keys[j], s.rid if s.rules[0] == "run name" or forms(s, s.rules[0]) else 0, name if forms(s, s.rules[1]) else 0, use, a, b)
    def many(s, kind, name): return s.h + (kind in "qe" and name not in s.given)

    def deal(s, blocks):
        out = {j: [] for j in s.peers}
        for name, (kind, n) in blocks(s.me).items():
            fo = s.follow(s.me, s.many(kind, name))
            xs, P = at(fo), [s.st(j, kind, n, name, "point", s.me, j) for j in fo]
            if len(fo) == s.h:
                v = s.given[name] if name in s.given else draw(kind, n, s.keys[s.me], s.rid if forms(s, "draw name") else 0, name)
                xs, P = xs + (0,), P + [s.lie["value"](name, s.shape(name, v)) if "value" in s.lie else s.shape(name, v)]
            ev = lambda z: mix(lag(xs, z), P) if kind == "q" else mixe(lage(xs, z), P)
            s.own[name], s.pt[name, s.me] = ev(0), ev(s.me + 1)
            for j in set(s.peers) - set(fo):
                out[j].append(plus(kind, ev(j + 1), s.st(j, kind, n, name, "pad", s.me, j) * forms(s, s.rules[2])))
        return s.lie["told"](out) if "told" in s.lie else out

    def shape(s, name, v): return v

    def take(s, blocks, part):
        s.form(sorted(part) == s.peers)
        for i in s.peers:
            todo = [(name, kind, n) for name, (kind, n) in blocks(i).items()]
            told = [x for x in todo if s.me not in s.follow(i, s.many(x[1], x[0]))]
            s.form(len(part[i]) == len(told) and all(sized(p, n, Q if kind == "q" else 32) for p, (_, kind, n) in zip(part[i], told)))
            got = {x[0]: p for x, p in zip(told, part[i])}
            for name, kind, n in todo:
                s.pt[name, i] = plus(kind, got[name], s.st(i, kind, n, name, "pad", i, s.me) * forms(s, s.rules[2]), -1) if name in got else s.st(i, kind, n, name, "point", i, s.me)

    def extract(s, name, kind):
        X = [s.pt[name, i] for i in range(s.M)]
        if kind == "q":
            return np.concatenate([mix([pow(i + 1, o, Q) for i in range(s.M)], X) for o in range(s.M - s.h)])
        if kind == "e":
            return np.concatenate([mixe([E.power(i + 1, o) for i in range(s.M)], X) for o in range(s.M - s.h)])
        return np.concatenate([xsum(np.stack([X[i][c::5] for i in range(s.M) for c in range(5) if E.mul(E.power(i + 1, o), 1 << c) >> r & 1] + [0 * X[0][::5]])) for o in range(s.M - s.h) for r in range(5)])

    def mac(s, a, b, *x): return H("mac", s.keys[a + b - s.me], a, b, x)
    def macs(s, stage): return {j: s.mac(s.me, j, s.rid, stage, s.dg) for j in s.peers}
    def hear(s, macs, stage): s.need(**{"echo_" + stage: lambda: all(macs.get(j) == s.mac(j, s.me, s.rid, stage, s.dg) for j in s.peers)})
    def absorb(s, x): s.dg = H("common", s.dg, x)

    def lists(s, lists, kinds, tag):
        """Lists of points: M of them, the own one as sent, and the fit. It gives the values."""
        s.form(len(lists) == s.M and all(len(x) == len(kinds) and all(sized(y, z.shape, Q if k == "q" else 32) for y, z, k in zip(x, s.mine, kinds)) for x in lists))
        js = tuple(range(s.M))
        s.need(**{tag + "_own": all((y == z).all() for y, z in zip(lists[s.me], s.mine)), tag + "_fit": lambda: all(fits([x[i] for x in lists], js, s.h, k) for i, k in enumerate(kinds))})
        s.absorb(lists if tag != "form" or forms(s, "form lists enter") else 0)
        return [value([x[i] for x in lists[:s.h + 1]], js[:s.h + 1], k) for i, k in enumerate(kinds)]


class Plan:
    """The layout of a batch, from the row and the task. order and dithers are lists of helpers for the columns and for the dithers, if a task may name them."""

    def __init__(p, w, M, h, n, signers, donors, order=None, dithers=None):
        p.w, p.n, p.signers, p.new = w, n, list(signers), [a for a in range(n) if a not in donors]
        C, p.nd = w.E.shape[1], len(dithers) if dithers else w.n1
        g = lambda a, b, c: np.add.outer(np.add.outer(a, b), c) % M
        z = lambda x: np.zeros(x, np.int64)
        p.col = [g(np.arange(C), np.array(A, np.int64), np.arange(W)) if not order else g(np.array(order), z(len(A)), z(W)) for A, W in zip((p.new, range(n)), w.cols)]
        p.dit = [np.stack([g(np.arange(w.k) + i + 2 * s, np.arange(n), np.arange(W)) if not dithers else g(z(w.k) + dithers[i], z(n), z(W)) for i in range(p.nd)]) for s, W in enumerate(w.cols)]
        p.b, p.top, p.wt = (w.b, w.b2), (3, 4), (w.wt, w.wt2)
        p.low = [-(-3 * (23 - b) // 5) for b in p.b]
        adds = len(w.steps) + sum(len(o) - 1 for o in w.outs)
        p.ands = adds * (w.b + 2) * p.col[0][0].size + (adds + w.k) * (w.b2 + 3) * p.col[1][0].size + 2 * p.dit[0].size + 3 * p.dit[1].size
        p.sums = len(p.new) * w.ring.ny + n * w.ring.nw
        p.tags, p.out = n * len(p.signers), M - h

    def spare(p, i): return -(-3 * sum((c == i).sum() for c in p.col) // 512) + (40 if p.w.ring.n == 256 else 3)

    def first(p, i):
        o = {}
        for s in (0, 1):
            c, d = int((p.col[s] == i).sum()), int((p.dit[s] == i).sum())
            o |= {"top%d" % s: ("w", c * p.b[s]), "low%d" % s: ("e", c * p.low[s]), "a%d" % s: ("w", c * p.top[s]), "carry%d" % s: ("e", c), "u%d" % s: ("w", d * p.top[s]), "m%d" % s: ("e", -(-3 * d * len(p.wt[s]) // 5))}
        return o | {"sptop": ("w", p.spare(i) * max(p.b)), "splow": ("e", p.spare(i) * max(p.low)), "nu": ("q", NR), "nub": ("e", -(-23 * NR // 5)),
                    "xw": ("w", 5 * -(-(p.ands + D2 * p.tags) // (5 * p.out))), "xq": ("q", -(-(p.sums + p.tags) // p.out)), "xe": ("e", -(-D2 * p.tags // p.out))}

    def second(p, i): return {"kb": ("e", -(-43 * NR // 5)), "bq": ("q", 1), "be": ("e", RA), "z": ("z", LT), "cq": ("q", 2)}


def add(x, y, carry):
    """A ripple adder on wires, lowest place first, with one AND for each carry."""
    out, c = [], np.zeros_like(x[0]) + carry
    for i in range(len(x)):
        out.append(x[i] ^ y[i] ^ c)
        if i + 1 < len(x):
            c = c ^ (yield [("and", x[i] ^ c, y[i] ^ c)])[0]
    return np.stack(out)


def both(*gs):
    """Runs programs side by side."""
    out, live = [None] * len(gs), {}
    for i, g in enumerate(gs):
        try:
            live[i] = next(g)
        except StopIteration as e:
            out[i] = e.value
    while live:
        got = yield [op for ops in live.values() for op in ops]
        for i in list(live):
            mine, got = got[:len(live[i])], got[len(live[i]):]
            try:
                live[i] = gs[i].send(mine)
            except StopIteration as e:
                out[i] = e.value
                del live[i]
    return out


def chain(w, X, shared, own):
    """The chain of additions on the words X of the columns. It gives one word for each row."""
    term = lambda c, v: np.concatenate([0 * v[:abs(c) - 1], v ^ np.uint8(c < 0)])[:len(v)]
    val, todo = {("d", j): x for j, x in enumerate(X)}, list(w.steps)
    while todo:
        now = [t for t in todo if all(u in val for _, u in t[1])]
        todo = [t for t in todo if t not in now]
        val.update(zip([t[0] for t in now], (yield from both(*[add(term(a, val[u]), term(b, val[v]), np.uint8(name in shared)) for name, ((a, u), (b, v)) in now]))))

    def line(r, o):
        acc = term(o[0][0], val[o[0][1]])
        for i, (c, t) in enumerate(o[1:]):
            acc = yield from add(acc, term(c, val[t]), np.uint8(i < own[r]))
        return acc
    return np.stack((yield from both(*[line(r, o) for r, o in enumerate(w.outs)])), 1)


def once(*ops): return (yield list(ops))
def gamma(f): return f - (f >> 10)
