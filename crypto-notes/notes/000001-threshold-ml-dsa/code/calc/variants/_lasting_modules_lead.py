"""The coordinator of the toy for proofs/glaze-lasting-setup-modules.md."""
import itertools

from _lasting_modules_party import *

FIVE, NEXT, FOUR, THREE = (5, 3, (2, 4)), (5, 3, (2, 3)), (4, 4, (1, 2, 3)), (4, 3, (1, 3))


class Run:
    def __init__(r, net, shape=FIVE, form=FORM, after=None, absent=0):
        r.net, (r.n, r.t, r.bad), r.f = net, shape, form
        keys = {(i, j): net.rng.bytes(32) for i in range(r.n) for j in range(i + 1, r.n)}
        r.ps = [Member(net, i, r.n, r.t, {j: keys[min(i, j), max(i, j)] for j in range(r.n) if j != i}, i in r.bad, absent) for i in range(r.n)]
        for p, x in zip(r.ps, after.ps if after else ()):
            p.keys, p.host = x.keys, x.host
        r.good, r.c, r.early, r.lenient, r.omit, r.late = [i for i in range(r.n) if i not in r.bad], r.ps[(*r.bad, 0)[0]], {}, (), (), {}

    def retag(r, i, j, m, dg): return (m, H("tag", r.ps[i].keys[j], i, j, dg, (m,)))
    def opens(r, which): return r.early.get(which) or [p.open(which=which) for p in r.ps]
    def peek(r, which):
        """The honest pieces of a toss, asked for ahead of their turn. Corrupt parties tag later."""
        x = [p.open(which=which) for p in r.ps]
        return x if all(x) else None

    def go(r, stop=None, **lie):
        """One session. lie names moments and functions on the run that the adversary calls there. A function that returns False ends the session."""
        ps, n, act = r.ps, r.n, lambda name: lie.get(name, lambda r: None)(r) is not False and name != stop
        every = lambda xs: all(x is not None for i, x in enumerate(xs) if i not in r.lenient)
        to = lambda boxes, i: {j: boxes[j][i] for j in range(n) if j != i}
        back = lambda xs, p: {j: xs[j] for j in p.before() if j not in r.omit}
        r.nonces = [p.start(form=r.f) for p in ps]
        if not (act("nonces") and every(r.nonces) and every([p.named(nonces=r.nonces) for p in ps])):
            return False
        r.up = [p.upload(**lie.get("matrix", {})) for p in ps]
        r.sums, r.lists, r.dg0 = sum(m["sum"] for m in r.up), [m["list"] for m in r.up], r.c.dg
        weigh = Member.weigh(r.c.m)
        r.shared = [add(*[weigh(j, m["points"][i]) for j, m in enumerate(r.up) if i in m["points"]]) if r.c.drawn else np.zeros(0, np.int64) for i in range(n)]
        if not (act("upload") and every([p.listed(sums=r.sums, lists=r.lists, shared=r.shared[p.i]) for p in ps]) and act("listed")
                and every([p.handed(box=to([m["hand"] for m in r.up], p.i)) for p in ps])):
            return False
        r.t1 = r.opens(0)
        r.pr = [p.project(opened=r.t1) for p in ps] if every(r.t1) else [None]
        if not every(r.pr):
            return False
        r.z, r.dg1 = sum(m["sum"] for m in r.pr), r.c.dg
        if not (act("project") and every([p.summed(z=r.z, **r.late) for p in ps]) and act("summed") and every([p.shown(box=to([m["hand"] for m in r.pr], p.i)) for p in ps])):
            return False
        r.t2 = r.opens(1)
        r.claims = [p.claim(opened=r.t2) for p in ps] if every(r.t2) else [None]
        if not (every(r.claims) and act("claims") and every([p.claimed(claims=r.claims) for p in ps])):
            return False
        r.t3 = r.opens(2)
        r.ans = [p.answer(opened=r.t3) for p in ps] if every(r.t3) else [None]
        if not (every(r.ans) and act("answers") and every([p.answered(answers=back(r.ans, p)) for p in ps])):
            return False
        r.t4 = r.opens(3)
        if not (every(r.t4) and act("toss 4")):
            return False
        r.leaves = [p.reveal(opened=r.t4) for p in ps]
        if not (every(r.leaves) and act("leaves")):
            return False
        r.passes = [p.revealed(leaves=back(r.leaves, p)) for p in ps]
        if not (act("pass") and every(r.passes)):
            return False
        r.prod = [p.products(tags={j: r.passes[j][p.i] for j in p.others if r.passes[j]}, **lie.get("dealers", {})) if r.passes[p.i] else None for p in ps]
        if None in r.prod:
            return act("products") and False
        r.o = sum(m["sum"] for m in r.prod)
        zero = np.zeros(NV, np.int64)
        r.dealt = [add(*[m["move"] for m in r.prod]) if r.c.drawn else add(zero, *[m["points"][i] for m in r.prod if i in m["points"]]) for i in range(n)]
        if not act("products"):
            return False
        r.rows = [None] * n
        for p in sorted(ps, key=lambda p: p.corrupt):
            r.rows[p.i] = p.commit(sum=r.o, box=to([m["hand"] for m in r.prod], p.i), dealt=r.dealt[p.i])
            if p.i == r.good[-1] and not act("honest rows"):
                return False
        if not (every(r.rows) and act("rows") and every([p.hold(box=to(r.rows, p.i)) for p in ps]) and act("held")):
            return False
        r.ta = r.opens(4)
        r.ties = [p.tie(opened=r.ta) for p in ps] if every(r.ta) else [None]
        if not every(r.ties):
            return False
        r.tied, r.ans2 = [m["list"] for m in r.ties], [m["answer"] for m in r.ties]
        if not (act("tie") and every([p.tied(lists=r.tied, hashes=to([m["hashes"] for m in r.ties], p.i), answers=back(r.ans2, p)) for p in ps])):
            return False
        r.tb = r.opens(5)
        r.leaves2 = [p.reveal2(opened=r.tb) for p in ps] if every(r.tb) else [None]
        if not every(r.leaves2):
            return False
        r.last = [p.revealed2(leaves=back(r.leaves2, p)) for p in ps]
        if not (every(r.last) and act("last")):
            return False
        done = [ps[i].store(tags={j: r.last[j][i] for j in ps[i].others if r.last[j]}) for i in r.good if r.last[i]]
        return any(done) if r.lenient else all(done)

    def key(r): return add(*[red(p.s) for p in r.ps])
    def tied_true(r): return all((add(*[mul(weight(j, s), r.ps[j].held) for j in s]) == r.key()).all() for s in itertools.combinations(range(r.n), r.t))

    def square_true(r):
        k = r.key()
        tr = np.concatenate([ringmul(k[a * DEG:(a + 1) * DEG], k[b * DEG:(b + 1) * DEG]) for a, b in PAIRS])
        return all((add(*[mul(weight(j, s), r.ps[j].share[NSK:]) for j in s]) == tr).all() for s in itertools.combinations(range(r.n), r.t))

    def fits(r): return all(((g.K[h.i] + np.outer(g.D, h.hx[g.i][:DEG]) - h.zz[g.i]) % PR == 0).all() for g in r.ps for h in r.ps if g is not h)
