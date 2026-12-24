"""Test of the masks of the stateless signer, on two worlds (proofs/stateless.md, end of section 6).

Run:  python3 stateless_two_worlds.py   (about ten minutes on four cores)

The parties of stateless_gyre_inputs.py, with all their tests, run a small circuit: four bits from squares, three masked products (the two factors of a residuosity test and a product of two bits), check A,
the unmasked test and check B. As in the proof, the stream of the one seed that the cheaters lack is a table of free values. SHAKE256 stands for all hashes, and identity signatures are ideal.
A lying coordinator and f cheaters rewind the parties and ask on true and false views. A second world flips the first bit. The opened squares and the opened test leave it at most 16 sets of inputs, and all are tried.
First worlds come from the first seeds on which the test keeps the slot. Where it finds the number too large it shows the bit, and the circuit drops the slot.
The solver takes the honest messages in stages, each affine in the values that are still free (tested at a random point), and carries the whole space of solutions on. So a stage with no solution rules the world out.
A solution counts only if a new run of the same adversary, with all hashes formed anew, gets the same answers, refusals, tags and cookies included.
"""
import sys
from collections import Counter
from itertools import count, islice, product
from multiprocessing import Pool

import _stateless_gyre_circuit as circuit
import _stateless_gyre_lead as lead
import _stateless_gyre_party as party
import _stateless_gyre_run as run
from _stateless_gyre_run import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


# ---- the small circuit, in place of Gyre's
def factors(b): return 296 + 8 + b[0] + b[1], 941781 + 8 + b[0] + b[1] + 13 - b[2] - b[3]      # Gyre's test on 23 bits, with eight further top bits at 1 and eleven low bits at 0
def small_shape(p, L): return {1: (0, 4, 0), 2: (3, 0, 0), 5: (0, 1, 0)}[L]


def small_gates(p, s, L):
    a = s["a"]
    X, Y = (a[:4], a[:4]) if L == 1 else ([a[4], a[4], s["b"][0]], [*factors(s["b"]), s["b"][2]]) if L == 2 else (s[2][:1], s[2][1:2])
    return np.array(X)[:, None] % Q, np.array(Y)[:, None] % Q, zeros(0)


def small_after(p, s, L, mask, o):
    s[L] = (mask + o[:len(mask)]) % Q
    if L == 1:
        r = roots()[o % Q].astype(np.int64)
        s["void"] = bool((r <= 0).any())
        s["b"] = None if s["void"] else (1 + s["a"][:4] * inv(r)) % Q * HALF % Q
    s["void"] |= L == 5      # the circuit ends here, so check B follows, and a pass shows as a cookie


class Member(Holder):
    def round(s, c, st): s.now = st["plan"][0]; return super().round(c, st)
    def rand(s, c, n, kind, *label, van=None):      # two more rules that a control drops, so that the round stands in place of the view
        return super().rand(c, n, kind, *((s.form("view of " + kind, label[0], s.now), *label[1:]) if kind in ("mask", "zero") else label), van=van)


class Hidden(dict):
    """The stream of the hidden seed, by label."""
    key, read, plain = None, set(), {}

    def vals(t, key, n, *label):
        name = repr(label)
        if key != t.key:
            return t.plain.get((key, n, name)) if (key, n, name) in t.plain else t.plain.setdefault((key, n, name), circuit.vals(key, n, *label))
        t.read.add(name)
        return t[name] if name in t else t.setdefault(name, circuit.vals(key, n, *label).copy())


T = Hidden()
party.PLAN, party.shape, party.gates, party.after, party.vals = [("round", 1), ("round", 2), ("check", "A"), ("round", 5), ("check", "B"), ("end",)], small_shape, small_gates, small_after, T.vals
run.shape, lead.Holder = small_shape, Member
circuit.kmat = (lambda f, g: lambda r: g(tuple(r.tolist())))(circuit.kmat, functools.lru_cache(4096)(circuit.kmat))      # the same matrices, kept between calls


def world(N, f, e, seed, drop):
    n, p = World(seed, drop), Size(False, 1)
    p.inputs, p.short_m, p.short_v, p.e = 5, False, False, e
    n.size = lambda k: p
    n.born(N, f)
    T.key, n.log = n.key["seeds"][n.C], []
    return n


# ---- the adversary
class Logged(Run):
    def ask(r, j, *do, **kw):
        o = super().ask(j, *do, **kw)
        r.n.log += [(j, do, r.back[j], o)] * (j in r.n.good)
        return o

    def on(r, *steps):
        """Rewinds the parties, takes steps, and then asks for the answer that needs the last check."""
        [x.restart() for x in r.n.P.values()]
        all(getattr(r, name)(**kw) for name, kw in steps)
        return r.end() if r.state()["plan"][0] == ("end",) else r.round()


def moves(n):
    t = Logged(n)
    t.to(2)
    c, h, j = n.C[0], n.good[-1], n.good[0]
    W0, W1 = t.calm(), t.calm(n.all[-2 * n.f - 1:])      # a window of its own for each product; one window of 2f + 1 parties
    A = lambda W, proofs=None: ("check", dict(W=W, proofs=proofs))
    last = lambda x: (x[0], np.concatenate([x[1][:-2], (x[1][-2:] + 1) % Q]))      # a proof with other values in its last round
    for step in (A(W0), A(W1), A(W1, lambda W: {c: t.own(W, last(t.own(W, None)["proof"]))}),
                 A(W1, lambda W: {c: (lambda x: dict(x, tags={i: v for i, v in x["tags"].items() if i != j}))(t.own(W, None))}),      # no tag for j
                 A(W1, lambda W: {h: (lambda x: dict(x, proof=last(x["proof"])))(t.ask(h, "prove", W, False))})):      # another proof under an honest name
        t.fork(2).on(step)
    for lie in (0, 1):      # check B on the true and on a false value of the test
        t.fork(2).on(A(W0), ("round", dict(values=lambda o: (o + lie) % Q)), ("check", {}))
    for times in ([4, 1, 1, 1], [1, 1, 4, 1]):      # a false square that is a square, for the first bit and for the third
        t.fork(0).on(("round", dict(values=lambda o: o * times % Q)), ("round", {}), A(W1))
    u = t.fork(1)
    u.round(lambda o: (o + [7, 0, 9]) % Q)      # false products, with true proofs and with a sum that fits the replies
    for step in (A(W0), A(W1, lambda W: {c: u.own(W, dict(nu=u.gap(W)))})):
        u.fork(2).on(step)
    return t


# ---- the solver
def stages(n):
    """The values in the honest answers, as functions of the table, in an order in which each stage is affine: points by rounds, the first two ends of each proof, its sum and its rounds, and the third end."""
    twin, out, kept, weights = {j: copy.copy(n.P[j]) for j in n.good}, {}, {}, {}

    def state(j, view, rounds, W):
        if (j, view) not in kept:
            x, was = twin[j], T.read
            x.corrupt, T.read = True, set()      # it forms values and makes no test
            x.restart()
            c = x.setting(n.key["kd"], b"", M, {})
            kept[j, view], T.read = (c, x.replay(c, 0, None, rounds, None), T.read), was
        c, st, read = kept[j, view]
        T.read |= read
        if W is not None and (view, id(W)) not in weights:
            weights[view, id(W)] = twin[j].lists(c, st, W)      # they read the replies and the list alone
        return (c, dict(st, memo={})) + (() if W is None else (W, weights[view, id(W)]))

    for j, do, rounds, o in n.log:
        view = (len(rounds), G([b["o"] for b in rounds if "o" in b]))
        at_ = lambda W=None, j=j, view=view, rounds=rounds: state(j, view, rounds, W)
        put = lambda key, who, fn, y: out.setdefault(key, {}).setdefault(who, (fn, y))
        if o and "points" in o:
            put((0, view[0], view), j, lambda j=j, s=at_: twin[j].points(*s()), o["points"])
        if o and "proof" in o:
            for k in range(-1, len(o["proof"][1]) // 2):
                cut = lambda x, k=k: x[0] if k < 0 else x[1][2 * k:2 * k + 2]
                put((2, k, view, G(do[1]), j), j, lambda j=j, s=at_, W=do[1], cut=cut: cut(twin[j].prove(*s(W))), cut(o["proof"]))
        if o and "ends" in o:
            for x, y in zip(do[2], o["ends"]):
                for part, cut in ((1, slice(2)), (3, slice(2, 3))):
                    put((part, 0, view, G(do[1]), x[0]), (j, G(x)), lambda j=j, s=at_, W=do[1], x=x, cut=cut: twin[j].ends(*s(W), [x])[0][cut], y[cut])
    return [(k[0], list(out[k].values())) for k in sorted(out, key=lambda k: (k[:2], -len(out[k]), k))], kept


def linear(J, y):
    """A solution of J x = y modulo q and a basis of the kernel, or None."""
    A, piv = np.concatenate([J, y[:, None]], 1) % Q, []
    for c in range(J.shape[1]):
        hit = np.flatnonzero(A[len(piv):, c]) + len(piv)
        if len(hit):
            r = len(piv)
            A[[r, hit[0]]] = A[[hit[0], r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, Q) % Q
            A = (A - np.where(np.arange(len(A)) == r, 0, A[:, c])[:, None] * A[r]) % Q
            piv.append(c)
    if A[len(piv):, -1].any():
        return None
    x, free = zeros(J.shape[1]), [c for c in range(J.shape[1]) if c not in piv]
    x[piv] = A[:len(piv), -1]
    K = zeros(len(free), J.shape[1])
    K[np.arange(len(free)), free] = 1
    K[:, piv] = -A[:len(piv)][:, free].T % Q
    return x, K


def solve(n, rng):
    """Moves the free values of the table until all stages meet the log. Gives None, or the kind of the stage that has no solution."""
    todo, kept = stages(n)
    ways = [{(name, i): 1} for name, v in T.items() if "input" not in name[:10] for i in range(len(v))]      # a basis of the space of solutions so far

    def joined(ds, w):
        out = {}
        for d, a in zip(ds, w):
            for k, v in d.items() if a else ():
                out[k] = (out.get(k, 0) + int(a) * v) % Q
        return {k: v for k, v in out.items() if v}

    def move(d, sign=1):
        for (name, i), v in d.items():
            T[name][i] = (T[name][i] + sign * v) % Q
        if any(name[3:7] in ("mask", "zero") for name, _ in d):
            kept.clear()

    for kind, msgs in todo:
        now = lambda: np.concatenate([fn().ravel() for fn, _ in msgs])
        def moved(d): move(d); y = now(); move(d, -1); return (y - y0) % Q
        def live(ds):      # the ways that move this stage, by halves
            return [] if not ds or not moved(joined(ds, rng.integers(1, Q, len(ds)))).any() else ds if len(ds) < 5 else live(ds[:len(ds) // 2]) + live(ds[len(ds) // 2:])
        T.read = set()
        y0 = now()
        read = set(T.read)
        near = [d for d in ways if any(name in read for name, _ in d)]
        on = live(near)
        J, r, ids = np.array([moved(d) for d in on], np.int64).reshape(len(on), len(y0)).T, rng.integers(1, Q, len(near)), set(map(id, on))
        mine = np.array([a for d, a in zip(near, r) if id(d) in ids], np.int64)
        assert np.array_equal(moved(joined(near, r)), (J * mine % Q).sum(1) % Q), "a stage is not affine"
        got = linear(J, np.concatenate([y.ravel() for _, y in msgs]) - y0)
        if got is None:
            return ("points", "ends", "proofs", "ends")[kind]
        move(joined(on, got[0]))
        ways = [d for d in ways if id(d) not in ids] + [joined(on, k) for k in got[1]]


FLIPS = list(product(product((1,), (0, 1), (0, 1), (0, 1)), (1, -1)))      # the bits that change, and the sign of the scale


def trial(job):
    """A first world and one second world. Gives None if the opened test rules it out. Else whether a new run gets the same answers before the solver and after it, the stage with no solution, and the answers by kind."""
    N, f, e, seed, drop, (flip, sign) = job
    T.clear(), T.plain.clear()
    n = world(N, f, e, seed, drop)
    t, name = moves(n), next(k for k in T if "input" in k[:10])

    def inputs():      # the values at 0, from all seeds, and the bits
        a = sum(T[name] if k == T.key else circuit._vals(k, 5, name) for k in n.key["seeds"].values()) % Q
        return a, (1 + a[:4] * inv(roots()[t.o(1)].astype(np.int64))) % Q * HALF % Q

    def same():
        m = world(N, f, e, seed, drop)
        moves(m)
        return plain(m.log) == plain(n.log)

    (a, b), X = inputs(), lambda b: (lambda x, y: int(x) * int(y) % Q)(*factors(b))
    root = int(roots()[X(b) * pow(X(b ^ flip), -1, Q) % Q])      # the scale must keep the opened value of the test
    if root < 0:
        return None
    T[name] = (T[name] + a * np.append(-2 * np.array(flip), sign * root - 1)) % Q
    assert np.array_equal(inputs()[1], b ^ flip)
    before, stop = not drop and same(), solve(n, np.random.default_rng(seed))
    return before, stop is None and same(), stop, Counter("refusals" if o is None else "complaints" if "complain" in o else "points of the test" if len(rounds) == 3 else KINDS[do[0]] for _, do, rounds, o in n.log)


def kept(N, f, seed):
    T.clear(), T.plain.clear()
    t = Logged(world(N, f, 2, seed, []))
    return t.to(4) and not residue(t.o(4))[0]


KINDS = dict(points="points of rounds 1 and 2", prove="proofs", ends="ends", end="passes of check B")
ROWS = ((None, "all rules"), ("view of mask", "control, masks of products ignore the view"), ("view of zero", "control, zeros ignore the view"), ("check A", "control, the test opens with no check"),
        ("vanish", "control, ends carry no vanishing mask"), ("proof tags", "control, proofs carry no tag"))
SIZES = ((7, 2, 16, 1), (4, 1, 16, 2), (7, 2, 2, 3), (4, 1, 2, 8))      # N, f, degree of K, first worlds
if __name__ == "__main__":
    top = {b: sum(v << i for i, v in enumerate([b[2], b[3]] + [0] * 11 + [1] * 8 + [b[0], b[1]])) for b in product((0, 1), repeat=4)}
    check("the test gives a residue exactly where the 23 bits reach q, for %d of the 16 values of the four bits" % sum(v >= Q for v in top.values()), all(residue(np.prod(factors(b)) % Q) == (v >= Q) for b, v in top.items()))
    seeds = [list(islice((s for s in count(100 * i) if kept(N, f, s)), k)) for i, (N, f, e, k) in enumerate(SIZES)]
    with Pool(4) as pool:
        done = pool.imap(trial, [(N, f, e, seed, [rule] * bool(rule), x) for (N, f, e, k), some in zip(SIZES, seeds) for rule, _ in ROWS for seed in some for x in FLIPS])
        for N, f, e, k in SIZES:
            for rule, text in ROWS:
                each = [[v for v in [next(done) for _ in FLIPS] if v] for _ in range(k)]
                x = sum(each, [])
                if not rule:
                    print("N = %d, f = %d, K of degree %d. Second worlds that the opened test allows, for each first world: %s. Honest answers in a run: %s" % (N, f, e, [len(v) for v in each], ", ".join("%d %s" % (v, u) for u, v in sorted(x[0][3].items()))))
                good, why = sum(v[1] for v in x), ", ".join(sorted({v[2] for v in x} - {None}))
                check("%s: %d of %d second worlds give the same answers%s" % (text, good, len(x), " (no solution for %s)" % why if why else ""), x and (all(v[2] for v in x) if rule else good == len(x) and all(v[3] == x[0][3] for v in x)))
                if not rule:
                    check("control, the flip with no solving: %d of %d give the same answers" % (sum(v[0] for v in x), len(x)), not any(v[0] for v in x))
    sys.exit(bool(bad))
