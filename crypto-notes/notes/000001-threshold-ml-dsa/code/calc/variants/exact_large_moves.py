"""Further moves on Yedoma for large groups (proofs/exact-on-large.md, section 6), each with its control.

Run: python3 exact_large_moves.py        (three to six minutes)
Runs are those of exact_large_inputs.py: five holders take messages, at full size, on real points in two slots and four lanes, pads, levels, blinds, lists and MACs, with check
rings of 24 to 69 bits. Key generation and batches are ideal there. Digits run the circuits on bits, in the clear. Copies in a batch run among the seven holders of
large_forms_inputs.py, on real dealings, slices, covers and checks. A move reads messages, public values and the state of corrupt holders. True values serve the judges, and pick an
attempt that ends as a play needs.
"""
import copy
import sys

import _exact_gates as X
import _exact_large_inputs as base
import _forms_rules as forms
from _exact_large_inputs import *
from _large_codes import CODES, exact
from exact_large_costs import triple
from exact_seeds_gates import number, wires

done, m, LAYOUT, KIT = [], b"m", base.layout, ("x0", "y0", "level", "beta")
def say(text, good): done.append(bool(good)); print("ok  " if good else "FAIL", text, flush=True)
def at(stage, f): return lambda b: f(b) if b.stage == stage else None
def by(n): return ", ".join(sorted({r for _, _, r in n.refused})) or "no test"
def released(n, t, a): return t.z() is not None and (t.z() == n.stock(a, t.msg).z).all()


class Group(Rig):
    """kit says where the ideal batch puts a kit. None: in the slot of its attempt. zeros: in slot 0, on wires that hold zeros in slot 1.
    paired: lanes 2i and 2i + 1 of one slot share the wires of their kits. The value in this slot is the kit of the even lane, and the uniform value in the other slot stands for
    that of the odd lane. A check reads the slot of its attempt, so both read the first."""
    kit = None

    def group(n, kit=None, **c):
        n.kit = kit; base.CACHE.clear()
        def paired(dg, kind, i, fl):
            slot, lane, w = LAYOUT(dg, kind, i, fl)
            return slot, lane, {r: x[:4] + ((slot, lane // 2),) if kind == "A" and r[0] in KIT else x for r, x in w.items()}
        base.layout = paired if kit == "paired" else LAYOUT
        return super().group(**c)

    def ends(n, job, ok=True, to=None):
        for i, a in enumerate(job.r["atts"]) if n.kit == "zeros" and job.ok else ():
            for (u, R), v in n.true[job.dg, "A", i].kit.items() if any(a) else ():
                if u in KIT: job.wires[LAYOUT(job.dg, "A", i, dict.fromkeys(PROGRAM, True))[2][u, R]] = RING[R].deal(n.rng, [v, 0 * v], n.c["M"], n.c["f"], u != "level")
        return super().ends(job, ok, to)


# ---- 1. the order of the ends in a list
def mirrored(*drop):
    """A false V. Holder 5, outside the last panel, lists first, which beside the point of the cheater gives the last mask. Each other holder gets the reply that fits its own point,
    a list that is constant at this point, and its own MACs as the sum."""
    n = Group(0, drop).group(omega=38); a, g, _ = n.pool(m, "hints"); rest = (2, 3, 4)
    t = Talk(n, [a], [g], m).until("blind 2", at("low", lambda b: b.vals.update({("low", 0): 0 * b.now["low", 0] + G2}))); wait = dict(t.sent); early = dict(t.step(to=(1, 5)).sent)
    point = lambda x: F.sum(np.stack([F.sc(w, early[l]["points"][0]) for l, w in zip((1, 5), F.lag((1, 5), x))]))
    t.sent, t.stage = wait, "blind 2"; t.step(lambda b: b.each.update({j: {("blind", 0, 2, "F"): -point(j) % Q} for j in rest}), to=rest)
    t.step(lambda b: b.each.update({v: dict(points={l: [point(v)] for l in (1, 2)}, sum=B.sum(np.stack(list(t.sent[v]["macs"].values())))) for v in rest}), to=rest)
    s, key = n.stock(a, m), n.key(); V = (((Q - 1) // 2 - 16 * n.true[a].w.ravel() - s.w1) * pow(16, -1, Q) + times(s.c, key.s2, Q).ravel() + n.true[g].m) % Q
    right = int((t.z() == s.z).sum()) if t.z() is not None else None
    return Box(false=int((t.told["low", 0] != V).sum()), passed=sum(x["stage"] == "end" for x in t.sent.values()), right=right, why=s.why, by=by(n))


# ---- 2 and 3. digits
def folds(code, V, twice, lines):
    """The folds of these lines, from the circuit on bits."""
    n = V.shape[1]; c = X.Circuit(n); L = X.lines(c, code, [wires(x, 10) for x in V], 1023, [[] for _ in range(code["k"])])
    return np.array([number(c, triple(c, triple(c, L[i][0], 11, 0), 10, 3) if twice else triple(c, L[i][0], 10, 3), n) for i in lines])


def fold(T, twice):
    """The same on integers."""
    if twice: T = T % 1024 + 3 * (T >> 10)
    return (T % 1024 + 3 * ((T >> 10) + 1)) % 1024


def total(n):
    """The law of a sum of n uniform residues."""
    d = np.ones(1)
    for _ in range(n): d = np.convolve(d, np.full(p, 1 / p))
    return d


class Names:
    """Line 0 of the code for 33 among 100. Its 49 numbers lie with 41 dealers, and the 33 of these with the most numbers cheat. Shares are in percent of the digits."""

    def __init__(s):
        s.code = exact(CODES[100, 33]); s.E = E = np.array(X.columns(s.code)).T; dealer = np.arange(E.shape[1]) % 97
        s.bad = np.isin(dealer, sorted(range(97), key=lambda d: -E[0][dealer == d].sum())[:33]); s.ours = int(E[0, s.bad].sum()); assert E.max() == 1 and E[0].sum() == 49

    def false(s, cheat, twice):
        """On the circuit: digits that are kept with bits other than their residue. cheat: all numbers of the cheaters are 1023."""
        V = np.random.default_rng(1).integers(0, p, (len(s.bad), 200000)); V[s.bad & cheat] = 1023; x = folds(s.code, V, twice, [0])[0]
        assert (x == fold(s.E[0] @ V, twice)).all()
        return 100 * float(((x >> 6 > 0) & (x != s.E[0] @ V % p + 3)).mean())

    def free(s, cheat, twice):
        """Exact: digits whose opened part is not the likeliest one for their residue, at 6, 5 and 4 bits. cheat: the most over sums of the cheaters, in steps of 64."""
        d, most = total(49 - s.ours * cheat), np.zeros(3)
        for c in range(0, 1023 * s.ours * cheat + 1, 64):
            T = c + np.arange(len(d)); x = fold(T, twice)
            law = [np.bincount(T % p * 64 + (x >> b) * (x >> 6 > 0), d, p * 64).reshape(p, 64) for b in (6, 5, 4)]; most = np.maximum(most, [100 * (y.sum() - y.max(1).sum()) for y in law])
        return most


class Neighbours:
    """The code for 8 among 25, which folds once. Eight of the nine dealers of line 0 cheat, and fix their numbers ahead. All lines give digits of four bits,
    as for h in K and F. The numbers put the step of the honest number of line 0 from p - 1 to 0 in the middle of the window from 512 to 527, so the top bit of this digit tells on which side it lies."""
    honest, numbers = 39, np.array([796, 0, 0, 0, 686, 0, 715, 0, 733, 509, 593, 709, 536, 661, 280, 517])

    def __init__(s):
        s.code = exact(CODES[25, 8]); s.E = E = np.array(X.columns(s.code)).T; dealer = np.arange(50) % 25
        C = set(dealer[E[0] > 0]) - {dealer[s.honest]}; s.bad = np.nonzero(np.isin(dealer, list(C)))[0]; s.near = [i for i in range(1, 24) if E[i, s.honest]]
        assert len(C) == 8 and E.sum(1).max() - 1 <= 19 and (E[0, s.bad] @ s.numbers + 3) % p == 520

    def opened(s, x, selector, low=4): return x >> 6 << 2 | (x % 64 >> low) * ((x >> 6 > 0) | (not selector))      # the top four digits, and digits low to 5

    def law(s, twice, selector, low=4):
        """For each neighbour and each opened value, its chance beside a top bit of 0 and of 1, from the law of the sum of the honest numbers."""
        out = np.zeros((len(s.near), 64, 2))
        for k, i in enumerate(s.near):
            w = np.convolve(total(s.E[i].sum() - s.E[i, s.bad].sum() - 1), np.full(8, 1 / 16))
            for bit, first in enumerate((p - 8, 0)): out[k, :, bit] = np.bincount(s.opened(fold(s.E[i, s.bad] @ s.numbers + first + np.arange(len(w)), twice), selector, low), w, 64)
        return out

    def play(s, twice, selector, groups=1 << 21, step=1 << 19):
        """Groups in which line 0 opens this window, which are 16 in 1021. The guess is 1 if more dropped neighbours open 1 than 0, 0 if fewer, and none at a tie. Gives the share of groups with a guess, the bias of the guess and its error."""
        rng, made, right = np.random.default_rng(5), 0, 0
        for _ in range(groups // step):
            V = rng.integers(0, p, (50, step)); V[s.bad] = s.numbers[:, None]; V[s.honest] = rng.integers(-8, 8, step) % p
            x = folds(s.code, V, twice, [0] + s.near); seen = s.opened(x, selector); assert (seen[0] == 32).all()
            vote = (seen[1:] == 1).sum(0) - (seen[1:] == 0).sum(0); made += int((vote != 0).sum()); right += int(((vote > 0) == (x[0] >> 3 & 1))[vote != 0].sum())
        return made / groups, (2 * right - made) / made, made ** -0.5


# ---- 4. an F that outlives a close
def meet(n, pairs, g, count, seen):
    """A batch on the same parts, a run up to the sums of Mark on the low part under another reply to Top, and a close. One approved message serves."""
    for _ in range(count):
        job = n.batch(atts=pairs); n.count += 1; turn = (n.count >> np.arange(6144) % 62 & (np.arange(6144) < 32)).astype(np.uint8)
        t = Talk(n, job.atts, [g], m).until("mark w", at("top", lambda b: b.vals.update({k: v ^ turn for k, v in b.now.items()})))
        for i, pair in enumerate(x for x in pairs if any(x)): seen.setdefault(pair, []).append((t.chal(i).astype(np.int8), t.log["mark", i, "w"]))
        t.close()
        for h in n.h.values(): h.runs.clear()      # closed runs and attempts only take memory
        for a in job.atts: n.true.pop(a)


def fit(C, mark):
    """A vector u with entries from -4 to 4 and a bound with mark = [c u <= bound]: a logistic fit, rounding, and single steps that shrink the misses. Gives u, the bound and the misses left."""
    Z, w = np.c_[C, -np.ones(len(C))].astype(float), np.zeros(257)
    for _ in range(12):
        pr = 1 / (1 + np.exp(np.clip(Z @ w, -40, 40))); w -= np.linalg.solve((Z * (pr * (1 - pr))[:, None]).T @ Z + np.eye(257) / 100, Z.T @ (mark - pr) + w / 100)
    u, C = np.clip(np.rint(w[:256] / w[:256].std() * (20 / 3) ** 0.5), -4, 4).astype(np.int64), C.astype(np.int64); r = C @ u
    bound = lambda: min((int(np.maximum(0, np.where(mark, r - t, t + 1 - r)).sum()), t) for t in range(-60, 61))
    loss, tau = bound()
    while loss:
        gap = np.where(mark, r - tau, tau + 1 - r); near = gap >= 0; step = C[near] * np.where(mark, 1, -1)[near, None]
        new = np.array([np.where(abs(u + d) > 4, 1 << 60, np.maximum(0, gap[near, None] + d * step).sum(0)) for d in (1, -1)]); d, k = np.unravel_index(new.argmin(), new.shape)
        if new.min() < loss: u[k] += 1 - 2 * d; r += (1 - 2 * d) * C[:, k]; loss = int(new.min())
        elif bound()[0] < loss: loss, tau = bound()
        else: break
    return u, tau, loss


def turned(key, u):
    """The judge: the most coefficients that u shares with a polynomial of s2, read backwards from some place and with either sign, as a coefficient of c s2 reads it."""
    ext = np.concatenate([-key.s2, key.s2], 1)[:, 256 + np.arange(256)[:, None] - np.arange(256)]
    return int(max((ext == u).sum(2).max(), (-ext == u).sum(2).max()))


def outlives(*drop):
    """The coordinator alone. It tries 32 nonces, keeps the slot whose mark is 1 nearest to half the time, and goes on until a fit foretells the next thousand marks."""
    n = Group(0, drop).group(C=()); n.count = 0; one = n.batch(8, 8, gates=1); g, seen = one.gates[0], {}
    part = lambda xs, s, i: (lambda ys: ys[i % len(ys)])([x for x in xs if x[2] % 2 == s])
    many = min(sum(x[2] % 2 == s for x in xs) for xs in (one.K, one.F) for s in (0, 1)); alone = lambda pair: [(None, None)] * (pair[0][2] % 2) + [pair]
    rank = lambda pairs: sorted((abs(f - 0.5), pair, j) for pair in pairs for j, f in enumerate(np.mean([x[1] for x in seen[pair]], 0)))
    try:
        for r in range(many): meet(n, [(part(one.K, i % 2, i // 2), part(one.F, i % 2, i // 2 + r)) for i in range(2 * many)], g, 16, seen)
        best = list(dict.fromkeys(x[1] for x in rank(seen)))[:4]
        for pair in best: meet(n, alone(pair), g, 48, seen)
        (_, pair, j), u, tau, sure = rank(best)[0], None, 0, False
        while len(seen[pair]) < 9000:
            meet(n, alone(pair), g, 1000 - len(seen[pair]) % 1000, seen); C, mark = np.array([x[0] for x in seen[pair]]), np.array([x[1][j] for x in seen[pair]]) == 1
            sure = u is not None and ((C[-1000:] @ u <= tau) == mark[-1000:]).all()
            if sure: break
            u, tau, _ = fit(C, mark)
    except Over: return Box(most=max(map(len, seen.values())), by=by(n))
    v, _, miss = fit(C[:-1000], np.roll(mark[:-1000], 1))
    return Box(nonces=len(seen), most=len(C) - 1000, sure=sure, right=turned(n.key(), u), blind=turned(n.key(), v), miss=miss)


# ---- 5. an attempt that is named twice
def solved(A, y):
    """x with A x = y modulo p, from the first rows that have full rank, or None."""
    k, A = A.shape[1], np.c_[A, y] % p
    for c in range(k):
        r = c + np.flatnonzero(A[c:, c])[:1]
        if not len(r): return None
        A[[c, r[0]]] = A[[r[0], c]]; A[c] = A[c] * pow(int(A[c, c]), -1, p) % p; f = A[:, c].copy(); f[c] = 0; A = (A - f[:, None] * A[c]) % p
    return A[:k, k:]


def twice(two, *drop):
    """The coordinator alone. The second Top gets a false bit. The last slot is empty and points at the places 0, 64, 128 and 192 of each polynomial.
    two: the request names two attempts, which the rules admit. Gives runs and the coefficients of s2 that are found."""
    n = Group(0, drop).group(C=()); rows, got, runs = [], [], 0
    while True:
        one = n.batch(8, 8, gates=1); pick = lambda xs, i: [x for x in xs if x[2] % 2 == i % 2][i // 2:][:1]
        job = n.batch(atts=[(*pick(one.K, i), *pick(one.F, i)) if pick(one.K, i) and pick(one.F, i) else (None, None) for i in range(8)])
        for i in range(0, len(job.atts) - two, 1 + two):
            t = Talk(n, [job.atts[i], job.atts[i + two]], one.gates, m).step(lambda b: b.vals.update({("top", 1): b.now["top", 1] ^ np.eye(1, 6144, dtype=np.uint8)[0]}))
            if t.stage != "fetch w": return Box(runs=runs, found=None, by=by(n))
            d = t.chal(0) - t.chal(1); runs += 1; t.close()
            rows += list(times(d, np.eye(256, dtype=np.int64), p).T[::64]); got += list(((t.log["fetch", 0, "w"] - t.log["fetch", 1, "w"])[-1] % p).reshape(6, 4).T)
            x = solved(np.array(rows), np.array(got)) if runs >= 64 else None
            if x is not None: return Box(runs=runs, found=int((np.where(x > p // 2, x - p, x).T == n.key().s2).sum()), by=by(n))


# ---- 6. a kit outside the slot of its attempt
def form(n, t, a, s1, s2):
    """The judge: the last right entry modulo p without y0, on values. It reads c s1 and c s2, the public weights and coins, and the places of the slots, which are hidden."""
    A, c, log, Y = n.true[a], t.chal(), t.run(1).log, []
    e1, be = times(c, s1, p).ravel(), log["weights", "P"][1]
    for x, it, e in (("w", A, times(c, s2, p).ravel()), ("K", n.true[A.K], e1[:768]), ("F", n.true[A.F], e1[768:])):
        E = np.zeros(-(-SHAPE[x][1] // 64) * 64, np.int64); E[getattr(it, "map", np.arange(1536))] = e; E = E.reshape(-1, 64)
        Y += [(E.T @ be[1:len(E) + 1] % p)[:, None], P.right(E[:, it.place & 63].T.ravel())]
    Y = np.concatenate(Y + [P.right(1)[None], np.zeros((2, 1, 3), np.int64)])
    for k in log["coins", "P"]: Y = P.sum(P.lm(k[:, None, None], np.concatenate([Y, 0 * Y[:-len(Y) % len(k)]]).reshape((len(k), -1) + Y.shape[1:])))
    return Y[-1, 0]


def kits(kit, two):
    """Honest runs up to Open, on one attempt in slot 1 or on two in slot 0. shows: the reply, or the sum of both replies that takes
    a common y0 out, is the form, and the form reads the key. masked: each reply is the form plus a public multiple of the y0 that the attempt reads."""
    n = Group(0).group(kit=kit); pairs = n.pairs(m, ["sign", None, "sign"] if two else [None, "sign"])
    job = n.batch(gates=2, atts=[x if i % 2 != two else (None, None) for i, x in enumerate(pairs)]); ts = [Talk(n, [a], [g], m).until("open") for a, g in zip(job.atts, job.gates)]
    mix = lambda xs: (P.lm(ts[1].run(1).log["y0", "P"], xs[0]) - P.lm(ts[0].run(1).log["y0", "P"], xs[1])) % p if two else xs[0]
    true, keyless = (mix([form(n, t, a, k * n.key().s1, k * n.key().s2) for t, a in zip(ts, job.atts)]) for k in (1, 0))
    masked = all(((t.log["open", 0, "P"][-1, 0] - form(n, t, a, n.key().s1, n.key().s2) - P.lm(t.run(1).log["y0", "P"], n.true[a].kit["y0", "P"][0])) % p == 0).all() for t, a in zip(ts, job.atts))
    return Box(shows=bool((mix([t.log["open", 0, "P"][-1, 0] for t in ts]) == true).all() and (true != keyless).any()), masked=masked)


# ---- 7. copies
@forms.rule
def trit(ctx):
    """A trit of key generation: the square of a drawn residue is kept, and its cube opens."""
    x = forms.Prog(); a = x.drawn("a", "F"); x.open("cube", "F", 3, [(None, x.keep("square", "F", 2, [(None, a, a)]), a)]); x.out(a)
    return x


@forms.rule
def powers(ctx):
    """Kept powers of a residue modulo p, as a digit gives them."""
    x = forms.Prog(); last = v = x.drawn("v", "P")
    for i in range(2, 6): last = x.keep(("power", i), "P", i, [(None, last, v)]); x.out(last)
    return x


def joined(rule, **args):
    """A batch, a copy of holder 4 after its Join, and records of the replies that the holder takes and of the bytes that it draws."""
    w = forms.World(kit.Net(1)); r, h = forms.Run(w, rule, **args), w.p[4]; x = copy.copy(h); x.mem = copy.deepcopy(h.mem); told, drawn, give, fresh = [], [], r.give, h.fresh
    def keep(*who): told.append(copy.deepcopy(r.reps[4])); return give(*who)
    r.give, h.fresh = keep, lambda size=32: drawn.append(fresh(size)) or drawn[-1]
    return w, r, x, told, drawn


def shown(rule, moved, other, place, copied=True, **args):
    """The copy takes the same replies, with its slice of Deal on one wire moved by 1. The two messages at a place by elements differ by its point of the other factor.
    With no copy the holder itself gets the second reply. Gives the batch and the point, or the test that refuses."""
    w, r, x, told, _ = joined(rule, **args); R, rnd = forms.RINGS[r.pr.w[moved]["ring"]], r.pr.when(place); r.go("notes" if copied else 2)
    told[0]["slices"][moved] = (told[0]["slices"][moved] + R.one) % R.mod
    if not copied: return w.p[4].reply(**told[0]) or by(w.net)
    for rep in told[:rnd - 1]: out = x.reply(**rep)
    point, pts = (out["terms"][place] - r.seen[rnd - 1][4]["terms"][place]) % R.mod, {l: w.p[l].mem["batches"][r.rid]["pt"][other][0].copy() for l in (0, 1, 4)}
    if moved == other: point = (point - 1) * pow(2, -1, R.mod) % R.mod      # (a + 1)^2 - a^2
    return Box(r=r.go(), point=point, cheaters=[pts[0][0], pts[1][0]], right=bool((point == pts[4]).all() and point.any()))


def picked(what):
    """One residue of a gate, modulo p, or of a trit, modulo q, on two slots. The points of two cheaters and of the copy pick among the roots of what has opened.
    Gives whether the point is right, the pairs of roots that fit, the honest holders that pass, and whether this pair holds the true values."""
    x = shown(what, "a", "a", "sq" if what == "gate" else "square"); r = x.r
    roots = [[forms.ROOT[int(v)] * s % p for s in (1, -1)] for v in r.shown["sq"]] if what == "gate" else [[pow(int(v), pow(3, -1, (Q - 1) // 3), Q) * pow(10, (Q - 1) // 3 * s, Q) % Q for s in range(3)] for v in r.shown["cube"]]
    fits = [[u, v] for u in roots[0] for v in roots[1] if forms.G("P" if what == "gate" else "F").poly(np.array([[u, v]]), np.array([x.cheaters]), False, (0, 1))[0, 4, 0] == x.point[0]]
    return x.right, len(fits), r.passed, bool(len(fits) == 1 and (r.out("a") == fits[0]).all())


def kernel(A, rng):
    """A random vector d with A d = 0 modulo p."""
    k = len(A); d = rng.integers(1, p, A.shape[1] - k)
    return np.r_[solved(A[:, :k], -A[:, k:] @ d % p)[:, 0], d]


def replayed(old):
    """After the pass the copy takes the recorded replies, with slices on four kept powers that are moved in the kernel of the weights of the test of form.
    old: it draws the bytes that the holder drew. Gives the honest holders that pass, the points that have moved at a pass of the copy on their digest, and the test that refuses."""
    w, r, x, told, drawn = joined("powers"); coin = w.p[0].mem["batches"][r.go("form").rid]["view"]["form coin"]; r.go()
    names = [y for y, v in r.pr.w.items() if v["ring"] == "P" and y in r.pr.sliced(v["rnd"]) and y != ("by", "P") for _ in range(v["n"] * (1 + v["single"]))]
    moved = [("power", i) for i in range(2, 6)]; d = kernel(forms.BIG["P"].rnd((len(names),), "form", "P", coin)[[names.index(y) for y in moved]].T, np.random.default_rng(1))
    if old: x.fresh = lambda size=32: drawn.pop(0)
    for rep in told:
        rep["slices"] |= {y: (rep["slices"][y] + k) % p for y, k in zip(moved, d) if y in rep["slices"]}
        if (out := x.reply(**rep)) is None: return r.passed, 0, by(w.net)
    return r.passed, sum(int((x.mem["wires"][r.g, y]["pt"] != w.p[4].mem["wires"][r.g, y]["pt"]).any()) for y in moved) * (out["passed"] == r.g), by(w.net)


def twin(h):
    """A copy of a holder that holds no run. Runs draw nothing, so a twin that takes the same messages is a copy at any later point."""
    assert not h.runs
    x = copy.copy(h); x.items, x.wires, x.approved, x.runs, x.jobs = copy.deepcopy(h.items), copy.deepcopy(h.wires), dict(h.approved), {}, {}
    return x


def follow(n, t, x, told, **r):
    """The twin takes the request and the replies that holder 2 took."""
    out = x.start(kid=t.kid, mu=t.mu, hM=H("message", m), O=t.O, S=(1, 2, 3), **r)
    for vals in told: out = x.reply(run=out["run"], vals=vals)
    return out


def after_batch():
    """The twin of holder 2 has passed the batch as in replayed(): its points of the powers under b are moved, in the kernel of 26 weights. Batches are ideal here, so the move is planted.
    It takes the true request and reply of a run on three attempts, so it sends Fetch under the pads of the holder. Gives its points of s2 modulo p that are found, and the coefficients
    of s2 that these give beside the points of the cheater."""
    n = Group(0).group(); *atts, g = n.pool(m, None, None, None, gates=1); n.h[2].approve(kid=n.kid, msg=m); x, rng, told = twin(n.h[2]), np.random.default_rng(3), []
    names = list(dict.fromkeys(x.items[a].w["pb"] for a in atts)); d = kernel(rng.integers(0, p, (26, len(names) * 26 * 62)), rng).reshape(-1, 26, 62)
    move = {y: np.c_[np.zeros((26, 2), np.int64), v] for y, v in zip(names, d)}; x.wires |= {y: (x.wires[y] + v) % p for y, v in move.items()}
    t = Talk(n, atts, [g], m).until("fetch w", lambda b: told.append(dict(b.vals))); out = follow(n, t, x, told, atts=tuple(atts), gates=(g,)); rows, got = [], []
    for i, a in enumerate(atts):
        it = n.h[1].items[a]; b = np.take_along_axis(move[it.w["pb"]] @ HOT[6] % p, np.arange(64) ^ it.pub["tb"][:, None], 1); C = times(t.chal(i), np.eye(256, dtype=np.int64), p).T
        diff = (out["places"][i]["val"] - t.raw[("fetch", i, "w"), 2]) * pow(P.weight(t.O, it.slot, 2), -1, p) % p
        for k in range(4): rows.append(b @ C[64 * k:64 * k + 64] % p); got.append(diff[:, k::4])
    pts = solved(np.concatenate(rows), np.concatenate(got)).T; w0, w1, w2 = P.lag((P.slot(0), P.slot(1), P.at(1)), P.at(2))
    v = (pts - w2 * n.h[1].disk.keys[n.kid].p2) * pow(w0 + w1, -1, p) % p
    return int((pts == n.h[2].disk.keys[n.kid].p2).sum()), int((np.where(v > p // 2, v - p, v) == n.key().s2).sum()), by(n)


def in_run(stage, *drop):
    """The twin of holder 2 takes another reply to Top, or to Fetch. The cheater takes its own pads off both messages of the next round."""
    n = Group(0, drop).group(); a, g, _ = n.pool(m, None); n.h[2].approve(kid=n.kid, msg=m); x, told = twin(n.h[2]), []
    t = Talk(n, [a], [g], m).until(stage, lambda b: told.append(dict(b.vals))); k, last = tuple(stage.split()[:1]) + (0, "w"), told[-1]
    told[-1] = {("top", 0): last["top", 0] ^ 1} if stage == "fetch w" else {("fetch", 0, "w"): (last["fetch", 0, "w"] + np.eye(1, 24, dtype=np.int64)) % p}
    out = follow(n, t, x, told, atts=(a,), gates=(g,)); R = n.h[1].runs[t.all[1]]
    pad = lambda dg: P.prf(t.raw[k, 2].shape, n.h[1].disk.pairs[2], "pad", R.r, dg if n.h[1].forms("pads read the digest") else R.g0, k, top=p)
    diff = (out["places"][0]["val"] + pad(out["g"]) - t.raw[k, 2] - pad(t.sent[2]["g"])) * pow(P.weight(t.O, 0, 2), -1, p) % p
    it = x.items[a]; hot = lambda u, b: np.take_along_axis(x.wires[it.w["p" + u]] @ HOT[b] % p, np.arange(2**b) ^ it.pub["t" + u][:, None], 1)
    c2 = sample_in_ball(challenge(t.mu, (told[0]["top", 0].reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0)))
    true = hot("a", 5)[:, 0] if stage == "shift w" else hot("b", 6) @ times(c2 - t.chal(), x.disk.keys[n.kid].p2, p).reshape(24, 64).T % p
    return int((diff == true).sum()), diff.size


def early_list(copied):
    """False marks on an attempt whose response the standard refuses. Holder 2, or its twin, takes any reply to Blind and lists its points of the last masks.
    Beside the points of the cheater these give the masks, and all other processes get the reply that fits."""
    n = Group(0).group(); a, g, _ = n.pool(m, "z"); n.h[2].approve(kid=n.kid, msg=m); x, told = twin(n.h[2]), []
    def clear(b): b.vals.update({k: 0 * v for k, v in b.now.items() if k[0] == "mark"}); told.append(dict(b.vals))
    t = Talk(n, [a], [g], m).until("blind 1", clear); zero = {k: 0 * v for k, v in t.now.items()}
    early = follow(n, t, x, told + [zero], atts=(a,), gates=(g,)) if copied else n.h[2].reply(run=t.all[2], vals=zero)
    own = lambda W: n.h[1].wires[n.h[1].items[a].w["mu", W.name]]
    mask = {W: W.sum(np.stack([W.sc(w, y) for w, y in zip(W.lag((W.at(1), W.at(2)), W.slot(0)), (own(W), early["points"][k]))])) for k, W in enumerate((P, B))}
    t.step(lambda b: b.vals.update({("blind", 0, 1, W.name): W.sub(0 * v, v) for W, v in mask.items()}), to=None if copied else (1, 3, 4, 5))
    if not copied: t.sent[2] = early
    t.until()
    return Box(out=released(n, t, a), why=n.stock(a, m).why, by=by(n))


if __name__ == "__main__":
    print("1. The order of the ends in a list, at a bound of 38 hints")
    x, y, z, u = mirrored(), mirrored("order of the ends"), mirrored("order of the ends", "pads read the digest"), mirrored("pads read the digest")
    say("under all rules %d honest holders pass check 2 (refused by %s)" % (x.passed, x.by), x.passed == 0 and x.by == "MACs")
    say("with no order %d pass on a V that is false in %d places, and the sum of Release is noise, with %d of 1280 values right" % (y.passed, y.false, y.right), y.passed == 3 and y.false > 1500 and y.right < 3)
    say("with no order and pads that do not read the digest, %d pass and a response leaves that the count refuses, %d of 1280 values right" % (z.passed, z.right), z.passed == 3 and z.right == 1280 and z.why == "hints")
    say("control, such pads under the order: %d pass (refused by %s)" % (u.passed, u.by), u.passed == 0 and u.by == "MACs")
    print("2. One fold on line 0 of the code for 33 among 100, in percent of the digits")
    N = Names(); x, y = [N.false(c, False) for c in (True, False)], [N.false(c, True) for c in (True, False)]
    say("kept with bits that are not their residue: %.1f beside 33 cheaters who enter 1023, %.1f on honest numbers, and none under two folds" % tuple(x), min(x) > 0 and max(y) == 0)
    x, y = [N.free(c, False) for c in (True, False)], [N.free(c, True) for c in (True, False)]
    say("exact, the opened part follows the name, at 6, 5 and 4 bits: at most %.2f, %.2f and %.2f beside these cheaters, %.2f, %.2f and %.2f on honest numbers, and none under two folds" % (*x[0], *x[1]),
        np.min(x) > 0.001 and np.max(y) < 1e-9)
    print("3. The selector on digits 4 and 5, on the code for 8 among 25, in groups where line 0 opens the window of the move (16 in 1021). A bias is the chance of a 1 less that of a 0")
    N = Neighbours(); bias = lambda L: (L[..., 1] - L[..., 0]) / np.maximum(L.sum(-1), 1e-300)
    L = N.law(False, False); b = bias(L.sum(0))
    say("no selector, exact: a dropped neighbour that opens 0 or 1 moves the top bit by %.3f and %.3f; seven neighbours open these %.2f times in such a group" % (b[0], b[1], L[:, :2].sum()), b[0] < -0.045 and b[1] > 0.045)
    say("under the selector, exact: no opened value of a neighbour moves it", abs(bias(N.law(False, True))).max() < 1e-9)
    say("no selector, exact: the largest bias is under 0.0001 with two folds, and also if neighbours open digit 5 only", max(abs(bias(y)).max() for y in (N.law(True, False), N.law(False, False, 5))) < 1e-4)
    x, y = N.play(False, False), N.play(False, True)
    say("on the circuit, 2^21 such groups: with no selector a guess in %.2f of them has the bias %.3f (error %.3f); under the selector in %.2f, %.3f (%.3f)" % (*x, *y), x[1] > 0.04 and abs(y[1]) < 4 * y[2])
    print("4. An F that outlives a close and joins a later batch")
    x, y = [outlives(*d) for d in ((), ("a close erases F",), ("F free",))], outlives("a close erases F", "F free")
    say("under all rules, with no erasure, and with no test at Join a nonce meets %d, %d and %d challenge, and the next batch is refused (%s; %s; %s)" % (*[z.most for z in x], *[z.by for z in x]),
        [(z.most, z.by) for z in x] == [(1, "not held"), (1, "F free"), (1, "not held")])
    say("with neither, the marks of the best of %d nonces on %d challenges give %d of 256 coefficients of a polynomial of s2, up to a rotation and a sign, and 1000 more confirm them" % (y.nonces, y.most, y.right), y.sure and y.right == 256)
    say("control, the same fit on marks beside other challenges misses some marks and finds under 64", y.miss > 0 and y.blind < 64)
    print("5. An attempt that is named twice")
    x, y, z = twice(0), twice(0, "attempt once"), twice(1)
    say("under all rules no run starts (refused by %s)" % x.by, x.found is None and x.by == "attempt once")
    say("without the rule %d runs give %d of 1536 coefficients of s2 to the coordinator alone" % (y.runs, y.found), y.found == 1536)
    say("control, two attempts in a request: %d runs give %d" % (z.runs, z.found), z.found < 10)
    print("6. A kit outside the slot of its attempt")
    x = kits(None, 0), kits(None, 1)
    say("under the rule each reply to Open is a form in c s, on hidden places, plus a multiple of its own y0, and neither one reply nor two give a form", all(y.masked and not y.shows for y in x))
    say("on wires that hold zeros in the slot of the attempt, one reply is the form", kits("zeros", 0).shows)
    say("on wires that hold the kit of a neighbour there, two replies give a form; one reply, on a uniform value that nothing else has read, does not", kits("paired", 1).shows and not kits("paired", 0).shows)
    print("7. A holder that is copied, under all rules")
    x = [shown("plain", u, v, "z1", ring="E").right for u, v in ("ab", "ba")]
    say("in a batch, an AND: one resumption for each factor shows the point of the other, %d of 2; with no copy the second reply is refused" % sum(x), all(x) and shown("plain", "a", "b", "z1", False, ring="E") == "one reply")
    x, y = picked("gate"), picked("trit")
    say("in a batch, a square of a gate: the point of a shows; beside two cheaters, on two slots, %d of 4 choices of signs fits, the true one, and %d honest holders pass" % x[1:3],
        x == (True, 1, 5, True) and shown("gate", "a", "a", "sq", False) == "one reply")
    say("in key generation, the square under a trit: the same, with %d of 9 choices of cube roots, and %d pass" % y[1:3], y == (True, 1, 5, True) and shown("trit", "a", "a", "square", False) == "one reply")
    x, y = replayed(True), replayed(False)
    say("in a batch, on the old bytes: the copy passes on the digest of the %d honest holders with %d of 4 kept points moved; on new bytes it stops (refused by %s)" % (*x[:2], y[2]), x == (5, 4, "no test") and y == (5, 0, "note of the check"))
    x = after_batch()
    say("such a copy in a run on three attempts: Fetch shows %d of its 1536 points of s2 modulo p, and beside the cheater %d of 1536 coefficients of s2" % x[:2], x == (1536, 1536, "no test"))
    for stage, text in (("fetch w", "Fetch, after another reply to Top"), ("shift w", "Shift, after another reply to Fetch")):
        x, y = in_run(stage), in_run(stage, "pads read the digest")
        say("a copy taken after the pass, %s: %d of %d values show, as by chance; control, pads that do not read the digest: %d" % (text, *x, y[0]), x[0] < 4 and y[0] == y[1])
    x, y = early_list(True), early_list(False)
    say("a copy taken after the pass, a last list: it lists early, and beside the cheater false marks pass check 1 and a response leaves that the standard refuses; with no copy none leaves (refused by %s)" % y.by,
        x.out and x.why == "z" and not y.out and "MACs" in y.by)
    print("%d of %d checks hold" % (sum(done), len(done))); sys.exit(not all(done))
