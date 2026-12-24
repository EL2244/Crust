"""Plays for silent_squares_inputs.py, first part: false squares, the hash form, helpers and the point test."""
from _squares_party import *

S2 = (1, 2)
SPARE, PAIRS = 58, 104      # in plan L: where the spare squares and the spare differences begin in the first opening


def two(n, bad=2): return n.setup(4, 2, {bad}), n.party(3 - bad), n.party(bad)
def coin(p, use): return p.last.coins[use]
def plus(x, at, e): x = np.array(x); x[at] = (x[at] + e) % q; return x


def hooks(**table):
    """Changes of replies by kind. A key names the kind with _ for each other sign."""
    name = lambda kind: "".join(ch if ch.isalnum() else "_" for ch in kind)
    return lambda kind, j, m: table[name(kind)](j, m) if name(kind) in table else m


def untrue(n, h, S=S2):
    """True if h has passed a final check on a false square or difference. Openings with no square are not read."""
    if not getattr(h, "last", None) or not h.last.passed:
        return False
    b, runs = h.last, [n.p[j].last for j in S]
    lane = sum(r.lane.x for r in runs) % q
    for part in b.passed:
        claims, linear = b.book[part]
        for l, C in claims.items():
            true = lane[l] ** 2 - (lane[l + 1] ** 2 if l % T_ == 2 else 0)
            if (sum(r.book[part][0][l].x for r in runs) + C.c - true)[0] % q:
                return True
    return False


def scale(values, e, square=True):
    """The least multiple of the error e under which all these values are squares, or none is."""
    return next(k for k in range(1, 999) if all(is_square(x) == square for x in (values + k * A64(e)) % q))


def error(c):
    """What a spare square in the last row, false by c.by, adds to W, and the shift of Q(r) that cancels it."""
    r = draw(H(coin(c, "r1@0"), 0), 2)
    pw = powers(r, N_ + 1)
    e = kmul(c.last.wt[0], mm(interpolate(ROOTS).T, pw[:-1])[-1]) * c.by % q
    return e, -kmul(e, kinv(mm(vanishing(ROOTS), pw))) % q


def gap(c, roots, value):
    """A row that vanishes on these columns and has this value under the linear form."""
    f = np.array([1], np.int64)
    for i in roots:
        f = np.convolve(f, [-COLS[i] % q, 1]) % q
    f = np.stack([f, 0 * f], 1)
    return kmul(f, kmul(value, kinv(c.last.form["lam"](f))))


def square(n, how, plan="L"):
    """A false square that has the form of a square, and one way to bring it through the final check."""
    n, h, c = two(n)
    def false(at, e):      # e gives the errors at these places, of which those in bare squares come first
        def change(j, m):
            bare = [i for i in at if SPARE <= i < PAIRS]
            c.by = scale(m["sum"][bare], e()[:len(bare)])
            return m | dict(sum=plus(m["sum"], at, c.by * A64(e())))
        return change
    on = dict(r1_0=false([PAIRS - 2], lambda: [1]))
    fill = lambda f, size: np.pad(f, ((0, size - len(f)), (0, 0)))
    grow_ = lambda row, g: (fill(row, max(len(row), len(g))) + fill(g, max(len(row), len(g)))) % q
    near = list(range(ROW - 1))
    if how in ("value", "moved", "early columns", "grind", "reopen", "piece", "place", "path", "long", "skip", "early b"):
        def named(out, b):
            test, y, y2 = out["all"]
            b.shift = error(c)[1]
            if how == "early b":
                beta = next(x for i in range(99) for x in [draw(H(b.coins["b@0"], i), 2)] if x.any())
                y2 = (y2 - kmul(b.shift, kinv(beta))) % q
            return dict(all=(test, (y + b.shift) % q, y2))
        c.lie["out named@0"] = named
        if how not in ("value", "early b"):
            roots = lambda b: columns(b.coins["columns@0"]) if how == "early columns" else range(4 * ROW) if how == "long" else near
            c.lie["out row@0"] = lambda out, b: dict(all=grow_(out["all"], vars(b).setdefault("gap", gap(c, roots(b), b.shift))))
    if how in ("grind", "reopen", "piece"):
        def fit(b, other):
            for i in range(200000):
                x = i.to_bytes(64, "little")
                if set(columns(H("coin", b.name, "columns@0", (int.from_bytes(other, "little") + i) % 2 ** 512))) <= set(near):
                    return x
        if how == "piece":
            on["open_columns_0"] = lambda j, m: dict(all=m["all"] | {1: (fit(c.last, m["all"][2][0]), b"")})
        else:
            on["open_columns_0"] = lambda j, m: dict(all=m["all"] | {2: (fit(c.last, m["all"][1][0]), b"")})
            c.lie["out columns@0"] = lambda out, b: dict(all=[(i, b.form["table"][i], b.form["leaves"][i][1], path(b.form["tree"], i)) for i in columns(coin(h, "columns@0"))])
        if how == "grind":
            on["commit_columns_0"] = lambda j, m: dict(all=m["all"] | {2: None}) if j == 1 else m
        if how == "piece":
            c.lie["out columns@0"] = lambda out, b: dict(all=[(i, b.form["table"][i], b.form["leaves"][i][1], path(b.form["tree"], i)) for i in columns(coin(h, "columns@0"))])
    if how == "place":
        c.lie["out columns@0"] = lambda out, b: dict(all=[(i, b.form["table"][i], b.form["leaves"][i][1], path(b.form["tree"], i)) for i in range(OPEN)])
    if how == "path":
        def fitted(out, b):
            test, new = draw(H(b.coins["r1@0"], 1), 8, 2), []
            for i, sym, salt, way in out["all"]:
                d = kmul(at_columns(b.gap)[i], kinv(b.form["beta"]))
                new.append((i, plus(plus(sym, [6, 7], d), [8, 9], -mm(d, test[6:8])), salt, way))
            return dict(all=new)
        c.lie["out columns@0"] = fitted
    flag = {"early b": ("open_r1_0", "early", "b"), "early columns": ("open_b_0", "early", "columns"), "early r1": ("open_weights_0", "early", "r1"), "skip": ("W_final0", "skip", "columns wait"),
            "early weights": ("reveal_W_seed0", "early", "weights")}.get(how)
    if flag:
        on[flag[0]] = lambda j, m: m | {flag[1]: flag[2]}
    if how == "early r1":
        c.lie["Q"] = lambda Q, b: plus(Q, 0, error(c)[1])
    if how == "early weights":
        ker = lambda: solve(draw(H(coin(c, "weights@0"), 0), 3, 2).T)[0]
        on["r1_0"] = false([PAIRS - 2, PAIRS - 1, -1], ker)
    if how == "shared":
        plan = dict(PLANS[0], shared=True)
        on["r1_0"] = false([PAIRS - 2, PAIRS - 1], lambda: [1, -1])
    if how == "own named":
        on["named_0"] = lambda j, m: dict(all=m["all"] | {1: (m["all"][1][0], (m["all"][1][1] + error(c)[1]) % q, m["all"][1][2])})
    if how == "own W":
        on["W_final0"] = lambda j, m: m | dict(all=m["all"] | {1: (m["all"][1] - error(c)[0]) % q})
    if how == "tags W":
        c.lie["share W@final0"] = lambda x, b, V: (x - error(c)[0]) % q
    n.batch(S2, plan, on=hooks(**on))
    return untrue(n, h)


def column_false(m, kind):
    """Each difference of the batch is false by 1."""
    at = dict(r1=range(PAIRS, PAIRS + 40), r2=range(34, 40), r3=range(4, 6))[kind]
    return m | dict(sum=plus(m["sum"], list(at), 1))


def helper(n, how):
    """A false helper takes up a false column."""
    n, h, c = two(n)
    on = {k + "_0": (lambda j, m, k=k: column_false(m, k)) for k in ("r1", "r2", "r3")}
    if how == "stored":
        n.batch(S2, until="commit weights@0", on=hooks(r2_0=lambda j, m: m | dict(sum=plus(m["sum"], [16, 17, 18], 1))))
        n.batch(S2, helpers=dict(final0=(h.last.name, 0, 0)), on=hooks(**on))
        return untrue(n, h)
    pts = tuple(range(2 * T_ + 1))
    def at():
        r = next(r for i in range(99) for r in [draw(H(coin(c, "outside/final0@0"), i), 2)] if r[1])
        return mm(interpolate(pts).T, powers(r, len(pts)))
    on["help_bind_final0"] = lambda j, m: dict(sum=plus(m["sum"], 6, 1))
    if how == "early":
        on["encoded_help_final0"] = lambda j, m: m | dict(early="outside/final0")
        on["help_bind_final0"] = lambda j, m: dict(sum=plus(plus(m["sum"], 6, 1), [14, 15], -kmul(at()[3], kinv(at()[7]))))
    if how == "tags":
        c.lie["share helpers@final0"] = lambda x, b, V: plus(x, [2, 3], -at()[3])
    if how == "own":
        on["helpers_final0"] = lambda j, m: m | dict(all=m["all"] | {1: plus(m["all"][1], [2, 3], -at()[3])})
    n.batch(S2, on=hooks(**on))
    return untrue(n, h)


def shows_noise(n, how):
    """A false d in the point test. The share of W then shows a value of the noise that is no lane."""
    n, h, c = two(n)
    wt = lambda: draw(coin(c, "zero/final@0"), 8, 2)
    eps = lambda: solve(wt().T)[0] if how == "early" else np.eye(8, dtype=np.int64)[0]
    on, kept = dict(d_final=lambda j, m: dict(sum=(m["sum"] + eps()) % q)), {}
    c.lie["share W@final0"] = lambda x, b, V: kept.setdefault("W", V).x
    if how == "early":
        on["row_0"] = lambda j, m: m | dict(early="zero/final")
    if how == "skip":
        on["W0_final0"] = lambda j, m: m | dict(skip="W0 first")
    if how == "tags":
        c.lie["share W0@final0"] = lambda x, b, V: (x + wt()[0]) % q
    if how == "own":
        on["W0_final0"] = lambda j, m: m | dict(all=m["all"] | {1: (m["all"][1] + wt()[0]) % q})
    n.batch(S2, on=hooks(**on))
    if "W" not in kept:
        return False
    e, x = eps().reshape(T_, 2), (h.last.tested.x + c.last.tested.x).reshape(T_, 2) % q
    W = (n.view["W@final0"][1]["all"] + kept["W"].x + kept["W"].c) % q
    return np.array_equal(-(W + kmul(c.last.wt, kmul(e, e)).sum(0)) % q, 2 * kmul(c.last.wt, kmul(e, x)).sum(0) % q)


def spent(n):
    """Two point tests on one group of stored helpers."""
    n, h, c = two(n)
    n.batch(S2)
    name, seen = (h.last.name, 0, 0), []
    for _ in range(2):
        n.view.pop("d final", None)
        n.batch(S2, helpers=dict(final0=name), until="d final")
        if 1 in n.view.get("d final", {}):
            seen.append((n.view["d final"][1]["sum"], h.last.tested.x))
    return len(seen) == 2 and np.array_equal((seen[0][0] - seen[1][0]) % q, (seen[0][1] - seen[1][1]) % q)


def second_key(n, how):
    """The partner claims a restart, or ends a second run of base transfers late. Tags on old helpers and on new values then stand under two keys, which split the sum."""
    n, h, c = two(n)
    old, kept = c.delta, {}
    if how == "race":      # two first batches start together
        c.delta = c.field(2)
        n.batch(S2, until="base")
        late, other, c.delta = n.state, c.delta, old
    n.batch(S2)
    if how == "late":      # a part passes on a new link under a second key, and the partner then names the old link again
        first, links, c.delta, c.links = c.delta, c.links, c.field(2), {}
        n.batch(S2, until="load@0")
        old, c.delta, c.links = c.delta, first, links
    name, stock = (h.last.name, 0, 0), c.stock
    held = h.stock[name]
    if how == "choices":
        c.delta = c.field(2)
    elif how == "late":
        pass
    elif how == "race":
        c.delta = other
        n.run(late, until="vole")
    else:
        c.renew()
        c.stock = stock
    if how == "between":      # a batch on transfers makes the new link first
        n.batch(S2)
    c.lie["share W0@final0"] = lambda x, b, V: kept.setdefault("W0", V).x
    n.view.pop("W0@final0", None)
    n.batch(S2, helpers=dict(final0=name), until="W0@final0")
    if 1 not in n.view.get("W0@final0", {}):
        return False
    out = n.view["W0@final0"][1]
    rest = (out["to"][2][0] - tagged(c.delta, kept["W0"].K[1], out["all"])) % q
    return np.array_equal(kmul(rest, kinv((old - c.delta) % q))[:, 0], -mm(draw(coin(c, "zero/final@0"), 12, 2).T, held["a"].x) % q)
