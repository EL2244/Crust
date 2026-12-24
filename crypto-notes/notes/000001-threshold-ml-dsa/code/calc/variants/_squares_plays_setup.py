"""Plays for silent_squares_inputs.py, second part: trees, transfers, the set-ups and the keys of tags."""
from _squares_plays import *


def leaf_error(n, plan, how):
    """An error on the leaf of an honest point. With no check before the squares open, only the right leaf makes all sums squares. The partner then takes the error back."""
    n, h, c = two(n)
    on, found = {}, {}
    def err(zero, b, j):
        b.err, by = np.array([1, 0, 0, 0]), np.array([1, 0, 0, 0])
        if how == "early":
            r = draw(H(b.coins["r0@0"], 0), 2)
            b.err = A64([r[0] * r[0] - G * (r[1] * r[1] % q), -2 * r[0], 1, 0])      # the least polynomial of the point
        if how == "weights":      # errors on four points of the partner at one place, which the weights of the columns cancel
            by = solve(mm(vander(ZS, T_).T, draw(b.coins["chi0@0"], T_, 2)).T)[0]
        b.by = mm(vander(ZS, T_), by)
        return plus(zero, (slice(0, T_), 0), by[:, None] * b.err)
    def back(out, b):
        single, pairs = np.array([y * T_ + z for y in range(N_) for z in (0, 1)]), np.arange(8, N_) * T_ + 2
        lanes, at = np.concatenate([single[:16], single[50:]]), list(range(16)) + list(range(SPARE, PAIRS))
        total = (out["sum"] + n.view["r1@0"][1]["sum"]) % q
        for x in range(2 * N_ // LP):
            e = (2 * mm(vander(ROOTS, 2 * N_ + 4)[:, LP * x:LP * x + LP], b.err)[:, None] * b.by % q).ravel()
            if all(is_square(g) for g in (total[at] - e[lanes]) % q):
                found["leaf"] = x
                b.sq[:, LP * x:LP * x + LP] -= 2 * b.by[:, None] * b.err % q
                b.sq %= q
                b.sqs[:] = b.squares()
                return dict(sum=plus(plus(out["sum"], at, -e[lanes]), slice(PAIRS, None), e[pairs + 1] - e[pairs]))
        return out
    c.lie["places"] = lambda u, b: np.concatenate([[u[0]] * T_, u[T_:]])
    if how == "weights":
        on = dict(trees=lambda j, m: m | dict(early="chi0"))
    c.lie |= {"leaf error": err, "out r1@0": back}
    theirs = lambda kind: n.view[kind][1]["to"][2]
    if how == "skip":
        on = dict(helpers_final0=lambda j, m: m | dict(skip="seed first")) if plan == "L" else dict(reveal_trees=lambda j, m: m | dict(skip="rows first"))
    if how == "early":
        on = dict(trees=lambda j, m: m | dict(early="r0"))
    if how == "share":
        c.lie["share W@seed0"] = lambda x, b, V: -(n.view["W@seed0"][1]["all"] + V.c) % q
    if how in ("late", "copy"):
        c.lie["out side open"] = lambda out, b: dict(to={1: theirs("side open")})
        c.lie["out side commit"] = lambda out, b: dict(to={1: None if how == "late" else theirs("side commit")})
    done = n.batch(S2, plan, on=hooks(**on))
    return 1 in done and found.get("leaf") == (h.last.u[0] + c.last.u[0]) // LP


def false_tree(n, how):
    """The builder of a tree for tags adds an error at the last level, and reads the place from the tags of the owner."""
    n, h, c = two(n)
    def trees(out, b):
        first = out["to"][1][0]
        return dict(to={1: [first | dict(last=plus(first["last"], (slice(None), 0), 1))] + out["to"][1][1:]})
    c.lie["out trees"], on, kept = trees, {}, {}
    if how == "late":
        c.lie["out expect trees"] = lambda out, b: dict(to={1: None})
        c.lie["out reveal trees"] = lambda out, b: dict(to={1: (b"", n.view["tags trees"][1]["to"][2])})
    c.lie["expect trees"] = lambda x, b, j: kept.setdefault("want", x)
    if how == "skip":
        on = dict(product=lambda j, m: m | dict(skip="trees checked"))
        c.lie["out digits fix row0"] = lambda out, b: kept.setdefault("at", b.at) and out
    if 1 not in n.batch(S2, "P", on=hooks(**on)):
        return False
    b = c.last
    pw = powers(b.rho, N_)
    if how == "skip":
        wt, said = draw(b.coins["tie/row0@0"][1], W_ * LP, 2), n.view["tie row0"][1]["to"][2]
        K = (mm(wt.T, c.points(b, b.rho, 1).K[1]) + b.pool[kept["at"] - 4:kept["at"] - 2].K[1]) % q
        rest, fits = (said[2] - tagged(c.delta, K, said[0]))[:, 0] % q, lambda a: mm(wt[:LP].T, pw[a ^ 1] - pw[a])
    else:
        rest, fits = (n.view["tags trees"][1]["to"][2] - kept["want"])[:LP, 0] % q, lambda a: (pw[a ^ 1] - pw[a]) % q
    return [a for a in range(N_) if np.array_equal(rest, fits(a))] == [h.last.u[0]]


def same_call(n):
    """Two batches on one call of the extension. False trees in the second show its places, and the corrected choices those of the first."""
    n, h, c = two(n)
    n.batch(S2, "P")
    first, said, kept = h.last, n.view["choices"][1]["to"][2], {}
    c.lie["out trees"] = lambda out, b: dict(to={1: [x | dict(last=plus(x["last"], (slice(None), 0), 1)) for x in out["to"][1]]})
    c.lie["expect trees"] = lambda x, b, j: kept.setdefault("want", x)
    n.batch(S2, "P", until="tags trees")
    if "want" not in kept or not h.attempts:
        return False
    pw, rest = powers(c.last.rho, N_), (n.view["tags trees"][1]["to"][2] - kept["want"])[:, 0].reshape(-1, LP) % q
    place = [next(a for a in range(N_) if np.array_equal(y, (pw[a ^ 1] - pw[a]) % q)) for y in rest]
    flips = (said ^ n.view["choices"][1]["to"][2]) @ (1 << np.arange(DEPTH - 1, -1, -1))
    return np.array_equal(np.array(place) ^ flips, first.u)


def two_calls(n):
    """Two parts call the VOLE under one tweak. The corrections then differ as the values do."""
    n, h, c = two(n)
    n.batch(S2, "L2", until="vole fix @1")
    x, y = h.last.drawn
    first, second = (n.view[k][1]["to"][2][0, :len(y)] for k in ("vole fix", "vole fix @1"))
    return np.array_equal((first - second) % q, (x[:len(y)] - y) % q)


def tag_key(c, b, i, offset):
    """With the offset of the builder the owner grows the whole tree, and reads the key of tags."""
    M = b.strings[1]["M"][i]
    K = [m ^ (1 - (int(b.u[i]) >> (DEPTH - 1 - l) & 1)) * offset for l, m in enumerate(M)]
    leaves = grow(b.tw(1, 2, i), offset, K, N_, b.whole, np.zeros(2, np.int64))[0]
    return (b.pay.M[1][i] - b.sent[1][i]["fix"] - leaves.sum(0)) * inv(b.v[i]) % q


def offset(n, how):
    """Two trees under one tweak, with one hidden node, or a path into the padding."""
    n, h, c = two(n)
    c.lie["strings"] = lambda _, b, j: {(0, 0): 77, (1, 0): 77}
    go = lambda places, **more: (c.lie.update(places=lambda u, b: np.concatenate([places, u[len(places):]])), n.batch(S2, until="product", **more), c.last)[2]
    if how == "trees":
        a = b = go([0, 16])
        i = 1
    elif how in ("cut", "fix"):
        b = go([56])
        if how == "fix":
            leaves = unfold(b.tw(1, 2, 0), 56, b.strings[1]["M"][0], b.sent[1][0], N_, b.whole, b.pay.M[1][0])[0]
            return np.array_equal((b.pay.M[1][0] - b.sent[1][0]["fix"] - leaves[:N_].sum(0)) * inv(b.v[0]) % q, h.delta)
        word = b.sent[1][0]["words"][0]
        return isinstance(word, tuple) and np.array_equal(tag_key(c, b, 0, b.nodes[1][0][1][2] ^ word[0] ^ word[1] ^ 77), h.delta)
    else:
        stale = hooks(hello=lambda j, m: dict(all={l: (x[0], 1, x[2]) for l, x in m["all"].items()})) if how == "entry" else None
        a, b, i = go([0], counts=1), go([16], counts=1, on=stale), 0
        if not hasattr(b, "nodes"):
            return False
    return np.array_equal(tag_key(c, b, i, a.nodes[1][0][1][1] ^ b.nodes[1][i][1][0] ^ 77), h.delta)


def guess_digits(n):
    """Each call of the VOLE tests one digit of the key of tags."""
    n, h, c = two(n)
    found = []
    for l in range(12):
        for g in range(16):
            c.lie["out vole fix"] = lambda out, b: dict(to={1: plus(out["to"][1], (l, 0), 1)})
            c.lie["out vole tie"] = lambda out, b: dict(to={1: (out["to"][1][0], plus(out["to"][1][1], l, g * draw(b.coins["vole@0"][1], 1, 2)[0]))})
            before = len(n.refused)
            n.batch(S2, until="cot")
            if len(n.refused) == before:
                found.append(g)
                break
    return len(found) == 12 and np.array_equal(mm(found, GADGET), h.delta)


def padless(n, where):
    """The sum that a check opens is a linear form in the values of its sender."""
    n, h, c = two(n, 1)
    if where == "vole":
        n.batch(S2, until="cot")
        x = np.concatenate([h.last.pay.x, h.last.pool.x])
        return np.array_equal(n.view["vole tie"][2]["to"][1][0], mm(x, draw(coin(c, "vole@0")[2], len(x), 2)))
    n.batch(S2, "P", until="encoded pay")
    return np.array_equal(n.view["tie pay"][2]["to"][1][0], mm(h.last.v[:W_], draw(coin(c, "tie/pay@0")[2], W_, 2)))


def short(n):
    """The sender asks for an encoding of one digit. The payloads of the receiver then lie in a list of 16."""
    n, h, c = two(n)
    c.lie["out digits pay"] = lambda out, b: dict(ideal={1: out["ideal"][1] | dict(asked=1)})
    n.batch(S2, "P", until="commit point@0")
    g, shown = c.last.encoded[1]
    return any(np.array_equal((shown + g[:, 0] * d) % q, h.last.v[:W_]) for d in range(16))


def untied(n, how):
    """The partner multiplies with another payload than it tagged, in all products and row checks alike. The share of W then shows a value of the noise that is no lane."""
    n, h, c = two(n)
    on, kept, more, points = {}, {}, np.eye(W_, dtype=np.int64)[0], c.points
    def payloads(v, b, j):      # in place, so that its own products read the new payload too
        v[:] = (v + more) % q
        return v
    def moved(b, r, sets=3):
        V = points(b, r, sets)
        if sets == 1:      # a vector of the row checks
            d = (more[:, None] * powers(r, N_)[b.u[:W_]] % q).ravel()
            kept.setdefault("shifts", [more]).append(d)
            V = Auth(V.x + d, V.M, V.K, V.c)
        return V
    c.lie["payloads"], c.points = payloads, moved
    for i, use in enumerate(["pay"] + ["row%d" % k for k in range(LP)]):
        def shift(b, i=i, use=use):      # what the new payload adds to the sum of this tie
            d = kept.get("shifts", [more])[i]
            return mm(d, draw(b.coins["tie/%s@0" % use][1], len(d), 2))
        if how != "tags":      # it opens the sum of the tagged vector
            c.lie["out tie " + use] = lambda out, b, shift=shift: dict(to={1: ((out["to"][1][0] - shift(b)) % q,) + out["to"][1][1:]})
        if how == "early":      # the corrections of the pad take the shift back
            on["digits_" + use] = lambda j, m, use=use: m | dict(early="tie/" + use)
            c.lie["out digits fix " + use] = lambda out, b, shift=shift: dict(to={1: plus(out["to"][1], (slice(None), slice(-2, None)), -shift(b))})
    c.lie["share W@final0"] = lambda x, b, V: kept.setdefault("W", V).x
    n.batch(S2, "P", on=hooks(**on))
    if "W" not in kept:
        return False
    b, r, point = c.last, draw(H(coin(c, "r1@0"), 0), 2), np.zeros((W_, N_), np.int64)
    point[np.arange(W_), b.u[:W_]] = more
    e = np.array([mm(c.column(b, r, z), point.ravel()) for z in range(T_)])
    form = lambda x: kmul(b.wt, kmul(e, x.reshape(T_, 2))).sum(0) % q
    W = n.view["W@final0"][1]["all"] + kept["W"].x + kept["W"].c
    return form(h.last.tested.x).any() and np.array_equal((W - form(e) - 2 * form(b.tested.x)) % q, 2 * form(h.last.tested.x) % q)


def other(n, how):
    """Moves on the check of the VOLE, on the row checks and on the form of a square, which a later check refuses too. True if h passes the batch."""
    n, h, c = two(n)
    on, plan = {}, "P" if how == "early chi" else "L"
    ker = lambda b, use, count: solve(draw(b.coins[use][1], count, 2).T)[0]
    if how == "vole":
        c.lie["out vole fix"] = lambda out, b: dict(to={1: plus(out["to"][1], (0, 0), 1)})
    if how in ("bit", "spare"):      # a value that is no square
        at = [0 if how == "bit" else PAIRS - 2]
        on = dict(r1_0=lambda j, m: dict(sum=plus(m["sum"], at, scale(m["sum"][at], [1], False))))
    if how == "early vole":      # false corrections on one digit, which the weights cancel
        on = dict(vole=lambda j, m: m | dict(early="vole"))
        c.lie["out vole fix"] = lambda out, b: dict(to={1: plus(out["to"][1], (0, slice(0, 3)), ker(b, "vole@0", 3))})
    if how == "early chi":      # errors along one row, which its weights cancel
        on = dict(encoded_pay=lambda j, m: m | dict(early="chi"))
        c.lie["places"] = lambda u, b: np.concatenate([[u[0]] * W_, u[W_:]])
        c.lie["leaf error"] = lambda zero, b, j: plus(zero, (slice(None), 0, 0), solve(draw(b.coins["chi@0"][1], 2, W_, LP)[0].T)[0])
    return 1 in n.batch(S2, plan, on=hooks(**on))
