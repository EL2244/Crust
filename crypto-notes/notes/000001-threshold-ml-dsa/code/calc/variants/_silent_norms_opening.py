"""The last steps of a hidden opening for silent_norms_inputs.py: rows of a Reed-Solomon code over GF(2^18), a real hash tree, real tags and coins.
A table has four rows of eight values. A row takes twelve random symbols for each of three openings, and an opening shows twelve of 176 columns.
An opening joins two claims that read the same places of the rows, so no rounds are needed. The rounds and the switch do not run."""
from _silent_norms_base import *
from _silent_norms_fields import *
from _silent_norms_fields import _prod, xor

R, M, COLS, OPEN = 4, 8, 12, 3
KK = M + COLS * OPEN
AT, ON = EXP[1:KK + 1], EXP[100:100 + 4 * KK]
CODE = np.array([lagrange(AT, x) for x in ON])
randL = lambda g, *shape: g.integers(0, ORD + 1, shape)
encode = lambda row: xor(mul(CODE, row[..., None, :]), -1) if row.shape[-1] == KK else row[KK:]      # a row comes as k values; a longer one also lists its columns
value = lambda b, row: xor(mul(b, row[..., :M]), -1)


def tree(name, leaves):
    levels = [leaves + [b""] * (256 - len(leaves))]
    while len(levels[-1]) > 1:
        x = levels[-1]
        levels.append([H("node", name, len(levels), i, x[2 * i], x[2 * i + 1]) for i in range(len(x) // 2)])
    return levels


class Side(Member):
    """Place 0 owns the table and place 1 verifies."""

    def start(s, d=None):
        s.ses = dict(name=b"s", dead=False, me=s.name, lk={0: b"0", 1: b"1"}, d=d)
        s.lk, s.lie = s.ses["lk"][s.name], {}
        s.ctxs = {b"v": dict(name=b"v", ses=s.ses, me=s.name, rest=[1 - s.name], coins={}, done=set(), opened=0)}

    def waits(s, c, use):
        if use[0] in "jbc":
            s.need(**{dict(j="claims_before_join", b="values_before_beta", c="rows_before_columns")[use[0]]: (dict(j="claims", b="bound", c="rows")[use[0]], use[1]) in c["done"]})

    def tagged(s, key):
        x, k = (int(v) for v in randL(stream(H("mask", s.net.salt), key), 2))
        return (x, k ^ mul(s.net.d, x)) if s.name == 0 else k

    def maps(s, c, i): return randL(stream(s.coin(c, ("r", i))), 2 * R + M)
    def joint(s, c, i): return randL(stream(s.coin(c, ("j", i))), 2) & (ORD if s.form("weights in L") else 1)
    def point(s, c, i): return np.append(xor(mul(s.joint(c, i)[:, None], s.maps(c, i)[:2 * R].reshape(2, R))), s.maps(c, i)[2 * R:])
    def beta(s, c, i, named): return named if named is not None and not s.form("beta formed") else next(x for x in randL(stream(s.coin(c, ("b", i))), 9) if x)
    def columns(s, c, i, named): return named if named is not None and not s.form("columns formed") else sorted(stream(s.coin(c, ("c", i))).choice(4 * KK, COLS, replace=False).tolist())

    @step()
    def commit(s):
        c, g = s.ctxs[b"v"], s.net.rng
        c["rows"] = randL(g, R + OPEN + 1, KK)                                                    # the table, one codeword for each opening, one for the test row
        c["word"], c["salt"] = encode(c["rows"]) ^ s.lie.get("far", 0), [s.fresh() for _ in ON]
        c["tree"] = tree(b"v", [H("leaf", b"v", i, c["salt"][i], c["word"][:, i]) for i in range(len(ON))])
        c["done"].add("root")
        return c["tree"][-1][0]

    @step("root")
    def hold(s, root):
        c = s.ctxs[b"v"]
        if "root" in c["done"]:
            raise Refused("twice")
        c["root"] = root
        c["done"].add("root")
        return True

    @step("again")
    def test_row(s, again):
        c = s.ctx(b"v")
        w = randL(stream(s.coin(c, ("t", again))), R + OPEN)
        s.need(test_row_once="test" not in c["done"])
        c["done"].add("test")
        return xor(mul(w[:, None], c["rows"][:-1])) ^ c["rows"][-1]

    @step("i")
    def claim(s, i):
        c = s.ctx(b"v")
        x = s.maps(c, i)
        if ("claims", i) in c["done"]:
            raise Refused("twice")
        c["done"].add(("claims", i))
        return [value(x[2 * R:], xor(mul(x[k * R:k * R + R, None], c["rows"][:R]))) ^ s.tagged((i, "claim", k))[0] ^ e for k, e in enumerate(s.lie.get("claims", (0, 0)))]

    @step("i", "claims")
    def claimed(s, i, claims):
        c = s.ctx(b"v")
        if ("claims", i) in c["done"]:
            raise Refused("twice")
        c["done"].add(("claims", i))
        c["claims", i] = claims
        return True

    @step("i")
    def bind(s, i):
        c = s.ctx(b"v")
        p = s.point(c, i)
        if ("bound", i) in c["done"]:
            raise Refused("twice")
        s.need(three_openings=i in range(OPEN))
        c["done"].add(("bound", i))
        c["v", i], c["M", i] = xor(mul(p[:R, None], c["rows"][:R])), c["rows"][R + i % OPEN]
        return [value(p[R:], x) ^ s.tagged((i, k))[0] ^ e for k, (x, e) in enumerate(zip((c["v", i], c["M", i]), s.lie.get("values", (0, 0))))]

    @step("i", "bound")
    def take(s, i, bound):
        c = s.ctx(b"v")
        if ("bound", i) in c["done"]:
            raise Refused("twice")
        s.need(three_openings=i in range(OPEN))
        c["done"].add(("bound", i))
        c["y", i] = bound
        return True

    @step("i", "beta?")
    def row(s, i, beta=None):
        c = s.ctx(b"v")
        b = s.beta(c, i, beta)
        if ("rows", i) in c["done"] or ("bound", i) not in c["done"]:
            raise Refused("order")
        c["done"].add(("rows", i))
        s.send(s.ses, 1, ("tag", i), (s.tagged((i, 0))[1] ^ mul(b, s.tagged((i, 1))[1]), s.tagged((i, 0))[1] ^ xor([mul(w, s.tagged((i, "claim", k))[1]) for k, w in enumerate(s.joint(c, i))])))
        return c["v", i] ^ mul(b, c["M", i])

    @step("i", "row", "test", "beta?")
    def rows(s, i, row, test, beta=None):
        c = s.ctx(b"v")
        b, p, y, tag = c.setdefault(("beta", i), s.beta(c, i, beta)), s.point(c, i), s.held(c, ("y", i)), s.heard(s.ses, 0, ("tag", i))
        s.need(rows_once=("rows", i) not in c["done"], degree=len(row) == len(test) == KK)
        w, x = s.joint(c, i), s.held(c, ("claims", i))
        s.check(s.ses, relation=tag[0] == s.tagged((i, 0)) ^ mul(b, s.tagged((i, 1))) ^ mul(s.ses["d"], value(p[R:], row) ^ y[0] ^ mul(b, y[1]))
                and tag[1] == s.tagged((i, 0)) ^ xor([mul(w[k], s.tagged((i, "claim", k))) for k in (0, 1)]) ^ mul(s.ses["d"], y[0] ^ xor(mul(w, np.array(x)))))
        c["done"].add(("rows", i))
        c["row", i], c["test"] = row, c.get("test", test)
        return True

    @step("i", "named?")
    def show(s, i, named=None):
        c = s.ctx(b"v")
        at = s.columns(c, i, named)
        s.need(one_set=("shown", i) not in c["done"])
        c["done"].add(("shown", i))
        return {x: (c["word"][:, x], c["salt"][x], [lev[x >> k ^ 1] for k, lev in enumerate(c["tree"][:-1])]) for x in at}

    @step("i", "cols", "root?", "named?")
    def verdict(s, i, cols, root=None, named=None):
        c = s.ctx(b"v")
        at, b, p, w = s.columns(c, i, named), s.held(c, ("beta", i)), s.point(c, i), randL(stream(s.coin(c, ("t", 0))), R + OPEN)
        row, test = encode(s.held(c, ("row", i))), encode(c["test"])
        if sorted(cols) != at:
            raise Refused("fields")

        def up(x):
            h = H("leaf", b"v", x, cols[x][1], cols[x][0])
            for k, o in enumerate(cols[x][2]):
                h = H("node", b"v", k + 1, x >> k + 1, *((o, h) if x >> k & 1 else (h, o)))
            return h
        s.check(s.ses, paths=all(up(x) == (root if root and not s.keeps("root from memory") else c["root"]) for x in at), row_fits=all(row[x] == xor(mul(p[:R], cols[x][0][:R])) ^ mul(b, cols[x][0][R + i % OPEN]) for x in at),
                test_row_fits=all(test[x] == xor(mul(w, cols[x][0][:-1])) ^ cols[x][0][-1] for x in at))
        return True


def begin(net, corrupt, lie=None):
    net.salt, net.d = net.rng.bytes(8), int(net.rng.integers(1, ORD))
    ps = {j: Side(net, j, j == corrupt) for j in (0, 1)}
    ps[0].start(), ps[1].start(net.d)
    ps[0].lie |= lie or {}
    ps[1].hold(root=ps[0].commit())
    toss(ps, b"v", ("t", 0))
    return ps, ps[0].test_row(again=0)


def opening(ps, test, i, how=None):
    """One opening. Gives the verdict, the row and the columns. A corrupt owner binds a false claim."""
    o, v, c = ps[0], ps[1], ps[0].ctxs[b"v"]
    coin = lambda u: toss(ps, b"v", (u, i))
    if not coin("r") or how == "join first" and not coin("j"):
        return None
    if o.corrupt:
        o.lie["claims"] = o.joint(c, i)[::-1] if how == "join first" else np.array([5, 0])
    if not v.claimed(i=i, claims=o.claim(i=i)) or how != "join first" and not coin("j") or how == "beta first" and not coin("b"):
        return None
    p, beta = o.point(c, i), {"beta zero": dict(beta=0), "beta one": dict(beta=1)}.get(how, {})
    err = xor(mul(o.joint(c, i), o.lie.get("claims", 0)))
    if o.corrupt:
        o.lie["values"] = err, mul(err, inv(o.beta(c, i, None))) if how == "beta first" else err * (how == "beta one")
    bound = o.bind(i=i)
    if bound is None or not v.take(i=i, bound=bound) or how != "beta first" and not coin("b") or how == "columns first" and not coin("c"):
        return None
    row = o.row(i=i, **beta)

    def move(cols):      # a codeword that moves the value by err and is zero on twelve columns
        e = np.array([_prod([x ^ ON[k] for k in cols]) for x in AT])
        return mul(e, mul(err, inv(value(p[R:], e))))
    e = move(o.columns(c, i, None) if how == "columns first" else range(COLS)) * (how in ("columns first", "named", "row", "forged", "root", "long", "far", "again"))
    sent = np.append(row ^ e, encode(row)) if how == "long" else row ^ e
    if not v.rows(i=i, row=sent, test=test, **beta) or how != "columns first" and not coin("c"):
        return None
    if how == "again" and not v.rows(i=i, row=row ^ move(o.columns(c, i, None)), test=test):
        return None
    named, more = dict(named=list(range(COLS))) if how == "named" else {}, {}
    cols = o.show(i=i, **named)
    if how in ("forged", "root"):
        f = mul(encode(e), inv(p[0]))
        c["word"][0] ^= f
        c["word"][-1] ^= mul(f, randL(stream(o.coin(c, ("t", 0))), R + OPEN)[0])
        if how == "root":
            c["tree"] = tree(b"v", [H("leaf", b"v", x, c["salt"][x], c["word"][:, x]) for x in range(len(ON))])
            more = dict(root=c["tree"][-1][0])
        cols = {x: (c["word"][:, x], c["salt"][x], [lev[x >> k ^ 1] for k, lev in enumerate(c["tree"][:-1])]) for x in cols}
    return dict(ok=v.verdict(i=i, cols=cols, **more, **named), row=row, cols=cols, p=p, beta=o.beta(c, i, None))


def false_value(net, how):
    far = np.zeros((R + OPEN + 1, 4 * KK), np.int64)
    far[0, ::2] = 9 * (how == "far")
    out = opening(*begin(net, 0, dict(far=far)), 0, how)
    return bool(out and out["ok"])


def table_shows(net, how):
    ps, test = begin(net, 1)
    o, c = ps[0], ps[0].ctxs[b"v"]
    if how == "beta zero":
        out = opening(ps, test, 0, how)
        return bool(out and (out["row"] == c["v", 0]).all())
    outs = [x for i in range(6 if how == "more" else OPEN) for x in [opening(ps, test, i)] if x]
    if how == "test":
        toss(ps, b"v", ("t", 1))
        again, w = o.test_row(again=1), xor([randL(stream(o.coin(c, ("t", k))), R + OPEN) for k in (0, 1)])
        if again is None:
            return False
        f = [mul(w[R + i], inv(x["beta"])) for i, x in enumerate(outs)]
        weights = w[:R] ^ xor([mul(a, x["p"][:R]) for a, x in zip(f, outs)])
        return (test ^ again ^ xor([mul(a, x["row"]) for a, x in zip(f, outs)]) == xor(mul(weights[:, None], c["rows"][:R]))).all()
    cols = {x: y for out in outs for x, y in out["cols"].items()}
    if how == "sets":
        [cols.update(o.show(i=0, named=list(range(k, k + COLS))) or {}) for k in (0, COLS, 2 * COLS, 3 * COLS)]
    at = sorted(cols)[:KK]
    return len(at) == KK and all(xor(mul(lagrange(ON[at], AT[m]), np.array([cols[x][0][0] for x in at]))) == c["rows"][0, m] for m in range(M))


def honest_openings(net):
    ps, test = begin(net, None)
    return all(opening(ps, test, i)["ok"] for i in range(OPEN)) and not net.refused
