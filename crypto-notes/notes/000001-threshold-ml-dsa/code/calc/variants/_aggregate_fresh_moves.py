"""Provers, scenes and judges for the toy on aggregates against precomputation."""
from _aggregate_fresh_parties import *

TEXT, MANY, OLD, ANY, OTHER = b"never signed", 58, flow(32, "a salt of the forger"), flow(32, "any digest"), flow(64, "any name")


class Scene:
    """A check, and beside it a prover with its mirror. Both take the same trusted inputs."""

    def __init__(s, n, form, nr=1, source=False):
        s.n, s.form, s.nr, n.nr, s.source, s.sigs = n, form, nr, nr, source and Source(n), dict([FIXED_ROW])
        s.check, s.mirror = (kind(n, form, nr, source and s.source.vk) for kind in (Check, Mirror))

    def both(s, step, **msg): return [getattr(p, step)(**msg) for p in (s.check, s.mirror)][0]

    def hold(s, count=128):
        """The trusted source draws table and name after the advice. With this premise dropped it hands out the constant table, and the world plants there if it can."""
        while not s.n.plant(seed := s.n.rng.bytes(32), s.n.guess) and not s.n.table(seed, 128)[1]:
            pass
        seed = seed if s.n.on("table drawn after the advice") else b"constant"
        s.n.plant(seed, s.n.guess)
        word = lambda name, table: dict(name=name, table=table, said=s.n.sign(s.n.giver[0], name, table))
        s.both("take", **word(s.n.rng.bytes(64), s.n.table(seed, count)[0]))
        if not s.n.on("one draw for all"):
            s.mirror.take(**word(s.n.rng.bytes(64), s.n.table(s.n.rng.bytes(32), count)[0]))

    def sign(s, pk, m, counted=True):
        n = s.n
        s.sigs[m if s.form == "named" else record(n, pk, m)] = n.signs(pk, m, counted) if pk in n.keys else own_sign(pk, n.mu(n.tr(pk), m))
        return pk, m

    def true_rows(s, c, recs): return [(row, s.sigs.get(r, FIXED_ROW[1])) for r, row in zip(recs, laid(s.n, recs, s.form == "named"))]  # with no signature at hand, one that belongs to another record
    def fixed_rows(s, c, recs): return [FIXED_ROW] * len(recs)

    def submit(s, system, body, rows=None, witness={}, after=None, pick=None, tree=None, head=None, table=None, **more):
        """Proves, folds and calls the check. after may change the body once the coins are drawn, and tree is a false tree over the table."""
        n, (form, S, k) = s.n, system
        blank = dict(points=[1] * k, claims=[((), 0)] * len(body["maps"]), acc=(), proof=b"")
        body = {x: blank[x] for x in dict(keys="claims acc", held="points claims acc", named="acc").get(form, "points").split() + ["proof"]} | body
        if not (seen := s.mirror.verify(system=system, body=body)):
            return s.check.verify(system=system, body=body)
        ident, x, tables = seen
        if form == "keys":
            table = table or s.mirror.kept[s.mirror.filed(x["proofs"][0]["name"], x["proofs"][0]["count"])][0]
        elif form == "held":
            table = s.mirror.kept["held"][1]
            cut = n.on("claim on the used positions")
        elif form == "named":
            table = [g for _, g in head]
        else:
            table, *true = build(n, ident, x["proofs"][0]["salt"], S)[2:] if form == "period" else (n.table(b"constant", S)[0], *constant(n, S)[:2])
            tree, head = tree or true
        proofs = []
        for c, (y, recs) in enumerate(zip(x["proofs"][:k], tables)):
            w = y | witness
            used = y.get("used") or [j < w["count"] for j in range(S)]
            proofs.append(witness | prove(n, w["salt"], S, head or w["name"], used, w["md"], (rows or s.true_rows)(c, recs), table[:y["count"]] if form == "held" and cut else table, form in ("keys", "held"), tree,
                                          form == "named" and [pk for pk, _ in head], pick and (lambda u, rows: pick(u, rows, recs))))
        acc = lambda: fold(n, more.get("fold", x.get("fold")), [y["md"] for y in x["proofs"][:k]], [(p["u"], p["v"]) for p in proofs])
        body |= {key: v for key, v in dict(points=[p["u"] for p in proofs], claims=[(p["pt"], p["A"]) for p in (proofs * 2)[:len(body["maps"])]], acc=acc() if folded(n, form) else ()).items() if key in body}
        if after:
            body |= after(body, proofs, tables, table[:len(tables[0])] if form == "held" and cut else table)
        ident, x, _ = s.mirror.verify(system=system, body=body)
        if folded(n, form):
            body["acc"] = x["acc"] = acc()
        return s.check.verify(system=system, body=body | dict(proof=outer(n, system, ident, x, proofs, **more)))


def between(n, low, high, count):
    low, high = (int.from_bytes(x, "big") for x in (low, high))
    return [(low + 1 + int.from_bytes(n.rng.bytes(70), "big") % (high - low - 1)).to_bytes(64, "big") for _ in range(count)]


def list_of(n, trs, size, nr=1, below=None, more=()):
    """A rising list that holds these hashes, filled with strings that are the hash of no known key. below of them come before the first hash. No matrix of its table is missing."""
    while True:
        count, low, high = size - len(trs) - len(more), bytes(64), b"\xff" * 64
        L = sorted([*trs, *more, *(between(n, low, high, count) if below is None else between(n, low, trs[0], below) + between(n, trs[-1], high, count - below))])
        if n.table(named_by(n, L)[0], width(size, nr))[1]:
            return L


def short_at(n, tr):
    """A search for a list whose table lacks the matrix at the position of this hash."""
    L = list_of(n, [tr], 60, below=9)
    while len(n.stream(named_by(n, L)[0], 9)) == ROWS:
        L[-1:] = between(n, L[-2], b"\xff" * 64, 1)
    return L


def on_keys(s, entries, size=60, S=64, L=None, maps=None, places={}, copies={}, below=None, k=None, **more):
    L = L or list_of(s.n, sorted({s.n.tr(pk) for pk, _ in entries}), size, s.nr, below)
    maps = maps or [list(range(len(entries)))]
    return s.submit(("keys", S, k or len(maps)), dict(L=L, entries=entries, maps=maps, places=places) | copies, **more)


def on_lists(s, entries, S=64, maps=None, form=None, copies={}, **more):
    maps, form = maps or [list(range(len(entries)))], form or s.form
    return s.submit((form, S, len(maps)), dict(entries=entries, maps=maps) | (dict(period=s.n.now) if form == "period" else {}) | copies, **more)


def returned(n, out, m=TEXT): return bool(out) and (n.victim, m) in out[0] and (n.victim, m) not in n.signed
def decoded(n, out, m=TEXT): return any(stock(n.victim, m, n.decode(pf["D"])) for pf in n.log[out[1]])
def forged(n, s, out, m=TEXT): return returned(n, out, m) and not any(stock(n.victim, m, sig) for sig in s.sigs.values())
def hidden(n, out): return returned(n, out) and not decoded(n, out)
def strangers(n, count=MANY): return [n.rng.bytes(1952) for _ in range(count)]


def two_rows(n, salt):
    """Advice: two values of mu under a key of the forger, with one signature and one digest of the row under this salt."""
    pk, a, b = own_key("forger"), n.rng.bytes(64), n.rng.bytes(64)
    rows = [(pk + mu, own_sign(pk, a)) for mu in (a, b)]
    n.store("ct", a, (pk, b))
    n.store("in", (salt, "row", rows[0]), (salt, "row", rows[1]), salt)

    def pick(u, now, recs):
        unit = lambda j: value(u, [NONE] * j + [xor(rows[0][0], rows[1][0])])
        turn = solve([unit(j) for j in range(len(recs))], value(u, recs) ^ value(u, [r for r, _ in now]))
        return [rows[1] if j in turn else r for j, r in enumerate(now)]
    return dict(rows=lambda c, recs: [rows[0]] * len(recs), pick=pick)


def two_keys(n, salt, one_tr=True):
    """Advice: two keys with one digest under this salt, and with one tr or with two heads of messages that leave one state."""
    a, b = strangers(n, 2)
    n.store("in", (salt, "kd", a), (salt, "kd", b), salt)
    n.store("tr", a, (b,)) if one_tr else n.store("head", (n.tr(a), b"a"), (n.tr(b), b"b"))
    return a, b


def false_tree(n, salt, S):
    row = 5, [1, 2, 3, 4, 5]
    cap = [n.Hin(salt, "row of the table", row)] * (4 * S)
    return ([row] * (4 * S), cap), n.Hin(salt, "top", S, cap)


def second_preimage(n, name, salt, S, const=False):
    """Advice: a tree whose rows all carry one point, with the root of the true tree."""
    under = salt if not const and n.on("tree under the salt") else SALT0
    tree, _ = false_tree(n, under, S)
    n.store("in", (under, "top", S, n.tree(under, n.table(name, S)[0])[1]), (under, "top", S, tree[1]), name, salt)
    return tree


def late(s, system, field, choices, c=0):
    """After the coins, picks one of two values for each of these places of a field of the body, so that the test on the entries passes."""
    def after(body, proofs, tables, table):
        us, g = (body["acc"][:2] if body.get("acc") else (body["points"], 1))
        def gap(turn):
            now = dict(body[field]) if isinstance(body[field], dict) else list(body[field])
            for i, (key, two) in enumerate(choices):
                now[key] = two[i in turn]
            recs = s.mirror.verify(system=system, body=body | {field: now})[2]
            return now, functools.reduce(lambda a, t: mul(a, g) ^ value(*t[:2]) ^ t[2]["v"], reversed(list(zip(us, recs, proofs))), 0)
        start = gap(())[1]
        return {field: gap(solve([gap({i})[1] ^ start for i in range(len(choices))], start))[0]}
    return after
