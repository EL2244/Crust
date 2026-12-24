"""Processes of earned_nearer_present_toy.py: a menu of rows on one key on small groups, a credit for each row, and weights by the size of the set."""
from copy import copy as twin
from functools import lru_cache
from itertools import combinations
from math import lcm, sqrt

import numpy as np

from _glaze_groups import key_of
from _inputs_kit import H, step
from _rime_capped_parts import Q, mat_vec, weigh
from _rime_earned_dealt import P1, copy, draw, drawn, rest, tag
from _rime_earned_members import Groups, Member, Session
from _rime_earned_parties import Process
from _rime_earned_public import ML, RHO, ROWS, Key, Z, row, values

WIDE, NARROW, LARGE = (106000, 36000, 16000, 55000), (106000, 34000, 15000, 55000), (118000, 40000, 21000, 65000)
line = lambda size, n, widths, m, M, K, D, cap, pick, centres: ("menu", 87, size, n, widths, m, (0.7, 0.45), 0, M, K, D, cap, pick, centres)
# the third field is the size of a row. Rows 20 to 29 sign, and rows 60 to 69 serve the plays
ROWS.update({20: line(7, 10, WIDE, 34, 1.2, 2, 3, 24, (8, 7), 8), 21: line(8, 10, WIDE, 34, 1.14, 2, 2, 24, (8, 7), 8), 22: line(10, 10, WIDE, 34, 1.1, 2, 2, 24, (8, 7), 8),
             23: line(8, 10, WIDE, 34, 1.28, 3, 5, 24, (8, 5), 8), 24: line(7, 10, WIDE, 34, 1.18, 2, 3, 24, (8, 7), 8),
             25: line(17, 25, (118000, 42000, 20000, 65000), 41, 1.27, 24, 56, 448, (5, 4), 8), 26: line(18, 25, (118000, 42000, 22000, 65000), 41, 1.2, 12, 24, 448, (4, 3), 8),
             27: line(19, 25, LARGE, 34, 1.16, 8, 16, 448, (4, 3), 8), 28: line(21, 25, LARGE, 34, 1.12, 5, 10, 448, (4, 3), 8), 29: line(25, 25, (118000, 38000, 21000, 65000), 34, 1.08, 3, 6, 448, (4, 3), 8),
             60: line(7, 10, NARROW, 27, 1.28, 8, 8, 32, (1, 1), 1), 61: line(8, 10, NARROW, 27, 1.12, 8, 1, 32, (1, 1), 1), 62: line(10, 10, NARROW, 27, 1.05, 16, 8, 32, (1, 1), 1),
             63: line(7, 10, NARROW, 27, 1.28, 8, 1, 32, (1, 1), 1), 64: line(6, 10, NARROW, 27, 1.28, 8, 8, 32, (1, 1), 1), 65: line(8, 10, NARROW, 27, 1.08, 8, 1, 32, (1, 1), 1),
             67: line(7, 10, NARROW, 27, 1.03, 4, 1, 24, (1, 1), 1), 68: line(8, 10, NARROW, 27, 1.03, 4, 1, 24, (1, 1), 1), 69: line(8, 10, (106000, 28000, 15000, 55000), 27, 1.03, 4, 1, 24, (1, 1), 1)})
# a menu: T, N, the size of a group, rows. Menu 5 is that of a faulty build
MENUS = {1: (7, 10, 2, (20, 21, 22)), 2: (7, 10, 3, (24, 23)), 3: (17, 25, 5, (25, 26, 27, 28, 29)), 4: (7, 10, 2, (60, 61, 62, 65)), 5: (7, 10, 2, (60, 64)), 6: (7, 10, 2, (67, 68))}
MINE = {"row of the menu", "sizes", "size at least", "size at most", "weights by size", "range by size", "D of the state", "K of the state", "kept row at Refine", "kept row at Sign", "cd names rows",
        "cd names weights", "view row", "rest under set", "per row"}


@lru_cache(None)
def sized(number):
    """A row whose variances are those of its size. T stays the threshold of the class."""
    r = row(number)
    r.size, r.T, r.resp = r.T, 7 if r.N == 10 else 17, r.n1 * 20 // 8
    return r


@lru_cache(None)
def numbers(menu, spoil=None):
    """The numbers of the class in integers, with weights for each size from T to N. spoil is a size whose weights a faulty build halves."""
    t, n, h, _ = MENUS[menu]
    c = key_of(t, n, h)
    unit = 2 ** 24 * lcm(*range(1, c.m + 1)) * lcm(*c.kappa.values())
    w = {a: {p: int(x * unit) // (2 if a == spoil else 1) for p, x in c.weights(a).items()} for a in range(t, n + 1)}
    return dict(h=h, steps={z: tuple(c.steps(z, x) for x in (0.7, 0.45)) for z in c.alpha}, w=w, unit=unit)


def at_size(nums, a): return {**nums, "w": nums["w"][max(a, min(nums["w"]))]}


def cd(menu, nums, build=(), rows=True, weights=True):
    """The digest of the class, with the record of each row and the weights of its size."""
    rs = [dict(build).get(a, a) for a in MENUS[menu][3]]
    return H("class", MENUS[menu][:3], P1, nums["steps"], [ROWS[a] for a in rs] if rows else (), [at_size(nums, ROWS[a][2])["w"] for a in rs] if weights else ())


class Menu(Key):
    """A deal for a menu. short names the parts that cd leaves out."""

    def __init__(k, menu, serial=0, short=()):
        t, n, h, rows = MENUS[menu]
        k.row = r = sized(rows[0])
        k.desc, k.nums, k.c, m = dict(form="menu", menu=menu, serial=serial), numbers(menu), key_of(t, n, h), n - t + 1
        k.ahat, k.dev = ML.expand_a(r.ps, RHO), np.repeat(r.dev, [r.n1, r.n2])
        sums = cd(menu, k.nums, (), "cd names rows" not in short, "cd names weights" not in short)
        key = H("deal", H("did", k.desc, sums))
        rec, seeds = dict(cd=sums, did=H("did", k.desc, sums), sid=H(key, "sid"), salt=H(key, "salt")), {g: H(key, 1, g) for g in combinations(range(n), h)}
        k.store = [dict(own=H(key, 1, (i,)), seeds={g: x for g, x in seeds.items() if i in g}, pair={l: H(key, 2, min(i, l), max(i, l)) for l in range(n) if l != i}) for i in range(n)]
        k.s = sum((copy(r, rec["salt"], rec["sid"], x["seeds"], x["own"], k.nums, (i,), (i,)) + draw(H(key, 3, i), *[8192 * m * m] * 2, r.n1, r.n2).astype(np.int64) + 16 * m) // (32 * m) for i, x in enumerate(k.store))
        k.f = [k.s[:r.n1] % P1] + [values(P1, r.n1, key, "shares", d) for d in range(1, t)]
        for i, x in enumerate(k.store):
            x["share"] = sum(c * pow(i + 1, d, P1) % P1 for d, c in enumerate(k.f)) % P1
        k.t1, k.t0 = ML.power2round((mat_vec(k.ahat, k.s[:r.n1] % Q, Z) + k.s[r.n1:]) % Q)
        k.pk = rec["pk"] = ML.pk_encode(RHO, k.t1)
        rec.update(t1=k.t1, t0=k.t0)
        k.record, k.gid = rec, H("id", rec)
        for i, x in enumerate(k.store):
            x["drawn"] = drawn(r, i, rec, x, at_size(k.nums, t))
            x["tag"] = tag(k.gid, i, x)
        k.a1, k.base, k.memo, k.true, k.views, k.menu = ML.columns(k.ahat)[1], -(k.t1 << 13) % Q, {}, {}, {}, menu
        k.m0, k.named = k.c.variance(t), rows[0]

    def at(k, number, build=()):
        """The key as a state reads it under this row."""
        real = dict(build).get(number, number)
        if (number, real) not in k.views:
            x = k.views[number, real] = twin(k)
            x.row, x.named, x.memo = sized(real), number, {}
            x.m0 = k.c.variance(max(x.row.size, x.row.T))
        return k.views[number, real]

    def truth(k, i, S):
        if (i, S) not in k.true:
            k.true[i, S] = rest(k.row, i, S, k.record, k.store[i], at_size(numbers(k.menu), len(S)))[0]
        return k.true[i, S]


deal = lru_cache(None)(Menu)


class Only(set):
    """The rules that a run met, among those that this toy adds."""
    def add(s, x): return super().add(x) if x in MINE else None


class Menus(Groups):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.shift, n.holders, n.lean, n.long, n.mixed = Only(), 0, set(), False, False, False

    def start(n, i, keys, corrupt=False, build=()):
        disk = n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={}, deals={}, sets=set(), desc={}))
        p = Signer(n, i, disk, corrupt, form="groups")
        p.build = build
        for k in keys:
            n.true[k.pk] = k
            if k.gid not in disk["deals"]:
                disk["desc"][k.gid] = k.desc
                p.take(kid=k.gid, **n.sealed(i, k))
            p.load(kid=k.gid)
        return p

    def over(n, i, k):
        """On some row the prices of the responses pass the attempts. A row outside the menu counts at the price of the menu's row of its size."""
        menu = {ROWS[a][2]: ROWS[a][10] for a in reversed(MENUS[k.menu][3])}
        price = lambda x: x.row.D if x.named in MENUS[k.menu][3] else menu[x.row.size]
        left = {}
        for g in (g for g in n.log.values() if (g["i"], g["key"].pk) == (i, k.pk)):
            left[g["key"].named] = left.get(g["key"].named, 0) + g["key"].row.K
        for tk, _, _ in n.given(i, k):
            left[n.log[tk]["key"].named] -= price(n.log[tk]["key"])
        return min(left.values(), default=0) < 0

    def joined(n):
        """Two holders answer one attempt of one session under unequal rows."""
        same = lambda a, b: n.log[a]["cm"] in n.log[b]["list"] and n.log[b]["cm"] in n.log[a]["list"]
        return any(a["i"] != b["i"] and (a["j"], a["ct"]) == (b["j"], b["ct"]) and same(a["tk"], b["tk"]) and n.log[a["tk"]]["key"].named != n.log[b["tk"]]["key"].named for a in n.out for b in n.out)


class Signer(Member):
    def keeps(s, rule): return rule != "size" and super().keeps(rule)      # two tests stand for the base's test of the size
    def numbers_of(s, menu): return numbers(menu, dict(s.build).get("halves"))      # a build may read another row for a number, or halve the weights of a size

    @step("kid", "record", "store", "dealer", "mac")
    def take(s, kid, record, store, dealer, mac):
        desc, s.taken = s.disk["desc"][kid], None
        t, n, _, rows = MENUS[desc["menu"]]
        sums = cd(desc["menu"], s.numbers_of(desc["menu"]), s.build, s.keeps("cd names rows"), s.keeps("cd names weights"))
        s.need(sizes=all(t <= ROWS[a][2] <= n for a in rows), version=desc["form"] == "menu", named_dealer=dealer == "named", keyed_tag=mac == H("deal", s.net.links.get((dealer, s.i)), record, store),
               kid=H("id", record) == kid, did=record["did"] == H("did", desc, sums), cd_equal=record["cd"] == sums)
        s.disk["deals"][kid] = record, store
        return True

    @step("kid")
    def load(s, kid):
        s.taken = None
        s.base(kid in s.disk["deals"] and kid not in s.keys)
        record, store = s.disk["deals"][kid]
        s.need(tag=store["tag"] == tag(kid, s.i, store))
        s.keys[kid] = k = s.net.true[record["pk"]]
        s.held = {**getattr(s, "held", {}), kid: dict(record=record, store=store, nums=s.numbers_of(k.menu), drawn=False)}
        s.disk["stores"][k.pk], s.notes = dict(own=H("own", kid, s.i, list(store["pair"].values()))), getattr(s, "notes", {})
        s.net.loaded[s.i, kid] = True
        return True

    @step("gid", "row")
    def commit(s, gid, row):
        s.taken = None
        s.base(gid in s.keys and row in ROWS and ROWS[row][0] == "menu" and ROWS[row][3] == s.keys[gid].row.N)
        k = s.keys[gid]
        s.need(row_of_the_menu=row in MENUS[k.menu][3])
        s.keys[gid] = k.at(row, s.build)
        try:
            return Process.commit.__wrapped__(s, gid)
        finally:
            s.keys[gid] = k

    def books(s, st, gid=None, account=None): return *super().books(st, gid, account), None if s.lax("per row") else st["key"].named

    def other(s, rule, cm, number):
        """The row that a step reads: that of the state, or one that the request names if the rule is dropped."""
        mine = s.find(cm)["key"]
        return mine.row if s.keeps(rule) or number is None else sized(number)

    @step("cm", "list", "total", "fd", "S", "size?", "row?")
    def open(s, cm, list, total, fd, S, size=None, row=None):
        st, more = s.find(cm), s.other("K of the state", cm, row).K
        k, s.taken = st["key"], cm
        s.need(size_at_least=len(S) >= k.row.size, size_at_most=len(S) <= k.row.size)
        s.asked, s.more = (k, S, s.own("weights by size", k.row.size, size)), more
        out = Process.open.__wrapped__(s, cm, list, total, fd, S)
        st["vw"] = H("view row", st["vw"], s.net.uses("view row", k.named))
        if not s.corrupt:
            s.net.log[st["tk"]]["vw"] = st["vw"]
        return out

    def earn(s, name, r, k=None):
        s.form_rest()
        s.put(name, min(r.cap, s.has(name) + s.more))

    def form_rest(s):
        (k, S, size), n = s.asked, s.net
        s.need(set_approval=(k.gid, S) in s.disk["sets"])
        if s.place(k, S) in s.rests:
            return
        h, r = s.held[k.gid], k.row
        s.need(drawn=lambda: h["drawn"] or drawn(r, s.i, h["record"], h["store"], at_size(h["nums"], r.T)) == h["store"]["drawn"])
        h["drawn"], nums = True, at_size(h["nums"], size)
        x = rest(r, s.i, S, h["record"], h["store"], nums)[0]
        x[0] += 0 if s.corrupt else n.shift
        s.need(range_test=(abs(x) <= 20 * k.dev * sqrt(s.own("range by size", k.m0, s.keys[k.gid].m0))).all())
        w = k.c.rest(s.i, S, nums["w"])
        s.rests[s.place(k, S)] = x
        s.notes[s.place(k, S)] = sum(a for (z, _), a in w.items() if set(z) <= n.holders), sum((a / nums["unit"]) ** 2 * float(k.c.alpha[len(z)]) for (z, _), a in w.items()), nums["unit"]

    def rest(s, k, S):
        x = super().rest(k, S)
        if not s.corrupt and s.net.holders:
            inner, var, unit = s.notes[s.place(k, S)]
            s.net.lean |= inner * len(set(S) & s.net.holders) != unit
            s.net.long |= var > 1.01 * k.m0
        return x

    def under(s, cm, f, **fields):
        """Runs a step with these values in place of those of the row."""
        st = s.states[cm]
        k = st["key"]
        if all(getattr(k.row, a) == x for a, x in fields.items()):
            return f()
        st["key"] = twin(k)
        st["key"].row = twin(k.row)
        st["key"].row.__dict__.update(fields)
        st["odd"] = True
        try:
            return f()
        finally:
            st["key"] = k

    @step("cm", "seeds", "named", "row?")
    def refine(s, cm, seeds, named, row=None):
        r, o = s.find(cm)["key"].row, s.other("kept row at Refine", cm, row)
        most = r.most2 if o is r else weigh(9.0 * r.fine, o.vb * (r.va - o.vb) / r.va, r.fine, np.empty(17))[1]
        return s.under(cm, lambda: Process.refine.__wrapped__(s, cm, seeds, named), vb=o.vb, most2=most)

    @step("cm", "seeds", "tags", "row?")
    def sign(s, cm, seeds, tags, row=None):
        o, s.named = s.other("kept row at Sign", cm, row), None
        st = s.states[cm]
        flags = s.under(cm, lambda: Process.sign.__wrapped__(s, cm, seeds, tags), M=o.M, v1=o.v1, va=o.va, vb=o.vb, vw=o.vw)
        s.net.mixed |= bool(flags) and st.get("odd", False) and not s.corrupt
        return flags

    @step("cm", "js", "row?")
    def respond(s, cm, js, row=None):
        if H(cm, js, None) in s.stored:
            return s.stored[H(cm, js, None)]
        odd, o = s.find(cm).get("odd"), s.other("D of the state", cm, row)
        out = s.under(cm, lambda: Member.respond.__wrapped__(s, cm, js), D=o.D)
        if cm in s.states:
            s.states[cm]["odd"] = odd
        return out


class Round(Session):
    """The coordinator names the row of the key that it was given."""

    def commit(x, to=None): return super().commit({p.i: {"row": x.k.named, **(to or {}).get(p.i, {})} for p in x.P})
