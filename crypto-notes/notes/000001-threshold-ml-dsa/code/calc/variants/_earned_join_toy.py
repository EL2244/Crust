"""Processes of earned_nearer_join_toy.py: a menu on chained seeds, with lists, checks and multipliers by row, several vectors in the file and a pick that ranks by admission."""
import hashlib
from functools import lru_cache
from itertools import combinations
from math import log

import numpy as np

import _earned_present_toy as P
import _rime_earned as RE
import _rime_earned_dealt as D
import _rime_earned_lead as lead
import _rime_earned_members as members
import _rime_earned_public as public
import earned_nearer_sets_toy as SC
import earned_nearer_shaped_nonce_toy as SH
from _earned_larger_groups import Stored, out_of
from _inputs_kit import H, rising, step
from _rime_capped_parts import Q, mat_vec, times, turn
from _rime_earned_parties import Process
from _rime_earned_public import ML, ONE, RHO, ROWS, Z, num, values
from _rime_levers_basis import level, mix, nearest

members.Member = P.Member
line, WIDE, NARROW, VECTORS = P.line, P.WIDE, P.NARROW, 2
ROWS.update({70: line(7, 10, WIDE, 34, 1.18, 2, 3, 24, (8, 7), 8), 71: line(7, 10, WIDE, 34, 1.2, 2, 3, 24, (8, 7), 8), 72: line(8, 10, WIDE, 34, 1.14, 2, 2, 24, (8, 7), 8), 73: line(10, 10, WIDE, 34, 1.1, 2, 2, 24, (8, 7), 8),
             75: line(17, 25, (118000, 42000, 20000, 65000), 41, 1.2, 12, 20, 320, (6, 5), 8), 76: line(17, 25, (118000, 42000, 20000, 65000), 41, 1.22, 14, 28, 448, (6, 5), 8), 77: line(19, 25, P.LARGE, 34, 1.15, 8, 14, 448, (4, 3), 8),
             **{a: line(size, 10, NARROW, 27, M, 4, 1, 32, (1, 1), 1) for a, size, M in ((80, 7, 1.2), (81, 7, 1.28), (82, 8, 1.12), (83, 7, 1.25), (84, 7, 1.22), (85, 8, 1.1))}})
# the way of a row: levels of its check (multiples of the mean squared shift of this row) or none, listed sets, the variance of its multiplier, and the bounds of (E3)
way = lambda check=None, listed=False, mult=0, bounds=(5.0, 45.0): dict(check=check, listed=listed, mult=mult, bounds=bounds)
WAY = {70: way((1.2, 1.3), True, 30, (2.6, 14.0)), 71: way(), 72: way((1.2, 1.3), False, 30, (2.8, 15.0)), 73: way(mult=30), 75: way((1.2, 1.3), True, 24, (2.6, 14.0)), 76: way(mult=20), 77: way(),
       80: way((1.11, 1.2), True, 30, (1.97, 14.0)), 81: way(), 82: way((1.12, 1.21)), 83: way(mult=30), 84: way((1.11, 1.2), True), 85: way(mult=30)}
COUNTS, SAMPLES = (8, 0), 60
P.MENUS.update({7: (7, 10, 3, (70, 71, 72, 73)), 8: (17, 25, 6, (75, 76, 77)), 9: (7, 10, 2, (80, 81, 82, 83, 84, 85))})
P.MINE = {"list for each listed row", "sizes in lists", "rows to check", "numbers of the row", "spectral test in the check", "one verdict", "S with a multiplier", "no S without one", "size at Commit",
          "listed at Commit", "size at Open", "listed at Open", "row of the state at Open", "pass under row",
          "set of Commit", "multiplier of the state", "approval at Commit", "list not empty", "empty list serves no set", "view row"}
small, plain_cd, plain_row = P.key_of, P.cd, P.sized
P.key_of = D.key_of = lru_cache(None)(lambda t, n, h: Stored(h, "17") if h > 5 else small(t, n, h))
P.cd = lambda menu, *a: H(plain_cd(menu, *a), "chain", VECTORS, [WAY[x] for x in P.MENUS[menu][3]])


# the chain: a member stores the seeds of the groups that send it out, and forms all others
def link(sid, g, low): return hashlib.shake_256(b"chain" + sid + bytes(g) + low).digest(32)
def seed(sid, seeds, own, g, n): return own if len(g) == 1 else seeds[g] if g in seeds else link(sid, g, seed(sid, seeds, own, tuple(x for x in g if x != out_of(g, n)), n))
def copy(r, salt, sid, seeds, own, nums, z, x): return D.draw(H("copy", salt, z, x, H("root", sid, x, seed(sid, seeds, own, x, r.N))), *nums["steps"][len(z)], r.n1, r.n2)
D.copy = copy


@lru_cache(None)
def sized(number):
    """The row with more offsets, and the bound on Omega that admits nine pairs in ten."""
    r = plain_row(number)
    r.J = 512 * VECTORS * r.centres
    r.s0 = level(r.score[:r.n[-1]].astype(np.int64), 4 / r.J, r.n2 - 256)
    a, b = r.n1 * r.dev[0] ** 2 / r.v1, r.dev[1] ** 2 * (256 / r.vw + 7 * ((256 - r.m) / r.va + r.m / r.vb))
    wa = b / (a + b) / (59 * (7 * (256 - r.m + r.m * r.va / r.vb) + 256 * r.va / r.vw))
    r.omega = lambda p, I: RE.one_omega(p, np.ascontiguousarray(I), wa * (r.va / r.vb - 1), r.m, 8, 7, 59, a / (a + b) / (59 * r.n1), wa, wa * r.va / r.vw, 0.0, 50.0, 0.0, RE.RC.COS)
    top = np.quantile([r.omega(x, np.argsort(np.random.default_rng(i).random((7, 256)), axis=1)[:, :r.m]) for i, x in enumerate(RE.fit_pool(87, 1, 10, 1.31)[2][:200])], .9)
    r.admits = lambda c, I: r.omega((RE.RC.COS @ c) ** 2 + (RE.RC.SIN @ c) ** 2, I.reshape(-1, r.m) % 256) <= top
    return r
P.sized = sized


@lru_cache(None)
def short():
    B, L = public.load(), public.basis()[0]
    few = np.stack([B[i] - mix(nearest(L, L[i].copy(), i), B) for i in range(1, 80)])
    loose = np.concatenate([np.zeros(256, bool), (B[~B[:, :256].any(1), 256:] != 0).any(0)])
    return few[np.argsort(((few * public.W)[:, ~loose] ** 2).sum(1) + 1e9 * ~few[:, :256].any(1))[:VECTORS], :256]
lead.true_file = lambda: dict(centred=True, v=short())


class Joined(P.Menu):
    """A key on chained seeds for a description with lists."""

    def __init__(k, menu, serial, lists):
        t, n, h, rows = P.MENUS[menu]
        k.row = r = sized(rows[0])
        k.desc, k.nums, k.c, m = dict(form="menu", menu=menu, serial=serial, lists=dict(lists)), P.numbers(menu), P.key_of(t, n, h), n - t + 1
        k.ahat, k.dev, sums = ML.expand_a(r.ps, RHO), np.repeat(r.dev, [r.n1, r.n2]), P.cd(menu, k.nums)
        key = H("deal", H("did", k.desc, sums))
        rec, every = dict(cd=sums, did=H("did", k.desc, sums), sid=H(key, "sid"), salt=H(key, "salt")), {(i,): H(key, 1, (i,)) for i in range(n)}
        k.store = [dict(own=every[i,], seeds={}, pair={l: H(key, 2, min(i, l), max(i, l)) for l in range(n) if l != i}) for i in range(n)]
        for g in (g for z in range(2, h + 1) for g in combinations(range(n), z)):
            o = out_of(g, n)
            every[g] = k.store[o]["seeds"][g] = link(rec["sid"], g, every[tuple(x for x in g if x != o)])
        k.s = sum((copy(r, rec["salt"], rec["sid"], x["seeds"], x["own"], k.nums, (i,), (i,)) + D.draw(H(key, 3, i), *[8192 * m * m] * 2, r.n1, r.n2).astype(np.int64) + 16 * m) // (32 * m) for i, x in enumerate(k.store))
        k.f = [k.s[:r.n1] % D.P1] + [values(D.P1, r.n1, key, "shares", d) for d in range(1, t)]
        for i, x in enumerate(k.store):
            x["share"] = sum(c * pow(i + 1, d, D.P1) % D.P1 for d, c in enumerate(k.f)) % D.P1
        k.t1, k.t0 = ML.power2round((mat_vec(k.ahat, k.s[:r.n1] % Q, Z) + k.s[r.n1:]) % Q)
        k.pk = rec["pk"] = ML.pk_encode(RHO, k.t1)
        rec.update(t1=k.t1, t0=k.t0)
        k.record, k.gid = rec, H("id", rec)
        for i, x in enumerate(k.store):
            x["drawn"] = D.drawn(r, i, rec, x, P.at_size(k.nums, t))
            x["tag"] = D.tag(k.gid, i, x)
        k.a1, k.base, k.memo, k.true, k.views, k.menu, k.seen = ML.columns(k.ahat)[1], -(k.t1 << 13) % Q, {}, {}, {}, menu, {}
        k.m0, k.named = k.c.variance(t), rows[0]

    def _turns(k, file):
        v = np.zeros((len(file["v"]), k.row.n1), np.int64)
        v[:, :256] = file["v"]
        t = np.stack([turn(k.image(x), a) for x in v for a in range(512)]) % Q
        return v, t, np.ascontiguousarray(t[:, 256:]).astype(np.int32)

    def off(k, file, e, low):
        v, t, _ = k.once(k._turns, file)
        u, o = k.once(k._centred, file["centred"], low[:256] % k.row.n[0], e // len(t))
        return u + turn(v[e % len(t) // 512], e % 512), (o + t[e % len(t)]) % Q

    def ranked(k, mu, v, I):
        got = super().ranked(mu, v, I)
        return got and sorted(got, key=lambda x: not k.row.admits(x[2] - ONE, I))

    def sets(k, a, i): return [S for S in (k.desc["lists"].get(a, ()) if WAY[a]["listed"] else combinations(range(k.row.N), ROWS[a][2])) if i in S]

    def likely(k, a, sets):
        """The sets in the order in which parties 0 to 5 try them: first those where the part that they know of the rest of a holder is longest."""
        x = k.at(a)
        return sorted(sets, key=lambda S: -max(SC.known(x, i, S, P.at_size(k.nums, x.row.size))[1] for i in S if i > 5))

    def fails(k, a, i, sets, by=None, exact=False):
        """The sets whose rests fail the samples of row a, at its levels or at those of row by, and those whose rests fail (E3)."""
        at, x, b = (a, i, tuple(sets), by or a, exact), k.at(a), k.at(by or a)
        if sets and at not in k.seen:
            X = np.array([D.rest(x.row, i, S, k.record, k.store[i], P.at_size(k.nums, x.row.size))[0] for S in sets])
            v = SC.shifts(x.row, X, SC.samples(H("check", k.record["salt"], k.record["cd"], a), a, SAMPLES), 0 if exact else 256) / SC.mean(b.row, b)
            k.seen[at] = ([S for S, y in zip(sets, v) if any((y > z).sum() > c for z, c in zip(WAY[b.named]["check"], COUNTS))], [S for S, y in zip(sets, X) if WAY[a]["mult"] and over(x, y)])
        return k.seen.get(at, ([], []))


deal = lru_cache(60)(Joined)
def over(k, x): return any(a > b for a, b in zip(SH.spectrum(k, x), WAY[k.named]["bounds"]))
def sound(desc):
    """The tests on lists."""
    rows, lists = P.MENUS[desc["menu"]][3], desc["lists"]
    return dict(list_for_each_listed_row=set(lists) == {a for a in rows if WAY[a]["listed"]}, list_not_empty=all(lists.values()), sizes_in_lists=all(len(S) == ROWS[a][2] and rising(S) for a, x in lists.items() for S in x))


class World(P.Menus):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.bad = n.peaked = n.skew = n.wave = n.unasked = False
        n.picked, n.deals, n.barred = np.zeros(2, int), 0, set()

    def dealt(n, menu, serial, lists, who, bars=False):
        """The dealer checks the parties in who, and deals again after a failure. It gives None if it refuses the description. With no single verdict it keeps a key that failed some rows, and marks nothing or bars these rows."""
        while True:
            k, n.deals = deal(menu, serial, lists), n.deals + 1
            if not all(n.uses(a.replace("_", " "), x, True) for a, x in sound(k.desc).items()):
                return None
            rows = [a for a in P.MENUS[menu][3] if WAY[a]["check"]]
            got = {a: [k.fails(a, i, k.sets(a, i), n.uses("numbers of the row", a, rows[0])) for i in who] for a in n.uses("rows to check", rows, rows[:1])}
            failed = {a for a, x in got.items() if any(s or n.uses("spectral test in the check", e, []) for s, e in x)}
            if not failed or n.uses("one verdict", False, len(failed) < len(rows)):
                n.barred = failed if bars else set()
                return k
            serial += 1

    def start(n, i, keys, corrupt=False, build=()):
        P.Signer, was = Signer, P.Signer
        try:
            p = super().start(i, keys, corrupt, build)
            p.disk["barred"] = set(n.barred)      # over the link of the dealer
            return p
        finally:
            P.Signer = was


Base = P.Signer


class Signer(Base):
    def keeps(s, rule): return rule not in ("size at least", "size at most", *getattr(s, "stood", ())) and super().keeps(rule)      # the test of the size at Open stands for both

    def listed(s, k, a, S):
        """The way of the row comes from the own code, and a missing list reads as an empty one."""
        x = s.disk["desc"][k.gid]["lists"].get(a, ())
        return not WAY[a]["listed"] or S in x or not x and s.lax("empty list serves no set")

    @step("kid", "record", "store", "dealer", "mac")
    def take(s, kid, record, store, dealer, mac):
        s.taken = None
        s.need(**sound(s.disk["desc"][kid]))
        return Base.take.__wrapped__(s, kid, record, store, dealer, mac)

    @step("gid", "body")
    def file(s, gid, body):
        s.taken = None
        s.base(gid in s.keys and body.keys() == {"centred", "v"} and body["v"].shape == (VECTORS, 256))
        s.files[s.net.name(s.keys[gid], body)] = gid, body
        return True

    def form_rest(s):
        (k, S, _), n = s.asked, s.net
        new, s.passes = s.place(k, S) not in s.rests, getattr(s, "passes", set())
        super().form_rest()
        if new and n.wave and not s.corrupt:
            s.rests[s.place(k, S)] = s.rests[s.place(k, S)] + 5 * np.tile(np.cos(np.pi * np.arange(256) * 33 / 256), 15) * k.dev
        at, w, x = (k.gid, None if s.lax("pass under row") else k.named, S), WAY[k.named], s.rests[s.place(k, S)]
        if at not in s.passes:
            s.need(range_test=(abs(x) <= 20 * k.dev * k.m0 ** .5).all(), spectral_test=lambda: not (w["mult"] and not w["check"] and over(k, x)))
            s.passes.add(at)

    def multiples(s, x):
        if getattr(s, "mult", (0,))[0] is not x:
            s.mult = x, SH.multiples(x)
        return s.mult[1]

    @step("gid", "row", "S?")
    def commit(s, gid, row, S=None):
        n, s.taken = s.net, None
        s.base(gid in s.keys and row in P.MENUS[s.keys[gid].menu][3] and row not in s.disk["barred"])
        k, b2 = s.keys[gid].at(row), WAY[row]["mult"]
        r = k.row
        s.need(S_with_a_multiplier=S is not None or not b2, no_S_without_one=S is None or b2)
        if S is None or not b2:
            return Base.commit.__wrapped__(s, gid, row)
        s.base(set(S) <= set(range(r.N)) and rising(S) and s.i in S)
        s.need(size_at_Commit=len(S) == r.size, listed_at_Commit=s.listed(k, row, S), approval_at_Commit=(gid, S) in s.disk["sets"])
        s.admit(n.caller)
        s.asked, s.commits, s.stood = (k, S, r.size), s.commits + 1, ("set approval",)      # the test above stands for that of Keys
        try:
            s.form_rest()
        finally:
            s.stood = ()
        x = s.rests[s.place(k, S)]
        n.peaked |= not s.corrupt and over(k, x)
        n.unasked |= not s.corrupt and (gid, S) not in s.disk["sets"]
        tk = H("token", s.disk["stores"][k.pk]["own"], gid, s.i, s.fresh(48), s.commits, s.date, s.machine)
        sd, a = [H("seed", w, tk) for w in (1, 2)], SH.multiplier(H("shape", tk), r.K, b2)
        h = a @ s.multiples(x).T
        y, u, index, err = SH.centred(num(H("nonce", tk)), h[:, :r.n1].copy(), np.rint(h[:, r.n1:]).astype(np.int64), k.ahat, Z, r.v1, r.va, r.vw, r.step[-1], r.step[0], r.most, r.most0)
        cm = tuple(n.digest(k, w + 1, s.i, x) for w, x in enumerate(sd))
        s.states[cm[0]] = dict(key=k, account=n.caller, tk=tk, sd=sd, cm=cm, y=y, u=u, index=index, err=err, done={"commit"}, sets={}, kept=set(), picks={}, flags=set(), gone=[], a=a, h2=np.rint(h[:, r.n1:]), S0=S, x=x, note=s.notes[s.place(k, S)], shape={})
        return cm, k.padded(index, s.i, sd)

    @step("cm", "list", "total", "fd", "S", "row?")
    def open(s, cm, list, total, fd, S, row=None):
        st, s.taken = s.find(cm), cm
        a = s.own("row of the state at Open", st["key"].named, row)
        s.base(isinstance(S, tuple))
        s.need(set_of_Commit=not WAY[st["key"].named]["mult"] or S == st.get("S0"), size_at_Open=len(S) == ROWS[a][2], listed_at_Open=s.listed(st["key"], a, S))
        return Base.open.__wrapped__(s, cm, list, total, fd, S)

    @step("cm", "seeds", "named")
    def refine(s, cm, seeds, named):
        st, s.taken = s.find(cm), cm
        s.need(multiplier_of_the_state=not WAY[st["key"].named]["mult"] or "a" in st)      # a step that reads a value which the state does not hold is refused
        out = Process.refine.__wrapped__(s, cm, seeds, named)
        if "a" in st:
            k, r = st["key"], st["key"].row
            U = s.multiples(st["x"])
            low = U.T @ (SH.weights(r)[:, None] * U)
            for j in out:
                at = r.n1 + st["sets"][j]
                Hm, g = low + (1 / r.vb - 1 / r.va) * U[at].T @ U[at], U.T @ (SH.weights(r, st["sets"][j]) * np.concatenate([st["y"][j], st["h2"][j] + st["err"][j]]))
                st["shape"][j] = g, SH.shape(Hm, g, st["a"][j], WAY[k.named]["mult"])
        return out

    def rest(s, k, S):
        if not s.testing:      # a Sign with no pick runs no test, so it sets no event
            return P.Member.rest(s, k, S)
        if not s.corrupt and WAY[k.named]["check"]:
            s.net.bad |= bool(s.net.true[k.pk].fails(k.named, s.i, (S,), exact=True)[0])
        return super().rest(k, S)

    @step("cm", "seeds", "tags")
    def sign(s, cm, seeds, tags):
        n, st, s.named = s.net, s.find(cm), None
        k, r = st["key"], st["key"].row
        s.taken = cm
        s.base("mu" in st and len(seeds) == len(st["S"]) and len(st["list"]) == len(st["S"]) and all(n.digest(k, 2, l, x) == c[1] for l, x, c in zip(st["S"], seeds, st["list"])))
        got = k.picks(st["file"], st["mu"], st["low"], st["fine"], n.owned(st["S"], seeds), st["sets"], st["named"], st["live"], n.ranks(k, st["last"], seeds)) if st["live"] else {}
        st["live"] = [j for j in got if r.admits(got[j][2] - ONE, st["sets"][j])]
        n.picked += np.array([len(got), len(st["live"])]) * (r.pick[0] > 1)
        s.testing = bool(st["live"])
        if "a" not in st:
            flags = Process.sign.__wrapped__(s, cm, seeds, tags)
            n.skew |= bool(WAY[k.named]["mult"] and s.testing and not s.corrupt)
            return flags
        s.at(cm, "sign")
        s.base(s.corrupt or all(tags.get(l) == H("tag", s.pair(k, l), st["last"], (l, s.i)) for l in st["S"] if l != s.i))
        st["picks"], x = {j: got[j] for j in st["live"]}, st["x"]      # the rest of the state
        s.rest(k, st["S0"])
        n.lean |= bool(not s.corrupt and n.holders and st["picks"] and st["note"][0] * len(set(st["S"]) & n.holders) != st["note"][2])
        for j, (w1, ct, c) in st["picks"].items():
            (g, lam), v = st["shape"][j], times(c - ONE, x)
            flag = s.corrupt or log(np.random.default_rng(num(H("coin", st["tk"], j))).random()) <= -(c - ONE) @ g - (v * v * SH.weights(r, st["sets"][j])).sum() / 2 + lam - log(r.M)
            st["flags"] |= {j} if flag else set()
            if not s.corrupt:
                n.tests.append((st["tk"], j, ct, st["S"], flag, 1))
        return sorted(st["flags"])


class Round(P.Round):
    """The coordinator names the row, and the set if the row has a multiplier. A field that is set to None is left out."""

    def commit(x, to=None):
        x.n.caller, out = x.who, []
        for p in x.P:
            msg = {"row": x.k.named, "S": x.S if WAY[x.k.named]["mult"] else None, **(to or {}).get(p.i, {})}
            out.append(p.commit(gid=x.k.gid, **{a: b for a, b in msg.items() if b is not None}))
        if None in out:
            return False
        x.cms, x.sw = map(list, zip(*out))
        x.list, x.total = list(x.cms), sum(x.sw) % (16 * x.r.n)
        return True


lead.Run = Round
