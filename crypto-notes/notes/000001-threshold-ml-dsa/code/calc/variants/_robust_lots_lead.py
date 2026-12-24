"""The coordinator of proofs/robust-lots.md, for robust_lots_inputs.py. Run carries messages and tests nothing. Lead is honest and makes the tests of Table E."""
import itertools

import numpy as np

from _inputs_kit import H, flow, xor
from _robust_lots_fit import _fits
from _robust_lots_party import Layout, Place, Role, chain, commit, context, leaf, lid, nu_of, rho, root, slots, sort, sums
from _freshet import bw

FOURS = np.array(list(itertools.combinations(range(25), 4)))


class Run(Role):
    """One session. twist maps a step to a function that changes the replies of cheaters. lost and slow map a step to parties whose request or reply is late.
    swap maps a dealer to the one whose showing the network hands over in its place."""

    def __init__(s, net, par, C=(), N=None, pars={}, places=None, terms=(0, 40)):
        super().__init__(net, "lead")
        N = N or par["N"]
        s.par, s.N, s.f, s.C, s.twist, s.named, s.terms, s.lost, s.slow, s.swap = par, N, (N - 1) // 3, sorted(C), {}, set(), terms, {}, {}, {}
        s.nu, s.rho = nu_of(s.f), rho(s.rule, par)
        s.T, s.D, s.e, s.all = N - s.f, s.f + 1, s.f + s.nu - 1, list(range(1, N + 1))
        s.p = places or {i: Place(net, i, pars.get(i, par), i in C) for i in s.all}
        s.good, s.keys, s.seen = [i for i in s.all if i not in C], [s.p[i].vk for i in s.all], {}
        net.start(s.rho)
        for x in s.p.values():
            x.begin(s.keys, terms)

    def ask(s, name, who=None, each=None, **msg):
        out = {}
        for l in s.all if who is None else who:
            try:
                r = None if l in s.lost.get(name, ()) else s.p[l].host(s.name, name, s.net.show(msg | (each(l) if each else {})))
            except (KeyError, IndexError, AttributeError):
                if l not in s.C:
                    raise
                r = None      # a cheater skips the tests, and has no value to send
            r = s.twist[name](l, r) if l in s.C and name in s.twist and r is not None else r
            if r is not None and l not in s.slow.get(name, ()):
                out[l] = s.net.show(r)
        return out

    def echo(s, kind, *a, **msg):
        got = s.ask(kind, *a, **msg)
        s.seen.setdefault(kind, {}).update(got)
        return got

    def to(s, kind, digest=None):
        """The tags made for each party. Cheaters tag the digest that this party holds."""
        def each(l):
            tags = {i: t[l] for i, t in s.seen.get(kind, {}).items() if l in t}
            d = digest and digest(s.p[l])
            return dict(tags=tags | ({c: s.p[c].tags(d)[l] for c in s.C if c != l and l in getattr(s.p[c], "out", {})} if d else {}))
        return each

    def low(s, got): who = sorted(got)[:s.D]; return s.net.move(who, [0], [got[l] for l in who])[0]

    def deal(s, dealers=None, cms=lambda l, i, cm: cm, hide=(), salts={}):
        """Rounds 1 to 5. The dealings of hide reach nobody, and salts gives some parties another salt."""
        lives = s.ask("hello")
        joins = s.ask("join", lives=[lives.get(i) for i in s.all])
        s.front = s.ask("deal", joins, lambda l: dict(joins={i: j for i, j in joins.items() if i != l}))
        s.ask("check", s.front, lambda l: dict(fronts={i: (d["head"], d["seal"], cms(l, i, d["cm"]), d["parcels"][l]) for i, d in s.front.items() if i != l and i not in hide}))
        s.dealers, salt, s.lid = dealers or sorted(s.front), s.fresh(), lid(s.rule, s.par, s.keys)
        s.sid = H("session", s.rho, s.lid, [lives.get(i) for i in s.all], s.terms)
        s.under = lambda x: H("deal", s.sid, x, s.dealers, [None if i in hide else H(s.front[i]["head"]) for i in s.dealers])
        s.deal_ = s.under(salt)
        s.echo("echo_deal", s.front, lambda l: dict(salt=salts[l](s) if l in salts else salt), dealers=s.dealers)
        s.lots = {i: sort(s.par, s.deal_, i) for i in s.dealers}
        return True

    def spares(s, **msg): s.six = s.ask("spares", s.front, s.to("echo_deal", lambda p: getattr(p, "deal_", None)), **msg); s.passing = s.dealers; return bool(s.six)

    def plan(s, P=None, K=None, total=None, who=None, **msg):
        s.P = list(s.net.rng.permutation(s.passing).tolist()) if P is None else P
        s.K = sorted(s.P[:s.D]) if K is None else K
        s.total = sum((s.front[i]["back"][s.lots[i]["key"]] for i in s.K if i in s.lots), np.zeros(s.net.shape, np.int64)) % s.net.m if total is None else total
        got = s.echo("echo_plan", who or s.front, total=s.total, K=s.K, P=s.P, **msg)
        fit = [r for r in s.par["rows"] if r[0] <= len(s.P)] or s.par["rows"][::-1]
        s.lay = Layout(s.par, s.D, s.P, s.lots, H("plan", s.deal_, s.total, s.K, s.P), msg.get("row", fit[0]) if not s.rule("row") else fit[0], s.rule)
        return bool(got)

    def test(s, who=None, each=lambda l: {}, **msg): s.eight = s.ask("test", who or s.front, lambda l: s.to("echo_plan", lambda p: getattr(p, "plan", None))(l) | each(l), **msg); s.void = []; return bool(s.eight)
    def listing(s, void=None, who=None): s.void, s.salt = s.void if void is None else void, s.fresh(); return bool(s.echo("echo_list", who or s.front, void=s.void, salt=s.salt))
    def open(s, who=None, **msg): s.ten = s.ask("open", s.front if who is None else who, s.to("echo_list", lambda p: getattr(p, "ld", None)), **msg); return len(s.ten) >= s.D

    def images(s):
        net, m, nk = s.net, 1 << s.par["bw"], 1 + s.par["xs"]
        s.master = {i: s.low({l: r["master"][i] for l, r in s.ten.items()}) for i in set(s.P)}
        s.op = {(i, a): xor(v[1], flow(48, "listed", s.sid, i, a, s.master[i])) for i in set(s.P) & set(s.front) for a, v in s.front[i]["back"].items() if a >= nk}
        bare = {(i, a): (s.front[i]["back"][a][0] - net.pad(m, s.sid, i, a, op)) % m for (i, a), op in s.op.items()}
        s.w = lambda b, x: sum((t * net.turn(bare[i, a], g) for i, a, t, g in s.lay.line(b, x) if (i, a) in bare), np.zeros(net.shape, np.int64)) % m

    def entry(s, j): w = s.w(j // s.lay.k, j % s.lay.k); return (j, *s.net.entry(w, s.par["R"], s.par["bw"])) if s.par["form"] == "A" else (j, H("mark", w))
    def fill(s, entries): return entries + [None] * (s.terms[1] - len(entries)) if s.par["form"] == "A" else entries

    def table(s, numbers=None, who=None, each=None, ops=None, drop=()):
        s.images()
        s.ops = [s.low({l: r["op"][u] for l, r in s.ten.items()}) for u in range(len(s.K))] if ops is None else ops
        room = s.terms[1] if s.par["form"] == "A" else s.lay.coins if s.rule("cut") else None
        s.numbers = [j for j in range(s.lay.k * s.lay.nb) if j // s.lay.k not in list(s.void) + list(drop)][:room] if numbers is None else numbers
        s.entries = s.fill([j if j is None else s.entry(j) for j in s.numbers])
        s.vouches = s.ask("table", s.front if who is None else who, each, ops=s.ops, entries=s.entries)
        return len(s.vouches) > s.f

    def prepare(s): return s.deal() and s.spares() and s.plan() and s.test() and s.listing() and s.open() and s.table()
    def image(s, j): return s.w(s.numbers[j] // s.lay.k, s.numbers[j] % s.lay.k)

    def request(s, j, msg, who=None, ctx=b"", index=None, **more):
        for l in who or s.all:
            s.p[l].approve(j if index is None else index, ctx, msg)
        return s.echo(("echo"), who, **(dict(j=j, w=s.image(j) if j < len(s.numbers) else s.w(0, 0)) | more))

    def held(s, j): return s.to("echo", lambda p: p.echoed[j][0] if j in getattr(p, "echoed", {}) else None)
    def coin(s, j, who=None, **more): got = s.ask("coin", who, s.held(j), j=j, **more); return got and [s.low({l: r[u] for l, r in got.items()}) for u in range(min(map(len, got.values())))] if len(got) >= s.D else None
    def answer(s, j, ops, who=None, **more): return s.ask("answer", who, s.held(j), j=j, ops=ops, **more)

    def serve(s, j, msg=b"m", who=None):
        """All three rounds for index j, or both votes for view j."""
        if s.par["form"] == "A":
            return s.vote(j, msg, who)
        s.seen["echo"] = {}
        s.request(j, msg, who)
        ops = s.coin(j, who)
        return ops is not None and s.answer(j, ops, who)

    def vote(s, view, block, who=None):
        """The ideal locks: phi shows at T - f honest notarize votes on a digest, and shares at T - f honest finalize votes in a view."""
        sigs, out = s.ask("notarize", who, view=view, block=block), {}
        for tab in {s.p[l].tab for l in sigs}:
            dig = H("digest", tab, view, block)
            if len(s.net.votes.get(dig, set()) - set(s.C)) >= s.T - s.f:
                phi = s.net.phi(dig)
                more = {c: s.p[c].sign("notarize", tab, view, block, H("check", dig, c, phi)) for c in s.C}
                s.ask("finalize", [l for l in sigs if s.p[l].tab == tab], view=view, block=block, phi=phi, sigs=sigs | more)
                s.salt48 = flow(48, "salt", dig, phi)
        got = s.net.shut.get((s.sid, view), {})
        return s.net.show(got) if len(set(got) - set(s.C)) >= s.T - s.f else {}

    def falls(s, more=()):
        """The number of sums on the key that the view fixes, for a key on which an honest party vouched."""
        for l in list(s.C) + list(more):
            s.p[l].read()
        lots = next((s.net.vouched[l] for l in s.good if l in s.net.vouched), None)
        if lots is None:
            return 0
        key = sum((s.net.lots[x] for x in lots), s.net.values(np.zeros((s.nu, 1, 1), np.int64)))
        return s.net.fixed(list(key.flat))


class Lead(Run):
    """The honest coordinator, on the ring."""

    def fold(s, got):
        flat = {l: np.concatenate([np.ravel(x) for x in v]) if isinstance(v, list) else np.ravel(v) for l, v in got.items()}
        mix = s.net.rng.integers(0, s.net.m, (2, len(next(iter(flat.values())))))
        return [{l: int((v * c % s.net.m).sum() % s.net.m) for l, v in flat.items()} for c in mix]

    def fit(s, folds, degree, least):
        who = set(folds[0])
        for y in folds:
            xs = sorted(y)
            who &= {xs[u] for u in bw(xs, [y[x] for x in xs], degree) or ()}
        return sorted(who) if len(who) >= least else None

    def decode(s, got):
        who = s.fit(s.fold(got), s.f, 2 * s.f + 1) if len(got) > 2 * s.f else None
        if who and all((s.net.move(who[:s.D], [l], [got[u] for u in who[:s.D]])[0] == got[l] % s.net.m).all() for l in who):
            s.named |= set(got) - set(who)
            return s.net.move(who[:s.D], [0], [got[l] for l in who[:s.D]])[0]

    def low(s, got): return s.decode(got) if s.rule("decoded masters") else Run.low(s, got)

    def off(s, l, value, at):
        """A point less the part that the slots fix, over the polynomial that vanishes on the slots."""
        m = s.net.m
        return (value - s.net.move(slots(s.nu), [l], at)[0]) % m * pow(int(np.prod([l - x for x in slots(s.nu)])), -1, m) % m

    def all_fits(s, got):
        y, z = s.fold(got)
        on = lambda w: [x for x, v in zip(w, s.net.move(w[:s.e + 1], w, np.array([z[x] for x in w[:s.e + 1]]))) if v == z[x]]
        return [w for w in map(on, s.walk(y, sorted(got))) if len(w) >= s.T]

    def walk(s, y, xs):
        first = bw(xs, [y[x] for x in xs], s.e)
        if first and len(xs) - len(first) < s.T - s.e:
            return [[xs[u] for u in first]] if len(first) >= s.T else []
        if s.N == 25:
            return [[i for i in s.all if m >> (i - 1) & 1] for m in _fits(np.array([y[x] for x in xs]), FOURS)]
        out = {tuple(x for x, v in zip(xs, s.net.move(S, xs, np.array([y[x] for x in S]))) if v == y[x]) for S in itertools.combinations(xs, s.e + 1)}
        return sorted(list(w) for w in out if len(w) >= s.T)

    def shown(s, i, l, lots, round):
        """The points that l shows, read by place, if leaves and points give its root in the header of i. None if no showing of this length, for this round and this dealer has come. A showing is kept."""
        if (i, l, round) not in s.kept and (v := s.read(i, l, lots, round)) is not None:
            s.kept[i, l, round] = v
        return s.kept.get((i, l, round))

    def read(s, i, l, lots, round):
        r = s.ask("show", [l], dealer=s.swap.get(i, i), **(dict(round=round) if s.rule("show round") else {})).get(l)
        r = None if r and (len(r["lots"]) != len(lots) or s.rule("show round") and r["round"] != round or s.rule("show dealer") and r["dealer"] != i) else r
        ok = r and root(s.sid, i, l, r["leaves"]) == s.front[i]["head"]["roots"][l] and all(leaf(s.sid, i, l, *x) == r["leaves"][a] for a, x in zip(lots, r["lots"]))
        return r and [x[1] for x in r["lots"]] if ok or r and not s.rule("leaves") else r and False

    def p5(s, i, lots, got, dig, listed):
        """True if dealer i passes, None if it is named for its lots, and False if neither holds yet."""
        net, nk, m = s.net, 1 + s.par["xs"], 1 << s.par["bw"]
        s.owes[i] = set(s.all if not listed or s.rule("all owe") else s.seen["echo_list"]) - set(got)
        for u, a in enumerate(lots):
            sd = s.decode({l: r["sd"][u] for l, r in got.items()})
            if sd is None:
                s.unread.add(i)
                return False
            x, op, image = net.lot(s.sid, i, a, sd, s.par["ws"] if a < nk else s.par["wy"], s.nu, 0 if a < nk else s.par["bw"])
            s.true[i, a], body, mod = (x, op), s.front[i]["back"][a], net.m if a < nk else m
            if ((image + net.pad(mod, s.sid, i, a, op)) % mod != (body if a < nk else body[0])).any():
                return s.named.add(i)
        at = np.array([sums(net, dig, i, [s.true[i, a][0][u] for a in lots], s.nu) for u in range(s.nu)])
        folds, first = [{l: int(s.off(l, r["sums"], at)[t]) for l, r in got.items()} for t in range(2)], s.first.get((i, listed))
        if first and s.rule("first fit"):
            who = [l for l in got if all(net.move(first, [l], [y[u] for u in first])[0] == y[l] for y in folds)]
        else:
            who = s.fit(folds, s.f - 1, 2 * s.f)
            s.first[i, listed] = who and who[:s.f]
        if who is None:
            if listed and s.rule("all show"):
                shown = {l: s.shown(i, l, lots, 10) for l in got}
                s.owes[i] |= {l for l, v in shown.items() if v is None}
                shown = {l: v for l, v in shown.items() if v}
                base = sorted(shown)[:s.f]
                rest = lambda l, u: s.off(l, shown[l][u], s.true[i, lots[u]][0])
                if any((net.move(base, [l], [rest(b, u) for b in base])[0] != rest(l, u)).any() for l in shown for u in range(len(lots))):
                    return s.named.add(i)
            return False
        for l in sorted(set(got) - set(who)):
            v = s.shown(i, l, lots, 10 if listed else 6)
            if v and (sums(net, dig, i, v, s.nu) == got[l]["sums"]).all():
                return s.named.add(i)
            (s.owes[i] if v is None else s.named).add(l)
        return True

    def spares(s):
        super().spares()
        s.true, s.passing, s.owes, s.ten, s.numbers, s.first, s.fell, s.doubts, s.unread, s.kept, s.ended = {}, [], {}, {}, [], {}, set(), {}, set(), {}, False
        for i in s.dealers:
            v, got = s.lots[i], {l: r[i] for l, r in s.six.items()}
            ok = s.p5(i, v["skey"] + v["sy"], got, s.deal_, False)
            for u, a in enumerate(v["skey"] + v["sc"]):
                op = s.decode({l: r["op"][u] for l, r in got.items()})
                ok = ok and (op is not None or not s.rule("spares decode"))
                if a in v["sc"] and op is not None and s.rule("coin spares") and commit(s.net, "coin", s.sid, i, a, op) != s.front[i]["cm"][a]:
                    ok = s.named.add(i)
                if (i, a) in s.true and s.rule("spare digest") and commit(s.net, "key", s.sid, i, a, s.true[i, a][1]) != s.front[i]["cm"][a]:
                    ok = s.named.add(i)
                if op is not None and (i, a) in s.true and s.rule("spare key") and (op != s.true[i, a][1]).any():
                    ok = s.named.add(i)
            s.passing += [i] if ok else []
        return True

    def short(s, v, width): d = width * s.lay.n ** 0.5; return bool(np.abs(v).max() <= s.par["bounds"][0] * d and np.linalg.norm(v) <= s.par["bounds"][1] * d * v.size ** 0.5)

    def test(s):
        super().test()
        s.v, s.eight = {}, {l: r for l, r in s.eight.items() if l not in s.named or not s.rule("left out")}
        for u, (b, x) in enumerate(s.lay.tests):
            got = {l: r[u] for l, r in s.eight.items()}
            found = [s.net.unpack(s.net.move(w[:s.e + 1], slots(s.nu), [got[l] for l in w[:s.e + 1]])) for w in s.all_fits(got)]
            fine = [v for v in found if s.short(v, s.par["wy"][0]) or not s.rule("first bounds")]
            if fine and (len(found) == 1 or not s.rule("one polynomial")):
                s.v[b, x] = fine[0]
            elif b not in s.void:
                s.void.append(b)
        return True

    def open(s):
        """Round 10. It may run again, and then asks the parties whose replies it lacks. A doubt stays until a dealer of its batch is named for its lots, or all of them pass again."""
        if s.ended and not (s.doubt and s.rule("open in doubt")):
            return False
        had, old = s.ten, s.doubts
        super().open([l for l in s.front if l not in had])
        s.ten, s.doubt, s.doubts, s.owes, s.unread = had | s.ten, set(), {}, {}, set()
        s.ld = H("void", s.lay.plan if s.rule("list names plan") else None, s.void, s.salt)
        dig, ok = s.ld if s.rule("spot") else H(s.void), {}
        for i in s.P:
            lots = s.lay.listed(i, s.void)
            ok[i] = not lots or s.p5(i, lots, {l: r["lots"][i] for l, r in s.ten.items()}, dig, True)
            s.fell |= set() if ok[i] is not None else {i}
        s.wait = set().union(*s.owes.values()) if s.rule("wait") else set()
        for u, (b, x) in enumerate(s.lay.tests):
            dealers = {i for i, _ in s.lay.batch(b)}
            if b not in s.void or dealers & s.fell:
                continue
            if not all(ok[i] for i in dealers):
                s.doubts[b] = old.get(b, set())
            elif s.rule("senders"):
                at = sum(t * s.net.spin(s.true[i, a][0], g) for i, a, t, g in s.lay.line(b, x)) % s.net.m
                got = {l: s.off(l, r[u], at) for l, r in s.eight.items()}
                who = s.fit(s.fold(got), s.f - 1, 2 * s.f if s.rule("two f fit") else 0)
                owes = [s.owes[i] - s.named - (set() if s.rule("for good") else s.doubt) for i in dealers]
                if who and max(map(len, owes)) >= s.T - s.e and s.rule("doubt"):
                    s.doubts[b] = s.doubts.get(b, set()) | set(got) - set(who)
                elif who:
                    s.named |= set(got) - set(who)
            s.doubt |= s.doubts.get(b, set())
        return True

    def table(s):
        if s.unread and s.rule("seeds first"):
            return False
        s.images()
        ops = [s.low({l: r["op"][u] for l, r in s.ten.items()}) for u in range(s.D)]
        if any(x is None for x in ops + list(s.master.values())):
            return False
        bad = {i for i, op in zip(s.K, ops) if commit(s.net, "key", s.sid, i, s.lots[i]["key"], op) != s.front[i]["cm"][s.lots[i]["key"]]}
        if bad and s.rule("key dealer"):
            s.named, s.ended = s.named | bad, True
            return False
        false = {i for (i, a), (_, op) in s.true.items() if isinstance(op, bytes) and (i, a) in s.op and s.op[i, a] != op} if s.rule("masters") else set()
        s.named |= false
        drop = [b for b in range(s.lay.nb) if false & {i for i, _ in s.lay.batch(b)}]
        rest = lambda b, x: s.net.dec(s.w(b, x), s.par["bw"]) - s.net.image(s.v[b, x])
        width = np.hypot(s.par["wy"][1], s.net.m / 2 ** s.par["bw"] / 12 ** 0.5)
        drop += [b for b, x in s.v if s.rule("second test") and not s.short((rest(b, x) + s.net.m // 2) % s.net.m - s.net.m // 2, width)]
        super().table(drop=drop, ops=ops, who=[l for l in s.front if l not in s.wait])
        s.pk = s.net.pk(s.rho, s.total - sum(s.net.pad(s.net.m, s.sid, i, s.lots[i]["key"], op) for i, op in zip(s.K, ops)))
        s.tab = H("table", s.N, s.lay.plan, s.ld if s.rule("table names list") else None, s.pk, s.terms, s.entries)
        m = (context(s.rule, s.par, "vouch"), s.lid, s.pk, s.terms, s.tab if s.par["form"] == "A" else None)
        good = [(l, g) for l, g in sorted(s.vouches.items()) if s.net.valid(s.keys[l - 1], g, *m) or not s.rule("vouches tested")]
        s.card = dict(pk=s.pk, terms=s.terms, tab=m[-1], vouches=good[:s.D])
        return len(good) > s.f

    def sign(s, j, msg=b"m"):
        """The signature for index or view j, or None."""
        net, pk = s.net, s.pk
        if s.par["form"] == "A":
            got = s.vote(j, msg)
            got = {l: s.twist.get("answer", lambda l, r: r)(l, r) if l in s.C else r for l, r in got.items()}
            if not got:
                return None
            _, a, b, w1 = s.entries[j - s.terms[0]]
            ctx, msg = b"", s.salt48 + chain(j, msg)
            mu = net.mu(pk, ctx, msg)
            c, shift = net.point(mu, w1), net.shift(a, b)
        else:
            s.seen["echo"], ctx = {}, b"ctx"
            s.request(j, msg, ctx=ctx)
            shares, ops = s.ask("coin", None, s.held(j), j=j), []
            for u, (i, a) in enumerate(s.lay.coin(j)):
                got = {l: r[u] for l, r in shares.items()}
                if len(got) < s.D:
                    return None
                op = Run.low(s, got)
                if commit(net, "coin", s.sid, i, a, op) != s.front[i]["cm"][a]:
                    op = s.decode(got) if s.rule("decoded coin") else op
                    if op is None or commit(net, "coin", s.sid, i, a, op) != s.front[i]["cm"][a]:
                        return s.named.add(i) if op is not None else None
                ops.append(op)
            got = s.answer(j, ops)
            mu = net.mu(pk, ctx, msg)
            c, (shift, w1) = net.challenge(s.image(j), mu, H("shift", H("request", s.tab if s.rule("request names table") else None, j, mu, s.image(j)) if s.rule("shift names request") else None, ops), s.par["R"], s.par["bw"])
        turn = net.rng.permutation(sorted(got)).tolist()
        for w in itertools.chain([turn], (w for _ in [0] for w in s.all_fits(got))):
            if len(w) > s.e and (sig := net.finish(net.move(w[:s.e + 1], slots(s.nu), [got[l] for l in w[:s.e + 1]]), pk, mu, c, shift, w1, ctx, msg)):
                return sig
