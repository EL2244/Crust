"""Parties of a batch with fit first (proofs/adaptive-moulin-majority.md, section 4). One small prime stands for all fields. See fit_first_inputs.py."""
import functools
import hashlib

import numpy as np

from _inputs_kit import Party, Refused, step

p, M, G, M1, M2 = 4129, 12, 16, 4, 4          # M divides p - 1, G relations, the two folds
assert all(p % d for d in range(2, 65)) and (p - 1) % M == 0 and (p - 1) % (2 * M1) == 0
ZETA = next(z for z in (pow(x, (p - 1) // (2 * M1), p) for x in range(2, 99)) if pow(z, M1, p) == p - 1)
AT1 = [pow(ZETA, 2 * j, p) for j in range(M1)] + [pow(ZETA, 2 * j + 1, p) for j in range(M1 - 1)]
AT2 = list(range(2 * M2 + 1))
vec = lambda x: np.array(x, np.int64) % p
def hb(n, *a): return hashlib.shake_256(repr(a).encode()).digest(n)
def draw(count, *a): return np.frombuffer(hb(4 * count, *a), np.uint32).astype(np.int64) % p
def flat(x): return tuple(sorted((k, flat(v)) for k, v in x.items())) if isinstance(x, dict) else tuple(int(y) for y in x.flat) if isinstance(x, np.ndarray) else x
def powers(g, count): return vec([pow(int(g), k + 1, p) for k in range(count)])


@functools.lru_cache(None)
def lag(points, at):
    """Rows of Lagrange weights of the points at each place of at."""
    out = np.ones((len(at), len(points)), np.int64)
    for r, x in enumerate(at):
        for c, a in enumerate(points):
            for b in points:
                if b != a:
                    out[r, c] = out[r, c] * ((x - b) * pow(a - b, -1, p) % p) % p
    return out


def fit(shares, degree, slots=(0,)):
    """shares maps places to vectors. The values in the slots, or None if some column misses the degree."""
    at = tuple(sorted(shares))
    rows = vec([shares[j] for j in at])
    base = rows[:degree + 1]
    return lag(at[:degree + 1], slots) @ base % p if (lag(at[:degree + 1], at) @ base % p == rows).all() else None


class Form:
    """Sets, degrees and deals. Each kind of value fills dealings of its own, and values past its count are dropped."""

    def __init__(s, packed, f=5):
        s.packed, s.f, s.k = packed, f, 1 + packed
        s.da, s.slots = f + s.k - 1, (0, 129)[:s.k]
        s.S = tuple(range(1, 2 * s.da + 2 + (not packed)))
        s.D = s.S[:2 * f + 1]
        s.W, s.A = (s.D, s.S) if packed else (s.S, s.D)          # holders of outputs, and of working values, who also deal
        check = dict(gc=1, g1=1, g2=1, h=2 * M1 - 2 + 2 * M2, fc=2)
        s.deals = dict(work=(s.S, s.da, dict(x=G, y=G, xy0=2, bw=2)), out=(s.W, f, dict(mo=2 * G, add=4, vs=1, **check, bo=2)), outq=(s.W, f, dict(sh=1, fq=2, bq=2))) if packed else \
            dict(work=(s.D, f, dict(x=G, y=G, mw=G // 2, **check, xy0=2, bw=2)), workq=(s.D, f, dict(fq=2)), out=(s.S, f, dict(mo=G // 2, add=8, bo=2)), outq=(s.S, f, dict(sh=1, bq=2)))
        s.wd, s.first, s.nd = len(s.A) - f, {}, {}
        for d, (_, _, kinds) in s.deals.items():
            s.nd[d] = 0
            for kind, count in kinds.items():
                s.first[kind] = (d, s.nd[d], count)
                s.nd[d] += -(-count // s.wd)
        s.L = dict(zip(s.D, lag(s.D, (0,))[0]))
        s.LA = dict(zip(s.A, lag(s.A, s.slots).T))

    def seeded(s, d, i):
        ring = s.deals[d][0] if s.packed else s.D
        at = ring.index(i) if i in ring else s.A.index(i)
        return tuple(sorted(ring[(at + 1 + t) % len(ring)] for t in range(s.deals[d][1] + 1)))

    def zero(s, number): return {s.W[(number + t) % len(s.W)] for t in range(s.f)}          # returned share number: these parties take 0
    def combs(s, j): return [c for c, who in (("cw", s.A), ("co", s.W), ("cq", s.W)) if j in who]


class Node(Party):
    def __init__(s, net, i, form, keys, share):
        super().__init__(net, i)
        s.i, s.F, s.keys, s.share, s.stage, s.late, s.passed, s.replay, s.cheat, s.held_back = i, form, keys, share, "task", False, False, False, None, False

    def rule(s, name):
        """A rule on how a value is formed. A fallen party goes on forming it as the others do."""
        s.net.met.add(name)
        return name not in s.net.drop

    def base(s, good):
        if not good and not s.corrupt:
            s.stage = "dropped"
            raise Refused("base")

    def need(s, **tests):
        try:
            super().need(**tests)
        except Refused:
            s.stage = "dropped"
            raise

    def at(s, now, then):
        s.base(s.stage == now)
        s.stage = then

    def absorb(s, *common): s.th = hb(32, "th", s.th, [flat(x) for x in common])
    def tag(s, key, label, i, j, th, entry): return hb(16, "tag", key, label, i, j, th, flat(entry))
    def tags(s, label, entry, th=None): return {} if s.replay else {j: s.tag(s.keys[j], label, s.i, j, th or s.th, entry) for j in s.F.W if j != s.i}

    def auth(s, label, entries, tags, th=None, senders=None):
        """Echoes go to the holders of outputs, so a helper of a packed batch tests no tag."""
        return s.replay or s.i not in s.F.W or all(tags.get(j) == s.tag(s.keys[j], label, j, s.i, th or s.th, entries[j]) for j in senders or s.F.S if j != s.i)

    def pad(s, number, count): return sum((1 if s.i < j else -1) * draw(count, s.rk[j], "pad", number) for j in s.F.A if j != s.i) % p
    def shape(s, entries, senders, size): return tuple(sorted(entries)) == tuple(senders) and all(len(entries[j]) == size and (0 <= entries[j]).all() and (entries[j] < p).all() for j in senders)

    @step("form")
    def task(s, form):
        s.at("task", "nonces")
        s.need(form=form == "first")
        s.base(form in ("first", "late"))
        s.late, s.form, s.nonce = form == "late", form, s.fresh()
        return s.nonce

    @step("nonces")
    def nonces(s, nonces):
        s.at("nonces", "shares")
        s.base(nonces[s.i] == s.nonce)
        s.th = s.rid = hb(32, "rid", s.form, s.F.packed, flat(nonces))
        s.rk = s.rk if s.replay else {j: hb(32, "run", k, s.rid) for j, k in s.keys.items()}
        out, s.own = {}, {}
        for d, (to, _, _) in s.F.deals.items() if s.i in s.F.A else ():
            seeded = s.F.seeded(d, s.i)
            points = dict(zip(to, lag(seeded, to) @ vec([draw(s.F.nd[d], s.rk[j], "point", d, s.i, j) for j in seeded]) % p))
            s.own[d] = points.get(s.i)
            out[d] = {j: (v + draw(s.F.nd[d], s.rk[j], "deal", d, s.i, j)) % p for j, v in points.items() if j != s.i and j not in seeded}
        if s.cheat == "deal":
            out["out"][s.F.S[-1]][s.F.first["add"][1]] += 1
        return out

    def terms(s, number, lo, hi):
        F, v = s.F, s.v
        if s.i not in F.A or hi == lo:
            return vec([])
        xy = v["x"][lo:hi] * v["y"][lo:hi] % p
        if F.packed:
            t = np.outer(xy, F.LA[s.i]).flatten() - (F.L[s.i] * v["mo"] if s.i in F.D else 0)
        else:
            t = F.L[s.i] * (xy - v["mw" if lo == 0 else "mo"])
        return (t + s.pad(number, len(t))) % p

    @step("part")
    def shares(s, part):
        s.at("shares", "dealt")
        F, s.v = s.F, {}
        for d, (to, _, kinds) in F.deals.items():
            if s.i in to:
                got = vec([s.own[d] if i == s.i else draw(F.nd[d], s.rk[i], "point", d, i, s.i) if s.i in F.seeded(d, i) else part[d][i] - draw(F.nd[d], s.rk[i], "deal", d, i, s.i) for i in F.A])
                made = got.T @ vec([[pow(i, h, p) for h in range(F.wd)] for i in F.A]) % p
                s.v.update({kind: made[F.first[kind][1]:].flatten()[:count] for kind, count in kinds.items()})
        return dict(tags=s.tags("dealt", ()), terms=s.terms(3, 0, 0 if F.packed else G // 2))

    def fit_coins(s): return vec([] if s.late or s.i not in s.F.D else [*s.v["fc"], *s.v["fq"]])

    @step("tags", "sums")
    def dealt(s, tags, sums):
        empty = dict.fromkeys(s.F.S, ())
        if s.F.packed:
            s.at("dealt", "back")
            s.base(s.auth("dealt", empty, tags))
            return dict(terms=s.terms(3, 0, G), early=vec([]) if s.rule("held first") else s.fit_coins())
        s.at("dealt", "coins")
        s.need(auth_before_coins=lambda: s.auth("dealt", empty, tags))
        s.base(len(sums) == G // 2)
        s.pub = sums
        s.absorb(sums)
        s.sent = s.fit_coins()
        return dict(entry=s.sent)

    @step("part")
    def back(s, part):
        s.at("back", "held")
        if s.i in s.F.W:
            s.v["ret"] = vec([0 if s.i in s.F.zero(n) else part[n] for n in range(2 * G)])
        return dict(tags=s.tags("held", ()))

    @step("tags")
    def held(s, tags):
        s.at("held", "coins")
        s.need(auth_before_coins=lambda: s.auth("held", dict.fromkeys(s.F.S, ()), tags))
        s.sent = s.fit_coins()
        return dict(entry=s.sent)

    def comb(s, coins):
        """For each list of this party, one value for each coin."""
        cover = dict(gc="covers coins", vs="covers coins", g1="covers coins", g2="covers coins", h="covers masks", ret="covers returned", add="covers added")
        out = {}
        for c in s.F.combs(s.i):
            deal, blind = dict(cw=("work", "bw"), co=("out", "bo"), cq=("outq", "bq"))[c]
            kinds = [k for k in s.F.deals[deal][2] if k not in ("fc", "fq", blind)] + ["ret"] * (s.F.packed and c == "co")
            a = np.concatenate([s.v[k] for k in kinds if k not in cover or s.rule(cover[k])])
            out[c] = vec([s.v[blind][r * s.rule("own blinds")] + powers(g, len(a)) @ a for r, g in enumerate(coins[c == "cq"])])
        return out

    @step("entries")
    def coins(s, entries):
        if s.stage == "fitted" and not s.keeps("once"):
            s.stage, s.th = "coins", s.th if s.rule("hash runs on") else s.before
        s.at("coins", "fitted")
        s.before, F = s.th, s.F
        if s.late:
            s.sent = {}
        else:
            s.base(s.shape(entries, F.D, 4))
            value = fit(entries, F.f)
            s.need(coin_own=lambda: s.i not in F.D or (entries[s.i] == s.fit_coins()).all(), coin_fit=value is not None)
            c = value[0] if value is not None else sum(F.L[j] * entries[j] for j in F.D) % p
            s.absorb(entries)
            two = int(s.rule("two coins"))
            s.sent = s.comb(((c[0], c[two]), (c[2], c[2 + two])))
            if s.cheat == "entry":
                s.sent["co"] = (s.sent["co"] + 1) % p
        s.th_fit, s.listed = s.th, s.sent
        return dict(entry=s.sent, tags={} if s.late else s.tags("fitted", s.sent), terms=s.terms(5, G // 2, G // 2 if F.packed else G))

    def fits(s, entries, size):
        F = s.F
        s.base(tuple(sorted(entries)) == F.S and all(s.shape({j: entries[j].get(c, ()) for j in who}, who, size) for c, who in (("cw", F.A), ("co", F.W), ("cq", F.W))))
        out = F.W if s.rule("all holders") else F.D
        good = lambda c, who, degree: lambda: fit({j: entries[j][c] for j in who}, degree) is not None
        return dict(fit_working=good("cw", F.A, F.da), fit_outputs=good("co", out, F.f if s.rule("degree") else F.da), fit_outputs_q=good("cq", out, F.f))

    def test_fitted(s, entries, tags):
        s.need(fitted_own=lambda: flat(entries.get(s.i, {})) == flat(s.listed), fitted_auth=lambda: s.auth("fitted", entries, tags, s.th_fit), **s.fits(entries, 2))
        s.absorb(entries)

    def coin(s, *kinds):
        s.sent = vec([s.v[k][0] for k in kinds] if s.i in s.F.D else [])
        return dict(entry=s.sent)

    @step("sums", "entries?", "tags?")
    def fitted(s, sums, entries=None, tags=None):
        s.at("fitted", "weigh")
        if not s.late:
            s.need(fit_first=entries is not None)
            s.held_back = entries is None
            if not s.held_back:
                s.test_fitted(entries, tags)
        s.base(len(sums) == (0 if s.F.packed else G // 2))
        s.pub = sums if s.F.packed else np.concatenate([s.pub, sums])
        s.absorb(sums)
        return s.coin("gc", *["vs"] * s.F.packed, *["fq"] * s.late)

    def opened(s, entries):
        s.base(s.shape(entries, s.F.D, len(entries[1])) and (s.i not in s.F.D or flat(entries[s.i]) == flat(s.sent)))
        value = fit(entries, s.F.f)
        s.base(value is not None)
        s.absorb(entries)
        return value[0]

    def products(s, number, at, skip, masks):
        """The sums of a fold, at all points but one."""
        F, wanted = s.F, tuple(at[:skip] + at[skip + 1:])
        if s.i not in F.A:
            return dict(terms=vec([]))
        w = lag(tuple(at[:len(s.X)]), wanted)
        t = (w @ s.X % p * (w @ s.Y % p)).sum(1) % p * (s.slot @ F.LA[s.i] % p) - (F.L[s.i] * masks if s.i in F.D else 0)
        return dict(terms=(t + s.pad(number, len(t))) % p)

    @step("entries", "listed?", "tags?")
    def weigh(s, entries, listed=None, tags=None):
        s.at("weigh", "fold1")
        F, v = s.F, s.v
        s.base(s.held_back == (listed is not None))
        if s.held_back:
            s.test_fitted(listed, tags)
        s.c = s.opened(entries)
        s.base(not F.packed or s.c[1] != 0)
        s.slot, w = powers(s.c[1], 2) if F.packed else vec([1]), powers(s.c[0], G)
        s.res = (v["mo"] + v["ret"]) % p if F.packed and s.i in F.W else None if F.packed else (np.concatenate([v.get("mw", vec([0] * (G // 2))), v["mo"]]) + s.pub) % p
        if s.i in F.A:
            s.X, s.Y = (w * v["x"] % p).reshape(M1, M2), v["y"].reshape(M1, M2)
        s.z = int(np.outer(w, s.slot).flatten() % p @ s.res % p) if s.i in F.D else 0
        return s.products(12, AT1, 0, v.get("h", vec([0] * 14))[:2 * M1 - 2])

    def folded(s, sums, masks, skip, width):
        s.base(len(sums) == len(masks))
        s.absorb(sums)
        h = (sums + masks) % p
        s.Hs = np.insert(h, skip, (s.z - h[skip:width - 1].sum()) % p)

    def fold(s, g, at):
        if s.i in s.F.A:
            w = lag(tuple(at[:len(s.X)]), (int(g),))[0]
            s.X, s.Y = w @ s.X % p, w @ s.Y % p
        s.z = int(lag(tuple(at), (int(g),))[0] @ s.Hs % p)

    @step("sums")
    def fold1(s, sums):
        s.at("fold1", "coin1")
        s.folded(sums, s.v.get("h", vec([0] * 14))[:2 * M1 - 2], 0, M1)
        return s.coin("g1")

    @step("entries")
    def coin1(s, entries):
        s.at("coin1", "fold2")
        s.fold(s.opened(entries)[0], AT1)
        if s.i in s.F.A:
            s.X, s.Y = (np.insert(a, 0, b).reshape(-1, 1) for a, b in zip((s.X, s.Y), s.v["xy0"]))
        return s.products(14, AT2, 1, s.v.get("h", vec([0] * 14))[2 * M1 - 2:])

    @step("sums")
    def fold2(s, sums):
        s.at("fold2", "coin2")
        s.folded(sums, s.v.get("h", vec([0] * 14))[2 * M1 - 2:], 1, M2 + 1)
        return s.coin("g2")

    @step("entries")
    def coin2(s, entries):
        s.at("coin2", "gate")
        g = s.opened(entries)[0]
        s.base(not 1 <= g <= M2)
        s.fold(g, AT2)
        s.sent = dict(**(dict(xy=vec([s.X[0], s.Y[0]])) if s.i in s.F.A else {}), **(dict(z=vec([s.z])) if s.i in s.F.D else {}), **(s.comb(((s.c[0],), (s.c[1],))) if s.late else {}))
        return dict(entry=s.sent, tags=s.tags("gate", s.sent))

    @step("entries", "tags")
    def gate(s, entries, tags):
        s.at("gate", "locked")
        F = s.F
        xy, z = {j: entries[j]["xy"] for j in F.A}, {j: entries[j]["z"] for j in F.D}
        s.base(tuple(sorted(entries)) == F.S and s.shape(xy, F.A, 2) and s.shape(z, F.D, 1) and flat(entries[s.i]) == flat(s.sent))
        s.base(s.auth("gate", entries, tags, senders=F.S if s.rule("gate from all") else F.A))
        s.base(not s.late or all(t() for t in s.fits(entries, 1).values()))
        a, b = fit(xy, F.da, F.slots), fit(z, F.f)
        s.need(last_fit=a is not None and b is not None)
        a, b = fit(xy, len(F.A) - 1, F.slots) if a is None else a, fit(z, 2 * F.f) if b is None else b
        s.need(product=(s.slot @ (a[:, 0] * a[:, 1] % p) - b[0, 0]) % p == 0)
        s.absorb(entries)
        s.seen, s.kept, s.v, s.rk = dict(s.v, res=s.res), s.v.get("sh"), None, None          # seen serves the judge of the toy, and no step
        return dict(tags=s.tags("locked", ()))

    @step("tags")
    def locked(s, tags):
        s.at("locked", "passed")
        s.base(s.i in s.F.W and s.auth("locked", dict.fromkeys(s.F.S, ()), tags))
        s.passed = True
        return dict(entry=(s.share - s.kept) % p)

    @step()
    def end(s):
        s.base(s.stage not in ("task", "nonces", "locked", "passed", "dropped"))
        s.stage, out, s.rk = "dropped", s.rk, None
        return out
