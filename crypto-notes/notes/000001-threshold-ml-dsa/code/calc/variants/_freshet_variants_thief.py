"""The adversary's own computation on the ring, for freshet_variants_keys.py.

The thief reads the replies that honest parties sent, the requests that they answered, the values of their builds, the states of cheaters, and a state or a torn store only where a play grants it.
It strips pads, writes each share as a linear equation at each of the 256 roots, solves for the key and signs. Only the functions named judge read the true values.
"""
import itertools

import numpy as np

import _fips204 as F
from _freshet_variants_dealing import count, locks, slots
from _freshet_variants_party import Reader, message, view_of
from _freshet_variants_values import OnRing, intt, lag, ntt
from _inputs_kit import H

Q = F.Q
ONE = np.eye(1, 256, dtype=np.int64)[0]


def inverse(a):
    out, e = np.ones_like(a), Q - 2
    while e:
        out, a, e = out * a % Q if e & 1 else out, a * a % Q, e >> 1
    return out


def solve(rows, target):
    """rows are (coefficients, value) modulo q. Gives the value of the target if it lies in their span."""
    pivots = {}

    def cut(co, val):
        co, val = np.array(co, np.int64) % Q, np.array(val, np.int64) % Q
        for k, (p, v) in pivots.items():
            co, val = (co - co[k] * p) % Q, (val - co[k] * v) % Q
        return co, val
    for co, val in rows:
        co, val = cut(co, val)
        if co.any():
            k = int(np.flatnonzero(co)[0])
            inv = pow(int(co[k]), -1, Q)
            pivots[k] = co * inv % Q, val * inv % Q
    co, val = cut(target, np.zeros_like(rows[0][1]))
    return None if co.any() else -val % Q


class Shadow(Reader):
    """What the requests to an honest party fix: plan, pairs, list and table."""

    def __init__(s, r, l):
        super().__init__(r.net, "shadow")
        s.keys, s.terms, s.D, s.tab, s.pk, s.t0, s.two, s.void, s.torn = r.keys, r.terms, r.D, getattr(r, "tab", None), getattr(r, "pk", None), getattr(r, "t0", None), None, [], r.torn.get(l, {})


class System:
    """Equations on the slots of lots and keys, at all roots at once. A lot is ("lot", dealer, number), and a key is ("key", k)."""

    def __init__(s, r): s.r, s.net, s.pivots, s.known, s.base, s.clashes = r, r.net, {}, {}, slots(r.nu) + r.C, 0

    def held(s, x, c):
        pts = s.r.kept[c]
        return pts[x[1]]["x"][x[2]] if x[0] == "lot" else sum(pts[i]["x"][s.r.lots[i]["key"][x[1]]] for i in s.r.K) % Q

    def dealt(s, i, a):
        """The slots of a lot that a cheater dealt, or whose seed is known."""
        if i in s.r.C and ("lot", i, a) not in s.known:
            got = {l: s.net.boxes[p[1]][1]["x"][a] for l, p in s.r.front[i]["parcels"].items()}
            who = sorted(got)[:s.r.e + 1]
            s.known["lot", i, a] = s.net.move(who, slots(s.r.nu), [got[l] for l in who])
        return s.known.get(("lot", i, a))

    def add(s, terms, l, value):
        """The sum of factor times the point of x at party l is this value. terms holds (x, factor at the roots). l may be a slot."""
        w, co, val = lag(tuple(x % Q for x in s.base), (l % Q,), Q)[0], {}, ntt(value)
        for x, factor in terms:
            fixed = sum(s.held(x, c) * w[s.r.nu + j] % Q for j, c in enumerate(s.r.C))
            have = s.dealt(*x[1:]) if x[0] == "lot" else None
            for u in range(s.r.nu):
                if have is not None:
                    fixed = fixed + have[u] * w[u] % Q
                else:
                    co[x, u] = (co.get((x, u), 0) + factor * w[u]) % Q
            val = (val - factor * ntt(fixed)) % Q
        while co := {k: v for k, v in co.items() if v.any()}:
            lead = max(co)      # lots go before keys
            if lead not in s.pivots:
                if co[lead].all():
                    inv = inverse(co[lead])
                    s.pivots[lead] = {k: v * inv % Q for k, v in co.items()}, val * inv % Q
                return
            (p, v), t = s.pivots[lead], co[lead]
            co, val = {k: (co.get(k, 0) - t * p.get(k, 0)) % Q for k in co.keys() | p.keys()}, (val - t * v) % Q
        s.clashes += bool(val.any())      # an equation that follows from others must agree with them

    def sums(s, k): return {x[1]: p for x, p in s.pivots.items() if x[0] == ("key", k)}

    def key(s, k):
        got, out = s.sums(k), []
        for u in range(s.r.nu if len(got) == s.r.nu else 0):
            out.append((got[u][1] - sum(got[u][0].get((("key", k), j), 0) * out[j] % Q for j in range(u))) % Q)
        return intt(np.array(out)) if out else s.rounded(k)

    def rounded(s, k):
        """With two shares beside those of cheaters one value of each polynomial is free. The guess is the shortest part of honest makers, with 0 in the sixth slot."""
        got, at = s.sums(k), lambda u, j: got[u][0].get((("key", k), j), np.zeros(256, np.int64))
        if sorted(got) != [1, 2] or any((at(u, j) != at(u, j)[0]).any() for u in got for j in range(u)):
            return None
        own = F.centre(sum((s.dealt(i, s.r.lots[i]["key"][k]) for i in s.r.K if i in s.r.C), np.zeros((3, 2, 256), np.int64)))
        x = np.arange(-1500, 1501)[:, None, None] + own[0]
        y = F.centre(intt(got[1][1]) - at(1, 0)[0] * (x % Q))
        z = F.centre(intt(got[2][1]) - at(2, 0)[0] * (x % Q) - at(2, 1)[0] * (y % Q))
        best = ((x - own[0]) ** 2 + (y - own[1]) ** 2 + (z - own[2]) ** 2 * np.array([1, 1 << 16])[:, None]).argmin(0)[None]
        return np.array([np.take_along_axis(v, best, 0)[0] for v in (x, y, z)]) % Q


class Stolen(OnRing):
    """The ring with ten parties and a thief. wide takes all 8,192 shifts in the votes of the shift."""
    N, wide, loot = 10, False, None

    def lot(n, sid, i, a, *rest):
        out = super().lot(sid, i, a, *rest)
        n.lots.setdefault((sid, i, a), out[0])      # for the judge
        return out

    def root(n, g): return ntt(n.spin(ONE, g))

    def centred(n, bw):
        """A rounded w for which w + A y+ has small low bits, at the shift (0, 0)."""
        w = (2 * F.G2 * n.rng.integers(0, 16, n.shape) - n.image(n.shift(0, 0))) % Q
        return ((w << (bw + 1)) + Q) // (2 * Q) % (1 << bw)

    def scores(n, w, radii):
        """The scores of all 8,192 shifts, by rising a + 512 b."""
        A, out = np.array([n.spin(n.a1[:, 0], a).ravel() for a in range(512)]), {R: [] for R in radii}
        for b in range(16):
            x = ((w + n.spin(n.a1[:, 1], b)).ravel() + A) % Q
            x = np.abs(F.centre(x - 2 * F.G2 * F.high_bits(x)))
            [out[R].append((np.maximum(0, R + x - F.G2) ** 2).sum(1)) for R in radii]
        return {R: np.concatenate(v) for R, v in out.items()}

    def steered(n, w, bw, R, delta, coin):
        if delta is None or not n.wide:
            return super().steered(w, bw, R, delta, coin)
        w = (n.dec(w, bw) + n.image(delta)) % Q
        if (at := H("least", w, R)) not in n.done:
            s = n.scores(w, [R])[R]
            n.done[at] = np.flatnonzero(s == s.min()).tolist()
        k = n.done[at][(coin or 0) % len(n.done[at])]
        return (k % 512, k // 512), F.high_bits(w + n.spin(n.a1[:, 0], k % 512) + n.spin(n.a1[:, 1], k // 512))

    def opened(n, r, votes):
        """Shares under pads that T rows open. A party that showed as many mixes as the lock has polynomials has shown all its rows, so a lock of one polynomial has one row for all digests."""
        rows, out, size = {}, [], locks(r.par)[1]
        mix = lambda x: (x["v"], x["d"] if size > 1 else b"")
        for v, l in {(x["v"], x["l"]) for x in votes}:
            mine = list({x["d"]: x for x in votes if (x["v"], x["l"]) == (v, l)}.values())
            for d in {x["d"] for x in votes if x["v"] == v} if len(mine) >= size > 1 else ():
                got = solve([(r.weights(1, x["d"]), x["reply"]["row"].ravel()) for x in mine], r.weights(1, d))
                rows.setdefault((v, d), {}).update({} if got is None else {l: got.reshape(r.D, n.el)})
        for x in votes:
            rows.setdefault(mix(x), {}).setdefault(x["l"], x["reply"]["row"])
        for (v, d), got in rows.items():
            mine = {c: r.p[c].part(r.p[c].row, v, 1, d) for c in r.C}
            for S in itertools.combinations(sorted(got), r.T - r.f):
                psi = n.move(list(S) + r.C, [0], [got[l] for l in S] + list(mine.values()))[0]
                fit = [x for x in votes if mix(x) == (v, d) and x["reply"]["chk"] == r.G("key", x["d"], x["l"], r.ev(psi, x["l"]))]
                if fit:
                    out += [x | dict(z=(x["reply"]["ct"] - n.hidden(r.G("pad", x["d"], x["l"], r.ev(psi, x["l"])), x["reply"]["ct"].shape, "pad")) % Q) for x in fit]
                    break
        return out

    def untie(n, r, sys, shares):
        """A coin picked each challenge among a few. Short slots show which shares answer one challenge, and then which choices give a short key."""
        short, found = lambda x, bound: np.abs(F.centre(x)).max() < bound, []
        for v in sorted({x["v"] for x in shares}):
            mine = {x["l"]: x for x in shares if x["v"] == v}
            one = next(iter(mine.values()))
            own = lambda c: [(sum(n.spin(sys.held(("lot", i, a), j), g) for i, a, g in one["lots"]) + n.times(c, sys.held(("key", one["key"]), j))) % Q for j in r.C]
            for c, S in itertools.product(one["cs"], itertools.combinations(sorted(mine), r.nu)):
                pts = [mine[l]["z"] for l in S] + own(c)
                if short(n.move(list(S) + r.C, slots(r.nu), pts), F.G1):
                    at = dict(zip(mine, n.move(list(S) + r.C, list(mine), pts)))
                    found += [(l, [intt(ntt(x["z"] - at[l]) * inverse(ntt(d - c)) % Q) for d in x["cs"] if (d != c).any()]) for l, x in mine.items() if (x["z"] != at[l]).any()]
                    break
        picks = list(dict(found).items())[:r.nu]
        for choice in itertools.product(*(x for _, x in picks)) if len(picks) == r.nu else ():
            if short(n.move([l for l, _ in picks] + r.C, slots(r.nu), list(choice) + [sys.held(("key", 0), j) for j in r.C]), 1 << 12):
                [sys.add([(("key", 0), n.root(0))], l, x) for (l, _), x in zip(picks, choice)]

    def steal(n, r):
        """Gives the number of sums on keys that the thief computes at all roots and the judge finds true. loot also says whether a forgery passes, and counts the shares in clear."""
        n.loot = 0, False, 0
        if not hasattr(r, "K"):
            return 0
        sys, see, seeds, votes, later = System(r), {l: Shadow(r, l) for l in r.good}, {}, [], []
        turned = lambda lots, g=0: [(("lot", i, a), n.root((h + g) % 512)) for i, a, h in lots]
        for name, l, m, reply, par in r.heard:
            x = see[l]
            x.par = par
            if name == "echo_plan":
                x.P, x.plan = m["P"], x.G("plan", r.deal_, m["total"], m["K"], m["P"])
            elif name == "test":
                g, x.two = x.lines(x.plan, x.P, m.get("g"), m.get("pairs"))
                later += [(turned(x.nonce(x.plan, x.P, r.lots, a)) + turned(x.nonce(x.plan, x.P, r.lots, b), g), l, v) for (a, b), v in zip(x.two, reply["v"])]
            elif name == "echo_list":
                x.void = m["void"]
            elif name == "open" and "lots" in reply:
                lots = {i: x.listed(x.plan, x.P, r.lots, x.two, x.void, i) for i in x.P} if x.keeps("opened lots") or "lots" not in m else m["lots"]
                [seeds.setdefault((i, a), {}).update({l: sd}) for i, v in lots.items() for a, sd in zip(v, reply["lots"][i]["sd"])]
            elif name == "show":
                later += [(turned([(m["dealer"], a, 0)]), l, v) for a, v in reply.items()]
            elif name == "table":
                x.entries = m["entries"]
                vars(x).update(x.torn)
            elif name == "finalize":
                M, u, t = m["M"], m.get("u"), r.terms["first"]
                dig, told = x.dig(M, u), {k: m[k] for k in ("w", "delta", "ab", "k", "t0") if k in m}
                got = [x.asked(M, dig, m["phi"], view_of(M) - t, None if u is None else u - t, coin, **told) for coin in ([None] if x.rule("first tie") else range(16))]
                key, entry = got[0][1], x.entries[got[0][0]]
                cs = list({c.tobytes(): c for *_, c in got}.values())
                votes.append(dict(l=l, v=view_of(M) - t, d=x.second(dig, m["phi"]), key=key, cs=cs, reply=reply, lots=x.nonce(x.plan, x.P, r.lots, x.serves(entry[0], x.two)) if entry else []))
        for l, state in r.states.items():
            [seeds.setdefault((i, a), {}).update({l: sd}) for i, p in state.get("pts", {}).items() for a, sd in p["sd"].items()]
            later += [([(("key", k), n.root(0))], l, v) for k, v in enumerate(state.get("s1", []))]
        keyed = count(r.terms) * (1 + r.par["xs"])
        for (i, a), got in seeds.items():
            got |= {c: r.kept[c][i]["sd"][a] for c in r.C}
            if len(got) >= r.D and i not in r.C:
                who = sorted(got)[:r.D]
                sys.known["lot", i, a] = OnRing.lot(n, r.sid, i, a, n.move(who, [0], [got[l] for l in who])[0], r.par["ws" if a < keyed else "wy"], r.nu, 0 if a < keyed else r.par["bw"])[0]
        for k in range(count(r.terms)):
            parts = [sys.dealt(i, r.lots[i]["key"][k]) for i in r.K]
            later += [([(("key", k), n.root(0))], at, sum(x[u] for x in parts) % Q) for u, at in enumerate(slots(r.nu))] if all(x is not None for x in parts) else []
        shares = n.opened(r, votes)
        later += [(turned(x["lots"]) + [(("key", x["key"]), ntt(x["cs"][0]))], x["l"], x["z"]) for x in shares if len(x["cs"]) == 1]
        [sys.add(*x) for x in later]
        n.untie(r, sys, [x for x in shares if len(x["cs"]) > 1])
        signed = [n.forge(r, k, n.unpack(x)) for k in range(count(r.terms)) if (x := sys.key(k)) is not None]
        assert not sys.clashes
        n.loot = n.judge_sums(r, sys), any(n.judge_forgery(r, *x) for x in signed if x), len(shares)
        return n.loot[0]

    def forge(n, r, k, s1):
        """A signature by s1 alone, on a block that nobody proposed."""
        M = message(r.terms["first"] + k * r.terms["span"], b"forged", chain=r.terms["chain"], epoch=r.terms["epoch"])
        for _ in range(20):
            y, salt = n.rng.integers(-1 << 14, 1 << 14, (5, 256)), n.rng.bytes(0 if r.par["variant"] == "shift" else 48)
            ctx, msg = (salt, M) if r.par["form"] == "ctx" else (b"", salt + M)
            w1, mu = F.high_bits(n.image(y)), n.mu(r.pk[k], ctx, msg)
            c = n.point(mu, w1)
            if sig := n.finish((y + n.times(c, s1))[None] % Q, r.pk[k], mu, c, 0, w1, ctx, msg):
                return M, salt, sig

    def judge_forgery(n, r, M, salt, sig):
        o = r.outsider()
        return bool(o and o.accept(M=M, salt=salt, sig=sig)) and all(x["M"] != M for x in n.log)

    def judge_sums(n, r, sys):
        keys, out = next((n.vouched[l] for l in r.good if l in n.vouched and n.vouched[l][0][0][0] == r.sid), []), 0
        for k, lots in enumerate(keys):
            true = ntt(sum(n.lots[x] for x in lots))
            out += sum(bool((sum(co[x] * true[x[1]] % Q for x in co) % Q == val).all()) for co, val in sys.sums(k).values())
        return out

    def element(n, r, lock, d, l):
        """The value at (0, l) of the mix of a lock for the digest d, if the rows of cheaters and the rows shown in view 1 fix it."""
        size, step = len(r.weights(lock, d)), ("notarize", "finalize")[lock]
        at = lambda x, al: np.concatenate([lag(tuple(range(r.T)), (x,), Q)[0] * a % Q for a in al])
        rows = [(at(c, np.eye(size, dtype=np.int64)[k]), r.ev(r.p[c].row[:, 0, lock * locks(r.par)[0] + k], l)) for c in r.C for k in range(size)]
        for name, j, m, reply, _ in r.heard:
            if name == step:
                rows.append((at(j, r.weights(lock, r.second(r.dig(m["M"]), m["phi"]) if lock else r.dig(m["M"]))), r.ev(reply["row"], l)))
        return solve(rows, at(0, r.weights(lock, d)))

    def early_salt(n, r, M):
        """The polynomial that gives the salt, from one more point beside the columns of cheaters. The judge reads it off honest columns."""
        d, col = r.dig(M), lambda l: r.p[l].part(r.p[l].col[0], 0, 0, r.dig(M))
        got = n.element(r, 0, d, 1)
        true = n.move(r.good[:r.D], range(r.D), [col(l) for l in r.good[:r.D]])
        return got is not None and n.same(n.move([1] + r.C, range(r.D), [got] + [col(c) for c in r.C]), true)

    def early_share(n, r, M, phi, l):
        d = r.second(r.dig(M), phi)
        got, ct = n.element(r, 1, d, l), next(x[3]["ct"] for x in r.heard if x[:2] == ("finalize", l))
        true = next(x["z"] for x in n.log if x["i"] == l)      # for the judge
        return got is not None and n.same(ct - n.hidden(r.G("pad", d, l, got), ct.shape, "pad"), true)
