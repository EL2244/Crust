"""A holder of plain_forms_inputs.py: the profile and a batch (Table E)."""
from _plain_forms_parts import *

SIZE = dict(xi=NZ, eta=NZ, xi2=NW, eta2=NW)


def base(holds, why):
    """A test of a base file, which this toy does not drop."""
    if not holds:
        raise Refused("base: " + why)


def joint_digits(I, primes=True):
    """The radices of a joint part: 2 for a bit, 3 for a trit. Past the test on primes a build rounds up to bits."""
    out = []
    for r in (2, 3):
        while I % r == 0:
            I, out = I // r, out + [r]
    return out + [2] * (I - 1).bit_length()


class Preparer(Party):
    def has(s, rule):
        """A rule on how a value is formed. Corrupt parties form labels as the honest ones do."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    @step("profile", "kid", "number", "rho", "t", "s1", "s2", "seeds", "pairs", "covers")
    def take(s, profile, **rest):
        p, f = profile, profile["f"]
        base(f >= 1 and 2 * f + 1 <= p["M"] <= p["N"] and f + 1 <= p["T"] <= p["M"] and p["b2"] <= p["bp"], "A2")
        if p["kind"] == "band":
            base(5 <= p["bm"] <= 23 and 6 <= p["bm2"] <= 23, "widths of wide masks")
            once = lambda parts, n: len(parts) == p["T"] and sorted(i for a, b in parts for i in range(a, b)) == list(range(n))
            s.need(signers=p["T"] == 2 * f + 1, centre=p["c0"] == p["c2"] == 0, line=tuple(p["line"]) == (1,) * (f + 1), chain=p["less"] == 0, open_digits=tuple(p["a"]) == (5, 6), cap_bound=p["K0"] <= 150,
                   counts=lambda: band_counts(p)[0] <= 331216 and band_counts(p)[1] <= 335072, parts=once(p["parts"][0], NZ) and once(p["parts"][1], NW))
        else:
            base(min(p["W"], p["I"], p["W2"], p["I2"]) >= 1, "E1")
            smooth = lambda I: np.prod(joint_digits(I), dtype=int) == I
            s.need(nine=p["W"] * p["I"] % 9 == 0 and p["W2"] * p["I2"] % 9 == 0, primes=smooth(p["I"]) and smooth(p["I2"]), window=s.nonce_window(p)[0] < s.nonce_window(p)[1] and s.low_room(p))
            if p["joint"] == "twins":
                s.take_twins(p)
        s.p, s.f, s.me, s.kid, s.seeds, s.pairs, s.covers, s.s1, s.s2 = p, f, *(rest[k] for k in ("number", "kid", "seeds", "pairs", "covers", "s1", "s2"))
        s.A, (t1, s.t0) = fips.expand_a(rest["rho"]), fips.power2round(rest["t"])
        s.pk, s.own, s.salt_, s.work, s.items, s.atts, s.approved, s.spent = fips.pk_encode(rest["rho"], t1), s.fresh(), None, None, {}, {}, set(), set()
        return True

    @staticmethod
    def nonce_window(p):
        kp, km = ranges(p["f"], p["b"])
        return max(kp + 8 * BETA, 8 * (G + p["R"] - p["c0"] - B) + 7 * p["P"]), min(Q - km - 8 * BETA, 8 * (G - p["c0"] + B) - 6)

    @staticmethod
    def low_room(p):
        """(T1) and (T2) leave a value at both ends of the remainder and for each top."""
        (kp, km), rest, w1 = ranges(p["f"], p["bp"]), np.array([[-1.0], [1.0]]) * Q / 2 ** (p["b2"] + 1), np.arange(16)[None]
        return bool((np.maximum(rest + kp + 16 * BETA, 16 * (BETA + p["R2"] - p["c2"]) + 15 * p["P"] + 1 - w1) + 1 <= np.minimum(rest + Q - km - 16 * BETA, 16 * (G - BETA - p["c2"]) - w1)).all())

    @step("kid")
    def salt(s, kid):
        base(kid == s.kid and s.work is None, "A4")
        s.salt_ = s.fresh()
        return s.salt_

    def roles(s, prep, S, a):
        """The rule of the profile. Rules other than the first of each kind are faults that a test must refuse."""
        p, f, helpers = s.p, s.f, [j for j in prep if j not in S]
        if p["kind"] == "short":
            return dict(owners=sorted(dict(signers=S, helpers=helpers).get(p["masks"]) or (helpers + S)[:f + 1]))
        size = f + 1 - (p["rule"] == "short runs")
        Sd = sorted(S[(a + i) % len(S)] for i in range(f + 1 - (p["rule"] == "few dithers") + (p["rule"] == "more dithers")))
        return dict(opens=[0, 1, 1] if p["rule"] == "shared part" else list(range(len(S))), runs=[tuple(sorted(S[(i + k) % len(S)] for k in range(size))) for i in range(len(S))], owners=sorted(helpers + Sd[len(helpers):]) if p["rule"] == "helper dithers" else Sd)

    @step("kid", "prep", "S", "attempts", "salts", "owners?")
    def join(s, kid, prep, S, attempts, salts, owners=None):
        """attempts: for each, the items that it names, by kind and part. A name is a carried item, or the number of another attempt."""
        p, f = s.p, s.f
        base(kid == s.kid and rising(prep) and rising(S) and len(prep) == p["M"] and len(S) == p["T"] and set(S) <= set(prep) <= set(range(1, p["N"] + 1)) and s.me in prep, "A5, A6")
        base(s.salt_ and len(salts) == len(prep) and salts[prep.index(s.me)] == s.salt_ and 1 <= len(attempts) <= p["most"], "A10, D1")
        rid, band = H("name", kid, prep, S, attempts, salts, owners), p["kind"] == "band"
        plan, carried = dict(new=[], atts={}), []
        if p.get("joint") == "twins":
            s.join_twins()
        for a, named in enumerate(attempts):
            r = s.roles(prep, S, a)
            if band:
                s.need(no_item=not named, runs=all(len(x) == f + 1 for x in r["runs"]), one_run=r["opens"] == list(range(len(S))), dither_set=len(r["owners"]) == f + 1 and set(r["owners"]) <= set(S))
            kinds = [("xi", 0), ("xi2", 0), ("eta", 0), ("eta2", 0)] if band else [("xi", 0)] + [("xi2", i) for i in range(p["stages"])]
            at = dict(r, blocks=[])
            for kind, part in kinds:
                old = named.get((kind, part))
                item = (rid, a, kind, part) if old is None else (rid, old, kind, part) if band else old
                if old is None:
                    plan["new"].append((item, kind, a, r["owners"]))
                elif not band:
                    held = s.items.get(item)
                    base(held and item not in carried and item[2:] == (kind, part) and (held["S"], held["prep"]) == (S, prep), "A9")
                    carried.append(item)
                    if kind == "xi":
                        s.need(kept_holders=owners in (None, held["owners"]))
                        at["owners"] = owners or held["owners"]
                at["blocks"] += [item] * (kind == "xi2")
                at.update({dict(xi="nonce").get(kind, kind): item})
            if not band:
                s.need(holders=p["masks"] == "signers" or len(set(at["owners"])) == len(at["owners"]) == f + 1)
                at["senders"] = at["owners"] if len(at["owners"]) > f else sorted(set(at["owners"]) | set(S))
            plan["atts"][a] = at
        for name in [x for x, at in s.atts.items() if set(carried) & {at["nonce"], *at["blocks"]}]:
            s.close(name)
        s.salt_, s.work = None, dict(rid=rid, prep=prep, S=S, plan=plan, view=rid, stage=0, old={x: s.items.pop(x) for x in carried}, wires={}, mine={}, products=[])
        s.net.join(rid, s.me, p, prep, plan)
        return True

    def turn(s, stage, reply=None):
        """Each round comes once and in order, after the test of Join, and each reply enters the view."""
        w = s.work
        good = w and w["stage"] == stage and s.net.going(w["rid"])
        if not good:
            s.work = None
        base(good, "A15")
        w["stage"], w["view"] = stage + 1, w["view"] if reply is None else H("chain", w["view"], reply)
        return w

    def stop(s, holds, why):
        if not holds and not s.corrupt:
            s.work = None
            raise Refused("base: " + why)

    def source(s, label, n, sets, binary=False):
        """The own point of a sum of pieces over these sets, and the sum of the pieces that it holds."""
        point, value = np.zeros(n, np.uint8 if binary else np.int64), np.zeros(n, np.uint8 if binary else np.int64)
        for U in sets:
            if U in s.seeds:
                x, w = draw(s.seeds[U], ("src", s.work["rid"], U, label), n, 2 if binary else Q), weight(0, (0,) + U, s.me, binary)
                point, value = (point ^ (x * w).astype(np.uint8), value ^ x.astype(np.uint8)) if binary else ((point + x * w) % Q, (value + x) % Q)
        return point, value

    def sets(s, test=lambda U: True): return [U for U in combinations(range(1, s.p["N"] + 1), s.f) if test(U)]

    def pad(s, among, n, mod, key, *label):
        out = np.zeros(n, np.int64)
        for l in among:
            if l != s.me:
                out = (out + (1 if s.me < l else -1) * draw(key(l), (*label, min(l, s.me), max(l, s.me)), n, mod)) % mod
        return out

    @step()
    def first(s):
        """Round 1: summands and dithers go to the adders, the bits of v are listed, and squares are sent."""
        w, p, f = s.turn(0), s.p, s.f
        lead, wires, numbers, lists = ([j for j in w["prep"] if j not in w["S"]] + w["S"])[:f], w["wires"], {}, {}
        for item, kind, a, _ in w["plan"]["new"]:
            n, at = SIZE[kind] // (p.get("stages", 1) if kind == "xi2" else 1), (item[1] if s.has("position attempt") else 0, kind if s.has("position item") else kind[-1] == "2", item[3])
            for i in range(f + 1):
                point, value = s.source(at, n, s.sets(lambda U: set(lead[:i]) <= set(U) and (i == f or lead[i] not in U)))
                wires[item, i], wires[item, "x"] = point, (wires.get((item, "x"), 0) + point * (p["line"][i] if kind[:3] == "eta" else 1)) % Q
                if s.me == lead[i] if i < f else s.me not in lead:
                    numbers[item, i if i < f else "set"] = larger(value)
        for a, at in w["plan"]["atts"].items():
            old = w["old"].get(at["nonce"])
            for j in at["owners"]:
                known = lambda vec, k, n: s.source((a if s.has("position attempt") else 0, vec, j), (k, n), s.sets(lambda U: j not in U), True)
                kept = old and j in old["owners"]
                wires[a, "u", j], u = (old["bits"][j], old["u"]) if kept else known("u", 3, NZ)
                wires[a, "u2", j], u2 = known("u2", 4, NW)
                if j == s.me:
                    num = lambda x: (x.astype(np.int64) << np.arange(len(x))[:, None]).sum(0)
                    w["mine"][a] = dict(u=u if kept else num(u), u2=num(u2), m=0, m2=0)
                    numbers.update({(("copy", a, vec), j): w["mine"][a]["u" + vec] for vec in ("", "2")})
                for vec, n in (("", NZ), ("2", NW)) if p["kind"] == "short" else ():
                    (k, odd, _), weights = piece(p["W" + vec]), s.weights(vec)
                    (hp, hv), (mp, mv) = known("high" + vec, k, n), known("mask" + vec, len(weights) - k, n)
                    wires[a, "m" + vec, j] = np.concatenate([mp, hp])
                    if j == s.me:
                        v = draw(s.own, ("piece", w["rid"], a, vec) if s.has("piece name") else ("piece", vec), n, odd)
                        last = (v >= 1 << len(mv) >> 1) * (len(mv) > 0)
                        bits = np.concatenate([to_bits(v - last * (weights[len(mv) - 1] if len(mv) else 0), len(mv))[:len(mv) - 1], last[None].astype(np.uint8)])[:len(mv)]
                        lists[a, vec], w["mine"][a]["m" + vec], w["mine"][a]["parts" + vec] = bits ^ mv, v + odd * num(hv), (v, mv)
        w["lists"] = lists
        s.net.enter(w["rid"], s.me, wires, s.numbers(numbers))
        return dict(lists=lists, terms=s.joint(0))

    def numbers(s, x): return x

    def weights(s, vec):
        k, odd, weights = piece(s.p["W" + vec])
        n = len(weights) - k
        return weights if s.has("weights") else [1 << i for i in range(n)] + weights[n:]

    def digits(s):
        """The digits of the joint parts, as (attempt, vector, digit, radix), and the number of places with spares. In a mixed layout a bit and a trit of the low mask share each twin."""
        p = s.p
        return [(a, vec, i, r, (n + 8) * (2 if p["mixed"] and vec else 1)) for a in s.work["plan"]["atts"] for vec, n in (("", NZ), ("2", NW)) for i, r in enumerate(joint_digits(p["I" + vec]))] if p["kind"] == "short" else []

    def joint(s, rnd):
        """Terms for squares and kept squares (round 0) and cubes (round 1), from a panel of 2f + 1."""
        w, out = s.work, {}
        if s.p.get("joint") == "twins":
            return out
        panel = tuple(w["prep"][:2 * s.f + 1])
        for d in s.digits():
            if rnd == 0:
                w["wires"][d, "pi"] = s.source((d, "pi"), d[4], s.sets())[0]
                w["wires"][d, "zeta"] = s.source((d, "zeta"), d[4], s.sets())[0] * (d[3] == 3)
            if s.me in panel and (rnd == 0 or d[3] == 3):
                x = w["wires"][d, "pi"] * w["wires"][d, "pi" if rnd == 0 else "sq"] - w["wires"][d, "zeta"] * (rnd == 0)
                out[d] = (x % Q * weight(s.me, panel) + s.pad(panel, d[4], Q, s.pairs.get, "pad", rnd, w["view"], d)) % Q
        return out

    def roots(s, d, reply):
        """The public tests on a square or cube, the places that serve, and the factors that turn pi into a digit."""
        root = power(reply, 1862315) if d[3] == 3 else square_roots(reply)
        if s.keeps("root"):
            s.stop(((root * root % Q * root if d[3] == 3 else root * root) % Q == reply).all(), "no root")
        use, spare = np.arange(d[4] - 8), [i for i in range(d[4] - 8, d[4]) if reply[i]]
        zero = np.nonzero(reply[use] == 0)[0] if s.has("spare") else []
        s.stop(len(zero) <= len(spare), "no spare")
        use[zero] = spare[:len(zero)]
        return use, inverse(root[use])

    def digit(s, d, reply):
        w, own = s.work, slice(d[3] - 2, None, 2) if d[4] > NW + 8 else slice(None)
        use, r = s.roots(d[:4] + (len(reply[own]),), reply[own])
        x = w["wires"][d, "pi"][own][use] * r % Q
        w["wires"][d, "digit"] = (x + 1) * inv(2) % Q if d[3] == 2 else ((x - w["wires"][d, "sq"][own][use] * r % Q * r) % Q * inv(1898495) + s.has("trit plus one")) % Q

    def shown(s, rnd, sums):
        """Replies to squares, kept squares and cubes, with their rows."""
        w, twins = s.work, s.p.get("joint") == "twins"
        form = "P" if twins and not s.has("rows on single points") else ""
        s.stop(sums.keys() == {d for d in s.digits() if rnd == 0 or d[3] == 3} and all(residues(x, d[4]) for d, x in sums.items()), "form")
        for d, x in sums.items():
            kept = rnd == 0 and d[3] == 3
            if s.has("kept row" if kept else "square row" if rnd == 0 else "cube row"):
                w["products"].append(((d, "pi" + form), (d, ("pi" if rnd == 0 else "sq") + form), (d, "zeta" + form) if kept else None, x))
            if kept:
                w["wires"][d, "sq"] = (w["wires"][d, "zeta"] + x) % Q
                if twins:
                    w["wires"][d, "sqP"] = (w["wires"][d, "zetaP"] + s.through(x)) % Q
            else:
                s.digit(d, x)

    @step("lists", "sums")
    def second(s, lists, sums):
        w = s.turn(1, (lists, sums))
        want = {(a, vec, j) for a, at in w["plan"]["atts"].items() for j in at["owners"] for vec in ("", "2")} if s.p["kind"] == "short" else set()
        s.stop(lists.keys() == want and (s.corrupt or all(np.array_equal(lists[a, vec, s.me], x) for (a, vec), x in w["lists"].items())), "own lists")
        for (a, vec, j), e in lists.items():
            k, _, weights = piece(s.p["W" + vec])
            s.stop(digits(e, (len(weights) - k, NW if vec else NZ), 2), "form")
            w["wires"][a, "m" + vec, j][:len(e)] ^= e.astype(np.uint8)
        if s.p.get("joint") != "twins":
            s.shown(0, sums)
        return dict(terms=s.joint(1))

    @step("sums", "opened")
    def third(s, sums, opened):
        """Cubes and the digits that open come in, and the difference goes out."""
        w, p, out = s.turn(2 + 4 * (s.p.get("joint") == "twins"), (sums, opened)), s.p, {}
        s.shown(1, sums)
        top = lambda kind: 8 if kind == "xi" else 2 ** p["a"][kind == "eta2"]
        s.stop(opened.keys() == {x[0] for x in w["plan"]["new"] if x[1] != "xi2"} and all(digits(x, SIZE[i[2]], top(i[2])) for i, x in opened.items()), "form")
        w["opened"] = opened
        for a, at in w["plan"]["atts"].items():
            x = lambda item: w["old"][item]["x"] if item in w["old"] else w["wires"][item, "x"]
            m0 = {vec: np.zeros(n, np.int64) for vec, n in (("", NZ), ("2", NW))}
            for vec in m0:
                factor = p.get("W" + vec)
                for d in [d for d in s.digits() if d[:2] == (a, vec)]:
                    m0[vec], factor = (m0[vec] + factor * w["wires"][d, "digit"]) % Q, factor * d[3]
            at["points"] = dict(xi=x(at["nonce"]), xi2=np.concatenate([x(i) for i in at["blocks"]]), m0=m0[""], **{k: x(at[k]) for k in ("eta", "eta2") if k in at})
            w["wires"][a, "m0"], w["wires"][a, "P"] = m0[""], (times_a(s.A, (at["points"]["xi"] * I8 - m0[""]) % Q) + m0["2"] - at["points"]["xi2"] * I16) % Q
            send = tuple(at.setdefault("senders", at["owners"]))
            if s.me in send:
                m = w["mine"].get(a, dict(u=0, u2=0, m=0, m2=0))
                term = weight(s.me, send) * w["wires"][a, "P"] - times_a(s.A, (m["u"] * I8 + m["m"] + np.zeros(NZ, np.int64)) % Q) + m["m2"] + m["u2"] * I16
                out[a] = (term + s.pad(send, NW, Q, s.pairs.get, "pad", 2, w["view"], a)) % Q
        return out

    @step("sums", "J?", "rest?")
    def fourth(s, sums, J=None, rest=None):
        """The reply to the difference. The party hands its points and claims to the check."""
        w, p = s.turn(3 + 4 * (s.p.get("joint") == "twins"), (sums, J, rest)), s.p
        s.stop(sums.keys() == w["plan"]["atts"].keys() and all(residues(x, NW) for x in sums.values()), "A13")
        cl = dict(D={}, g={}, J={}, products=w["products"], weights={v: s.weights(v) for v in ("", "2")} if p["kind"] == "short" else {})
        for a, at in w["plan"]["atts"].items():
            g = w["old"][at["nonce"]]["g"] if at["nonce"] in w["old"] else w["opened"][at["nonce"]]
            D = (sums[a] + times_a(s.A, (g * I8 - G + p.get("c0", 0)) % Q) + G2 - p.get("c2", 0)) % Q
            own = J is None or s.has("own index")
            at.update(g=g, D=D, J=(32 * D * 2 ** p["b2"] + Q) // (2 * Q) if own else J[a])
            at["rest"] = 16 * D - at["J"] * Q / 2 ** p["b2"] if own else rest[a] / 1.0
            w["wires"][a, "side"] = (sums[a] - w["wires"][a, "P"]) % Q
            cl["D"][a], cl["g"][a], cl["J"][a] = D, g, at["J"]
        cl["opened"] = {i: x for i, x in w["opened"].items() if i[2] == "xi" or s.has("top row")}
        cl["ties"] = [(x[0], i) for x in w["plan"]["new"] for i in range(s.f) if x[1][:3] != "eta" or s.has("mask tie")]
        cl["sums"] = [(a, cl["weights"], not s.has("same bits")) for a in w["plan"]["atts"]] if s.has("tie") else []
        s.net.enter(w["rid"], s.me, w["wires"], {})
        s.net.end(w["rid"], s.me, w["view"], cl)
        return True

    @step()
    def verdict(s):
        w, p = s.turn(4 + 4 * (s.p.get("joint") == "twins")), s.p
        W, s.work = s.net.verdict(w["rid"], s.me), None
        base(W is not None, "Verdict")
        for a, at in w["plan"]["atts"].items():
            mine, away = w["mine"].get(a, {}), [j for j in at["owners"] if j not in w["S"]]
            if p["kind"] == "short":
                held = dict(S=w["S"], prep=w["prep"])
                s.items[at["nonce"]] = dict(held, x=at["points"]["xi"], g=at["g"], owners=at["owners"], u=mine.get("u", 0), bits={j: w["wires"][a, "u", j] for j in at["owners"]})
                s.items.update({i: dict(held, x=x) for i, x in zip(at["blocks"], np.split(at["points"]["xi2"], p["stages"]))})
            if s.me in w["S"]:
                s.atts[w["rid"], a] = dict(at, S=w["S"], W=W[a], last=w["view"], stage="ready", u=mine.get("u", 0), m=mine.get("m", 0), tops={k: w["opened"][at[k]] for k in ("eta", "eta2") if k in at},
                                           bits={j: w["wires"][a, "m", j] for j in away if p["kind"] == "short"})
            elif mine and not s.keeps("helper erases"):
                s.atts[w["rid"], a] = dict(at, S=w["S"], stage="helper", mine={k: mine[k] for k in ("u", "u2", "m", "m2")})
        return w["view"]

    def close(s, name): s.atts.pop(name, None)


def power(x, e):
    out, x = np.ones_like(x), x % Q
    while e:
        out, x, e = out * x % Q if e & 1 else out, x * x % Q, e >> 1
    return out


def inverse(x): return power(x, Q - 2)


def square_roots(x):
    """The smaller root of each square. q - 1 is 1023 times 2^13, and 10 is no square."""
    r, t, c = power(x, 512), power(x, 1023), pow(10, 1023, Q)
    for i in range(12, 0, -1):
        odd = power(t, 1 << i - 1) == Q - 1
        r, t, c = np.where(odd, r * c % Q, r), np.where(odd, t * (c * c % Q) % Q, t), c * c % Q
    return np.minimum(r, (Q - r) % Q)
