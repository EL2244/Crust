"""The secret rounding on circulant codes (Table C of proofs/cores-circulant.md): parties that take messages, and plays. circulant_inputs.py runs them.

Five or seven holders, five to twelve places and the true q. Residues, points, pads, masks, lists, exact and packed sums, the hand-off of a packed x, layouts and windows are real, and terms show whole.
Set-up, key, Join, gates, the link (three sums on values), the supply of dealt values, the opening of the top, the values of tags and the coordinator's copy of the program are ideal. Ranges are those of section 4.
Shifts of late inputs are formed by substitution, which reads the form of the chain. Tests of the base files have no name here and are never dropped.
Sizes: b = 5 and r = 9 unless a play names others, so the bounds of Table C on b are not tested. A challenge has three entries, so c s2 stays within m = 12. A cell then has 261,889 points beside a margin of 192, and a range
that is short by a cell or two gives a false lift within a few hundred runs. At b = 15 a cell has 256 points beside a margin of 16 x 196, which _circulant_full.py runs. Plays in which the adversary sets the size of the gap also run at b = 15.
"""
import copy
from math import ceil, log2

import numpy as np

from _circulant_parts import NAMED, Q, Box, Holder, World, bears, chain, challenge, code, forward, gamma, has_form, inv, larger, number, rank, weight, whole, word
from _inputs_kit import H, Lin, Party, Refused, step

G8, BIG, I16 = (Q - 1) // 2, (1 << 61) - 1, inv(16)
LIGHT, SEVEN = NAMED["5,2:1,2,2b"], NAMED["7,2:2,3,4b"]
is_row = lambda c: "row" in c                                                   # a matrix of one line, with one column for each dealer
matrix = lambda c, memo={}: memo.setdefault(repr(c), np.array([c["row"]]) if is_row(c) else whole(c))
size = lambda c: (len(c["row"]), 1, 0) if is_row(c) else (c["M"], c["t"], c["k"])      # positions, vectors, late vectors
add = lambda c, words, n: [sum(e * w for e, w in zip(c["row"], words)) % (1 << n)] if is_row(c) else chain(c, words, n)
cell = lambda b: ceil(Q / 2 ** b)
reach = lambda c, l, b: (lambda w: ((w - 1) * cell(b) + w, w))(int(np.abs(matrix(c)[l]).sum()))      # kappa+ and kappa- of a line of weight w
family = lambda net, p: [U for U in net.seeds if p % net.N + 1 in U]            # a smaller family of sets: those that hold the next party


def row(**more):
    out = dict(N=5, f=2, T=3, supply="seeds", way="operand", coarse=False, b=5, r=9, m=12, codes=[LIGHT], groups=[0], at=[(0, l) for l in range(5)])
    out.update(more)
    return out


def law(net, rule):
    """A rule on how values are formed. Corrupt parties follow it too, unless a play says otherwise."""
    net.met.add(rule)
    return rule not in net.drop


def wires(r, at):
    """The wires of an attempt that hold a place: lanes of three groups on dealt values. A lane with no place is fill."""
    if r["supply"] != "dealt":
        return [[x] for x in at if x]
    return [[(s + i, l) for i in range(3)] for s, l in sorted({(g // 3 * 3, l) for g, l in filter(None, at)})]


def lowered(point, b, r, low=True):
    """The operand: its word on b digits, its residue and its arc."""
    arc, R = divmod(point, Q)
    F = larger(R) >> 27 - r << 27 - r
    return (F >> 23 - b, gamma(F), arc) if low else ((R << b) // Q, R, arc)


class Gates(Box):
    def __init__(b, net):
        super().__init__(net)
        b.parts, b.tops, b.hidden = {}, {}, net.rng.bytes(32)

    def packed(b, p, rid, at):
        """A point of a drawn packed residue of degree f + 1."""
        x = sum(b.net.one(b.hidden, rid, at, d) * pow(p.j, d, Q) for d in range(b.net.f + 2))
        return b.net.show(x) if p.corrupt else x

    def mask(b, rid, pr, a, place):
        """The drawn residue under an exact sum, or slot a of the one under a packed sum."""
        if pr["supply"] == "packed":
            return sum(b.net.one(b.hidden, rid, place, d) * (-a) ** d for d in range(b.net.f + 2))
        return sum(b.net.one(k, "r", rid, a, place) for k in b.net.seeds.values())

    def weights(b, rid, panel, honest):
        """What a coordinator can expand once the honest parts of the coin have left."""
        return b.coin(rid, len(b.joined[rid][honest[0]]["ties"])) if set(panel) & set(honest) <= b.parts.get(rid, set()) else None

    def bits(b, rid, pr, view, J):
        """The top bits and the 23 (or n) bits with which number J enters."""
        p, n, seeds = pr["dealer"][J], pr["b"] + 4, b.net.seeds
        if J in pr["late"]:
            x = view["late"][J] ^ word(seeds, p, n if pr["coarse"] else 27, pr["mask"][J])
            return (0, x) if pr["coarse"] else (x >> 23, x & (1 << 23) - 1)
        if pr["supply"] != "seeds":
            return b.owned[rid, p, J]
        if pr["coarse"]:
            return 0, word(seeds, p, n, pr["source"][J], pr["sets"][p])
        return word(seeds, p, 4, ("alpha", pr["source"][J]), pr["tops"][p]), view["lists"][J] ^ word(seeds, p, 23, pr["mask"][J])

    def run(b, rid, pr, view):
        net, n, B, out, gaps = b.net, pr["b"] + 4, pr["b"], {}, {}
        ent = {J: b.bits(rid, pr, view, J) for J in pr["dealer"]}
        R = lambda J: net.val(sum((net.one(k, *pr["source"][J]) for U, k in net.seeds.items() if pr["dealer"][J] not in U and (pr["sets"][pr["dealer"][J]] is None or U in pr["sets"][pr["dealer"][J]])), Lin()))
        for a in range(pr["K"]):
            line, total = {}, {}
            for g, c in enumerate(pr["codes"]):
                M, t, _ = size(c)
                e = [ent[a, g, v, i] for v in range(t) for i in range(M)]
                for l, I in enumerate(add(c, [F if pr["coarse"] else (top << B) + (F >> 23 - B) for top, F in e], n)):
                    line[g, l], total[g, l] = I, sum(int(x) * (Q * top + gamma(F)) for x, (top, F) in zip(matrix(c)[l], e))
            W, S = [], []
            for place, at in enumerate(pr["at"]):
                op, res, arc = view["operand"][a][place]
                W.append((line.get(at, 0) + op) % (1 << n) >> B)
                S.append((total.get(at, 0) + (res + Q * arc if at not in pr["lines"] else 0)) % (16 * Q))
                if at and pr["supply"] != "seeds" and not pr["coarse"]:
                    gaps[a, place] = total[at] - net.val(b.mask(rid, pr, a, place)) - view["d"][a, place] - (res if at in pr["lines"] else 0)
            out[a] = dict(W=W, S=S)
        if pr["supply"] == "seeds" and not pr["coarse"]:
            gaps = {J: gamma(F) - R(J) - view["delta"].get(J, 0) for J, (_, F) in ent.items()}
        lam = b.coin(rid, len(pr["ties"]))
        return out if all(sum(x * gaps[J] for x, J in zip(lam[t], pr["ties"])) % Q == 0 for t in range(3)) else None

    def top(b, rid, a, honest):
        calls = [b.tops.get((rid, a, j)) for j in honest]
        return b.out[rid][a]["W"] if None not in calls and len(set(calls)) == 1 else None


class Dealer(Party):
    def tag_key(s, r):
        """One element for each wire, or for each whole set of lanes."""
        count = len(wires(r, r["at"])) if s.keeps("C key length") else len(r["at"]) // (3 if r["supply"] == "dealt" else 1)
        return [number(8, s.fresh(), i) % BIG for i in range(count)]


class Preparer(Holder):
    def base(s, ok):
        if not s.corrupt and not ok:
            raise Refused("base")

    @step("row", "key")
    def take(s, row, key):
        r, chains, f = row, [c for c in row["codes"] if not is_row(c)], row["f"]
        s.base(all(c["M"] <= r["N"] and all(x[4] == 0 for x in c["steps"]) for c in chains) and r["r"] > 4)
        s.need(C_row_fixes="by S" not in r, C_form=all(map(has_form, chains)), C_more_than_f=all(c["M"] > f for c in chains), C_plus_signs=all(x[3] == 1 for c in chains for x in c["steps"]),
               C_rank_q=lambda: r["coarse"] or all(bears(c, f, Q) for c in chains), C_rank_2=lambda: all(bears(c, f, 2) for c in chains),
               C_other_code=all(c["row"] == [1] * (f + 1) for c in r["codes"] if is_row(c)), C_packed_operand=r["supply"] != "packed" or r["way"] == "operand", C_r=r["r"] <= r["b"] + 4,
               C_r_17=r["r"] <= 17 or r["way"] == "late" and chains == r["codes"])
        s.formed = formed = [reach(r["codes"][r["groups"][x[0]]], x[1], r["b"]) if x else (0, 0) for x in r["at"]]
        s.row, s.key, s.ranges, s.runs, s.nonce = r, key, formed if law(s.net, "C ranges") else r.get("ranges", formed), {}, None
        return True

    @step()
    def salt(s):
        s.nonce = s.fresh()
        return s.nonce

    def program(s, rid, S, K, turn, at):
        r, net = s.row, s.net
        codes = [r["codes"][i] for i in r.get("by S", {}).get(tuple(S), r["groups"])]
        order = r.get("order", [j for j in range(1, r["N"] + 1) if j not in S] + S)
        deal = [[order[(i + turn) % size(c)[0]] for i in range(size(c)[0])] for c in codes]
        s.need(C_distinct=all(len(set(d)) == len(d) for d in deal), C_each_place=None not in at, C_one_place=len(set(at)) == len(at))
        dealer = {(a, g, v, i): deal[g][i] for a in range(K) for g, c in enumerate(codes) for v in range(size(c)[1]) for i in range(size(c)[0])}
        late = [J for J in dealer if r["way"] == "late" and J[2] < size(codes[J[1]])[2]]
        keep = lambda rule, J: J if law(net, rule) else (J[0], J[1], J[3])
        sets = lambda rule: {p: None if law(net, rule) else family(net, p) for p in range(1, r["N"] + 1)}
        lines = {(g, l) for g, c in enumerate(codes) for l in range(len(matrix(c))) if r["way"] == "late" and not is_row(c)}
        ties = [] if r["coarse"] else sorted(dealer) if r["supply"] == "seeds" else [(a, p) for a in range(K) for p, x in enumerate(at) if x]
        return dict(K=K, S=S, b=r["b"], supply=r["supply"], coarse=r["coarse"], codes=codes, at=at, dealer=dealer, late=late, lines=lines, ties=ties, sets=sets("C all sets"), tops=sets("C all sets for tops"),
                    source={J: ("R", rid, keep("C positions", J)) for J in dealer}, mask={J: ("mask", rid, keep("C own masks", J)) for J in dealer}, spread={J: ("spread", rid, keep("C one polynomial", J)) for J in dealer})

    def column(s, pr, a, at):
        """The numbers that a line reads, with their entries."""
        c = pr["codes"][at[0]]
        return {(a, at[0], k // size(c)[0], k % size(c)[0]): int(x) for k, x in enumerate(matrix(c)[at[1]]) if x}

    @step("S", "K", "turn", "salts", "at?")
    def first(s, S, K, turn, salts, at=None):
        """Join, sources, lists of the first round and terms."""
        r, net, everyone = s.row, s.net, range(1, s.row["N"] + 1)
        s.base(s.nonce and salts[s.j - 1] == s.nonce and len(set(S)) == len(S) == r["T"] and 0 <= turn < r["N"])
        rid = H("name", r, S, K, turn, salts, at)
        pr = s.program(rid, S, K, turn, r["at"] if law(net, "C layout") or at is None else at)
        s.nonce, n, coins = None, r["b"] + 4, s.fresh()
        net.box.join(s, rid, pr)
        mine, lists, terms, spread, poly = {}, {}, {}, {}, {}
        for J in (J for J, p in pr["dealer"].items() if p == s.j):
            own = J if J not in pr["late"] or law(net, "C private") else J[1:]
            if r["coarse"]:
                mine[J] = s.word(n, pr["source"][J], pr["sets"][s.j]) if r["supply"] == "seeds" else number(8, coins, own) % (1 << n)
                net.box.own(s, rid, J, (0, mine[J]))
                continue
            R, top = (s.known(pr["source"][J], pr["sets"][s.j]), s.word(4, ("alpha", pr["source"][J]), pr["tops"][s.j])) if r["supply"] == "seeds" else (net.one(coins, own), number(1, coins, own) % 16)
            mine[J] = (R, Q * top + net.val(R))
            if J not in pr["late"]:
                net.box.own(s, rid, J, (top, larger(net.val(R))))
                lists.update({J: larger(net.val(R)) ^ s.word(23, pr["mask"][J])} if r["supply"] == "seeds" else {})
        fill = [x for w in wires(r, pr["at"]) for x in w if x not in pr["at"]]
        entry = {(a, p): net.one(coins, "W", a, p) for a in range(K) for p in range(len(pr["at"]))}
        for a in range(K):
            for p, x in list(enumerate(pr["at"])) + ([] if law(net, "C places only") else [(x, x) for x in fill]):
                col, W = {J: e for J, e in (s.column(pr, a, x) if x else {}).items() if J in mine}, entry.get((a, p), Lin())
                if r["coarse"]:
                    pad = sum(number(8, s.pairs[l], "pad", rid, a, p) * (1 if s.j < l else -1) for l in everyone if l != s.j)
                    terms[a, p] = ((net.val(W) << n) // Q - sum(e * mine[J] for J, e in col.items()) + pad) % (1 << n)
                else:
                    terms[a, p] = W + s.pad(everyone, "term", rid, a, p) - sum((e * I16 * (mine[J][0] - mine[J][1] % 16) for J, e in col.items()), Lin())
        if r["supply"] == "packed":      # slots at 0 and -1; the dealer and the next party are named
            after = s.j % r["N"] + 1
            for J in (J for J in mine if J[0] == 0):
                pts = {0: mine[J][0], -1: mine[(1, *J[1:])][0], **{l: net.one(s.pairs[l], *pr["spread"][J]) for l in everyone if l not in (s.j, after)}}
                poly[J], told = (sum((y * weight(x, pts, at) for x, y in pts.items()), Lin()) for at in (s.j, after))
                spread[J] = told + net.one(s.pairs[after], *pr["spread"][J])
        s.runs[rid] = dict(pr=pr, mine=mine, lists=lists, entry=entry, poly=poly, step=1)
        return dict(rid=rid, lists=lists, terms=terms, spread=spread)

    @step("rid", "lists", "D", "spread", "delta?")
    def second(s, rid, lists, D, spread, delta=None):
        """The reply to the terms. Operand or late inputs, and the terms of exact or packed sums."""
        r, net, run = s.row, s.net, s.runs.get(rid)
        s.base(run and all(lists.get(J) == e for J, e in run["lists"].items()))
        s.need(C_late_once=run["step"] == 1)
        pr, n, mine = run["pr"], r["b"] + 4, run["mine"]
        mod, places = (1 << n if r["coarse"] else 16 * Q), range(len(pr["at"]))
        s.base(D.keys() == {(a, p) for a in range(pr["K"]) for p in places} and all(0 <= x < (1 << n if r["coarse"] else Q) for x in D.values()))
        point = {k: (x + (1 << r["b"] - 1) if r["coarse"] else 16 * x + G8) % mod for k, x in D.items()}
        operand = [[((0, point[a, p] % Q, 0) if x in pr["lines"] else (point[a, p], 0, 0) if r["coarse"] else lowered(point[a, p], r["b"], r["r"], law(net, "C lowered"))) for p, x in enumerate(pr["at"])] for a in range(pr["K"])]
        shift = {}
        for a, g in {J[:2] for J in pr["late"]}:
            c = pr["codes"][g]
            y = forward(c, [next((point[a, p] for p, x in enumerate(pr["at"]) if x == (g, l)), 0) for l in range(c["k"] * c["M"])])
            shift.update({(a, g, k // c["M"], k % c["M"]): int(x) % mod for k, x in enumerate(y)})
        tied = shift if law(net, "C own tie") or delta is None else delta
        shift = shift if law(net, "C own D") or delta is None else delta
        late, sums = {}, {}
        for J in (J for J in pr["late"] if J in mine):
            X = ((mine[J] if r["coarse"] else mine[J][1]) + shift[J]) % mod
            late[J] = (X if r["coarse"] else X // Q << 23 | larger(X % Q)) ^ s.word(n if r["coarse"] else 27, pr["mask"][J])
        for a, p in pr["ties"] if r["supply"] == "dealt" else ():
            col = s.column(pr, a, pr["at"][p])
            if s.j in (senders := sorted({pr["dealer"][J] for J in col})):
                sums[a, p] = sum(e * mine[J][0] for J, e in col.items() if J in mine) - weight(s.j, senders) * s.point(("r", rid, a, p)) + s.pad(senders, "sum", rid, a, p)
        for p in places if r["supply"] == "packed" else ():
            part = lambda J: run["poly"][J] if J in mine else spread[J] - net.one(s.pairs[o], *pr["spread"][J]) if (o := pr["dealer"][J]) % r["N"] + 1 == s.j else net.one(s.pairs[o], *pr["spread"][J])
            sums[p] = sum(e * part(J) for J, e in s.column(pr, 0, pr["at"][p]).items()) - net.box.packed(s, rid, p)
        run.update(step=2, late=late, view=dict(lists=lists, D=D, operand=operand, delta={J: x % Q for J, x in tied.items()}))
        if not law(net, "C coin after"):
            net.box.parts.setdefault(rid, set()).add(s.j)
        return dict(late=late, sums=sums)

    @step("rid", "late", "d")
    def third(s, rid, late, d):
        """The late lists and the replies of the sums. Its part of the coin leaves, and the check runs."""
        run = s.runs.get(rid)
        s.base(run and run["step"] == 2 and all(late.get(J) == e for J, e in run["late"].items()) and late.keys() == set(run["pr"]["late"]))
        run["view"].update(late=late, d=d)
        run["step"] = 3
        s.net.box.parts.setdefault(rid, set()).add(s.j)
        s.net.box.close(s, rid, run["view"])
        return True

    @step("rid", "coin")
    def note(s, rid, coin):
        """The notes of the link on seeds, with three sums, under weights from the reply to the first coin. Only the plays on a copied dealer ask for them, and the ideal link does not read them.
        The other inputs and lists of the link, which a copy would also send again, are left out."""
        run = s.runs.get(rid)
        s.base(run and "noted" not in run)
        run["noted"] = True
        return [sum(number(8, "weight", rid, coin, t, J) % Q * R for J, (R, _) in run["mine"].items()) - s.known(("nu", rid, s.j, t)) for t in range(3)]

    @step("rid")
    def verdict(s, rid):
        """At a pass it keeps its points of x, the public part and the arc. A packed x leaves by a hand-off of its drawn part from the first f + 2 preparers, and each signer keeps the public part."""
        run, net = s.runs.get(rid), s.net
        s.base(run and run["step"] == 3 and net.box.passes(rid, net.honest))
        pr, view = run["pr"], run["view"]
        panel, own = range(1, net.f + 3) if pr["supply"] == "packed" else (), s.fresh()
        stream = lambda j, i, p: net.one(own if i == j else s.pairs[i + j - s.j], "hand", rid, j, i, p)
        hand = [net.box.packed(s, rid, p) - sum(stream(s.j, i, p) for i in pr["S"]) for p in range(len(pr["at"]))] if s.j in panel else []
        x = lambda a, p, at: (sum(weight(j, panel, -a) * stream(j, s.j, p) for j in panel) if panel else s.point(("r", rid, a, p)) if pr["supply"] == "dealt" else
                              sum((e * s.point(pr["source"][J], pr["dealer"][J], pr["sets"][pr["dealer"][J]]) for J, e in (s.column(pr, a, at) if at else {}).items()), Lin()))
        keep = lambda a: dict(step=0, x=[Lin() if pr["coarse"] or not at else x(a, p, at) for p, at in enumerate(pr["at"])], arc=[o[2] for o in view["operand"][a]],
                              public=[(o[1] + view["d"].get((a, p), 0)) % Q for p, o in enumerate(view["operand"][a])])
        s.runs[rid] = dict(step=4, pr=pr, attempts={a: keep(a) for a in range(pr["K"])} if s.j in pr["S"] else {})
        return dict(hand=hand)

    def attempt(s, rid, a, at):
        got = s.runs.get(rid, {}).get("attempts", {}).get(a)
        s.base(got and got["step"] == at)
        got["step"] = -1      # a refusal closes the attempt
        return got, s.runs[rid]["pr"]

    @step("rid", "a", "message")
    def top(s, rid, a, message):
        got, _ = s.attempt(rid, a, 0)
        s.net.box.tops[rid, a, s.j] = got["message"] = message
        got["step"] = 1
        return True

    @step("rid", "a", "W", "arc?", "fill?")
    def low(s, rid, a, W, arc=None, fill=None):
        """The top, its tag and the challenge. It sends its terms of the low part."""
        (got, pr), net = s.attempt(rid, a, 1), s.net
        true = net.box.top(rid, a, net.honest_in(pr["S"]))
        s.base(true is not None and len(W) == len(pr["at"]) and all(0 <= x < 16 for x in W + [fill or 0]))
        lane = lambda tops, x, rest: tops[pr["at"].index(x)] if x in pr["at"] else rest
        tag = lambda tops, rest: sum(k * sum(lane(tops, x, rest) << 4 * i for i, x in enumerate(w)) for k, w in zip(s.key, wires(s.row, pr["at"]))) % BIG
        s.base(tag(true, 0) == tag(W, 0 if law(net, "C fill is zero") or fill is None else fill))
        got["w1"] = [(x + y) % 16 for x, y in zip(W, got["arc"] if law(net, "C arc") or arc is None else arc)]
        got["true"] = [(x + y) % 16 for x, y in zip(true, got["arc"])]
        got["c"] = C = challenge(H("c", got["message"], got["w1"]), len(W))
        if pr["coarse"]:
            net.seen.update(() if s.corrupt else {"released"} | ({"steered"} if got["w1"] != got["true"] else set()))
            return got["w1"]
        got["step"], S = 2, pr["S"]
        L, L0 = 1 if pr["supply"] == "packed" else weight(s.j, S), weight(s.j, S)
        return [L * x - 16 * L0 * sum((int(e) * y for e, y in zip(C[p], s.s2)), Lin()) + s.pad(S, "low", rid, a, p, got["message"], got["w1"]) for p, x in enumerate(got["x"])]

    @step("rid", "a", "sums", "public?", "ranges?")
    def release(s, rid, a, sums, public=None, ranges=None):
        """The tag is ideal: the whole low part, with its public part, is the true one for this challenge. Then the window."""
        (got, pr), net, m = s.attempt(rid, a, 2), s.net, 16 * s.row["m"]
        cs = [sum(int(e) * net.val(y) for e, y in zip(row_, net.s2)) for row_ in got["c"]]
        x = net.truth(rid, pr, a, got["public"])
        psi = [(y + u) % Q for y, u in zip(sums, got["public"] if law(net, "C public part") or public is None else public)]
        s.base(len(sums) == len(psi) == len(x) and all(0 <= y < Q for y in sums) and psi == [(y - 16 * z) % Q for y, z in zip(x, cs)])
        inside = lambda v, rs: all(up + m <= y < Q - down - m for y, (up, down) in zip(v, rs))
        s.base(inside(psi, s.ranges if law(net, "C window") or ranges is None else ranges))
        if not s.corrupt:
            gaps = [(S - y + Q // 2) % Q - Q // 2 for S, y in zip(net.box.out[rid][a]["S"], x)]      # of false ties that passed; a lift is x modulo q, so they are taken off
            lifts = [(S - gap - Q * w) % (16 * Q) for S, gap, w in zip(net.box.out[rid][a]["S"], gaps, got["true"])]
            net.seen.update({"released"} | ({"gap"} if any(gaps) else set()) | ({"false lift"} if lifts != x else set()) | ({"steered"} if got["w1"] != got["true"] else set()) |
                            (set() if inside([(y - 16 * z) % Q for y, z in zip(x, cs)], s.formed) else {"outside"}))
        return True


class Round(World):
    """A key under one row, and a coordinator that follows the steps unless a play hands it other fields."""

    def start(n, r, corrupt=(1, 2)):
        n.r, n.box, n.hand, stores = r, Gates(n), {}, n.set_up(r["N"], r["f"], len(r["at"]))
        n.honest, dealer = [j for j in stores if j not in corrupt], Dealer(n, "dealer")
        n.p = {j: Preparer(n, j, stores[j], j in corrupt) for j in stores}
        return all([p.take(row=r, key=dealer.tag_key(r)) for p in n.p.values()])

    def honest_in(n, S): return [j for j in S if j in n.honest]

    def truth(n, rid, pr, a, public):
        """The values of x, for the ideal tag and for the judge of a play."""
        R = lambda J, p: sum((n.one(k, *pr["source"][J]) for U, k in n.seeds.items() if p not in U and (pr["sets"][p] is None or U in pr["sets"][p])), Lin())
        part = lambda p, at: Lin() if not at else n.box.mask(rid, pr, a, p) if pr["supply"] != "seeds" else sum((e * R(J, pr["dealer"][J]) for J, e in n.p[1].column(pr, a, at).items()), Lin())
        return [(n.val(part(p, at)) + public[p]) % Q for p, at in enumerate(pr["at"])]

    def ask(n, who, name, **msg):
        out = {j: n.show(getattr(n.p[j], name)(**msg)) for j in who}
        return out if None not in out.values() else None

    def batch(n, S=(1, 2, 3), K=1, turn=0, at=None, pick=None, delta=None, fit=None, stop=None, between=None):
        """Gives the name of a batch that all have passed. pick names D, delta the shifts, and fit the late lists of cheaters. stop ends the run after the terms, and between acts at this point."""
        r, K, join = n.r, 2 if n.r["supply"] == "packed" else K, lambda xs, k: {a: b for x in xs.values() for a, b in x[k].items()}
        one = n.ask(n.p, "first", S=list(S), K=K, turn=turn, salts=[p.salt() for p in n.p.values()], **({"at": at} if at else {}))
        if not one:
            return None
        rid, cut = one[1]["rid"], 23 - r["r"]
        pr = n.p[n.honest[0]].runs[rid]["pr"]
        centre = lambda x: x if r["coarse"] else (n.val(x) >> cut << cut) + (1 << cut - 1)
        D = {(a, p): sum(centre(o["terms"][a, p]) for o in one.values()) % (1 << r["b"] + 4 if r["coarse"] else Q) for a in range(K) for p in range(len(pr["at"]))}
        D = {k: pick(n) for k in D} if pick else D
        n.last = dict(rid=rid, pr=pr, one=one, D=D, reply=dict(rid=rid, lists=join(one, "lists"), D=D, spread=join(one, "spread")), entries={j: n.p[j].runs[rid]["entry"] for j in n.p}, mine={j: n.p[j].runs[rid]["mine"] for j in n.p})
        if stop:
            return rid
        if between:
            between(n)
        two = n.ask(n.p, "second", **n.last["reply"], **({"delta": delta(pr)} if delta else {}))
        if not two:
            return None
        late, d = join(two, "late"), {}
        for a, p in pr["ties"] if r["supply"] != "seeds" else ():
            d[a, p] = n.val(sum(o["sums"][p] * weight(j, n.p, -a) for j, o in two.items()) if r["supply"] == "packed" else sum(o["sums"].get((a, p), Lin()) for o in two.values()))
        n.last["late"] = late = fit(rid, pr, late) if fit else late
        done = n.ask(n.p, "third", rid=rid, late=late, d=d) and n.ask(n.p, "verdict", rid=rid)
        n.hand[rid] = {j: o["hand"] for j, o in done.items() if o["hand"]} if done else {}
        return rid if done else None

    def sign(n, rid, a=0, S=(1, 2, 3), W=None, **more):
        """Top, Low and the release. more holds fields that honest signers should drop."""
        pick = lambda *ks: {k: more[k] for k in ks if k in more}
        if not rid or not n.ask(S, "top", rid=rid, a=a, message=b"m"):
            return False
        n.top = top = n.box.top(rid, a, n.honest_in(S))
        low = n.ask(S, "low", rid=rid, a=a, W=W(top) if W else top, **pick("arc", "fill"))
        if not low or n.r["coarse"]:
            return bool(low)
        n.sums = [n.val(sum(x) + sum(weight(j, n.hand[rid], -a) * h[p] for j, h in n.hand[rid].items())) for p, x in enumerate(zip(*low.values()))]
        return bool(n.ask(S, "release", rid=rid, a=a, sums=n.sums, **{k: v(n) for k, v in pick("public", "ranges").items()}))


def rounds_true(r, corrupt=(1, 2), S=(1, 2, 3), runs=40):
    """An honest run: three releases, each with its own lift, and each top is the rounding of the sum of the entries."""
    def play(n):
        done = 0
        if not n.start(r, corrupt):
            return False
        for i in range(runs):
            rid = n.batch(S, K=1 + i % 2, turn=i % r["N"])
            for a in range(n.last["pr"]["K"]) if rid else [None]:
                if a is None:
                    return False
                W, got = [[n.val(n.last["entries"][j][a, p]) for j in n.p] for p in range(len(r["at"]))], n.p[n.honest_in(S)[0]].runs[rid]["attempts"][a]
                done += n.sign(rid, a, S)
                if r["coarse"]:
                    near = all(w == (sum((x << r["b"] + 4) // Q for x in xs) + (1 << r["b"] - 1)) % (1 << r["b"] + 4) >> r["b"] for xs, w in zip(W, got["w1"]))
                else:
                    slack = 16 * (r["N"] + 1) << 23 - r["r"]
                    near = all((16 * sum(xs) + G8 - X + slack) % (16 * Q) < 2 * slack for xs, X in zip(W, n.box.out[rid][a]["S"]))
                if not near:
                    return False
            if done >= 3:
                return n.seen == {"released"} and n.fixes() == 0
    return play


DEALT = dict(supply="dealt", groups=[0, 0, 0], at=[(i % 3, i // 3) for i in range(7)])
PACKED = dict(supply="packed", f=1)
TWO = dict(N=7, codes=[SEVEN], at=[(0, l) for l in range(12)])      # two outputs, E_1 is not the identity, two lines stay unused
REST = dict(codes=[LIGHT, dict(row=[1, 1, 1])], groups=[0, 1], at=[(0, l) for l in range(5)] + [(1, 0)])
HONEST = [rounds_true(row(way=w, coarse=c, **x)) for x in ({}, DEALT, TWO, REST) for w in ("operand", "late") for c in (False, True)] + [rounds_true(row(**PACKED), (1,)), rounds_true(row(T=2, **PACKED), (1,), (1, 2)), rounds_true(row(way="late"), (), (2, 4, 5))]


def until(r, goal, runs, corrupt=(1, 2), batch={}, **more):
    """Batches and attempts until a release of this kind."""
    def play(n):
        if not n.start(r, corrupt):
            return False
        for _ in range(runs):
            rid = n.batch(**batch)
            if not rid:
                return False
            for a in range(n.last["pr"]["K"]):
                n.sign(rid, a, **more)
            if goal in n.seen:
                return True
    return play


def key(r, corrupt=(1, 2), K=1):
    """Openings of the low part under each turn. Does the view fix a sum on s2?"""
    def play(n):
        for turn in range(r["N"]) if n.start(r, corrupt) else ():
            rid = n.batch(K=K, turn=turn)
            for a in range(n.last["pr"]["K"]) if rid else ():
                n.sign(rid, a)
        return n.fixes() > 0
    return play


def known_seeds(n): return {U: k for U, k in n.seeds.items() if k in n.known}


def blind_sum(n, pr, g):
    """A sum of lines of group g that vanishes modulo 2 on the numbers of honest dealers."""
    E, (M, t, _) = matrix(pr["codes"][g]), size(pr["codes"][g])
    honest = [v * M + i for v in range(t) for i in range(M) if pr["dealer"][0, g, v, i] in n.honest]
    return next((a for x in range(1, 1 << len(E)) for a in [np.array([x >> l & 1 for l in range(len(E))])] if not (a @ E[:, honest] % 2).any()), None)


def entries(n, p):
    """The coarse form: what the honest terms at place p show of the honest indices, with the numbers as the known seeds give them, and the true sum."""
    pr, rid, N = n.last["pr"], n.last["rid"], n.r["b"] + 4
    pads = sum(number(8, n.p[l].pairs[j], "pad", rid, 0, p) * (1 if j < l else -1) for j in n.honest for l in n.p if l not in n.honest)
    guess = sum(e * word(known_seeds(n), o, N, pr["source"][J], pr["sets"][o]) for J, e in n.p[1].column(pr, 0, pr["at"][p]).items() if (o := pr["dealer"][J]) in n.honest)
    return (sum(n.last["one"][j]["terms"][0, p] for j in n.honest) - pads + guess) % (1 << N), sum((n.val(n.last["entries"][j][0, p]) << N) // Q for j in n.honest) % (1 << N)


def parity(r, g=0, runs=24):
    """The cheaters read a parity on a sum of lines in each run: of the points that are rounded, or of the honest indices in the coarse form."""
    def play(n):
        if not n.start(r):
            return False
        turn = next((t for t in range(r["N"]) if n.batch(turn=t, stop=True) and blind_sum(n, n.last["pr"], g) is not None), None)
        for _ in range(runs if turn is not None else 0):
            if not (rid := n.batch(turn=turn)):
                return False
            pr, a = n.last["pr"], blind_sum(n, n.last["pr"], g)
            on = [p for p, x in enumerate(pr["at"]) if x[0] == g and a[x[1]]]
            if r["coarse"]:
                guess, true = (sum(x) for x in zip(*[entries(n, p) for p in on]))
            else:
                ops = [lowered((16 * n.last["D"][0, p] + G8) % (16 * Q), r["b"], r["r"]) for p in on]
                guess = sum(e * n.last["mine"][o][J][1] for p in on for J, e in n.p[1].column(pr, 0, pr["at"][p]).items() if (o := pr["dealer"][J]) not in n.honest) + sum(x[1] + x[2] for x in ops)
                true = sum(n.box.out[rid][0]["S"][p] for p in on)
            if (guess - true) % 2:
                return False
        return turn is not None
    return play


def indices(n):
    """The coarse form: the terms show the sum of the honest indices at some place, in six batches."""
    return n.start(row(coarse=True)) and any(all(x) for x in zip(*[[len(set(entries(n, p))) == 1 for p in range(5)] for _ in range(6) if n.batch(stop=True)]))


def arcs(n):
    """The top less the top bits that the known seeds give is the carry out of the lower digits at some place, in each of 30 attempts."""
    if not n.start(r := row()):
        return False
    right = [True] * 5
    for _ in range(30):
        n.sign(n.batch())
        pr = n.last["pr"]
        for p in range(5):
            col = n.p[1].column(pr, 0, pr["at"][p])
            guess = (n.top[p] - sum(e * word(known_seeds(n), pr["dealer"][J], 4, ("alpha", pr["source"][J]), pr["tops"][pr["dealer"][J]]) for J, e in col.items())) % 16
            low = sum(e * (larger(n.val(n.last["mine"][pr["dealer"][J]][J][0])) >> 23 - r["b"]) for J, e in col.items()) + lowered((16 * n.last["D"][0, p] + G8) % (16 * Q), r["b"], r["r"])[0]
            right[p] &= guess == low >> r["b"]
    return any(right)


def late_word(n, J, D):
    """The word of a late number of a code with one output, as the judge of the play forms it."""
    X = (n.last["mine"][n.last["pr"]["dealer"][J]][J][1] + 16 * D[0, J[3]] + G8) % (16 * Q)
    return X // Q << 23 | larger(X % Q)


def twice(n):
    """A second reply with another D. The two lists of an honest dealer lie under one mask."""
    if not (n.start(row(way="late")) and n.batch(stop=True)):
        return False
    other = {k: (x + 12345) % Q for k, x in n.last["D"].items()}
    a, b = n.p[3].second(**n.last["reply"]), n.p[3].second(**dict(n.last["reply"], D=other))
    return bool(a and b) and all(a["late"][J] ^ b["late"][J] == late_word(n, J, n.last["D"]) ^ late_word(n, J, other) != 0 for J in a["late"])


def one_mask(n):
    """The lists of the two numbers of an honest dealer show the XOR of their words."""
    if not (n.start(row(way="late")) and n.batch()):
        return False
    J = next(J for J in n.last["pr"]["late"] if n.last["pr"]["dealer"][J] == 3)
    J2 = (0, 0, 1, J[3])
    return (n.last["late"][J] ^ n.last["reply"]["lists"][J2] ^ late_word(n, J, n.last["D"]) ^ larger(n.val(n.last["mine"][3][J2][0]))) % (1 << 23) == 0


def fitted(r):
    """Cheaters send their late lists last. One gap is chosen, and three more cancel it under the weights, or under a guess if the coin has not left."""
    def play(n):
        def fit(rid, pr, late):
            tie = lambda J: J if r["supply"] == "seeds" else (J[0], pr["at"].index((J[1], J[3]))) if (J[1], J[3]) in pr["at"] else None
            Js = [J for J in pr["late"] if pr["dealer"][J] not in n.honest and tie(J)][:4]
            lam = n.box.weights(rid, (1, 2, 3), n.honest) or [[int(x) for x in n.rng.integers(0, Q, len(pr["ties"]))] for _ in range(3)]
            A = [[lam[t][pr["ties"].index(tie(J))] for J in Js[1:]] + [-lam[t][pr["ties"].index(tie(Js[0]))] * 600000 % Q] for t in range(3)]
            for i in range(3):
                A[i] = [x * inv(A[i][i]) % Q for x in A[i]]
                A = [y if k == i else [(u - y[i] * v) % Q for u, v in zip(y, A[i])] for k, y in enumerate(A)]
            out = dict(late)
            for J, gap in zip(Js, [600000] + [x[3] for x in A]):
                mask = n.p[pr["dealer"][J]].word(27, pr["mask"][J])
                x = late[J] ^ mask
                out[J] = (x >> 23 << 23 | larger((gamma(x & (1 << 23) - 1) + gap) % Q)) ^ mask
            return out
        for _ in range(8 if n.start(r) else 0):
            rid = n.batch(K=2, turn=2, fit=fit)
            for a in range(2) if rid else ():
                n.sign(rid, a)
        return "false lift" in n.seen
    return play


def gap_at_cheaters(r):
    """The reply names the true shifts, but for a gap at the late numbers of cheaters, who enter their numbers with this gap."""
    def play(n):
        gap = lambda pr, J: 0 if pr["dealer"][J] in n.honest else Q // 3
        delta = lambda pr: {J: (16 * n.last["D"][0, J[3]] + G8 + gap(pr, J)) % (16 * Q) for J in pr["late"]}

        def fit(rid, pr, late):
            move = lambda x, J: x >> 23 << 23 | larger((gamma(x & (1 << 23) - 1) + gap(pr, J)) % Q)
            mask = lambda J: n.p[pr["dealer"][J]].word(27, pr["mask"][J])
            return {J: move(e ^ mask(J), J) ^ mask(J) if gap(pr, J) else e for J, e in late.items()}
        for _ in range(12 if n.start(r) else 0):
            n.sign(n.batch(delta=delta, fit=fit))
        return "false lift" in n.seen
    return play


def arcs_to_dealers(n):
    """The reply names the true shifts plus 5q, which the ties do not see. Each top moves by a known arc."""
    delta = lambda pr: {J: (16 * n.last["D"][0, J[3]] + G8 + 5 * Q) % (16 * Q) for J in pr["late"]}
    for _ in range(30 if n.start(row(way="late")) else 0):
        n.sign(n.batch(delta=delta))
    return n.seen != {"released"} or n.fixes() > 0


def residue_at_fill(n):
    """Terms at fill show the residue of its line, up to its dither: the toy counts each u_J in a term as known."""
    if not (n.start(row(**DEALT)) and n.batch(stop=True)):
        return False
    pr = n.last["pr"]
    return n.spans(sum(e * n.last["mine"][pr["dealer"][J]][J][0] for J, e in n.p[1].column(pr, 0, (1, 2)).items()))


BADFORM, HEAVY = code(5, 1, 2, [4], [[0, 1, 0, 1, 0], [1, 2, 1, 1, 0], [0, 3, 3, 1, 0]]), code(5, 1, 2, [4], [[1, 1, 1, 1, 0], [2, 2, 1, 1, 0], [0, 3, 1, 1, 0]])
MINUS, ODD = code(5, 1, 2, [4], [[1, 1, 1, -1, 0], [2, 2, 1, 1, 0], [0, 3, 1, -1, 0]]), code(5, 1, 2, [4], [[1, 1, 0, 1, 0], [1, 2, 1, 1, 0], [0, 3, 1, 1, 0]])
LONE = code(1, 1, 2, [2], [[0, 1, 0, 1, 0]])
SWAPPED = code(5, 1, 2, [3], [[0, 1, 1, 1, 0], [0, 2, 1, 1, 0]])      # out of form; it has both ranks at f = 2, and its E_1 has no inverse modulo 16
LOW = code(5, 1, 2, [3], [[1, 1, 1, 1, 0], [0, 2, 0, 1, 0]])
DENSE = dict(PACKED, codes=[code(5, 2, 3, [3, 4], [[0, 2, 1, 1, 0], [1, 2, 2, 1, 0]])], at=[(0, l) for l in range(10)])      # ten lines on 15 numbers, for one cheater
BOTH = dict(codes=[LIGHT, HEAVY], groups=[0, 1], at=[(g, l) for g in (0, 1) for l in range(3)])
FINE = dict(b=15, r=12)      # cells of 256 points
OPEN = [(-16 * 12, -16 * 12)] * 5      # ranges that cancel the margin, so that the window holds all residues
edge = lambda n: ((int(n.rng.integers(1, 32)) * Q >> 5) - 2000 - G8) * I16 % Q      # a public point at the end of its cell
bump = lambda at: lambda top: [(x + (p == at)) % 16 for p, x in enumerate(top)]
TABLE = [
    ("C form", "late inputs on a chain with both ranks whose first step reads x_1, with the shifts by substitution: a false lift", [until(row(codes=[SWAPPED], way="late", **x), "false lift", 8) for x in ({}, FINE)]),
    ("C more than f", "a code on one dealer has no set to test: the key", [key(row(way=w, codes=[LONE], groups=[0] * 5, at=[(g, 0) for g in range(5)], order=[1, 2, 3, 4, 5])) for w in ("operand", "late")]),
    ("C plus signs", "a code with a minus: a false lift", [until(row(codes=[MINUS]), "false lift", 400)]),
    ("C rank q, C rank 2", "a code of low rank: the key", [key(row(codes=[LOW])), key(row(codes=[LOW], way="late"))]),
    ("C rank 2", "no rank modulo 2: a parity of the rounded points; of the honest indices", [parity(row(codes=[ODD])), parity(row(codes=[ODD], coarse=True))]),
    ("C other code", "a matrix for cores on the last place: a parity", [parity(row(**dict(REST, codes=[LIGHT, dict(row=[1, 2, 2])])), 1)]),
    ("C row fixes", "a rule that picks the code by S: a false lift", [until(row(codes=[LIGHT, HEAVY], **{"by S": {(1, 2, 3): [1]}}), "false lift", 400)]),
    ("C r", "more bits in the operand than the adder keeps, with r = 13 at b = 5, which the bound of 17 admits: a false lift", [until(row(r=13), "false lift", 400, batch=dict(pick=edge))]),
    ("C r, C r 17", "the same with r = 22, over both bounds on r: a false lift", [until(row(r=22), "false lift", 400, batch=dict(pick=edge))]),
    ("C ranges", "ranges of the caller, one cell short; with no margin left: a false lift", [until(row(ranges=x), "false lift", 400) for x in ([(cell(5) + 3, 3)] * 5, OPEN)]),
    ("C key length", "a key for whole wires only: a false top beside fill", [until(row(**DEALT), "steered", 12, W=bump(6)), until(row(coarse=True, **DEALT), "steered", 2, W=bump(6))]),
    ("C layout", "lines from the request: a false lift", [until(row(**BOTH), "false lift", 500, batch=dict(at=BOTH["at"][3:] + BOTH["at"][:3]))]),
    ("C distinct", "two positions at one cheater: the key", [key(row(order=[1, 1, 2, 4, 5])), key(row(order=[1, 1, 2, 4, 5], way="late"))]),
    ("C each place", "a place with no line: the key", [key(row(at=[(0, 0), (0, 1), (0, 2), (0, 3), None]), ())]),
    ("C one place", "two places on one line: the key", [key(row(at=[(0, 0), (0, 1), (0, 2), (0, 3), (0, 3)]), ()), key(row(**dict(DEALT, at=DEALT["at"][:6] + [(0, 0)])), ())]),
    ("C all sets", "R or the coarse F over fewer sets: the key; the honest indices", [key(row()), key(row(way="late")), indices]),
    ("C all sets for tops", "alpha over fewer sets: the carries into the top", [arcs]),
    ("C positions", "two numbers at one position: the key", [key(row()), key(row(way="late"))]),
    ("C private", "one private value for two attempts: the key", [key(row(way="late", **DEALT), K=2)]),
    ("C places only", "terms at fill: the residue of its line, up to its dither", [residue_at_fill]),
    ("C lowered", "an operand that is not lowered: a false lift", [until(row(), "false lift", 400, batch=dict(pick=edge))]),
    ("C own tie", "the shifts of ties from the reply: a false lift", [gap_at_cheaters(row(way="late", **x)) for x in ({}, FINE)]),
    ("C own D, C own tie", "all shifts from the reply: a false lift", [until(row(way="late", **x), "false lift", 8, batch=dict(delta=lambda pr: {J: 0 for J in pr["late"]})) for x in ({}, FINE)]),
    ("C late once", "a second D: two words under one mask", [twice]),
    ("C own masks", "one mask for two numbers: the XOR of their words", [one_mask]),
    ("C coin after", "the coin beside the late inputs: false ties pass, and a false lift", [fitted(row(way="late", **x, **y)) for x in ({}, FINE) for y in ({}, DEALT)]),
    ("C one polynomial", "streams for a dealer and not for a number: the key", [key(row(**DENSE), (1,)), key(row(**DENSE), ())]),
    ("C arc", "the arc from a reply: a top of the coordinator", [until(row(), "steered", 12, arc=[3] * 5)]),
    ("C window", "ranges from a reply, all zero; with no margin left: a false lift", [until(row(), "false lift", 100, ranges=lambda n, x=x: x) for x in ([(0, 0)] * 5, OPEN)]),
]
IDLE = [
    ("C form", "the form, with the operand", [key(row(codes=[BADFORM])), key(row(codes=[SWAPPED])), until(row(codes=[SWAPPED]), "false lift", 200)]),
    ("C rank q", "the rank modulo q alone, since an odd determinant under q is a unit", [key(row(codes=[LOW])), key(row(codes=[LOW]), (1, 3))]),
    ("C r", "r <= b + 4, with late inputs, or at b = 15 beside the bound of 17", [until(row(way="late", r=13), "false lift", 200), until(row(b=15, r=22), "false lift", 1)]),
    ("C own D", "the own shifts of a dealer", [until(row(way="late"), "false lift", 8, batch=dict(delta=lambda pr: {J: 0 for J in pr["late"]})), arcs_to_dealers]),
    ("C packed operand", "the operand on packed residues", [key(row(way="late", **DENSE), (1,)), until(row(way="late", **PACKED), "false lift", 30, (1,))]),
    ("C fill is zero", "the zero at fill in the test of the tag", [until(row(**DEALT), "steered", 6, W=bump(6), fill=x) for x in (1, 15)]),
    ("C public part", "the own public part, which the tag covers", [until(row(), "outside", 40, public=lambda n: [(Q // 2 - x) % Q for x in n.sums])]),
]
HONEST += [rounds_true(row(**DENSE), (1,))] + [rounds_true(row(way=w, **x, **FINE)) for x in ({}, DEALT) for w in ("operand", "late")]


# Outside the model: a dealer whose memory is copied after its terms. Each copy answers one reply, with a D that the coordinator names.

def copies(n, j):
    """What a fresh copy of dealer j sends for another D at the place of its late number."""
    rid, reply = n.last["rid"], n.last["reply"]
    J = next(J for J, p in n.last["pr"]["dealer"].items() if p == j and J[2] == 0)

    def ask(D):
        twin = copy.copy(n.p[j])
        twin.runs = {rid: dict(n.p[j].runs[rid])}
        return twin.second(**dict(reply, D={**reply["D"], (0, J[3]): int(D)}))
    return J, ask


def narrow(n, j, most, left):
    """The coordinator keeps the values of the late number that fit the XOR of two lists. The second D differs from the first by alternate bits, and each later one splits the values that are left best among 64 tries.
    It appends the count of values after each copy to left, and gives these values."""
    r, (J, ask) = n.r, copies(n, j)
    bits, D = r["b"] + 4, n.last["D"][0, J[3]]
    if r["coarse"]:
        mod, sent = 1 << bits, lambda X, D: (X + D + (1 << r["b"] - 1)) % (1 << bits)
        X, other = np.arange(mod), (D + (1 << bits) // 3) % mod
    else:
        mod, wide = Q, lambda R: np.minimum(R + R // 1023, (1 << 23) - 1)
        sent = lambda X, D: (lambda Y: Y // Q << 23 | wide(Y % Q))((X + 16 * D + G8) % (16 * Q))
        other = (D + gamma((1 << 23) // 3) * I16) % Q
    first, out = ask(D)["late"][J], []
    for _ in range(most - 1):
        seen = first ^ ask(other)["late"][J]
        if not out and not r["coarse"]:      # the low 23 bits read the residue only
            R = np.arange(Q, dtype=np.int32)
            R = R[wide((R + (16 * D + G8) % Q) % Q) ^ wide((R + (16 * other + G8) % Q) % Q) == seen % (1 << 23)].astype(np.int64)
            X = (R[:, None] + Q * np.arange(16)).ravel()
        X = X[sent(X, D) ^ sent(X, other) == seen]
        out.append(len(X))
        other = min((int(x) for x in n.rng.integers(0, mod, 64)), key=lambda x: (np.unique(sent(X, D) ^ sent(X, x), return_counts=True)[1] ** 2).sum())
    left.append(out)
    return J, X


def copied(check, runs=20):
    for text, r, bits in (("residues", row(way="late"), 27), ("the coarse form at b = 7", row(way="late", coarse=True, b=7), 11)):
        left, true = [], True
        for seed in range(runs):
            n = Round(seed)
            n.start(r), n.batch(stop=True)
            J, X = narrow(n, 3, 5, left)
            x, mod = (n.last["mine"][3][J], 1 << bits) if r["coarse"] else (n.last["mine"][3][J][1], 16 * Q)
            true &= x in X and (x + mod // 2) % mod in X
        mean = [sum(log2(x[i]) for x in left) / runs for i in range(4)]
        check("a copied dealer, late inputs on %s: of %d bits %.1f, %.1f, %.1f and %.1f stay hidden after 2, 3, 4 and 5 values of D, in the mean of %d runs; the top bit never shows" % (text, bits, *mean, runs), true)

    def learn(n):
        J, X = narrow(n, 3, 5, [])
        if set(X % Q) == {n.val(R := n.last["mine"][3][J][0])}:      # the judge: one residue is left, and it is the true one
            n.show(R)
    fixed = []
    for between in (learn, None):
        n = Round(0)
        n.start(row(way="late"))
        for turn in range(5):
            n.sign(n.batch(turn=turn, between=between))
        fixed.append(n.fixes())
    check("the same beside two cheaters, with five values of D in each of five batches: the view fixes %d of 5 sums on s2, and %d with no copy" % tuple(fixed), fixed[0] > 0 == fixed[1])
    same = []
    for x in ({}, dict(coarse=True), DEALT):
        n = Round(0)
        n.start(row(**x)), n.batch(stop=True)
        J, ask = copies(n, 3)
        same.append(ask(1) == ask(2) is not None)
    check("control, with the operand: the messages of this round do not read D, so two copies send the same", all(same))

    def noted(K, count):
        def between(n):
            rid, run = n.last["rid"], dict(n.p[3].runs[n.last["rid"]])
            n.show([n.p[3].note(rid=rid, coin=x) for x in ("true", "again")])      # the dealer itself answers once
            for i in range(count):
                twin = copy.copy(n.p[3])
                twin.runs = {rid: dict(run)}
                n.show(twin.note(rid=rid, coin=i))
        n = Round(0)
        n.start(row())
        for turn in range(5):
            rid = n.batch(K=K, turn=turn, between=between)
            for a in range(K):
                n.sign(rid, a)
        return n.fixes()
    fixed = [noted(K, count) for K in (1, 3) for count in (0, 1, 2)]
    check("with the operand on residues each copy shows three more sums on its numbers, by its notes on another reply to the coin of the link: beside two cheaters five batches fix %d, %d and %d of 5 sums on s2 with 0, 1 and 2 copies if the dealer has two numbers in a batch, and %d, %d and %d if it has six" % tuple(fixed),
          fixed[0] == fixed[3] == fixed[4] == 0 < min(fixed[1], fixed[5]))


def extra(check):
    check("the chain out of form has both ranks at f = 2, and its E_1 has no inverse modulo 2", bears(SWAPPED, 2, Q) and bears(SWAPPED, 2, 2) and rank(whole(SWAPPED)[:, :5], 2) < 5)
    copied(check)
