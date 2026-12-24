"""Parties for Tables A and B of proofs/cores-circulant.md: cores on circulant codes, on seeds and on dealt values, and groups over blocks.

An attempt has one stage, all signers open it, and step 8 runs by tags. A challenge has three entries of size one, so the whole margin is 48 times the bound on s2.
A new nonce is only a mark in the request, which allows a spoil. A place to which the rule gives no line takes the residue 0.
"""
from itertools import permutations

from _circulant_parts import NAMED, Q, Box, Holder, bears, chain, challenge, code, gamma, has_form, inv, larger, nc_on_steps, number, ranges, weight, whole, word
from _inputs_kit import H, Lin, Refused, step

B, R, BIG = 5, 9, 2 ** 61 - 1      # places of the adder under the top, bits of a cell, modulus of tags
CELL = (Q - 1) >> R
LIGHT, TWO = NAMED["5,2:1,2,2b"], NAMED["7,2:2,3,4b"]
LIGHT, TWO = ({k: c[k] for k in ("M", "k", "t", "outs", "steps")} for c in (LIGHT, TWO))
HEAVY = code(5, 1, 2, [3], [[1, 1, 1, 1, 0], [0, 2, 1, 1, 1]])
MINUS = code(5, 1, 2, [3], [[1, 1, 1, 1, 0], [0, 2, 1, -1, 0]])
WEAK = code(5, 1, 2, [3], [[1, 1, 1, 1, 0], [0, 2, 0, 1, 0]])
BENT = code(5, 1, 2, [4], [[0, 1, 0, 1, 0], [1, 2, 1, 1, 0], [0, 3, 3, 1, 0]])
SWAPPED = code(5, 1, 2, [3], [[0, 1, 1, 1, 0], [0, 2, 1, 1, 0]])      # out of form, and it bears f = 2 modulo q and modulo 2
LONE = code(1, 1, 2, [2], [[0, 1, 0, 1, 0]])
TURNED = code(5, 2, 4, [9, 6], [[3, 2, 1, 1, 1], [2, 4, 3, -1, 1], [1, 5, 3, 1, 0], [1, 5, 3, 1, 0], [4, 7, 4, 1, 0], [0, 8, 4, 1, 0]])
BELOW = code(5, 1, 2, [4], [[1, 1, 2, 1, 1], [2, 1, 2, -1, 0], [0, 3, 2, 1, 0]])


def profile(**change):
    return dict(dict(N=5, f=2, S=[1, 2, 4], supply="seeds", notes=False, nonce=False, wide=False, codes=[LIGHT], rule="plain", blocks=[[0, 1, 2, 3, 4]], eta=4, margin=16 * 12), **change)


def lay(P, preparers, new, turn):
    """The rule of a profile: groups with code, dealers, the places of each line, and set and lane on dealt values. new lists the blocks of new items.
    Whole sets of groups take the first code, and what is left takes the last one. The other names of rules stand for faults in a profile."""
    lanes, rule, out = 3 if P["supply"] == "dealt" else 1, P["rule"], []
    spans = [[(n, p) for p in P["blocks"][x]] for n, x in enumerate(new)]
    if rule == "cross" or P["wide"] and lanes == 1:
        spans = [sum(spans, [])]
    if rule == "lanes" and len(spans) == lanes:      # each item has a group of its own, in one set
        spans = [[x for row in zip(*spans) for x in row]]
    if rule == "loose":      # one place for each wire
        spans = [[y for x in s for y in [x] + [None] * (lanes - 1)] for s in spans]
    if P["wide"] and lanes > 1:      # each block starts on a wire of its own
        spans = [[x for s in spans for x in s + [None] * (-len(s) % lanes)]]
    for span in spans:
        while span:
            c = 0 if len(span) >= lanes * P["codes"][0]["k"] * P["codes"][0]["M"] else len(P["codes"]) - 1
            if rule == "short" and c:
                break
            M, lines = P["codes"][c]["M"], P["codes"][c]["k"] * P["codes"][c]["M"]
            order = [preparers[i % len(preparers)] for i in range(M)] if rule != "same" else preparers[1:] + preparers[-1:]
            take, span = span[:lanes * lines], span[lanes * lines:]
            for lane in range(lanes):
                at = [[x] if x else [] for x in take[lane::lanes]]
                out.append(dict(code=c, dealers=[order[(i + turn) % M] for i in range(M)], at=at + [[]] * (lines - len(at)), set=len(out) - lane, lane=lane))
            if rule == "twice" and len(span) == 1:
                out[-1]["at"][0], span = out[-1]["at"][0] + span, []
    return out


def most_wires(P):
    """The number of wires that an attempt of the profile can have: for each block the most that the rule gives it, over all lists of new blocks."""
    blocks, most = range(len(P["blocks"])), {}
    for new in (x for count in blocks for x in permutations(blocks, count + 1)):
        where = {y: (g["set"], l) for g in lay(P, list(range(1, P["N"] + 1)), new, 0) for l, at in enumerate(g["at"]) for y in at}
        for n, x in enumerate(new):
            most[x] = max(most.get(x, 0), len({where.get((n, p), p) for p in P["blocks"][x]}))
    return sum(most.values())


class Gates(Box):
    def run(b, rid, G, view):
        n, out, gaps = b.net, dict(kept={("none",): 0}, value={("none",): 0}, groups=G["groups"]), []
        for g, x in enumerate(G["groups"]):
            c = G["codes"][x["code"]]
            E, words, res = whole(c), [], []
            for col in range(c["t"] * c["M"]):
                p = x["dealers"][col % c["M"]]
                raw = view["lists"][g][col] ^ word(n.seeds, p, 27, x["mask"][col]) if G["seeds"] else b.owned.get((rid, p, (g, col)), -1)
                if raw >> 23 != -gamma(raw % (1 << 23)) % 16:
                    return None
                words.append((raw >> 23 << B) + (raw % (1 << 23) >> 23 - B))
                res.append(gamma(raw % (1 << 23)))
                out["kept"]["number", g, col] = words[-1]
                if G["seeds"]:
                    true = sum(n.val(n.one(k, *x["source"][col])) for U, k in n.seeds.items() if p not in U and (G["family"] is None or U in G["family"][p])) % Q
                    gaps.append((x["tie"][col], res[-1] - true))
                    res[-1] = true
                elif G["notes"]:      # inputs of residues
                    true = (sum(n.val(n.one(k, *x["mu"][col])) for U, k in n.seeds.items() if p not in U) + view["sums"]["note", g, col]) % Q
                    gaps.append(((g, col), res[-1] - true))
                    res[-1] = true
                out["value"]["number", g, col] = res[-1]
            for l, index in enumerate(chain(c, words, B + 4)):
                out["kept"]["line", g, l], out["value"]["line", g, l] = index, int(E[l] @ res) % Q
                if not G["seeds"] and (g, l) in view["sums"]:
                    shown = (sum(n.val(n.one(k, "sum", rid, g, l)) for k in n.seeds.values()) + view["sums"][g, l]) % Q
                    gaps.append((x["tie"][l], out["value"]["line", g, l] - shown))
                    out["value"]["line", g, l] = shown
        names = sorted({t for t, _ in gaps})
        if any(sum(row[names.index(t)] * gap for t, gap in gaps) % Q for row in b.coin(rid, len(names))):
            return None
        look = lambda what, at: (out if at[0] == rid else b.out[at[0]])[what][at[1:]]
        out["W"], out["true"] = [], {}
        for w, lanes in enumerate(G["wires"]):
            out["W"].append([])
            for i, (place, top, low) in enumerate(lanes):
                J, U = view["J"][w][i], sum(word(n.seeds, j, 4, ("dither", rid, w, i, j)) for j in G["S"])
                out["W"][-1].append(0 if place is None and G["zero"] else ((look("kept", top) + J % (1 << R - 4) >> R - 4) + U) % 16)
                if place is not None:
                    out["true"][place] = ((look("value", low) + 16 * CELL * J) % Q, U, (out["W"][-1][-1] + (J >> R - 4)) % 16)
        return out

    def call(b, p, what, rid, digest): b.owned[what, rid, p.j] = digest
    def called(b, what, rid, honest): return len({b.owned.get((what, rid, j)) for j in honest} | {None}) == 2 and all((what, rid, j) in b.owned for j in honest)
    def tag(b, key, W): return sum(k * (1 + sum(x << 4 * i for i, x in enumerate(lanes))) for k, lanes in zip(key, W)) % BIG

    def spoil(b, rid, honest):
        """Allowed beside a new nonce, before a pass. It shows the kept digits of the carried lines that the batch names, in all lanes of their wires. Gives them by batch, group and line."""
        G = b.joined.get(rid, {}).get(honest[0])
        if not G or not G["bare"] or b.out.get(rid) or not all(j in b.joined[rid] for j in honest):
            return {}
        b.dead.add(rid)
        named = {(top[0], b.out[top[0]]["groups"][top[2]]["set"], top[3]) for lanes in G["wires"] for place, top, _ in lanes if place is not None and top[0] != rid}
        return {(r, g, l): b.out[r]["kept"]["line", g, l] for r, a, l in named for g, y in enumerate(b.out[r]["groups"]) if y["set"] == a}


class Preparer(Holder):
    def forms(s, rule):
        """A rule on how a value is formed. Corrupt parties form public values as the others do."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    @step("P")
    def take(s, P):
        codes = P["codes"]
        s.need(form=all(map(has_form, codes)), more_than_f=all(c["M"] > P["f"] for c in codes), size=all(c["M"] <= P["N"] for c in codes), rank=lambda: all(bears(c, P["f"], Q) for c in codes))
        rs = [[(a, z + 16) for a, z in ranges(c, B, None if s.forms("nc on adders") else nc_on_steps(c))] for c in codes]
        s.need(negative_range=min(min(x) for r in rs for x in r) >= 0, blocks_alone=not (P["wide"] and P["nonce"]), whole_margin=P["margin"] == 48 * P["eta"])
        lanes = 3 if P["supply"] == "dealt" else 1
        wires = most_wires(P) if s.forms("tag length") else -(-sum(map(len, P["blocks"])) // lanes)
        s.P, s.ranges, s.kid, s.tagkey = P, rs, H(P), [number(8, s.fresh()) % BIG for _ in range(wires)]
        s.restart()
        return s.kid

    def restart(s): s.salt, s.items, s.wires, s.batch, s.att = None, {}, {}, {}, {}

    @step()
    def hello(s):
        s.salt = s.fresh()
        return s.salt

    def spans_of(s, groups): return {x: s.ranges[g["code"] if s.forms("range by place") else 0][l // s.P["codes"][g["code"]]["M"]] for g in groups for l, at in enumerate(g["at"]) for x in at}

    @step("kid", "salts", "turn", "names", "spare", "nonce", "layout?", "senders?", "ranges?", "tops?", "lows?")
    def request(s, **m):
        """names holds, for each block of the profile, None for a new item or the name of a carried one, or nothing for a batch of spare blocks."""
        P, ids, seeds = s.P, list(range(1, s.P["N"] + 1)), s.P["supply"] == "seeds"
        carried = [x for x in m["names"] if x]
        if m["kid"] != s.kid or len(m["salts"]) != len(ids) or m["salts"][s.j - 1] != s.salt or not 0 <= m["turn"] < len(ids) or m["nonce"] and not P["nonce"] or len(m["names"]) not in (0, len(P["blocks"])):
            raise Refused("base")
        if len(set(carried)) < len(carried) or not all(x is None or x in s.items and s.items[x]["block"] == i and s.items[x]["state"] != "spent" for i, x in enumerate(m["names"])):
            raise Refused("base")
        rid = H("name", {k: v for k, v in m.items() if k != "turn" or s.forms("turn in name")})
        new = [i for i, x in enumerate(m["names"]) if x is None] + m["spare"]
        groups = m["layout"] if "layout" in m and not s.forms("layout formed") else lay(P, ids, new, m["turn"])
        placed = [x for g in groups for at in g["at"] for x in at]
        item = lambda gs: {x[0] for g in gs for at in g["at"] for x in at}
        s.need(one_line=sorted(placed) == [(n, p) for n, x in enumerate(new) for p in P["blocks"][x]], one_place=all(len(at) <= 1 for g in groups for at in g["at"]),
               distinct=all(len(set(g["dealers"])) == len(g["dealers"]) and set(g["dealers"]) <= set(ids) for g in groups), one_item=P["wide"] or all(len(item([g])) <= 1 for g in groups),
               lanes_in_one_item=P["wide"] or all(item([x]) in (set(), item([g for g in groups if g["set"] == x["set"]])) for x in groups))
        family = None if s.forms("all sets") else {p: [U for U in s.net.seeds if U[0] == min(set(ids) - {p})] for p in ids}
        where, points, used, notes = {}, {}, [], P["notes"]
        for g, x in enumerate(groups):
            c = P["codes"][x["code"]]
            M, E = c["M"], whole(c)
            x["source"] = [("source", rid, g, col if s.forms("positions") else col % M) for col in range(c["t"] * M)]
            x["mask"] = [("mask", rid, g, col if s.forms("masks") else col % M) for col in range(c["t"] * M)]
            x["tie"] = [(g, i) if s.forms("tie weights") else (g, i % M if seeds else 0) for i in range(c["t"] * M)]
            x["mu"] = [("mu", rid, g, col if not notes or s.forms("own mu") else col % M) for col in range(c["t"] * M)]
            for col in range(c["t"] * M if seeds or notes else 0):
                p = x["dealers"][col % M]
                points[rid, "number", g, col] = s.point(x["mu"][col], p) if notes else s.point(x["source"][col], p, family and family[p])
            for l, at in enumerate(x["at"]):
                if at or any(y["at"][l] for y in groups if y["set"] == x["set"]) and (notes or not s.forms("no sum at fill")):      # notes give the point of a line at fill with no message
                    used.append((g, l))
                    points[rid, "line", g, l] = sum((points[rid, "number", g, col] * int(e) for col, e in enumerate(E[l]) if e), Lin()) if seeds or notes else s.point(("sum", rid, g, l))
                where.update({y: (rid, "line", g, l) for y in at})
        made = {}
        for n, x in enumerate(new):      # the wires of a new item: for each lane its place, or None for fill, and its line
            sets = sorted({(groups[where[n, p][2]]["set"], where[n, p][3]) for p in P["blocks"][x] if (n, p) in where})
            lanes = [[(next((y[1] for y in g["at"][l] if y[0] == n), None), (rid, "line", i, l)) for i, g in enumerate(groups) if g["set"] == a and (not g["at"][l] or g["at"][l][0][0] == n)] for a, l in sets]
            lanes += [[(p, where.get((n, p), (rid, "none")))] for p in P["blocks"][x] if p not in [y[0] for w in lanes for y in w]]
            spans = s.spans_of(groups)
            made[rid, n] = dict(block=x, state="new", lanes=lanes, spans={p: spans.get((n, p), (0, 0)) for p in P["blocks"][x]})
        s.need(one_wire_with_fill=all(sum(any(p is None for p, _ in w) for w in it["lanes"]) <= 1 for it in made.values()))
        names = [x or (rid, new.index(i)) for i, x in enumerate(m["names"])]
        wires, spans = [], {}
        for i, name in enumerate(names):
            it = made.get(name) or s.items[name]
            for w in it["lanes"]:
                top = lambda p, at: m["tops"].get(p, at) if "tops" in m and name not in made and not s.forms("kept lanes") else at
                low = lambda p, at: m["lows"].get(p, at) if "lows" in m and name not in made else at
                wires.append([(p, top(p, low(p, at)), low(p, at)) for p, at in w])
            spans.update(it["spans"])
            if name not in made and "ranges" in m and not s.forms("kept ranges"):
                spans.update({p: m["ranges"] for p in it["spans"]})
            if name not in made and P["wide"] and not s.forms("first batch"):
                spans.update({p: v for (n, p), v in s.spans_of(lay(P, ids, list(range(len(names))), m["turn"])).items() if n == i})
        read = [((names[i], p), low) for w in wires for p, _, low in w if p is not None for i, x in enumerate(P["blocks"]) if p in x and names[i] not in made]
        if not all(low in s.wires for _, low in read) or len({low for _, low in read}) < len(read):      # a wire that it does not hold, or one that is named twice
            raise Refused("base")
        s.need(addresses=all(s.wires[low][1] == p for p, low in read))
        points.update({low: s.wires[low][0] for _, low in read})
        points[rid, "none"] = Lin()
        senders = {(g, l): sorted({groups[g]["dealers"][col % len(groups[g]["dealers"])] for col, e in enumerate(whole(P["codes"][groups[g]["code"]])[l]) if e}) for g, l in used}
        if "senders" in m and not s.forms("senders"):
            senders = {x: m["senders"] for x in senders}
        if notes:      # a note for each number, in place of exact sums
            senders = {("note", g, col): [x["dealers"][col % len(x["dealers"])]] for g, x in enumerate(groups) for col in range(len(x["mu"]))}
        G = dict(codes=P["codes"], groups=groups, seeds=seeds, notes=notes, family=family, wires=wires, S=P["S"], zero=s.forms("zero at fill"), bare=m["nonce"], senders=senders)
        for x in carried:
            s.att.pop(s.items[x]["state"], None)
            s.items[x]["state"] = "spent" if s.j in P["S"] else "free"      # locked: only the pass frees it from this state
        s.salt, s.batch[rid] = None, dict(G=G, points=points, made=made, names=names, spans=spans, stage=0, view={})
        s.net.box.join(s, rid, G)
        return rid

    def at(s, rid, stage):
        x = s.batch.get(rid)
        if not x or x["stage"] != stage or not all(j in s.net.box.joined[rid] for j in s.net.honest):
            s.batch.pop(rid, None)
            raise Refused("base")
        x["stage"] += 1
        return x, x["G"]

    @step("rid")
    def lists(s, rid):
        """Round 1: on seeds the masked bits of its numbers, and on dealt values its terms of exact sums."""
        x, G = s.at(rid, 0)
        mine, terms, lie = {}, {}, getattr(s, "lie", {})
        for g, y in enumerate(G["groups"]):
            M, E, own = len(y["dealers"]), whole(G["codes"][y["code"]]), {}
            for col in range(E.shape[1]):
                if y["dealers"][col % M] == s.j:
                    own[col] = s.known(y["source"][col], G["family"] and G["family"][s.j]) if G["seeds"] else s.net.one(x.setdefault("coins", s.fresh()), *y["source"][col])
                    v = (s.net.val(own[col]) + lie.get((g, col), 0)) % Q
                    raw = larger(v) + (-v % 16 << 23)
                    s.net.words[rid, s.j, g, col], s.net.numbers[rid, g, col] = raw, own[col]
                    if G["seeds"]:
                        mine[g, col] = raw ^ s.word(27, y["mask"][col])
                    else:
                        s.net.box.own(s, rid, (g, col), raw)
            terms.update({("note", g, col): v - s.known(y["mu"][col]) for col, v in own.items() if G["notes"]})
            for (a, l), from_ in G["senders"].items() if not G["notes"] else ():
                if a == g and not G["seeds"] and s.j in from_:
                    terms[g, l] = sum((v * int(E[l, col]) for col, v in own.items()), Lin()) - x["points"][rid, "line", g, l] * weight(s.j, from_) + s.pad(from_, rid, "sum", g, l)
        x["mine"], x["noted"] = mine, {at: s.net.val(v) for at, v in terms.items() if G["notes"]}
        return dict(lists=mine, terms=terms)

    @step("rid", "lists", "sums")
    def terms(s, rid, lists, sums):
        x, G = s.at(rid, 1)
        if any(lists[g][col] != v for (g, col), v in x["mine"].items()) or set(sums) != (set() if G["seeds"] else set(G["senders"])) or not all(0 <= v < Q for v in sums.values()) or any(sums[at] != v for at, v in x["noted"].items()):
            s.batch.pop(rid)
            raise Refused("base")
        x["view"].update(lists=lists, sums=sums)
        for at in [at for at in x["points"] if at[:2] == (rid, "line") and not G["seeds"]]:
            row = whole(G["codes"][G["groups"][at[2]]["code"]])[at[3]]
            x["points"][at] += sum(int(e) * sums["note", at[2], col] for col, e in enumerate(row)) if G["notes"] else sums[at[2:]]
        out, coins = {}, s.fresh()
        for w, lanes in enumerate(G["wires"] if s.j in G["S"] else []):
            for i, (p, _, low) in enumerate(lanes):
                if p is not None or low in x["points"] and not s.forms("no term at fill"):
                    entry = s.net.one(coins, p) if p is not None else Lin()
                    out[w, i] = entry + (s.word(4, ("dither", rid, w, i, s.j)) - x["points"][low] * weight(s.j, G["S"])) * inv(16) + s.pad(G["S"], rid, H(x["view"]), "terms", w, i)
        return out      # whole terms: the adversary gets more than cells

    @step("rid", "J", "fill?")
    def close(s, rid, J, fill=0):
        x, G = s.at(rid, 2)
        if sorted(J) != sorted(p for w in G["wires"] for p, _, _ in w if p is not None) or not all(0 <= v < 1 << R for v in J.values()):
            s.batch.pop(rid)
            raise Refused("base")
        x["view"]["J"] = [[J[p] if p is not None else 0 if s.forms("J at fill") else fill for p, _, _ in w] for w in G["wires"]]
        s.net.box.close(s, rid, x["view"])
        return True

    @step("rid")
    def verdict(s, rid):
        x, G = s.at(rid, 3)
        del s.batch[rid]
        if not s.net.box.passes(rid, s.net.honest):
            for name in x["names"]:
                s.items.pop(name, None)
            raise Refused("base")
        placed = {at: (name, p) for name, it in x["made"].items() for w in it["lanes"] for p, at in w if p is not None}
        s.wires.update({at: (v, placed.get(at)) for at, v in x["points"].items() if at[0] == rid and (at in placed or not s.forms("erase"))})
        s.items.update({name: dict(it, state="free") for name, it in x["made"].items()})
        for name in x["names"]:
            s.items[name]["state"] = rid
        if x["names"] and s.j in G["S"]:
            s.att[rid] = dict(G=G, names=x["names"], spans=x["spans"], J=x["view"]["J"], digest=H(rid, x["view"]), stage=0)
        return True

    def on(s, rid, stage):
        a = s.att.get(rid)
        if not a or a["stage"] != stage:
            s.att.pop(rid, None)
            raise Refused("base")
        a["stage"] += 1
        return a

    def shut(s, rid, state="free"):
        for name in s.att.pop(rid)["names"]:
            s.items[name]["state"] = state if s.items[name]["state"] == rid else s.items[name]["state"]

    @step("rid", "message")
    def top(s, rid, message):
        a = s.on(rid, 0)
        a["digest"] = H(a["digest"], message)
        s.net.box.call(s, "top", rid, a["digest"])
        return [(w, i) for w, lanes in enumerate(a["G"]["wires"]) for i, (p, _, _) in enumerate(lanes) if p is not None or not s.forms("no top at fill")]

    @step("rid", "W", "fill?")
    def low(s, rid, W, fill=0):
        """Takes the top, marks all items spent and opens them."""
        a = s.on(rid, 1)
        wires, S = a["G"]["wires"], a["G"]["S"]
        if sorted(W) != sorted(a["spans"]) or not all(0 <= v < 16 for v in [*W.values(), fill]):
            s.shut(rid)
            raise Refused("base")
        a["star"] = [[W[p] if p is not None else 0 if s.forms("star at fill") else fill for p, _, _ in w] for w in wires]
        a["w1"] = {p: (W[p] + (a["J"][w][i] >> R - 4)) % 16 for w, lanes in enumerate(wires) for i, (p, _, _) in enumerate(lanes) if p is not None}
        a["digest"] = H(a["digest"], a["star"])
        a["c"] = challenge(H(a["digest"], a["w1"]), len(W))
        for name in a["names"]:
            s.items[name]["state"] = "spent"
        cs = lambda p: sum((v * int(e) for v, e in zip(s.s2, a["c"][p]) if e), Lin()) if p is not None else Lin()
        return {(w, i): (s.wires[at][0] - cs(p) * 16) * weight(s.j, S) + s.pad(S, a["digest"], "low", w, i)
                for w, lanes in enumerate(wires) for i, (p, _, at) in enumerate(lanes) if p is not None or at in s.wires and not s.forms("no low part at fill")}

    @step("rid", "psi")
    def check(s, rid, psi):
        a, m = s.on(rid, 2), s.P["margin"]
        if sorted(psi) != sorted(a["spans"]) or not all(0 <= v < Q and a["spans"][p][0] + m <= v < Q - a["spans"][p][1] - m for p, v in psi.items()):
            s.shut(rid)
            raise Refused("base")
        a["psi"], a["digest"] = psi, H(a["digest"], psi)
        s.net.box.call(s, "check", rid, a["digest"])
        return True

    @step("rid", "shift")
    def release(s, rid, shift):
        """Step 8: the values of the low part are tested by the box, and the top under the own key for tags."""
        a, n = s.on(rid, 3), s.net
        out, key = n.box.out[rid], [(n.val(v) + Q // 2) % Q - Q // 2 for v in n.s2]
        cs = {p: 16 * int(a["c"][p] @ key) for p in a["psi"]}
        s.shut(rid)
        if not n.box.called("check", rid, [j for j in a["G"]["S"] if j in n.honest]) or any((out["true"][p][0] - cs[p] - v) % Q for p, v in a["psi"].items()):
            raise Refused("base")
        if (n.box.tag(s.tagkey, out["W"]) + shift - n.box.tag(s.tagkey, a["star"])) % BIG:
            raise Refused("tag")
        for p, (x, U, w1) in out["true"].items() if not s.corrupt else ():      # what the plays look for
            lift = (x + Q * ((U - x) % 16) - Q * w1 + 8 * Q) % (16 * Q) - 8 * Q
            n.seen.update({"released"} | ({"false lift"} if lift != a["psi"][p] + cs[p] else set()) | ({"steered"} if w1 != a["w1"][p] else set()) | ({"past q"} if lift >= Q else set()))
        return True
