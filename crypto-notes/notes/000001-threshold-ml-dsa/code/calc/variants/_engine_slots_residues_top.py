"""The top of an attempt for engine_slots_residues.py: wires of bits with points in GF(32), and tags in GF(2^20), on numbers.

An ideal supply gives the wires, the tag keys K'_v and the masks, each in the shape of its exit. Tags, the hand-off, Top and the test of the tag run as messages.
Slots lie at 0, 1 and 2, and holder j at j + 3. Four wires of three lanes give one element of a tag, and a top has two elements for each slot.
"""
import itertools
import random

from _engine_slots_wires_fields import EM, IN, ORD, OUT, W as lagrange, ke, ki, km, kread, read as eread, whole, xs
from _inputs_kit import Refused, flow, step

at = lambda who: tuple(j + 3 for j in who)
over = lambda who, slot: dict(zip(who, lagrange(slot, at(who))))
small = lambda *a: flow(1, *a)[0] & 31
large = lambda *a: int.from_bytes(flow(3, *a), "little") & ORD
_base = {}
for _t in range(20):
    _r, _tag = whole([(1 << _t % 5) * (c == _t // 5) for c in range(4)]), 1 << _t
    while _r.bit_length() in _base:
        _r, _tag = (x ^ y for x, y in zip((_r, _tag), _base[_r.bit_length()]))
    _base[_r.bit_length()] = _r, _tag


def parts(x):
    """The four elements of GF(32) that give this element of GF(2^20)."""
    tag = 0
    while x:
        x, tag = (a ^ b for a, b in zip((x, tag), _base[x.bit_length()]))
    return [tag >> 5 * c & 31 for c in range(4)]


def shapes(p, form):
    """For each element of a top, or of its key, in this form: its wire, its slot and all slots of the wire."""
    k = p["k"]
    hand = form == "packed" and p["top"] == "hand"
    return [(i // k, i % k, tuple(range(k))) if hand else (i, s, (s,)) for i in range(2 * k) for s in [i % k * (form == "packed")]]


def handed(p, form): return form == "packed" and p["top"] == "hand", form == "packed" and p["topmask"] == "packed"
def window(p, q): return q["who"] if handed(p, q["form"])[0] else q["who"][:2 * p["f"] + 1]


class Supply:
    def supply(n, name, slots, bits=False):
        """The values in the slots, and the point of each holder, on a uniform polynomial of degree f + len(slots) - 1."""
        if name not in n.wires:
            rnd, f = random.Random(repr((n.mark, name))), n.p["f"]
            vals = [IN[rnd.randrange(8)] if bits else rnd.getrandbits(20) for _ in slots]
            more, nodes = [rnd.getrandbits(5 if bits else 20) for _ in range(f)], slots + tuple(range(20, 20 + f))
            n.wires[name] = dict(zip(slots, vals)), [(eread if bits else kread)(x, nodes, vals + more) for x in at(range(n.p["N"]))]
        return n.wires[name]

    def true_top(n, rid, form, g, t): return [[OUT[n.wires["W", rid, g, t, w, c][0][s]] for c in range(4)] for w, s, _ in shapes(n.p, form)]


class Top:
    def top_keys(s, rid, who, forms):
        out = {}
        for form, v in itertools.product(forms, who):
            for i, (w, slot, slots) in enumerate(shapes(s.p, form)):
                vals, pts = s.net.supply(("K'", rid, form, v, w), slots)
                out["K'", form, v, i] = pts[s.j]
                out |= {("key'", form, i): vals[slot]} if v == s.j else {}
        return out

    def top_tags(s, attempts):
        """It takes its points of each top and mask, and sends its terms of the tags if it is in the window."""
        r, p, n = s.run, s.p, s.net
        q, sh = r["q"], shapes(p, r["q"]["form"])
        wide, win = handed(p, q["form"])[1], window(p, q)
        r["W"] = {(g, t, w, c): n.supply(("W", r["rid"], g, t, w, c), slots, True)[1][s.j] for g, t in attempts for w, _, slots in sh for c in range(4)}
        own = lambda g: g if s.forms("D9 own mask") else 0
        r["z'"] = {(g, v, t): n.supply(("z'", r["rid"], own(g), v, None if wide else t), tuple(range(p["k"])) if wide else (0,))[1][s.j] for g, t in attempts for v in q["S"]}
        if s.j not in win:
            return {}
        term = lambda g, v, t: xs(ke(over(win, slot)[s.j], km(s.store["K'", q["topform"], v, i], whole([r["W"][g, t, w, c] for c in range(4)]))) for i, (w, slot, _) in enumerate(sh))
        return {(g, v, t): term(g, v, t) ^ ke(over(win, t * wide)[s.j], z) ^ xs(large(s.pair[l], "pad", 6, r["g"], g, v, t) for l in win if l != s.j) for (g, v, t), z in r["z'"].items()}

    def stream(s, rid, j, i, name, own=None):
        """The stream of a hand-off from j to i, at the position of this output."""
        place, draw = name if s.forms("D11 position") else (name[0], 0) + name[2:], small if name[0] == "W" else large
        return draw(s.pair[i + j - s.j], "hand", rid, j, i, place) if i != j else draw(own, place) if own else 0

    def top_hand(s, to, own):
        """The hand-off of packed tops and masks. Gives the values for the coordinator, and what a signer keeps."""
        r, p = s.run, s.p
        q, rid, (hand, wide) = r["q"], r["rid"], handed(p, r["q"]["form"])
        P, S = q["panel"], q["S"]
        wires = ({("W", *a): x for a, x in r["W"].items()} if hand else {}) | ({("z'", g, v): x for (g, v, _), x in r["z'"].items()} if wide else {})
        delta = {a: x ^ xs(s.stream(rid, s.j, i, a, own) for i in to) for a, x in wires.items()} if s.j in P else {}
        if s.j not in S:
            return delta, None
        O, got = S[:p["openers"]], lambda a, slot, by: xs(by(L, s.stream(rid, j, s.j, a, own)) for j, L in over(P, slot).items())
        share = {(g, t, i, c): got(("W", g, t, w, c), slot, lambda a, b: EM[a][b]) if hand else EM[over(O, slot).get(s.j, 0)][r["W"][g, t, w, c]]
                 for g, t in r["taut"] for i, (w, slot, _) in enumerate(shapes(p, q["form"])) for c in range(4)}
        mask = {(g, v, t): got(("z'", g, v), t, ke) if wide else ke(over(S, 0)[s.j], z) for (g, v, t), z in r["z'"].items()}
        return delta, dict(share=share, mask=mask, tau=r["taut"], form=q["topform"])

    def top_pad(s, draw, who, *label): return xs(draw(s.pair[l], "top", *label) for l in who if l != s.j)

    @step("rid", "attempt", "message")
    def top(s, rid, attempt, message):
        """Three bits of each wire in each slot, and a share toward each tag."""
        m = s.mem.get(rid)
        if not m or m["state"].get(attempt) != "ready":
            raise Refused("base")
        (g, t), S, u = attempt, m["S"], m["top"]
        m["state"][attempt], m["message", attempt], O = "top", message, S[:s.p["openers"]]
        bits = {a[2:]: OUT[x] ^ s.top_pad(small, O, rid, attempt, message, a[2:]) & 7 for a, x in u["share"].items() if a[:2] == attempt} if s.j in O else {}
        to = {v: u["mask"][g, v, t] ^ s.top_pad(large, S, rid, attempt, message, "tag", s.pad_name(v)) for v in S}
        u["mine", attempt] = to.pop(s.j)
        return dict(bits=bits, to=to)

    @step("rid", "attempt", "top", "sum")
    def told(s, rid, attempt, top, sum):
        m = s.mem.get(rid)
        if not m or m["state"].get(attempt) != "top":
            raise Refused("base")
        del s.mem[rid]      # a refused reply or a failed tag ends the batch
        if len(top) != 2 * s.p["k"] or any(len(e) != 4 or not set(e) <= set(range(8)) for e in top):
            raise Refused("base")
        u = m["top"]
        if s.p["tags"]:
            s.need(D16_equation=u["tau"][attempt] ^ sum ^ u["mine", attempt] == xs(km(s.store["key'", u["form"], i], whole([IN[x] for x in e])) for i, e in enumerate(top)))
        m["state"][attempt], m["told", attempt], s.mem[rid] = "told", top, m
        return True


def plain(n, b, attempt, m):
    """The replies of an honest coordinator."""
    (g, t), q, p = attempt, b["q"], n.p
    (hand, wide), P = handed(p, q["form"]), b["panel"]
    top = [[xs(a["bits"].get((i, c), 0) for a in m.values()) ^ (OUT[eread(slot, at(P), [b["delta"][j]["W", g, t, w, c] for j in P])] if hand else 0) for c in range(4)] for i, (w, slot, _) in enumerate(shapes(p, q["form"]))]
    return {v: (top, xs(a["to"][v] for j, a in m.items() if j != v) ^ (kread(t, at(P), [b["delta"][j]["z'", g, v] for j in P]) if wide else 0)) for v in m}


def fitted(n, b, attempt, message, m, to):
    """The replies of a coordinator beside f cheaters, if the hand-off went to the set named to, or None if this set is not S and no top fits. It takes the first top that fits its view. For each honest signer it writes the test of the tag as a linear equation in the hidden values of the key,
    and tells the top and the sum that meet it. If this top is not made of bits, it tells the one that it took."""
    (g, t), q, p, rid = attempt, b["q"], n.p, b["rid"]
    (hand, wide), P, S, C, sh = handed(p, q["form"]), b["panel"], q["S"], sorted(n.C), shapes(p, q["form"])
    O, win, bad = S[:p["openers"]], window(p, q), [n.who[c] for c in C]
    good, thru = [j for j in S if j not in C], lambda rd, slots, vals, pts: lambda j: rd(j + 3, slots + at(C), list(vals) + pts)
    pads = lambda draw, who, *label: xs(h.top_pad(draw, [l for l in who if l not in C], rid, attempt, message, *label) for h in bad if h.j in who)
    known = lambda j, a: xs(n.who[i].stream(rid, j, i, a) for i in to if i in C)
    rest = lambda j, a, poly: poly(j) ^ b["delta"][j][a] ^ known(j, a) if j not in C else xs(n.who[j].stream(rid, j, i, a) for i in good)
    W = {}
    for w, slots, c in sorted({(w, slots, c) for w, _, slots in sh for c in range(4)}):
        a, mine = ("W", g, t, w, c), [h.run["W"][g, t, w, c] for h in bad]
        seen = {slot: xs(m[j]["bits"].get((i, c), 0) for j in good) ^ pads(small, O, (i, c)) & 7 for i, (x, slot, _) in enumerate(sh) if x == w}

        def fits(poly):
            if hand and not set(to) - n.C:      # each value of the hand-off shows a bare point
                return not any(rest(j, a, poly) for j in P if j not in C)
            if hand:
                return all(OUT[xs(EM[L][rest(j, a, poly)] for j, L in over(P, s).items())] == e for s, e in seen.items())
            return all(OUT[xs(EM[L][poly(j)] for j, L in over(O, s).items() if j not in C)] == e for s, e in seen.items())
        tries = [(x, thru(eread, slots, [IN[y] for y in x], mine)) for x in itertools.product(range(8), repeat=len(slots))]
        W[w, c] = next((x for x in tries if fits(x[1])), tries[0] if to == S else None)
        if not W[w, c]:
            return None
    took, out = [[W[w, c][0][slots.index(slot)] for c in range(4)] for w, slot, slots in sh], {}
    wire = {j: [whole([W[w, c][1](j) for c in range(4)]) for w, _, _ in sh] for j in win}
    for v in good:
        ks, zs = shapes(p, q["topform"]), tuple(range(p["k"])) if wide else (0,)
        mask = lambda z: thru(kread, zs, [z * (s == t * wide) for s in zs], [h.run["z'"][g, v, t] for h in bad])
        key = lambda u, i: thru(kread, ks[i][2], [u[l] for l, x in enumerate(ks) if x[0] == ks[i][0]], [h.store["K'", q["topform"], v, i] for h in bad])
        tag = lambda u, z: xs(xs(ke(over(win, slot)[j], km(key(u, i)(j), wire[j][i])) for i, (_, slot, _) in enumerate(sh)) ^ ke(over(win, t * wide)[j], mask(z)(j)) for j in win)
        ours = lambda z: xs(ke(L, rest(j, ("z'", g, v), mask(z))) for j, L in over(P, t).items()) if wide else xs(ke(over(S, 0)[j], mask(z)(j)) for j in good)
        zero, T = [0] * len(sh), b["taut"][g, v, t]
        base, by = tag(zero, 0), km(ours(1) ^ ours(0), ki(tag(zero, 1) ^ tag(zero, 0)))
        want = [parts(km(by, tag([int(l == i) for l in range(len(sh))], 0) ^ base)) for i in range(len(sh))]
        top = [[IN.index(x) for x in e] for e in want] if all(x in IN for e in want for x in e) else took
        out[v] = top, xs(m[j]["to"][v] for j in good if j != v) ^ pads(large, S, "tag", bad[0].pad_name(v)) ^ T ^ km(by, T ^ base) ^ ours(0)
    return out | {c: (out[good[0]][0], 0) for c in S if c in C}
