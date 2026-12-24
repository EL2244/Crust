"""Programs for seed_engine.py: wires, positions, places and lines (sections 2, 9, 10 and 11 of the engine, and what
the other files add to them). A wire forms the point of a holder when a step first reads it."""
import functools
from types import SimpleNamespace as Obj
import numpy as np
from seed_engine_rings import *
from seed_engine_keys import long_stream

def order(ok, why): need(ok, "Order", why)
class Wire:
    unread, lows, under, forms, second = False, 0, False, 0, False  # what the rules on reading a wire count
    def __init__(s, ring, n, slot, after, points, value=None, knows=(), source=False):
        s.ring, s.n, s.slot, s.after, s.knows, s.source = ring, n, slot, after, set(knows), source
        s.pts, s.val = functools.lru_cache(None)(points), value and functools.lru_cache(None)(value)
    def known(s, j):
        assert j in s.knows
        return s.val(j)
class Public:
    def __init__(s, ring, n, after, get, shown=True):
        s.ring, s.n, s.after, s.get, s.shown = ring, n, after, functools.lru_cache(None)(get), shown and not ring.whole
def total(R, xs, add=None): return functools.reduce(add or R.add, xs)
def merge(R, *parts):  # adds points slot by slot
    out = {}
    for slot, x in (item for part in parts for item in part.items()): out[slot] = R.add(out[slot], x) if slot in out else x
    return out
def fill(R, x, n): return np.concatenate([x, R.zero(n - len(x))])

# ---------- positions ----------
PER_BLOCK = {"words": 2, "strings": 4, "short strings": 12, "numbers of 2": 8, "numbers of 4": 4, "second 2^17": 4, "small": 4}
MODULUS = {"strings": Q, "short strings": P10, "strings for PS": PS, "second PS": PS, "strings for PF": PF}
class Region:
    def __init__(s, stream, kind): s.stream, s.kind, s.per, s.used, s.start = stream, kind, PER_BLOCK.get(kind, 2), 0, None
    def read(s, st, at, n):  # n words, numbers or strings from place "at" on
        first, m = at // s.per, MODULUS.get(s.kind)
        x = st.blocks(s.start + first, -(-(at + n) // s.per) - first)
        v = numbers(x, 4 if m == P10 else 16 // s.per)
        if m == P10: v = (v[:, None] >> U([0, 10, 20])).reshape(-1)
        v = v[at % s.per:][:n]
        if not m: return v
        ok, v = good(v, m)
        for i in map(int, np.flatnonzero(~ok)):
            v[i] = st.spare(12 * s.start + at + i if m == P10 else 4 * s.start + (at + i) * 4 // s.per, m)
            COUNT[f"spare string modulo {NAMES[m]}"] += 1
        return v.astype(np.int64)

# ---------- forms ----------
class Dot:
    def __init__(s, left, right, sizes):
        (s.L, s.R), (s.no, s.nr, s.nc, s.nb) = (left, right), sizes
        s.n, s.wires = s.no * s.nr * s.nc, [left[0], right[0]]
        order(all(1 <= x <= 2**20 for x in sizes) and all(abs(x) <= 2**20 for x in left[1:] + right[1:]), "the sizes of a dot")
    def side(s, side, rows, j, size=None, nb=None):  # entry (i, b) of a side, as an array by i, b and lane
        (w, first, rho, sigma), size = side, size or s.no
        x = fill(w.ring, w.pts(j), w.n + size).reshape(-1, size)
        at = first + rho * np.arange(rows)[:, None] + sigma * np.arange(nb or s.nb)
        return x[np.where((at >= 0) & (at < len(x) - 1), at, -1)]
    def at(s, j):
        R, A, B = s.L[0].ring, s.side(s.L, s.nr, j), s.side(s.R, s.nc, j)
        return total(R, [R.mul(A[:, None, b], B[None, :, b]) for b in range(s.nb)]).reshape(-1)
def turned(x, n, lanes):  # for each lane b of s and c < n, the lane of x that s_b meets in coefficient c, with its sign
    at = np.arange(256)[:, None] + np.arange(n)
    y = x.reshape(lanes // 256, 256, *x.shape[1:])[:, at % 256]
    return y.reshape(lanes, n, *x.shape[1:]), np.tile(at >= 256, (lanes // 256, 1))
def star_rows(R, x, n, lanes):  # the same for each 256 lanes of the form, with the signs put in
    for k in range(0, n, 256):
        y, minus = turned(x[k // 256 * lanes:][:lanes], min(256, n - k), lanes)
        yield np.where(minus.reshape(minus.shape + (1,) * (y.ndim - 2)), R.neg(y), y)
class Form:
    def __init__(s, n, products=(), linear=(), star=None, dot=None):
        s.n, s.products, s.linear, s.star, s.dot = n, products, linear, star, dot
        s.wires = [w for p in products for w in p] + list(linear) + list(star or ()) + (dot.wires if dot else [])
        s.ring, s.slot, s.after = s.wires[0].ring, s.wires[0].slot, max(w.after for w in s.wires)
        s.degree = 2 if products or star or dot else 1
    def lin(s, j): return merge(s.ring, *({w.slot: w.pts(j)[:s.n]} for w in s.linear))
    def at(s, j):
        R, parts = s.ring, [{a.slot: s.ring.mul(a.pts(j)[:s.n], b.pts(j)[:s.n])} for a, b in s.products]
        if s.dot: parts.append({s.slot: s.dot.at(j)})
        if s.star:
            x, y = (w.pts(j) for w in s.star)
            rows = [total(R, [R.mul(row, y[b:b + 1]) for b, row in enumerate(rows)]) for rows in star_rows(R, x, s.n, len(y))]
            parts.append({s.slot: np.concatenate(rows)})
        return merge(R, s.lin(j), *parts)

class Program:
    def __init__(s, keys, kind, preparers, targets, wide, narrow, folds, names, fixed=False):
        s.keys, s.kind, s.prep, s.targets, s.wide, s.narrow, s.folds, s.names = keys, kind, preparers, targets, wide, narrow, folds, names
        s.run, s.E, s.slot, s.attempt, s.position = kind == "run", keys.E, 0, 0, 0
        s.follow, s.packing, s.in_parts, s.sealing, s.guards, s.lean = s.run, not s.run, False, False, [], False
        s.bits, s.bits_W, s.powers = Bits(s.E), None, {}
        s.K = s.bits.check
        s.places, s.lines, s.ties, s.numbers, s.checks, s.outputs = [], [], [], [], [], set()
        s.regions, s.open_regions, s.ends = [], {}, {}
        s.g, s.coins, s.at_level, s.at_weights = [], None, {}, {}
        s.fixed, s.sent, s.uses, s.covering, s.parts, s.last = fixed, 0, set(), False, {}, None  # "uses" names calls that others exclude
        M, f = len(preparers), keys.f
        order(len(set(targets)) == len(targets) and min(targets) >= 0 and max(targets) < keys.N and M >= 2 * f + 1, "the sets of the request")
        order(folds or kind == "draw" or M >= 3 * f + 1, "no folds among few")
        order(keys.slots == 1 or M == keys.N and not (s.run and folds), "preparers or folds on slots")
        if kind == "batch": s.panel(wide, 2), s.panel(narrow, 1)
    def panel(s, senders, degree):
        order(set(senders) <= set(s.prep), "a sender is no preparer")
        order(len(senders) > degree * s.keys.f, "a short panel")
    def only(s, ok, call):  # calls that a run or a covering does not take
        order(not s.run and (ok or not s.covering), call + " in a run or on a covering")
        if not ok: s.uses.add("owner")
    def reads(s, wires):  # wires of the present slot alone, but for residues that lie in slot 0
        for w in wires: order(w.slot in (s.slot, s.slot_of(w.ring)) and w.slot == wires[0].slot and not w.unread, "a wire that this call may not read")
    def given(s, after): order(s.sent <= after and not (s.run and after >= 256), "the round of a given value")
    def ring(s, name):
        s.uses |= {"large"} if name in ("PS", "PF") or "2^" in name else {"short"} if name in ("p", "p^26") else set()
        if name.startswith("2^"):
            order(1 <= int(name[2:]) <= 41, "n out of range")
            return s.powers.setdefault(name, Power(int(name[2:]), s.E.galois, s))
        return {"bits": s.bits, "K": s.K, "q": Zq, "F": Zq.check, "p": Zp, "p^26": Zp.check, "PS": ZS, "PF": ZF}[name]
    def held(s, n): return max(n, s.W.n) if s.folds and any(isinstance(l.ring, Power) for l in s.lines) else n
    @functools.cached_property
    def W(s): return RingW(s.bits_W or (17 if all(l.ring.bits <= 17 for l in s.lines if isinstance(l.ring, Power)) else 41), s.E.galois)
    def slot_of(s, R):  # where a new wire lies
        return 0 if R in (ZS, ZF) or R in (Zq, Zq.check) and not s.follow else s.slot

    def room(s, use, family, kind, slot, n, apart=None):  # n units in a region; "apart" names further regions
        if s.kind == "draw": use = "release"
        if s.run: use = "run" + use
        stream = (use, s.attempt, 4 * s.position + ["words", "strings", "short strings"].index(kind)) if s.run else (use, 0, 0)
        key = stream, family, kind, slot, apart
        if key not in s.open_regions: s.regions.append(s.open_regions.setdefault(key, Region(stream, kind)))
        region = s.open_regions[key]
        region.used += n
        at = region.used - n
        return functools.lru_cache(None)(lambda seed, V: region.read(
            long_stream(seed, use, s.keys.name, V, s.names[stream[1]], s.keys.form), at, n))
    def lay_out(s):  # regions follow in the order of their first use, and take no further wire
        for region in s.regions:
            if region.start is None:
                region.start = s.ends.get(region.stream, 2**32 * region.stream[2])
                end = s.ends[region.stream] = region.start + -(-region.used // region.per)
                if s.keys.form == "whitened" and s.kind != "draw":
                    order(end <= 2**32 * region.stream[2] + 2**14 and region.stream[2] < 2**9 if s.run else end <= 2**23, "a long whitened stream")
        s.open_regions = {}
    def family(s, family):
        s.only(family[0] == "all", "a source")
        order(family[0] != "known" or family[1] in s.prep, "an owner is no preparer")
        order(s.sets(family) and set(s.sets(family)) <= set(s.keys.sets), "a family holds no set")
        return family
    def sets(s, family):
        if family[0] == "one": return [family[1]]
        return [V for V in s.keys.sets if family[0] == "all" or not V >> family[1] & 1 and V & family[2] == family[2]]
    def drawn(s, R, n, family, slot, read, form=lambda x: x):  # the wire on the pieces form(read(seed))
        piece = lambda j, V: form(read(s.keys.keys[j].seed[V], V))
        points = lambda j: total(R, [R.zero(n)] + [R.scale(phi(R.field, V, slot, j), R.const(piece(j, V))) for V in s.sets(family) if not V >> j & 1])
        knows = [j for j in range(s.keys.N) if not family[1] >> j & 1] if family[0] == "one" else family[1:2]
        return Wire(R, n, slot, 0, points, lambda j: total(R, [piece(j, V) for V in s.sets(family)], R.vadd), knows, True)
    def source(s, R, n, family=("all",), use="source", slot=None, apart=None, slots=None):  # one wire, or one for each of "slots"
        slot = s.slot_of(R) if slot is None else slot
        units = -(-n // 64) if R is s.bits else n * 4 if R is s.K else n * R.g if R.whole else n
        read = s.room(use, family, R.kind, slot, units, apart)
        if R is s.bits: form = lambda x: R.unpack(x.tobytes(), 64 * units)[:n]
        elif isinstance(R, RingW): form = lambda x: x.reshape(n, -1) & R.mask
        else: form = lambda x: x.reshape(n, -1) if R.whole else x
        return s.drawn(R, n, family, slot, read, form) if slots is None else {t: s.drawn(R, n, family, t, read, form) for t in slots}
    def second(s, R, n):  # a source with its second form
        all = s.family(("all",))
        read = s.room("source", all, "second " + R.name, s.slot, n)
        if R is ZS: out = s.drawn(R, n, all, 0, read), s.drawn(s.ring("2^41"), n, all, s.slot, read, lambda x: U([(int(v) << 41) // PS for v in x]))
        else:
            form = lambda x: ZS.of_ints([330 * Q * (int(v) % 2**17) + (int(v) >> 16 & 1) for v in x])
            out = s.drawn(R, n, all, s.slot, read), s.drawn(ZS, n, all, 0, read, form)
        for w in out: w.second, w.unread = True, w.ring is ZS
        return out
    def small_source(s, n):
        read, low = s.room("source", s.family(("all",)), "small", 0, n, object()), lambda x: x & U(2**26 - 1)
        out = [s.drawn(Power(17, s.E.galois), n, ("all",), t, read, low) for t in range(s.keys.slots)]  # held modulo 2^17 in each case
        s.uses.add("large")
        for w in out: w.unread = True
        return [s.drawn(R, n, ("all",), 0, read, lambda x, R=R: R.of_ints(map(int, low(x)))) for R in (ZS, Zq)] + out
    def low(s, x, under=False):
        s.reads([x])
        x.lows, x.under = x.lows + 1, x.under or under
        order(isinstance(x.ring, Power) and not (x.under and (x.second or x.lows > 1 or x.forms)), "a source under a kept place")
        planes = np.arange(s.E.m, dtype=np.uint8)
        return Wire(s.bits, x.n, x.slot, x.after, lambda j: np.bitwise_or.reduce((x.pts(j) & U(1)).astype(np.uint8) << planes, 1))

    def place(s, kind, R, n, round, senders, x, **more):  # x(j) gives the values of a list or sum, or points by slot
        pl = Obj(kind=kind, ring=R, n=n, round=round, senders=senders, x=x, reply=None, packed=False, part=None, read=False,
                 sealing=s.sealing, cut=None, check=False)
        vars(pl).update(more)
        s.panel(senders, 0)
        order(round > s.sent, "a place in a round that is sent")
        pl.public = Public(R, n, round, lambda: pl.reply)
        s.places.append(pl)
        return pl
    def line(s, form, less, after):  # the rows of a form less a wire or a reply
        R = form.ring
        s.lines.append(Obj(ring=R, n=form.n, products=form.products, star=form.star, dot=form.dot, slot=form.slot, attempt=s.attempt,
                           after=max(after, form.after), lin=lambda j: merge(R, form.lin(j), less(j)), covered=False))
    def test(s, form, panel, packed, opened=False):  # the rules on a kept or open form
        R, square = form.ring, opened and [*map(list, form.products), *form.linear] == [form.wires[:1] * 2, form.wires[0]] and not form.star
        s.panel(panel, form.degree)
        order(all(w.ring is R for w in form.wires), "rings differ")
        order(all(w.n == form.n for w in sum(map(list, form.products), list(form.linear))), "lanes differ")
        order(form.slot == 0 or packed or s.follow and not R.whole, "a place above slot 0")
        for w in set(form.wires):
            w.forms += not square
            order(not (w.under and w.forms), "a form reads a source under a kept place")
        if form.star:
            x, y = form.star
            if isinstance(R, Power): order(form.n % 256 == 0 and y.n % 256 == 0 and x.n == y.n * form.n // 256, "the lengths of a star")
            else: order(R in (ZS, ZF) and form.n <= 256 and x.n == y.n <= 32 * 256 and x.n % 256 == 0, "the lengths of a star")
        if form.dot:
            d, g = form.dot, R.check.g
            s.uses.add("ten")
            order(R in (s.bits, Zp) and d.L[0].n % d.no == d.R[0].n % d.no == 0 and d.nc <= g, "the wires of a dot")
    def packs(s, R, kept, panel, parts=False):
        fits = s.keys.slots > 1 and panel == s.prep and not R.whole and R not in (ZS, ZF) and (R is not Zq or s.follow or not kept)
        if fits and (parts or not s.packing): s.uses.add("unpacked")
        return fits and s.packing and not parts
    def plus_reply(s, mask, pl, value=None, knows=()):  # the wire of an input or kept place
        R = mask.ring
        def points(j):
            if pl.part is None: return R.add(mask.pts(j), R.const(pl.reply))
            return R.add(mask.pts(j), R.scale(phi(R.field, pl.part, mask.slot, j), R.const(pl.reply)))
        return Wire(R, mask.n, mask.slot, pl.round, points, value, knows)
    def input(s, R, n, p, round, values, slot=None):
        s.family(("known", p, 0))
        mask, values = s.source(R, n, ("known", p, 0), "mask", slot), functools.lru_cache(None)(values)
        pl = s.place("input", R, n, round, [p], lambda j: R.vadd(values(j), R.vneg(mask.val(j))))
        return s.plus_reply(mask, pl, values, [p])
    def keep(s, form, panel, after=0, under=None, also=(), round=None):
        R = form.ring
        s.reads(form.wires), s.test(form, panel, s.packs(R, True, panel))
        if also:
            s.only(True, "a mask in further slots"), s.uses.add("ten")
            order(R in (s.bits, Zq, Zp) and form.slot not in also and min(also) >= 0 and max(also) < s.keys.slots, "further slots")
        masks = {form.slot: under} if under else s.source(R, form.n, use="mask", slot=form.slot, apart=tuple(also) or None, slots=[form.slot, *also])
        x = lambda j: merge(R, form.at(j), {form.slot: R.neg(masks[form.slot].pts(j))})
        pl = s.place("keep", R, form.n, round or max(form.after, after) + 1, panel, x,
                     packed=s.packs(R, True, panel), slot=form.slot, read=bool(under or also), parts=s.in_parts and R is s.bits)
        wires = [s.plus_reply(mask, pl) for mask in masks.values()]
        s.line(form, lambda j: {form.slot: R.neg(wires[0].pts(j))}, pl.round)
        pl.wire = wires[0]
        return wires + [pl.public]
    def open(s, form, panel, after=0, parts=False, link=False):
        R, slots = form.ring, [w.slot for w in form.wires]
        packed = s.packs(R, False, panel, parts)
        if parts:
            order(R in (s.bits, Zq, Zp) and len(set(slots)) == len(slots) and (s.follow or not any(slots)), "parts")
            if len(slots) > 1: s.uses.add("ten")
        elif not link: s.reads(form.wires)
        s.test(form, panel, packed, True)
        pl = s.place("open", R, form.n, max(form.after, after) + 1, panel, form.at, packed=packed, slot=form.slot, degree=form.degree)
        s.line(form, lambda j: {form.slot: R.neg(R.const(pl.reply))}, pl.round)
        return pl
    def loose(s, R, n, hand_in, target, panel, round):  # hand_in(j) gives the points of a sender, slot by slot
        mask = s.source(R, n, use="mask")
        s.only(True, "a loose place"), s.panel(panel, 2), s.uses.add("loose")
        order(R in (s.K, Zq.check) and target in s.targets and mask.slot == 0, "a loose place")
        mask.unread = True
        return mask, s.place("loose", R, n, round, panel, lambda j: merge(R, hand_in(j), {0: R.neg(mask.pts(j))}), target=target)
    def early(s, side, dot, mu, round):
        R, wires = mu.ring, [side[0], mu, *dot.wires]
        s.reads(wires)
        order(s.run and not s.folds and dot.no == 1 and all(w.ring is Zp and w.after < round for w in wires), "an early place")
        order(mu.n == dot.nc and side[0].n % dot.nc == 0, "the lanes of an early place")
        def x(j):
            A, psi = dot.side(side, 1, j, dot.nc, dot.nr)[0], dot.at(j).reshape(dot.nr, dot.nc)
            return {mu.slot: total(R, [mu.pts(j), *R.mul(A, psi)])}
        return s.place("open", R, dot.nc, round, s.prep, x, slot=mu.slot, early=(side, dot, mu, s.attempt), degree=3)
    def late(s, pl, after):
        order(pl.early and pl.early[3] == s.attempt, "a late place for another attempt, or twice")
        (side, dot, mu, _), pl.early = pl.early, None
        Y = s.keep(Form(dot.n, dot=dot), s.prep, round=max(after, pl.round) + 1)[0]
        s.line(Form(dot.nc, linear=[mu], dot=Dot(side, (Y, 0, 0, 1), (dot.nc, 1, 1, dot.nr))), lambda j: {mu.slot: mu.ring.neg(pl.reply)}, pl.round)
        return Y
    def claim(s, form):
        s.only(True, "a claim"), s.reads(form.wires)
        order(all(w.ring is s.bits and w.n == form.n for w in form.wires) and set.intersection(*(w.knows for w in form.wires)), "a claim")
        s.line(form, lambda j: {}, 0)
    def tie(s, wires, parts):
        s.only(False, "a tie")
        order(all(w.ring is wires[0].ring for w in wires) and wires[0].ring in ((Zq, Zp) if parts else (Zq,)), "the ring of a tie")
        order(parts or wires[0].slot == 0, "a plain tie above slot 0")
        if len(wires) > 1 or wires[0].slot: s.uses.add("ten")
        s.ties.append(Obj(parts=wires, ring=wires[0].ring, n=sum(x.n for x in wires)))
        return s.ties[-1]
    def number(s, wires, dealer, of, after, factors, times):  # a vector of numbers, in a tie or by factors
        s.only(False, "numbers"), s.panel([dealer], 0)
        order(sum(w for _, w in wires) < 2**of.ring.bits and times < of.ring.m, "weights or factor")
        order(all(x.ring is s.bits and x.n == of.n and dealer in x.knows for x, _ in wires), "a number reads a bit that its dealer does not know")
        s.numbers.append(Obj(wires=wires, dealer=dealer, ring=of.ring, n=of.n, after=after, factors=functools.lru_cache(None)(factors)))
        order(sum(v.n for v in s.numbers if v.dealer == dealer) <= 2**20, "too many numbers")

    def share_out(s, r):  # the parts of round r: their members and places
        d, mine = s.keys.f, [pl for pl in s.places if pl.round == r and getattr(pl, "parts", False) and not pl.read and pl.wire not in s.outputs]
        n = len(s.prep) // d
        parts = [([s.prep[((r * n + i) * d + k) % len(s.prep)] for k in range(d)], []) for i in range(n)]
        size = lambda part: sum(pl.ring.size(pl.n) for pl in part[1])
        for pl in mine: min(parts, key=size)[1].append(pl)
        if min(map(size, parts)) > 64:
            s.parts[r] = parts
            for Z, places in parts:
                for pl in places: pl.part = number(Z)
    def after_verdict(s, r):  # round r follows a Verdict that has no kept place beside it
        return any(c.round == r - 1 for c in s.checks) and not any(pl.kind == "keep" and pl.round == r - 1 for pl in s.places)
    def close(s):  # the rules on the whole program, and the positions, once the calls so far have ended
        fam, new = s.keys.fam, s.follow or s.uses & {"short", "ten"}
        order(s.covering == bool(fam) and not (fam and fam.signers) and not (s.covering and s.uses & {"owner"}), "a covering")
        order(not ("large" in s.uses and new), "values modulo 2^n or P beside a call of section 10 or 11")
        order(s.keys.slots == 1 or not ("loose" in s.uses and (new or s.uses & {"picks", "unpacked"}) or s.folds and (s.follow or s.ties)), "on slots")
        order(not s.in_parts or not (s.follow or s.targets != s.prep), "in parts")
        if s.in_parts:
            for r in {pl.round for pl in s.places}: s.share_out(r)
        if s.kind != "draw":
            order(bool(s.guards) == s.keys.sealed and not (s.guards and (s.covering or s.parts)), "guards")
            order(not s.lean or not s.run and s.keys.slots > 1 and s.guards == s.prep and "large" not in s.uses, "a lean batch")
            last = max([s.last or 0] + [x.round for x in s.places + s.checks * s.run])
            order(last < (256 if s.run or s.keys.slots > 1 else 65535), "too many rounds")
        for pl in s.places * s.run:
            linear = pl.kind == "open" and getattr(pl, "degree", 1) == 1
            order(pl.round > 1 or linear, "round 1 of a run")
            if pl.senders != s.prep or pl.packed and pl.kind == "open":
                order(linear and (s.fixed if pl.round == 1 else s.after_verdict(pl.round)), "a panel in a run")
        s.lay_out()
