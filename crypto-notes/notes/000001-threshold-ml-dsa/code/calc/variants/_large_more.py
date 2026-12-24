"""Prices for Frazil on the engine for large groups when any M of the N holders prepare (proofs/tables-large-absent.md).

Units are those of _large.py: pairs (bits sent, bits received) for one preparer in the mean. rows() gives bytes for a later signature.
Other scripts build their forms from Units, cores(), fixed() and search().
"""
from math import ceil
from pathlib import Path

from _large import Large

HERE = Path(__file__).resolve().parent
TL = {"__file__": str(HERE / "tables_large_costs.py"), "__name__": "tables_large"}
exec((HERE / "tables_large_costs.py").read_text().split('\nif __name__ == "__main__":')[0], TL)
add, chances, GATES, words, ML = TL["add"], TL["chances"], TL["MT"]["GATES"], TL["words"], TL["ML"]
TK, T17, T64, CO = TL["TK"], TL["T17"], TL["T64"], TL["CO"]
less = lambda *xs: min(xs, key=lambda x: x[0])


class Units(Large):
    """The units at any number of slots from one on. A gate and both messages of a lift go by values where this sends less."""

    def listed(s, points, rest, deg=None, wires=1):
        return max(0, super().listed(points, rest, deg, wires))

    def pan(s, products=True):
        """The share of the preparers in a panel of 2f' + 1 or f' + 1."""
        return ((1 + products) * s.d + 1) / s.M

    def gate(s, n=1, kind="wire"):
        return less(super().gate(n, kind), s.by_values(n, kind=kind))

    def opened(s, n=1, kind="wire", public=True):
        up = s._per(1 + max(0, s.k * s._shape(kind)[2] - 1) / (s.g - 1 if s.columns else 1) / s.out, 0, kind, n)[0]
        return min(up, n * s.pan()), n * public

    def lift(s, n, m=None, points=True, masks=True):
        m, (u, d) = m or n, s.drawn(n)
        u += s.opened(m)[0] + masks * min(s._per(1 + max(0, s.k * s.l / s.w - 1) / s.out, 0, "wire", 1)[0], s.pan())
        return u, d + (2 * s._per(0, s.out / s.M, "wire", n)[1] if points else m + masks)

    def equal(s, n, values):
        """One wire with equal slots that holds this many values of n bits, as a draft mask whose reply is a slice."""
        return n * s.w * s.listed(s.M - s.d - 2, s.k - values / s.w) / s.out, n * s.w * s.out / s.M

    def low(s, slots, n):
        """One drawn wire of residues on this many slots, of degree f + slots - 1."""
        deg = s.f + slots - 1
        return n * s.listed(s.M - deg - 2, 0, deg) / s.out, n * (s.out - slots) / s.M

    def kept_whole(s, n, products=True):
        """One value of n bits, kept by values in a coordinate of a single whole mask."""
        return n * s.pan(products) + s.drawn(n, "witness", True)[0], n * s.out / s.M

    def plain(s):
        """A bit kept by values on a plain single wire."""
        return add((1, (s.pan(), 0)), (s.w, s.drawn(1, "residue", True)), ((s.w - 1) / s.out, (1, 0)))


def units(M, f, g=2, k=None, w=8, lanes=4):
    """On keys of three the wedge runs on points, and kits take pair keys."""
    pair = Units(M, f, k=k, w=w, lanes=lanes)
    return (Units(M, f, g, k=k, w=w, lanes=lanes, columns=False) if g > 2 else pair), pair


per_wire = lambda e: e.w + 1 - e.l      # coefficients of the key in one wire of the polynomial shape
lanes_of = lambda N, f: max(x for x in (1, 2, 4, 8, 16, 32) if x <= (N - 2 * f + 1) // 2)


def kit_lifts(pair, points):
    """The lifts of a kit, with replies in points or in public."""
    return add(*((1, pair.lift(64, m, points, False)) for m in list(range(1, 65)) + list(range(23, 43))), *((1, pair.lift(64, m, points)) for m in range(8, 23)))


def in_points(pair):
    """Whether the lifts of a kit take replies in points, which have four entries in the check where public ones have one."""
    return kit_lifts(pair, True)[1] <= kit_lifts(pair, False)[1]


def cores(e, pair, gates=GATES["deep"], public=False, twice=1):
    """The tables of a nonce with its lifts, the kit up to its outputs, the load of the key for a batch, and entries of the check over 17 bits for one nonce and once.
    public: lifts take public replies, x is not kept, and the key is loaded on plain wires."""
    n, ((g1, g2), _) = e.l * e.k, gates
    full = lambda places: ceil(places / n) * n
    place = lambda g, fair, top, m: add((twice * g - m, e.gate()), (fair, e.drawn()), *((1, e.lift(17, top - i, not public)) for i in range(m)), (1, e.lift(17, top, not public, False)), (not public, e.gate(17)))
    nonce = add((full(1280), place(g1, 51, 17, 4)), (full(1536), place(g2, 63, 16, 5)))
    kit = add((708 - 128 - 15, pair.gate()), (170, pair.drawn()), (1, kit_lifts(pair, in_points(pair))))
    per = 1 if public else per_wire(e)
    wires = 11 * ceil(256 / per)
    load = add((wires, e.equal(17, per)), (2816 * 17, (e.pan(False), 0)))
    return nonce, kit, load, ((1 if public else 4) * (1280 * 5 + 1536 * 6) / n, wires)


def fixed(e, pair, size, entries, gates=GATES["deep"], primes=(), forms=((), ()), first=False):
    """Bytes of a batch of attempts and of a batch of kits beside their places, with deals that are not used up, and the rounds of the checks."""
    n, ((g1, g2), extra) = e.l * e.k, gates
    left = lambda x, bits: (1 if first else 0.5 if size[0] >= 30 else 0.75) * words(x) * x.listed(x.M - x.d - 2, x.k - 1) * x.w * bits / 8
    fa = e.batch(2 * size[0] * (1280 * (g1 + extra) + 1536 * (g2 + extra)) / n, [(17, size[0] * entries[0] + entries[1])], primes=primes, forms=forms[0])
    fk = pair.batch(2 * size[1] * 16428 / n, [(64, (4 if in_points(pair) else 1) * 99 * size[1] / n)], forms=forms[1])
    return [(x["sent"] + y, x["down"]) for x, y in ((fa, left(e, 6 + 6 * 17 + 3)), (fk, left(pair, 4 + 5 * 64)))], (fa["rounds"], fk["rounds"])


def search(e, parts, lo, nested=False, profile=None):
    """The cheapest panels and digits. parts(a, test, fit, commit) gives a dict of pairs of bytes, with the key 'after', and the rounds. lo: the least panel."""
    M, f, out = e.M, e.f, []
    for T1 in range(lo, min(M, max(lo + 11, 8 * f // 5)) + 1):
        for T2 in range(max(T1 if nested else lo, min(M, 2 * f - 6)), M + 1):
            for r in (12, 13, 14):
                test, fit, s1, s2 = chances(f, T1, T2, r)
                if fit < 0.85 or profile not in (None, (T1, T2, r)):
                    continue
                p, rounds = parts(1 / (test * fit), test, fit, ((3680 * T1 + 192 * r * T2) / M, 2688))
                up, down = (sum(x[i] for x in p.values()) / 1e3 for i in (0, 1))
                out.append(dict(kB=up, down=down, helper=up - p["after"][0] / 1e3, hdown=down - p["after"][1] / 1e3, rounds=rounds, parts=p, k=e.k, at=(T1, T2, r), test=test, fit=fit))
    return min(out, key=lambda x: x["kB"])


def chain_counts(a, test, fit, chain):
    """Lists, kits, sums for each owner, bodies and rounds. chain: positions of a list, and whether all bodies go at once."""
    if not chain:
        return a, a, 2 * a, a, 3 * a
    lists = 1 / (1 - (1 - test) ** chain[0]) / fit
    bodies = chain[0] * lists if chain[1] else a
    return lists, chain[0] * lists, lists + 2 * bodies, bodies, 3 * lists if chain[1] else 2 * lists + a


def work(e, a, kits, gates=GATES["deep"], public=False):
    """Core-seconds of a party, counted as in tables_large_costs.py."""
    n, ((g1, g2), _), wk = e.l * e.k, gates, Large(e.M, e.f, e.g, k=e.k, w=e.w, lanes=e.l).work()
    return a * ((1280 * g1 + 1536 * g2) * (10 * e.w / n + 1) * TK + 15616 * (1 if public else 4) * 5 * e.w * T17 / n + 0.05 + (1280 * 300 + 1536 * 350) / n * (wk["products"] / CO.GF + wk["stream"] * e.w / CO.AES)) + kits * (400 if in_points(Units(e.M, e.f, k=e.k, w=e.w, lanes=e.l)) else 100) * 5 * e.w * T64 / n


def rows(N, M, f, T, w=8, lanes=4, g=2, size=(68, 272), kz=None, chain=0, gates=GATES["deep"], k=None, public=None, loads=1, base=False, twice=1):
    """The form that aborts, with M of N preparing. loads: batches that one load serves. public None: the form with the fewer bytes in both directions.
    base: the choices of frazil-large.md, as a control."""
    if public is None:
        return min((rows(N, M, f, T, w, lanes, g, size, kz, chain, gates, k, p, loads, base, twice) for p in ((False,) if base else (False, True))), key=lambda x: x["kB"] + x["down"])
    e, pair = units(M, f, g, k or min((M - 2 * f + 1) // 2, 2 ** w - N), w, lanes)
    kz, eK, point = kz or lanes_of(N, f), e.ell / 8, 8 * w
    core, kit, load, entries = cores(e, pair, gates, public, twice)
    nonce = add((1, core), (256, e.by_values(17, single=True) if base else e.kept_whole(17)), (1, TL["add"]((1280 / kz, TL["bundle"](e)[1])) if base else add((1280 / kz, pair.low(kz, 23)))))
    kit = add((1, kit), (1, pair.by_values(64, single=True)), (128, pair.plain()), (64 * w, pair.drawn(1, "residue", True)))
    fx, ahead = fixed(e, pair, size, (entries[0], 2816) if base else entries, gates, [(32, 2)] if base else ())
    whole, once = e.drawn(8 * eK, "residue", True), (0, 0) if base else load

    def parts(a, test, fit, commit):
        lists, kits, sums, bodies, rounds = chain_counts(a, test, fit, chain)
        after = (lists * (eK + 32 * (f + 1) * base) + sums * T * eK + kits * point + bodies * 3680 / kz, lists * (eK + 160 + (32 if base else eK) + 32 * bool(chain)) + kits * ((f + (not base)) * point + 8 * base + 128))
        return dict(nonces=add((a / 8, nonce)), kits=add((kits / 8, kit)), blinds=add(((a * T + lists) / 8, whole)), batches=add((a / size[0], fx[0]), (kits / size[1], fx[1])),
                    load=add((a / size[0] / loads / 8, once)), commit=add((a, commit)), after=after), rounds

    x = search(e, parts, max(e.d, f + kz - 1) + 1)
    a = 1 / (x["test"] * x["fit"])
    x.update(public=public, secs=work(e, a, chain_counts(a, x["test"], x["fit"], chain)[1], gates, public), ahead=ahead, nonce=[y / 8e3 for y in nonce], fixed=fx, batch=[(size[0] * nonce[i] + once[i] + size[0] * (T + 1) * whole[i]) / 8 + fx[0][i] for i in (0, 1)])
    return x


show = lambda x: "%.0f; %.0f" % (x["kB"], x["down"])
split = lambda x: ", ".join("%s %.1f/%.1f" % (key, u / 1e3, d / 1e3) for key, (u, d) in x["parts"].items())
SET = ((25, 8, 17, 5, 3, (30, 255)), (50, 16, 34, 8, 4, (36, 288)), (100, 33, 67, 8, 4, (68, 272)), (200, 66, 134, 8, 4, (70, 280)))

if __name__ == "__main__":
    for (N, f, T, w, l, size), want in zip(SET, ((97, 72), (76, 57), (57, 43), (58, 45))):
        x = rows(N, N, f, T, w, l, size=size, base=True)
        print(N, show(x), "printed", want, split(x))
