"""Prices for proofs/seed-engine-coverings.md, in the models of the signers' own scripts.

Run:  python3 coverings_costs.py              (about two minutes)
      python3 coverings_costs.py --controls   takes one slot too few, inputs to helpers first, the code for 17 dealers, s1 in one slot and Opens on 256 bits in the controls, which must then fail

kB are sent by the busiest party and received by a signer for a later signature. Sizes of families for 25 holders are those of coverings_sets.py.
Those for 28, 32 and 34 are the plain coverings that coverings_larger.py tests, with no good sets added, and the second family there counts all sets of f signers.
They serve Frazil. Serac needs good members, so its seeds and work in section 5 are lower figures, and the last line there adds the shares that good sets take among 25.
Section 8 counts bits and products by formulas. Its values from all sets of d lie in the ring of points, and it counts one product as one sum.
"""
import contextlib
import io
import re
import sys
from itertools import combinations
from math import ceil, comb, log2, prod
from pathlib import Path

HERE, LESS = Path(__file__).resolve().parent, int("--controls" in sys.argv)
sys.argv = sys.argv[:1]
src = (HERE / "moulin_variants_costs.py").read_text().split('\nprint("1. Controls")')[0]
src = src.replace("OPT = dict(gates=91", '''for old, new in (("h = max(T - f, 1)", "h = max(T - e.true, 1)"), ("joint = comb(e.M, f) *", "joint = e.sets *"),
                 ("topped * 768 + 4416 * cores + last * (e", "topped * 768 * e.runs + 4416 * cores * e.runs + last * (e"), ("keys = (f + 1) *", "keys = e.keepers *"),
                 ("(3 if e.g else 1)))", "e.joins))"),
                 ("2 * keys * 8 * e.keys", "2 * keys * 8 * (e.low or e.keys)"), ("got = fresh / nb", "got = -unseen(e, core, att, made, tries, fresh, kn, per, nb, kb) + fresh / nb")):
    assert src.count(old) == 1, old
    src = src.replace(old, new)
OPT = dict(gates=91''', 1)
exec(src)
RC, any_nonce = PK["RC"], nonce
FAMILY = {(25, 8, 8): (comb(25, 8), comb(24, 8)), (25, 8, 9): (163980, 104975), (25, 8, 10): (41111, 28138), (25, 8, 11): (19642, 11111), (25, 8, 12): (9634, 5079)}      # sets, most at a party
PLAIN = {(25, 8, 9): (163375, 104560), (25, 8, 10): (39468, 27324), (25, 8, 11): (17100, 9576), (25, 8, 12): (6650, 3458)}      # no member has to be good
SECOND = {(25, 8, 9, 17): 12871, (25, 8, 10, 17): 12872, (25, 8, 11, 17): 12892, (25, 8, 12, 17): 13115}      # most seeds of the second family at a signer
LARGER = [tuple(map(int, line.split()[:5])) for line in (HERE / "_coverings_larger.txt").read_text().splitlines()[1:]]
FAMILY.update({x[:3]: x[3:] for x in LARGER} | {(M, f, f): (comb(M, f), comb(M - 1, f)) for M, f, *_ in LARGER})


def unseen(e, core, att, made, tries, fresh, kn, per, nb, kb):
    """Bytes of kept places and inputs that a party does not get, less one hash a round."""
    kept = 1536 * (made * (core["masks"] + core["down"] + 23 * bool(e.low)) + tries * (att["masks"] + 4 * bool(e.low))) + 1280 * fresh * (OPT["gates"] - 5) + kn * KIT["gates"]
    return e.hide and e.hide * kept / 8 - 64 * (35 * per + 75 * fresh / nb + 105 * kn / kb)


def nonce(e, *a):
    y = any_nonce(e, *a)
    return dict(y, stream=y["stream"] + 2.96e-9 * e.keys * CO.AES * (e.show >= 0.15 and not e.small))      # eight coordinates in the ring


def scaled(M, d, keys, *a, **k):
    """The engine's batch at degree d, with its streams on fewer seeds."""
    x, part = SE["batch"](M, d, *a, **k), keys / comb(M - 1, d)
    return dict(x, stream=x["stream"] * part, secs=x["secs"] - x["labels"] * (1 - part))


class Cover(Slots):
    """Degree d and M - 2d slots. low: a second family for the T signers. runs: openers in runs, in the first kind. code: the f of the matrix, which from d on needs no added good sets."""

    def __init__(s, M, f, d, T, low=False, runs=False, hide=False, code=None, k=None):
        k = k or min(M - 2 * d, d + 1)
        PK["FAM"][M, d, k] = PK["family"](M, f, k) if k > 1 else (0, 0, 0, 0)
        super().__init__(M, d, T, k)
        family = (code or 0) >= d and PLAIN.get((M, f, d)) or FAMILY.get((M, f, d), (comb(M, d), comb(M - 1, d)))
        s.true, (s.sets, s.keys), s.low, s.hide, s.slots = f, family, low * SECOND.get((M, f, d, T), comb(T - 1, f)), hide * d / M, k
        s.joins, s.room = 1 if LESS else k, 0      # s1 is held in all slots, so each slot has its own joined products on it
        s.bare, s.small, s.keepers, s.code = s.keys * (M - 1 - d) / (M - 1), M + k <= 32, (f if low else d) + 1, code or min(m["f"] for m in CO.MATRICES if m["f"] >= f)
        s.known = ((M - 1) * s.bare + s.keys) / M      # the mean over dealers, since an owner reads all seeds that it holds
        s.opt, s.runs = dict(l=260 if s.small else 256, lr=260 if s.small else 256, flat=M > 3 * d), s.opening(1) if runs else 1

    def matrices(s): return [dict(k=1, dealers=s.f + 1, weight=s.f + 1)] + [m for m in CO.MATRICES if m["f"] == s.code and m["dealers"] <= s.M and (m["f"] != 8 or m["k"] in (5, 6))]
    def opening(s, bits): return bits * max(s.keepers, s.T // 2 + 1) / s.T
    def moved(s, x, bits, read): return dict(x, show=x["show"] + bits, stream=x["stream"] + 2 * read * s.low + bits * s.cover) if s.low else x
    def core(s, *a): return s.moved(super().core(*a), 23, 40)
    def attempt(s, *a): return s.moved(super().attempt(*a), 4, 4)

    def batch(s, rows, leaves, ring=0, key_tags=0):      # a check that folds has blocks for the products of one slot, and works on all
        el, flat = s.opt["l"] / 8 + s.opt["lr"] / 2 * bool(ring), s.opt["flat"]
        whole, x = (scaled(s.M, s.f, s.keys, int(rows / k), leaves, int(ring / k), **s.opt) for k in (1, 1 if flat else s.slots))
        s.room = max([s.room] + [prod(b) for b in x["blocks"][1:]])
        opens = (s.slots - 1) * el * (not flat)      # one Open from d + 1 senders for each slot, and blinds that are added up in each slot
        st = x["stream"] + (whole["secs"] - rows * 15e-9 - leaves * 62e-9) * CO.AES + 8 * (s.slots - 1) * (s.M if flat else 2 * s.M + 1) * s.keys * el
        return dict(sent=x["sent"] + opens * (s.f + 1) / s.M, down=x["down"] + opens, stream=st)

    def total(s, items, online=0.0, batch=None, per=1.0):      # dealers in plain turns on a covering, as in busiest
        x = super().total(items, online, batch, per)
        return x if s.true == s.f else (busiest(s, items, online, batch or dict(sent=0, down=0, stream=0), per, 0, 0)[0],) + x[1:]


helpers_first = busiest


def busiest(e, items, online, fx, per, every, helper):
    """On a covering the profile maps dealers to holders in plain turns, so inputs cannot go to helpers first."""
    if getattr(e, "true", e.f) == e.f or e.win != e.M:
        return helpers_first(e, items, online, fx, per, every, helper)
    p = lambda key: sum(l[key] * c * n for l, c, n in items)
    dealt, own = (sum(l["deal"] * c * n for l, c, n in items if bool(l["dealers"]) == x) / 8 / y for x, y in ((True, e.M), (False, e.T)))
    base, panel = p("every") / 8 + p("masks") * e.mask / 8 + fx["sent"] * per + every + p("show") * e.show / 8 + dealt, 2 * e.f + 1 - e.T if helper else e.M - e.T
    sent = (base + p("signer") / 8 + online + own) / 1e3, (base + helper) / 1e3 * (e.M > e.T), base / 1e3
    return (*sent, e.T * sent[0] + panel * sent[1] + (e.M - e.T - panel) * sent[2], *CO.Engine.total(e, items, 0, fx, per)[1:])


A, B = 9.4, 8.2
serac = lambda e, alone=False, at=None: pick(rows(e, alone, nonces=4 * e.slots if e.slots > 1 else 32, **(dict(tops=("binary",)) if alone else {})), at or (A if alone else B))
say = lambda x: "%.0f (helper %.0f); %.0f at %.1f, %.2g s" % (x["kB"], x["helper"], x["down"], x["rounds"], x["secs"])
print("1. Controls")
x, y = serac(Cover(25, 8, 8, 17, k=9 - LESS)), serac(Cover(21, 8, 8, 17, k=5 - LESS))
check("on all seeds the model sends %.1f kB on nine slots and %.1f among 21, the printed 38 and 50" % (x["kB"], y["kB"]), round(x["kB"]) == 38 and round(y["kB"]) == 50)
dealt = dict.fromkeys(("every", "masks", "show", "signer", "down", "stream", "rows", "leaves"), 0) | dict(deal=8 * 25000, dealers=15)
x = (Slots if LESS else Cover).total(Cover(25, 8, 9, 10), [(dealt, 1, 1)], 1000)[0] - 1
check("on a covering 25 kB of dealt inputs add %.1f kB to a signer, its share among 25 holders" % x, abs(x - 1) < 1e-9)
x = Cover(25, 8, 10, 17, low=True)
rows(x, False, first=True, only=(2, 1, "binary", 19, 11, 10, 3, 2, 480))
check("in a first batch on five slots the blocks of the ring hold %d products, over the 16640 of two nonces and s1 in one slot" % x.room, x.room > 1280 * (6 * 2 + 1))


class Window(PK["SlotRounding"]):
    def __init__(s, M, f, d, T, k=None):
        super().__init__(M, d, T, k or M - 2 * d)
        s.true, s.keys, s.opt = f, FAMILY[M, f, d][1], dict(flat=M > 3 * d)

    def busiest(s, A, a, on_s, on_h):      # dealers in plain turns on a covering
        sh, deal, cap, each = (A * x for x in a[:4])
        return super().busiest(A, a, on_s, on_h) if s.f == s.true else (each + max(on_s, on_h) + sh + deal / s.M, each + on_h + sh + deal / s.M)

    def nets(s, places, public): return [RC.network(1, [1] * s.f, s.f, places, public)] + [RC.network(k, c, s.true, places, public) for k, c in RC.CODES[s.M, s.true]]

    def ahead(s, form, b, r, K):      # the engine's script reads codes and seeds by (M, f)
        space, keep = SE["Rounding"].ahead.__globals__, (SE["batch"], SE["net_products"], RC.CODES.get((s.M, s.f)))
        space["batch"] = lambda M, d, *a, **k: (lambda x, part: dict(x, stream=x["stream"] * part, secs=x["secs"] - x["labels"] * (1 - part)))(keep[0](M, d, *a, **k), s.keys / comb(M - 1, d))
        space["net_products"] = lambda k, c, f, *a: keep[1](k, c, f if k == 1 else s.true, *a)
        RC.CODES[s.M, s.f] = RC.CODES[s.M, s.true]
        out = super().ahead(form, b, r, K)
        space["batch"], space["net_products"] = keep[:2]
        return out


x = RC.window(Window(25, 8, 8, 17, 9 - LESS), 196)
check("the window sends %.1f kB and receives %.0f on nine slots, the printed 35 and 205" % (x["kB"], x["down"]), (round(x["kB"]), round(x["down"])) == (35, 205))

space = {"__file__": str(HERE / "exact_seeds_costs.py"), "__name__": "part"}
text = (HERE / "exact_seeds_costs.py").read_text().split('if __name__ == "__main__"')[0]
for old, new in (("comb(M - 1, f)", "seeds(M, f)"), ("comb(M - 2, f)", "seeds(M, f) * (M - 1 - f) / (M - 1)"), ("comb(N - 1, f)", "seeds(N, f)"), ("BAND[f]", "BAND[TRUE.get(f, f)]"),
                 ('SE["batch"](M, f, int(products)', "scaled(M, f, seeds(M, f), int(products)"), ("1536 * 10 * f)", "1536 * 10 * (9 if f in TRUE else f))")):
    assert old in text, old
    text = text.replace(old, new)
space.update(scaled=scaled, TRUE={9: 8, 10: 8, 11: 8}, seeds=lambda M, d: FAMILY[M, 8, d][1] if M == 25 else comb(M - 1, d))
with contextlib.redirect_stdout(io.StringIO()):
    exec(text, space)
space["LIKE"].update({(25, d): (25, 8) for d in (9, 10, 11)})


def yedoma(d, T=25, low=False, k=None, M=25):
    """kB sent and received, with unseen parts too, rounds after the message and core-seconds."""
    k = k or M - 2 * d
    space["COVERS"][k] = PK["family"](M, 8, k)[3]
    space["LIKE"][M, d] = max(n for n in (17, 21, 25) if n <= M - LESS * (M < 25)), 8      # the code for the most dealers that fit
    x, (a, y, *_, e3) = space["row"](M, d, T, k, approve=T == M), space["wave"](1)
    t, move = x["t"], low * (a * (26 * 957 + 15 * 557 + 512 * 23 + 6144) + y * (17 * 637 + 768 * 23))
    if low:      # runs are those of 17 parties on their own seeds
        p, old = space["after"](17, 17, 8, space["MAIN"], True), space["after"](T, M, d, space["MAIN"], True)
        x = dict(x, up=x["up"] + (p["up"] - old["up"] + move / k / 8 + e3 * 4416 * (min(M - 1 - d, 2 * d) - d) / M) / 1e3, down=x["down"] + move / 8e3, secs=x["secs"] + p["secs"] - old["secs"] + 4 * move * comb(16, 8) / CO.AES)
    hidden = d / M * (t["kept"] + 10 * t["prod_p"] + t["in_q"] + t["in_p"] + move) / 8e3 - 0.064 * x["ahead"] * a / 35
    return x["up"], x["down"], x["down"] - hidden, x["rounds"], x["secs"]


x = yedoma(8, k=9 - LESS)
coarse, fine = (re.search(r"^\(25, 8, 9\) ([\d.]+); (\d+) \|", (HERE / name).read_text(), re.M).groups() for name in ("exact_seeds_costs.out", "exact_slots_costs.out"))
check("Yedoma sends %.1f kB and receives %.0f on nine slots, the %s and %s of exact_seeds_costs.out; the finer count of exact_slots_costs.out has %s and %s" % (*x[:2], *coarse, *fine),
      (round(x[0]), round(x[1])) == tuple(map(int, coarse)))
x = yedoma(8, 17, M=21)
check("with 17 of 21 online it sends %.1f kB and receives %.0f, within 1%% of the 80 and 392 of the file on slots" % x[:2], abs(x[0] / 80 - 1) < 0.01 and abs(x[1] / 392 - 1) < 0.01)
x = yedoma(8, 21, M=21)
check("with all 21 online, Fetch packed and folds, it sends %.1f kB and receives %.0f, within 1%% of the 72 and 392 there" % x[:2], abs(x[0] / 72 - 1) < 0.01 and abs(x[1] / 392 - 1) < 0.01)

MT, ON = {"__file__": str(HERE / "moulin_tables_costs.py"), "__name__": "part"}, {}
text = (HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0]
for old, new in (("comb(M, f)", "ON['n0']"), ("comb(N, f)", "ON['n0']"), ("t16 if M > 3 * f", "t16 if M > 3 * ON['d']"), ('fx["stream"] * keys / comb(M - 1, f)', 'fx["stream"]'), ("(2 * f + 1) / M, comb(N - 1, f), [], T - f", "(2 * ON['d'] + 1) / M, ON['keys'], [], T - ON['e']"), ("(2 * f + 1) / M - show", "(2 * ON['d'] + 1) / M - show"),
                 ("+ 1280 * 23 + 256 * n) * keys / CO.AES", ") * keys / CO.AES + (1280 * 23 + 256 * n * (1 + ON['low'])) * ON['late'] / CO.AES"), ("* t16 + 2560e-9 + 512e-9)", "* t16) + ON['late'] * (2560e-9 + (1 + ON['low'] / 2) * 512e-9)"),
                 ("range(f + 1, min(M, f + 6) + 1)", "range(ON['d'] + 1, min(M, ON['d'] + 6) + 1)"), ("(M + 2 * f + 1) // 2, M})", "(M + 2 * f + 1) // 2, M, 2 * f + 3 if ON['d'] > f else M} - set(range(ON['d'] + 1)))"),
                 ("(33 * (f + 1) + 1)", "(33 * (ON['e'] + 1) + 1)"), ("kits * ((f + 1) * (table + 784) + (2 * f + 1) * G * (f + 1) * E), kits * (table + 784 + G * (f + 1) * E)", "kits * ((ON['e'] + 1) * (table + 784) + (2 * ON['e'] + 1) * G * (ON['e'] + 1) * E), 0"),
                 ("kits * keys * (385 * 10e-9 + 235 * (f + 1) * 1e-9 + 2 * (f + 1) * tk + 128 * 98 / CO.AES) + lists * keys * 3", "kits * ON['late'] * (385 * 10e-9 + 235 * (ON['e'] + 1) * 1e-9 + 2 * (ON['e'] + 1) * tk + 128 * 98 / CO.AES) + lists * ON['late'] * 3"),
                 ("steps * (f + 1) * EP", "steps * (ON['e'] + 1) * EP"), ("early = keys * tk * (bodies * (2 * T + f + 1) + lists * 3 * T + steps * (f + 1))", "early = ON['late'] * tk * (bodies * (2 * T + ON['e'] + 1) + lists * 3 * T + steps * (ON['e'] + 1))"),
                 ("fixed=max(base + online + (move - (M - T) * x) / T, base + x) / 1e3", "fixed=(base + split(online + more / T, ((a * 3680, T1), (a * 192 * r, T2)), M, f, T)) / 1e3"),
                 ("down=(a * (bits / 8 +", "down=(a * (bits / 8 - ON['hide'] * (ON['d'] / M * (1280 * (gates[0] - 4) + 1536 * (gates[1] - 5)) / 8 - 64 * 62 / size) +")):
    assert old in text, old
    text = text.replace(old, new)


def split(own, parts, M, f, T):
    """The busiest party's share of Commit, if each panel holds f + 1 signers or more and helpers fill it as far as this helps."""
    pool, least = sum(b * t for b, t in parts), sum(b * max(f + 1, t - M + T) for b, t in parts)
    return max(own + least / T, (pool + T * own) / M) if M > T else pool / M + own


MT.update(ON=ON, split=split)
exec(text, MT)
engine = MT["space"]["batch"]


def ring_check(M, f, slots, rows, n, products):
    """The check of that script at degree d, on fewer seeds, with blocks for one slot and one Open from d + 1 senders for each slot where it folds."""
    d, keys = ON["d"], ON["keys"]
    flat, l, part = M > 3 * d, 256 if M + slots > 32 else 260, keys / comb(M - 1, d)
    x, y, u, v = (engine(M, d, int(rows / k), 0, int(r / k), l=l, lr=l, flat=flat) for k in (1, 1 if flat else slots) for r in (0, products))
    out = {key: u[key] + (v[key] - u[key]) * n / 4 for key in ("sent", "down", "stream")} | dict(secs=x["secs"] + (y["secs"] - x["secs"]) * n / 4)
    el = (256 if LESS else l) / 8 * (1 + n)
    opens = (slots - 1) * el * (not flat)
    return dict(sent=out["sent"] + opens * (d + 1) / M, down=out["down"] + opens, stream=out["stream"] * part + 8 * (slots - 1) * (M if flat else 2 * M + 1) * keys * el, secs=out["secs"] - x["labels"] * (1 - part))


own_check, MT["ring_check"] = MT["ring_check"], ring_check


def tables(M, f, d, T, two, low=False, hide=False, k=None, at=None, profile=None, **o):
    """kB sent and received, rounds and core-seconds for Frazil. low: the second family, for a fixed signer set. profile: that of the key, for its first batch."""
    sets, keys = PLAIN.get((M, f, d)) or FAMILY.get((M, f, d), (comb(M, d), comb(M - 1, d)))
    ON.update(d=d, e=f if low else d, low=low, hide=hide, keys=keys, late=SECOND.get((M, f, d, T), comb(T - 1, f)) if low else keys, n0=comb(T, f) + 30 if low else sets)
    key = "fixed" if low else "any"
    res = MT["rows"](M, f, T, k or min(M - 2 * d, d + 1), two, **o)
    x = next(y for y in res if y["profile"] == profile) if o.get("first") else MT["pick"](res, at or (2.15 if two else 3.2), key)
    return dict(x, kB=x[key])


x = tables(25, 8, 8, 17, 0, k=9 - LESS)
check("Frazil sends %.1f kB, receives %.0f and works %.0f s on nine slots, the printed 22, 100 and 47" % (x["kB"], x["down"], x["secs"]), (round(x["kB"]), round(x["down"]), round(x["secs"])) == (22, 100, 47))
x = tables(21, 8, 8, 17, 0, k=5 - LESS)
check("among 21, where the check folds on five slots, it sends %.1f kB, the printed 33" % x["kB"], round(x["kB"]) == 33)
x, y = (fn(21, 8, 5, 1e5, 6, 2e4) for fn in (ring_check, own_check))
check("there the check sends %.0f B and receives %.0f, with the streams and work of that script's own" % (x["sent"], x["down"]), all(abs(x[key] / y[key] - 1) < 1e-9 for key in y))
if LESS:
    print(len(bad), "of 10 checks fail")
    sys.exit(len(bad) != 10)

print("\n2. Serac, 17 of 25 with 8 corrupt, two stages: sent (helper); received at rounds, core-seconds | received with unseen parts | at 5.8 and 12.5 rounds | fill MB sent, received, core-minutes")
for d in (8, 9, 10, 11, 12):
    e, low = Cover(25, 8, d, 17, low=d > 8), d > 8
    x = serac(e)
    y = pick(rows(e, False, first="fill", only=x["profile"], nonces=4 * e.slots if e.slots > 1 else 32), 99)
    z = pick(rows(e, False, first=True, only=x["profile"]), 99)
    print("   d %d, %d slots, %d + %d seeds, second kind:" % (d, e.slots, e.keys, e.low), say(x), "| %.0f |" % serac(Cover(25, 8, d, 17, low=low, hide=True))["down"],
          "%.0f, %.0f | %.1f, %.1f, %.1f | first signature %.0f" % (serac(e, at=6.2)["kB"], serac(e, at=13.5)["kB"], y["kB"] / 1e3, y["down"] / 1e3, y["secs"] / 60, z["kB"]))
    if low:
        print("      first kind, openers in runs:", say(serac(Cover(25, 8, d, 17, runs=True), True)), "| %.0f" % serac(Cover(25, 8, d, 17, runs=True, hide=True), True)["down"], "| all open:", say(serac(Cover(25, 8, d, 17), True)),
              "| %d sign:" % (2 * d + 1), say(serac(Cover(25, 8, d, 2 * d + 1))), "| %.0f" % serac(Cover(25, 8, d, 2 * d + 1, hide=True))["down"])
print("   a matrix for ten in place of good sets:", say(serac(Cover(25, 8, 10, 17, low=True, code=10))))
print("   fewer preparers on all their seeds:", "; ".join("%d: %s, with parts %.0f" % (M, say(serac(Cover(M, 8, 8, 17))), serac(Cover(M, 8, 8, 17, hide=True))["down"]) for M in (23, 22, 21, 20, 19, 17)))
print("   once for a signer set at d = 10, from 15 senders of 25: moving s2 and the correlation takes %.1f kB of places, and s1 with it for Frazil %.1f" % tuple((n * 23 + 128 * 49) * 15 / 25 / 8e3 for n in (1536, 1280)))

print("\n3. Yedoma, 8 corrupt among 25: sent; received; with unseen parts; rounds; core-seconds")
for name, o in (("all seeds, 25 online", dict(d=8)), ("all seeds, 17 online", dict(d=8, T=17)), ("d 9, 25 online", dict(d=9)), ("d 9, 19 online", dict(d=9, T=19)), ("d 9, 17 online, second family", dict(d=9, T=19, low=True)),
                ("d 10, 25 online", dict(d=10)), ("d 10, 21 online", dict(d=10, T=21)), ("d 10, 17 online, second family", dict(d=10, T=21, low=True)), ("d 11, 25 online", dict(d=11)),
                ("23 prepare on all their seeds, 17 online", dict(d=8, T=17, M=23)), ("21 prepare, 17 online", dict(d=8, T=17, M=21)), ("19 prepare, 17 online", dict(d=8, T=17, M=19))):
    print("   %s: %.0f; %.0f; %.0f; %.1f; %.2g" % (name, *yedoma(**o)))

print("\n4. The capped window at 17 of 25 and Nunatak on cores (d + 1 sign, in turns among 17 and fixed; three stages, batches of 32): sent; received; core-seconds")
for d in (8, 9, 10):
    x = RC.window(Window(25, 8, d, 17), 196)
    gone = d / 25 * x["A"] * 192 * (x["shows"] + 23 * 4.5) / 1e3
    e, out = Cover(25, 8, d, d + 1), []
    for among in (17, None):
        out.append("%.0f; %.0f; %.2g" % NU["best"](e, "binary", 3, among=among)[:3])
    print("   d %d: window %.0f; %.0f (%.0f with unseen parts); %.2g s, %.1f rounds | Nunatak" % (d, x["kB"], x["down"], x["down"] - gone, x["secs"], x["rounds"]), " | ".join(out))

print("\n5. Serac with a third corrupt in larger groups: seeds at a party, in the second family | sent; received, core-seconds")
for M, f, ds in ((28, 9, (9, 10, 11, 12)), (32, 10, (10, 12, 13, 14)), (34, 11, (13, 14, 15))):
    for d in ds:
        e = Cover(M, f, d, 2 * f + 1, low=d > f, hide=True)
        print("   %d of %d, d %d, %d slots: %d, %d |" % (2 * f + 1, M, d, e.slots, e.keys, e.low), say(serac(e, at=8.4)), "| first kind " + say(serac(Cover(M, f, d, 2 * f + 1, runs=True, hide=True), True)) if d > f else "", flush=True)
grown = []
for key in (x for x in FAMILY if x[0] > 25 and x[2] - x[1] > 1 and x[0] - 2 * x[2] < 8):
    plain, share = FAMILY[key], [a / b for a, b in zip(FAMILY[25, 8, 8 + key[2] - key[1]], PLAIN[25, 8, 8 + key[2] - key[1]])]
    FAMILY[key] = tuple(a * b for a, b in zip(plain, share))
    grown.append("%d, d %d: %.2f, %.0f kB, %.2g s" % (key[0], key[2], share[1], *map(serac(Cover(*key, 2 * key[1] + 1, low=True, hide=True), at=8.4).get, ("kB", "secs"))))
    FAMILY[key] = plain
print("   if good sets add the share of seeds that they add among 25 at the same d - f:", "; ".join(grown))

print("\n5b. Frazil: sent; received, with unseen parts; core-seconds, at 3.2 rounds | at 4 | at 2.15 | short circuits at 3.2 | a first batch of three | a full batch, MB")
for M, f, d, T, low, k in ((25, 8, 8, 17, 0, None), (25, 8, 9, 17, 1, None), (25, 8, 9, 19, 0, None), (25, 8, 10, 17, 1, None), (25, 8, 10, 21, 0, None), (25, 8, 11, 17, 1, None), (25, 8, 11, 23, 0, None), (25, 8, 12, 17, 1, None),
                           (23, 8, 8, 17, 0, None), (21, 8, 8, 17, 0, None), (19, 8, 8, 17, 0, None), (17, 8, 8, 17, 0, None), (28, 9, 11, 19, 1, None), (28, 9, 12, 19, 1, None), (32, 10, 13, 21, 1, None), (32, 10, 14, 21, 1, None), (34, 11, 14, 23, 1, None), (34, 11, 15, 23, 1, None)):
    cell = lambda two, **o: (lambda x, y: "%.0f; %.0f, %.0f; %.2g" % (x["kB"], x["down"], y["down"], x["secs"]))(tables(M, f, d, T, two, low, **o), tables(M, f, d, T, two, low, True, **o))
    x = tables(M, f, d, T, 0, low)
    z = tables(M, f, d, T, 0, low, profile=x["profile"], depth="shallow", first=3)
    print("   %d of %d, f %d, d %d%s:" % (T, M, f, d, ", second family" * low), cell(0), "|", cell(0, at=4), "|", cell(1), "|", cell(0, depth="shallow"), "| %.0f; %.0f, signs with %.2f | %.2f" % (z["kB"], z["down"], z["signs"], x["fill"]))
    print("      ", x["at"], "| in two rounds", tables(M, f, d, T, 1, low)["at"], flush=True)

print("\n6. Bounds on the number of seeds: any scheme with local products; Shamir sharing at the largest degree; all sets of f")
for M, f in ((25, 8), (34, 11), (50, 16), (100, 33), (25, 12)):
    print("   %d, %d: %.3g; %.3g; %.3g" % (M, f, ceil(comb(M, f) / comb(M - f - 1, f)), ceil(comb(M, f) / comb((M - 1) // 2, f)), comb(M, f)))
print("   majorities of majorities on five groups of five: %d sets of nine holders, %d at a party" % (comb(5, 3) ** 4, comb(5, 3) ** 4 * 9 // 25))
tail = lambda N, f, n: sum(comb(f, c) * comb(N - f, n - c) for c in range((n + 1) // 2, n + 1)) / comb(N, n)
print("\n7. Committees drawn at random: chance that half or more are corrupt, at 13, 19 and 25 members; the least size with no such chance above 2^-40 and 2^-64")
for N, f in ((50, 16), (100, 33), (100, 10)):
    print("   %d of %d corrupt:" % (f, N), ", ".join("%.2g" % tail(N, f, n) for n in (13, 19, 25)), ";", [next(n for n in range(3, N + 1, 2) if all(tail(N, f, m) < 2.0 ** -b for m in range(n, N + 1, 2))) for b in (40, 64)])

print("\n8. What did not pay, among 25 with 8 corrupt. Bits for a gate at one preparer, on points of five bits, where k slots carry messages and s = k or 7 slots carry a reply")
print("   d, k | public replies: sent; received, with unseen parts | one point for the replies: received at s = k, 7 | three bits in an element: sent, over public replies; received at s = k, 7")
point = lambda d, s: 5 / s * (25 - d - 1 + s) / 25      # a polynomial of degree d holds the replies of s slots and is zero at d + 1 - s preparers; the others get one point
for d in (9, 10):
    k = 25 - 2 * d
    print("   %d, %d | %.2f; 1, %.2f | %.2f, %.2f | %.2f, %.2f; %.3f, %.3f" % (d, k, 1 / k, 1 - d / 25, point(d, k), point(d, 7), 5 / 3 / k, 5 / 3, point(d, k) / 3, point(d, 7) / 3))


def carry(tensor, V, s, N, last=None):
    """An alternating tensor on the sets of holders, carried to the first s holders one holder at a time, modulo 101, with the number of products (the map of proofs/wedge-dealing.md)."""
    products = 0
    for n in sorted(range(s, N), key=lambda n: (n == last, -n)):
        for H in [H for H in tensor if n in H]:
            x, rest = tensor.pop(H), tuple(i for i in H if i != n)
            for i in set(range(s)) - set(rest):
                J = tuple(sorted(rest + (i,)))
                tensor[J], products = (tensor.get(J, 0) + (-1) ** (H.index(n) + J.index(i)) * V[i][n] * x) % 101, products + 1
    return tensor, products


def full(rows):
    for c in range(len(rows)):
        at = next((r for r in range(c, len(rows)) if rows[r][c]), None)
        if at is None:
            return False
        rows[c], rows[at] = rows[at], rows[c]
        rows[c + 1:] = [[(x - r[c] * pow(rows[c][c], -1, 101) * y) % 101 for x, y in zip(r, rows[c])] for r in rows[c + 1:]]
    return True


def wedge(N, f, d):
    """Products at one of the first N - f holders and at another one, whose own step comes last."""
    h, s = N - d, N - f
    steps = [comb(n - 3, h - 2) for n in range(s + 1, N + 1)]
    return (s - 1) * sum(steps), s * (sum(steps[1:]) + comb(s - 1, h - 1))


cauchy, ones = ([[pow(n - i, -e, 101) if n > 6 else 0 for n in range(9)] for i in range(7)] for e in (1, 0))
hides = lambda V: sum(full([[carry({H: 1}, V, 7, 9)[0].get(J, 0) for J in combinations(range(7), 5)] for H in combinations(sorted(set(range(9)) - set(C)), 5)]) for C in combinations(range(9), 2))
x = hides(cauchy), hides(ones), tuple(carry({H: 1 for H in combinations(range(9), 5) if j in H}, cauchy, 7, 9, j)[1] for j in (0, 8))
check("among nine with two corrupt, on all sets of four, the wedge of a Cauchy matrix has full rank on the hidden seeds of %d of 36 pairs; control, a matrix of ones: %d; products %s, as counted" % x, x[0] == 36 > x[1] and x[2] == wedge(9, 2, 4))
print("   all sets of d among 25: hidden seeds, which give as many values | seeds at a party | for one value: pieces drawn and weighed, products of the wedge | pieces on the covering | products over these")
for d in (9, 10):
    hidden, keys, one = comb(25 - 8, d - 8), comb(24, d), FAMILY[25, 8, d][1]
    low, high = (x / hidden for x in wedge(25, 8, d))
    print("   %d: %d | %d | %.0f, %.0f to %.0f | %d | %.1f to %.1f" % (d, hidden, keys, keys / hidden, low, high, one, low / one, high / one))
sys.exit(1 if bad else 0)
