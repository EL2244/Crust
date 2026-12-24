"""The price of Frazil on the engine with replies as points, on the counts of moulin_tables_costs.py, coverings_costs.py and names_tables_costs.py.

price(N, f, d, M, engine) gives kB up (busiest), kB down, kB that a party sends if the M preparers coordinate in turns ("both"), and core-seconds, for a later signature.
N holders have the seeds, on a family of sets of d, and M of them prepare. engine: "bits" (as printed), "parts" (unseen parts) or "lanes".
"""
from functools import lru_cache
from math import ceil, comb, log2
from pathlib import Path

import _cores as CO

HERE = Path(__file__).resolve().parent
text = (HERE / "coverings_costs.py").read_text()
plain = next(line for line in text.split("\n") if line.startswith("PLAIN = "))
text = plain + "\n" + text[text.index("MT, ON = "):text.index("x = tables(25, 8, 8, 17, 0, k=9 - LESS)")]
mark = "MT.update(ON=ON, split=split)"
text = text.replace(mark, '''old = "out.append(dict(any="
assert old in text
text = text.replace(old, "out.append(dict(a=a, bodies=bodies, kits=kits, lists=lists, steps=steps, T1=T1, T2=T2, test=test, n=n, bits=bits, gates=gates, show=show, apart=fx is apart, one=one, two_rings=apart, chk=cn if fx is apart else fx, any=")
for old, new in (("N + slots > 32", "ON['wide']"), ("one if first else", "one if first or ON['cold'] else"), ("kits, rounds = bodies + ahead * K * lists,", "kits, rounds = (ON['listed'] / ((1 - (1 - test) ** ON['listed']) * fit) if ON['listed'] else bodies + ahead * K * lists),"), ("256 * 2816 / 256 + kits / a * 40)", "2816 * (not ON['layer']) + kits / a * 40)"), ("2816 * 7)", "2816 * (7 - ON['layer']))"), ("sum(n - a - i > 16 for i", "sum(n - a * (not ON['layer']) - i > 16 for i")):
    assert text.count(old) == 1, old
    text = text.replace(old, new)
''' + mark).replace("256 if M + slots > 32", "256 if ON['wide']")
S = dict(LESS=0, HERE=HERE, CO=CO, comb=comb, FAMILY={})
exec(text, S)
MT, ON, SE = S["MT"], S["ON"], S["MT"]["space"]
SETS = dict(S["PLAIN"])                                  # (holders, f, d): sets, most seeds at a party
LABEL, TAG, SUMS, PARTS = SE["LABEL"], 16, 64, MT["PARTS"]
LANES = {5: 3, 6: 3, 8: 4}                               # bits that multiply in a point of w bits
T16, T32 = {5: 0.38e-9, 6: 0.5e-9, 8: 0.73e-9}, {5: 1.04e-9, 6: 1.28e-9, 8: 1.75e-9}      # units for a piece times a point (ring_piece_times.py sets measured times beside them)
FIRST = (4, 7)                                           # the first product of the chain and the products of two index bits
LESS = [0]                                               # slots that a control takes away
RING = lambda n: 1e-6 * n / 4                            # a product in GR(2^n, 256)


def family(N, f, d):
    return SETS.get((N, f, d)) or ((comb(N, d), comb(N - 1, d)) if d == f else None)


def layouts(N, d, M, gates, n, less=0):
    """Bits up and down at one preparer for a nonce, for each field and layout. less: gates that a row lacks at each place of the first part."""
    for w, lam in LANES.items():
        sigma = min(d + 1, 2 ** w - N) - LESS[0]
        if sigma < 1:
            continue
        k = min(M - 2 * d, sigma)
        values, hear = (2 * d + 1) / M, (M - d - 1 + sigma) / M / sigma      # a value from a panel; an element of a reply, for each slot
        send = lambda u: min(w / u / k, values)
        for many, u in ((w - 1, 2), (w, 1)):                     # values in a wire a, and outputs in an element
            up = down = 0
            for part, ((places, m), g) in enumerate(zip(PARTS, gates)):
                g -= less * (part == 0)
                squares = MT["lifts"](n - part, m)
                fill = lambda c: ceil(places / c) * c
                first = FIRST[part] * (gates == MT["GATES"]["deep"][0])      # products of two fresh bits go up with no lanes
                up += fill(lam) * (g - first) * send(lam) + places * (squares + first) * min(1 / k, values) + places * (n - part) * send(u)
                down += fill(lam) * (g - m) * hear * w / lam + fill(many) * squares * hear * w / many + fill(w) * n * hear
            yield dict(slices=down, w=w, sigma=sigma, k=k, many=many, u=u, up=up * (1.01 if k > 1 else 1) + 256 * n * values, down=down + 256 * n, hear=hear, elements=send(lam) < values)


def lanes(x, N, f, d, M, keys, few, force=None):
    """A row with its nonces on lanes, in the layout that moves least on the whole row. few: only d + 1 preparers read the rounds of the coordinator's proof."""
    fit = [y for y in layouts(N, d, M, x["gates"], x["n"], int(x["bits"] < MT["nonce_bits"](x["n"], x["gates"]))) if not force or all(y[c] == v for c, v in force.items())]
    return min((laid(x, N, d, M, keys, few, L) for L in fit), key=lambda y: y["any"] + y["down"])


def laid(x, N, d, M, keys, few, L):
    """The row in the layout L."""
    n, size, a, flat = x["n"], x["size"], x.get("made", x["a"]), M > 3 * d
    w, e = L["w"], 32 * n * (260 if L["w"] == 5 else 258 if L["w"] == 6 else 256) / 256
    count = {}
    for part, (places, m) in enumerate(PARTS):
        for i in list(range(m)) + [0]:
            count[n - part - i] = count.get(n - part - i, 0) + places * size
    nu, lifts = ceil(log2(max(count.values()))), sum(count.values()) / size
    proof = 3 * nu * e * ((d + 1) / M if few else 1) + 64 * nu * few + sum(2 * e * m / n for m in count)
    up, down = 0, 64 * (M - 1) + (d + 1) * (e / n + e) + proof               # notes, the test of form, the proof
    if not flat:                                                             # Open on traces, w times as long
        ex = e * (n if x["apart"] or "made" not in x else 22) / n             # the ring of the rows for x; the robust form has the run for u too
        wide, run = w * L["sigma"] * (e / n + ex), (w * L["sigma"] - L["k"]) * e * ("made" in x)      # run: the Open of the run for u goes unpacked from all, in place of k elements
        more = (L["sigma"] - L["k"]) * ex                                    # entries in the plain ring, on the further slots
        up, down = up + wide * min(1 / L["k"], (d + 1) / M) + more * (d + 1) / M + run, down + wide + more + run
        if not x["apart"] and "made" not in x:                               # the rows for u need the ring of u
            up, down = up + x["two_rings"]["sent"] - x["one"]["sent"], down + x["two_rings"]["down"] - x["one"]["down"]
    old_up = x["bits"] * x["show"] * (1.01 if x["show"] < (2 * d + 1) / M else 1)
    was = 8 if ON["wide"] else 5
    big = lambda low: sum(c * sum(n - p * low - i > 16 for i in list(range(m)) + [0]) for p, (c, m) in enumerate(PARTS))
    piece = lambda v, low: big(low) * T32[v] + (lifts - big(low)) * (T16[v] if flat else T32[v])      # with names and public replies, x2 is lifted modulo 2^n
    secs = keys * (piece(w, 1) - piece(was, "made" not in x) + 2816 * (T32[w] + n / CO.AES)) + lifts * 60e-9 + RING(n) * (0.2 if flat else 2.5) * lifts * w / L["many"]
    if "made" in x:                                                          # words for e_u from a panel, one point for w values
        dims = lambda P, s: P - s - d * (P - 1) / (N - 1)
        k0 = min(M - 2 * d, d + 1)
        secs += keys * 256 * max(dims(2 * d + 1, 1) - dims(M, k0) / k0, 0) * (n / CO.AES + T32[w])
    more = (L["sigma"] - min(M - 2 * d, d + 1)) * keys * 8 * (e / n + e) * (1 if "made" in x else M) / CO.AES + 2 * (not flat) * w * L["sigma"] * keys * 8 * (e / n + e) * (1 if "made" in x else M) / CO.AES
    return dict(x, any=x["any"] + (a * (L["up"] - old_up) / 8 + a / size * up) / 1e3, down=x["down"] + (a * (L["down"] - x["bits"]) / 8 + a / size * down) / 1e3,
                secs=x["secs"] + a * secs + a / size * (max(more, 0) + 2 ** (nu / 2 + 2) * RING(n)), lead=a * lifts * 3 * RING(n), layout=L, nu=nu, extra=(up, down), proof=proof,
                fill=x["fill"] + (size * (L["up"] - old_up) / 8 + up) / 1e6)


def names(x, N, d, M, keys, slots, rho=1):
    """The layer of names_tables_costs.py, at degree d on this many seeds."""
    size, n, dims = x["size"], x["n"], lambda P, s: P - s - d * (P - 1) / (N - 1)
    show, flat = 1 / slots if slots > 1 else 1, M > 3 * d
    unit = (256 if ON["wide"] else 260) / 8                                  # bytes for each bit of an element of a check ring
    E = ceil(unit)
    made = x["a"] * size / (size - rho)
    batches = made / size
    up, down, secs = (batches - x["a"] / size) * x["chk"]["sent"], (batches - x["a"] / size) * x["chk"]["down"], 0
    for ring, times, old in [(n if x["apart"] else 22, batches, x["a"] / size)] + [(22, x["kits"] / 256, x["kits"] / 256)] * x["apart"]:
        e = unit * (1 + ring)
        up += times * (128 + 96 + e + 96 - (M - 1) * (32 + e))
        down += times * (128 + M * (64 + 32 + e + 64 + 32) + 32 - (32 + e))
        secs += keys * (times * (8 * ((32 + e) * dims(M, 1) + e * slots * (1 if flat else 2)) / CO.AES + 2 * LABEL) - old * 8 * M * e * slots * (1 if flat else 2) / CO.AES)
    e, levels = unit * n, [] if flat else SE["blocks"](2816)
    fold = SE["values"](levels) + slots if levels else 0
    up += batches * (64 + 96 + e * (1 + fold))
    down += batches * (64 + M * (32 + e) + e * fold + 8)
    secs += batches * keys * (8 * (size * 32 * n * show * dims(M, slots) + e * (1 + fold) * dims(M, 1) + e * (fold + 2 * slots)) / CO.AES + (4 + len(levels)) * LABEL)
    secs += batches * (2.5 if levels else 0.2) * 2816 * slots * 16e-6 + made * 2816 * SE["FLAT"] * RING(n)
    extra, T1, T2, w = made - x["a"], x["T1"], x["T2"], 8 if ON["wide"] else 5
    top, pair = max(T1, T2), (N - 1 - d) / (N - 1)
    a_sent = top / M * (E * top + 32 + 3680) + (T1 * 1280 * n + T2 * 1536 * (n - 1)) / 8 / M + 2 * SUMS * w * n / 8 + 32 + E
    a_secs = keys * (comb(top, 2) * pair * (N - 2 - d) / (N - 2) + top) * E * 8 / CO.AES * 2 + 2816 * SUMS * 20e-9
    up += extra * (x["bits"] * show * (1.01 if slots > 1 else 1) / 8 + a_sent) + x["a"] * 32 * top / M
    down += extra * (x["bits"] / 8 + 32)
    secs += extra / x["a"] * x["secs"] * 0.9 + extra * a_secs + made * keys * 8 * E * (1 + (top - 1) * pair) / CO.AES + batches * keys * 2 * LABEL
    late = TAG * (x["steps"] + 2 * x["bodies"]) + (x["lists"] - 1) * (d + 1) * 32
    return dict(x, any=x["any"] + (up + late) / 1e3, down=x["down"] + (down + (x["lists"] - 1) * 64) / 1e3, after=x["after"] + late / 1e3, secs=x["secs"] + secs,
                fill=x["fill"] * (size - rho) / size + up / batches / 1e6, made=made)


@lru_cache(None)
def rows(N, f, d, M, two, robust, hide, size, depth, seeds, listed=0, cold=False):
    """listed: positions of a list that each spend a kit, whichever opens. cold: no other batch shares a check on kits."""
    sets, keys = seeds or family(N, f, d)
    k = min(M - 2 * d, d + 1)
    ON.update(listed=listed, cold=cold, d=d, e=d, low=False, layer=robust, hide=hide, keys=keys, late=keys, n0=sets, wide=N + (d + 1 if robust and d == f and N == 3 * f + 1 else k) > 32)
    res = MT["rows"](M, d if robust else f, 2 * d + 1, k, two, size=size, depth=depth, N=N)
    return [names(x, N, d, M, keys, k) for x in res] if robust else res, keys, ON["wide"]


def price(N, f, d, M, engine="lanes", robust=True, two=False, at=None, size=36, depth="deep", lazy=False, few=False, seeds=None, force=None, cold=False, profile=None):
    """lazy: the commitment goes to the 2d + 1 signers only. seeds: (sets, seeds at a party) of another family. Robust rows read d for f in panels and variances. profile: that of the key, if it is fixed."""
    res, keys, ON["wide"] = rows(N, f, d, M, int(two), robust, engine == "parts", size, depth, seeds, 0, cold)
    res = [x for x in res if profile in (None, x["profile"])]
    T = 2 * d + 1
    res = [lanes(x, N, f, d, M, keys, few, force) if engine == "lanes" else x for x in res]
    res = [dict(x, down=x["down"] - lazy * x["a"] * 2.688 * (M - T) / M) for x in res]
    res = [dict(x, both=(x["any"] - x["after"] * (M - T) / M + x["down"]) * (M - 1) / M, up=x["any"]) for x in res]
    key = "any" if engine == "bits" else "both"
    for r in (0, 0.03, 0.1):
        x = MT["pick"]([dict(y, after=y["any"]) if key == "both" else y for y in res], (at or (2.15 if two else 3.2)) + r, key)
        if x:
            up = x["after"] if key == "both" else x["any"]
            both = x["both"] if key == "both" else (up - x["after"] * (M - T) / M + x["down"]) * (M - 1) / M
            return dict(x, up=up, both=both, keys=keys)
