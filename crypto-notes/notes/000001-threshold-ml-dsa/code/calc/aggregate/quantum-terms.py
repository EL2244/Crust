#!/usr/bin/env python3
"""python3 code/calc/aggregate/quantum-terms.py

Sizes, depths and levels for the quantum reductions of proofs/aggregate-quantum.md.
All sizes and chances are base-2 logarithms. Prices are those of security/margins.md."""
import sys
from functools import lru_cache
from importlib import import_module
from math import ceil, log2, pi, sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "methods"))
db = import_module("_database_costs")          # the counts of proofs/quantum-database.md

NONE, bad = -1e9, 0
G_Q, DEEP, G_C = 21, 10, 18                    # a call in the prices of problems: gates and depth in superposition; classical gates
G_P, D_P = 20, 12                              # lower bounds for one pass of SHA-512: gates and ticks
ROW = {40: 30, 64: 54}                         # the row of the circuit's Table 1 for each cap on depth
MLWE65, STMSIS65, CHALLENGES = 191.8, 199.1, 225.35
LINES = {1: {40: 117, 64: 93}, 3: {40: 181, 64: 157}}
LONGEST, TREE, WIDE = 15618, (4688, 512), (2**24, 512)
INNER = {"half": (15, 19, 8), "lean": (15, 17.02, log2(63)), "gate": (0, 0, 0)}   # classical gates, quantum gates, depth
PRICES = dict(INNER, margins=(17, 20, 9))
up = lambda x: ceil(log2(x))


def check(name, ok):
    global bad
    bad += not ok
    print(("ok   " if ok else "FAIL ") + name)


def add(*xs):
    top = max(xs)
    return top if top < NONE / 2 else top + log2(sum(2.0 ** (x - top) for x in xs))


roots = lambda *xs: 2 * add(*[x / 2 for x in xs])


def best(t):                                   # Lemma 9 of the main proof: each pair (a, b) gives a bound
    top = max(t)
    a1, a0, a3, lam, y = [2.0 ** (x - top) for x in t]

    def psi(u, v):
        a, b = 2.0 ** u, 2.0 ** v
        f = 1 + a + b
        return (f + b) * a1 + a * a0 + f * a3 + sqrt(f * (1 + b) * lam * lam / a + f * f * y * y / b)
    u, v, step = 0.0, -4.0, 4.0
    now = psi(u, v)
    while step > 0.1:
        near = min((psi(u + i * step, v + j * step), i, j) for i, j in ((1, 0), (-1, 0), (0, 1), (0, -1)))
        if near[0] < now * (1 - 1e-9) and abs(u) < 60 and abs(v) < 60:
            now, u, v = near[0], u + near[1] * step, v + near[2] * step
        else:
            step /= 2
    return 2 * (top + log2(now))


def outer(Q, d, Qc, f):
    e2 = -f["digest"]
    l1 = add(1 + e2, -512)
    l2, nu = add(l1, 1 + e2), log2(f["places"] + f["rounds"] + 1)
    amp = lambda k: add((1 + d + Q + add(roots(k, add(Q, Qc) - 512), l2 + add(Q - 1, Qc))) / 2, Q + add(l2 / 2, log2(pi) + e2 / 2))
    y = add((Qc + add(Qc + l1, nu + Q + e2)) / 2, (e2 + Qc + Q) / 2, e2 / 2 + Qc - 0.5)
    return best([amp(-f["kappa"]), amp(NONE), (e2 + Qc + Q) / 2, (Qc - f["kappa"]) / 2, y])


def inner_ideal(Q, d, Qc):
    nb, rounds = 41243424, 911
    l2, r0 = log2(160 * nb + 3) - 448, (log2(nb) - 448) / 2
    amp = lambda k: add((1 + d + Q + add(roots(k, log2(rounds) + add(Q, Qc) - 507), l2 + add(Q - 1, Qc))) / 2, Q + add(l2 / 2, log2(pi) + r0))
    return best([amp(-218), amp(NONE), r0 + (Qc + Q) / 2, (Qc - 218) / 2, (log2(161 * (2 * (nb + rounds + 1) + 4)) + Qc + add(Q, Qc - 1) - 448) / 2])


def search(G, D, bits, gates=G_Q, deep=DEEP):  # the form of Lemma 7 of the main proof
    q = G - gates
    return roots(G - G_C, 2 + q + min(q, D - deep)) - bits


lattice = lambda G: add(G - MLWE65, G - STMSIS65)
generic = lambda G, D: add(search(G, D, CHALLENGES), search(G, D, 256))
forge = lambda G, D: min(0, add(lattice(G), generic(G, D)))
prf = lambda G, D, blocks, key=512: min(0, add(search(G, D, 512, G_P, D_P) + add(blocks, 0), search(G, D, key, G_P, D_P)))


def inner(W, G, D, price, salts=None):         # advice at known attacks, a text of 2^10 bits a gate; drawn salts unless given
    c, q, deep = PRICES[price]
    Q, Qc, m = G - q, G - c, add(W + 10, 30)
    d = min(Q, D - deep)
    return min(0, roots(inner_ideal(Q, d, Qc), m + (min(54, W - G_C) if salts is None else salts) - 443, 13 + m + roots(Qc, 2 + d + Q) - 507))


# ---- Lemma 2: a layer of reads of a classical table ----
def table(entries, a=74, v=512):
    p, b = up(entries), a + 2
    pair, step = 102 * b + 19 * (b + v), 62 * up(b) + 58 + 2 * up(b + v)
    t1 = (p + 2) * pair + 130 * (v + 2) + 2 * a
    return dict(entry=log2(t1), slot=log2(2 * t1 + p * (p + 3) / 2 * pair + 212 * a + 8 * v), deep=log2((p + 1) * (p + 2) * step + 240 * (p + 2) + 1000), size=log2(entries))


# ---- Lemma 3: one block of the planted matrix hash ----
def planted(blocks, draws, kept, bits, errors, rows, turns, sums):
    s, w = up(draws - kept + 2), bits + 13
    gates = (draws * 102 * bits + 2 * draws * 48 * 14 + s * draws * 40 * (bits + s + 1) + blocks * (17 * 540 + 400)
             + turns * rows * (19 * (bits + 1) + 1) + sums * (4096 + 100) * 40 * w + sums * 12 * 40 * w + 12 * 2 * 256 * 36 + 12 * sums * 17 * bits + 2**13)
    deep = 62 * up(bits) + 40 + 28 * 34 * 14 + 60 * s + 400 + 60 * turns + 22 * 40 + 6 * 34 * w + 1000
    return dict(calls=log2(2 * (blocks + errors) + 2 * gates / 2**G_P), gates=log2(2 * gates), deep=log2(2 * deep), blocks=blocks)   # depth beside two passes


MAT = {"flat ring": planted(685, 8211, 8192, 41, 6, 4096, 13, 12), "ring": planted(807, 8600, 8192, 46, 2, 4096, 13, 12),
       "module": planted(906, 9656, 9216, 46, 2, 8192, 9, 48)}
form = lambda kappa, digest, rounds, places, check, mat, lwe, hops, lists: dict(locals())   # lists: calls of 2^54 registrations
FORMS = {
    "flat": form(142, 256, 378, 167772157, 11.1, None, None, 0, NONE),
    "two layers": form(142, 256, 241, 167772157, 10.8, "module", 289.4, 2, 55),
    "two layers, ring": form(142, 256, 2**10, 2**30, 13, "ring", 289.4, 1, 55),
    "flat, digest, small": form(142, 256, 378, 167772157, 11.1, "flat ring", 367.8, 1, NONE),
    "registered, small": form(142, 256, 2**10, 2**30, 25, "flat ring", 367.8, 1, 78.01),
    "flat, digest, large; half": form(203, 384, 2**10, 2**30, 13, "flat ring", 367.8, 1, NONE),
    "registered, large": form(203, 384, 2**10, 2**30, 25, "flat ring", 367.8, 1, 78.01),
    "near category 3": form(206, 384, 2**10, 2**30, 13, "ring", 289.4, 1, 55)}

SHOWN = list(FORMS)[3:]


@lru_cache(maxsize=None)
def extraction(W, cap, name, twice=0):         # both caps on calls in full
    f, Q = FORMS[name], W - G_P
    return min(0, outer(Q, max(0, min(Q, cap - D_P + twice)), add(W - G_C, f["check"]), f))


error = lambda m, n: add(m - 193, 2 * n - 357)
calls_of = lambda W: (add(W - G_P, W - G_C, 0), W - G_C)  # M and n for the attacker's own calls


def record(W, cap, f, entry, steps=None, extra=NONE, twice=0):
    """Gates, sub-layers, their depth and the depth of recorded calls. steps: log of the cap on steps of classical calls.
    extra: further honest calls, whose own passes over a bucket are fixed work and left out. twice = 1 doubles layers and steps."""
    q, n = W - G_P, add(W - G_C, f["check"])
    m, row = add(q, n, extra, 0), ROW[cap]
    k, places = db.costs(row, *entry, m), db.ROWS[row][1]
    subs = min(q, add(min(q, cap - D_P + twice), k["d0"]))
    gates = add(k["c"] + add(m, 12) + subs, k["slot"] + q, k["call"] + n, k["end"] + add(m, 12))
    chain = add(n, extra) if steps is None else min(add(n, extra), add(steps + twice, f["check"], k["d0"]) + log2(places))
    return gates, subs, k["deep"], chain + k["calldeep"]


def reads(W, cap, f, twice=0):                 # Lemma 2: gates and depth for all layers
    t, d = table(2**64 * MAT[f["mat"]]["blocks"]), min(W - G_P, cap - D_P + twice)
    return add(t["entry"] + t["size"] + d, t["slot"] + W - G_P), d + t["deep"]


def tester(W, cap, f, entry=WIDE):             # Lemma 5, with the calls of registrations among the entries
    return add(W + 16, record(W, cap, f, entry, extra=f["lists"])[0], reads(W, cap, f)[0], 26 + W - G_P)


def shown(W, cap, name, machine, U=10, price="half", grow=0, served=True):
    """Theorem 6. The inner player near category 3 has the free record. grow: log of a factor on the forger's gates and depth."""
    f, D, q = FORMS[name], min(W, cap), W - G_P
    m, d, (tg, td) = MAT[f["mat"]], min(q, cap - D_P), reads(W, cap, f)
    G, DB = {"memory": (W + grow, D + grow), "planted": (add(W, W + m["calls"]), add(D + log2(3), d + m["deep"])), "table": (add(W, tg), add(D, td))}[machine]
    T = (G, DB, G - G_C)                       # the tester makes the forger's moves
    terms = dict(ext=extraction(W, cap, name), uf=U + forge(G, DB), prf=U + prf(*T), lwe=U + log2(f["hops"]) + tester(W, cap, f) - f["lwe"],
                 sim=U + 11.01 + error(*calls_of(W)))
    if name == "near category 3":
        terms["inner"] = U + (inner(W, W, D, price) if served else inner(W, add(W, tg), add(D, td), price))
    return total(terms), dict(terms, short=U + prf(*T, 256))


def hidden(W, cap, name, steps, U=10, price="half", hashed=False, table_by="challenger", honest=NONE, twice=0):
    """steps = 'free': Theorem 8 under its premises. Else Theorem 9, with the log of the cap on steps, or None."""
    f, q, free = FORMS[name], W - G_P, steps == "free"
    D = min(W, cap) if not twice else min(W, add(cap, steps) + 2)
    m, d, two = MAT.get(f["mat"]), min(q, cap - D_P + twice), name != "flat"
    g, subs, deep, calls = record(W, cap, f, TREE, None if free else steps, honest, twice)
    blocks = 8200 if two else LONGEST          # blocks of the longest call, for which the attacker pays one pass
    longest, ticks = log2(blocks), min(W, cap) + twice             # ticks: those of all layers together
    G0 = add(W, g, W + 1 + longest)
    GB = add(G0, W + m["calls"]) if m else G0
    DB = add(D, subs + deep, ticks + log2(2 * (blocks + 1)), calls, d + m["deep"] if m else NONE)
    tg, td = reads(W, cap, f, twice) if m else (NONE, NONE)
    GT, DT, blocks = add(GB, tg), add(DB, td), W - G_C + longest + 1
    terms = dict(ext=extraction(W, cap, name, twice), sim=U + (11.01 if free else 13) + error(*calls_of(W)))
    if not free:
        terms["prf"] = U + two + prf(GT, DT, blocks)
        if hashed:                             # the second tester also records the salt hash, with no cap on its steps
            g2, subs2, deep2, calls2 = record(W, cap, f, WIDE)
            terms["prf"] = add(terms["prf"], U + prf(add(GT, g2), add(DT, subs2 + deep2, calls2), blocks))
    if name == "near category 3":
        terms["uf"] = U + forge(W, D)          # the forger of Theorem 6, with read memory
    elif free:
        terms["uf"] = U + min(0, add(lattice(add(W, g, W + m["calls"] if m else NONE)), generic(*((add(W, W + m["calls"]), add(D + log2(3), d + m["deep"])) if m else (W, D)))))
    else:
        terms["uf"] = U + forge(GB, DB)
    if two:
        GZ, DZ = (W, D) if free else (G0, DB)
        GZ, DZ = {"challenger": (GZ, DZ), "circuit": (add(GZ, tg), add(DZ, td)), "key": (GB, DB)}[table_by]
        terms["lwe"] = U + log2(f["hops"]) + tester(W, cap, f) - f["lwe"]
        terms["inner"] = U + inner(W, GZ, DZ, price, roots(W - G_C, 2 + d + q) if hashed else None)
    return total(terms), dict(terms, size=(GB - W, DB))


total = lambda t: add(t["ext"], *[x + log2(1.005) for k, x in t.items() if k != "ext"])


def level(f, hi=300):
    """The least value of work over bound, and the work at which the bound reaches 1."""
    low, w = 1e9, float(G_P)
    while w < hi and f(w) < 0:
        low, w = min(low, w - f(w)), w + 1
    if w >= hi:
        return low, hi
    a, b = w - 1, w
    while b - a > 0.02:
        a, b = ((a + b) / 2, b) if f((a + b) / 2) < 0 else (a, (a + b) / 2)
    return min(low, a), a


both = lambda f, i=0: "; ".join("%.1f" % level(lambda w: f(w, c))[i] for c in (40, 64))

print("Controls: the conventions of the tables of margins give their figures")
old = lambda W, c, f: outer(W - 21, min(W - 21, c - 10), add(W - 21, log2(1692)), f)
print("  extraction at 142, 203 and 206 bits, all calls at 2^21:", *[both(lambda w, c: old(w, c, FORMS[n])) + "," for n in ("two layers", "flat, digest, large; half", "near category 3")])
check("one key: 191.8, 189.9", [round(level(lambda w: forge(w, min(w, c)))[0], 1) for c in (40, 64)] == [191.8, 189.9])

print("\nParts (Lemmas 2 and 3, Table 2)")
for n, m in MAT.items():
    t = table(2**64 * m["blocks"])
    print("  %-9s planted read: %.2f passes (arithmetic %.2f gates), depth %.2f beside two passes; table: %.2f gates a layer, %.2f a slot, depth %.2f"
          % (n, m["calls"], m["gates"], m["deep"], t["entry"] + t["size"], t["slot"], t["deep"]))
for cap, W in ((40, 130), (64, 108)):
    for e in (TREE, WIDE):
        k = db.costs(ROW[cap], *e, calls_of(W)[0])
        print("  record, cap %d, points of %d bits: %.2f an entry and sub-layer, %.2f a slot, %.2f a call, depths %.2f and %.2f, added sub-layers %.2f, places %d"
              % (cap, e[0], k["c"], k["slot"], k["call"], k["deep"], k["calldeep"], k["d0"], db.ROWS[ROW[cap]][1]))
print("  rate with the record as a list, 4,688 + 512 bits: %.2f, %.2f" % tuple(db.rate(ROW[c], *TREE) for c in (40, 64)))
load = max(log2(1.01) - 12 - j * (a + 1) - db.lf(a + 1) + add(56, 12 + j + log2((a + 1) / a)) for r, (j, a) in db.ROWS.items() if r in ROW.values())
check("at 2^56 steps a part overfills the places with chance 2^%.1f M, under 2^-202 M" % load, load < -202)
check("the first term of the error is under 2^-195 M in the rows for 2^30 and 2^54 layers", max(db.error(r) for r in ROW.values()) < -195)
print("  one pass of SHA-512 in Table 6 of ePrint 2024/513: %.1f gates, depth %.1f" % (log2(1864872 + 226533 + 1346011), log2(17303)))
sums = 80 * 6 + 64 * 3 + 8                     # ripple adders that keep their carries: 63 Toffoli and 313 CNOT gates each
toffoli = 63 * sums + 80 * (62 + 64 + 64)      # and the constant, the choice and the majority of each round
lean = log2(15 * toffoli + 313 * sums + 80 * (2 * 192 + 192 + 320 + 63 + 126 + 64) + 64 * 371 + 24 * 64)
check("a pass with ripple adders has %d Toffoli gates and at most 2^%.2f gates in all, over the lower bound" % (toffoli, lean), G_P < lean < G_Q)

print("\nShown digests, 1,024 keys, at depth 2^40; 2^64. Plain circuits take the better reduction at each size")
plain = lambda w, c, n: min((shown(w, c, n, m) for m in ("planted", "table")), key=lambda r: r[0])
LARGE, NEAR = SHOWN[2], SHOWN[4]
for n in SHOWN:
    print("  %-26s read memory %s   plain, level %s   plain, reaches 1 at %s" % (n, both(lambda w, c: shown(w, c, n, "memory")[0]),
          both(lambda w, c: plain(w, c, n)[0]), both(lambda w, c: plain(w, c, n)[0], 1)))
print("  near category 3 at the prices", ", ".join(PRICES) + ":", "   ".join(both(lambda w, c: shown(w, c, NEAR, "memory", price=p)[0]) for p in PRICES))
print("  the same if the player reads the streams by Lemma 2:", both(lambda w, c: shown(w, c, NEAR, "memory", served=False)[0]))
for n in SHOWN[2:]:
    print("  terms alone, %s:" % n, *["%s %s," % (p, both(lambda w, c: plain(w, c, n)[1][p])) for p in ("lwe", "prf", "short", "sim")])
print("  growth of the distinguisher at 2^181 and 2^157 gates: %.1f, %.1f" % tuple(tester(LINES[3][c], c, FORMS[NEAR]) - LINES[3][c] for c in (40, 64)))
print("  half form, with SHAKE256 recorded on texts of 2^33 bits: lwe", both(lambda w, c: 10 + tester(w, c, FORMS[LARGE], (2**33, 8192)) - 367.8),
      "; 2^69 honest calls add 2^%.0f" % (21.01 + error(69, 69)))
print("  large forms, a forger of twice the gates and depth:", both(lambda w, c: shown(w, c, LARGE, "memory", grow=1)[0]),
      "; two passes over the longest input for each call:", both(lambda w, c: shown(w, c, LARGE, "memory", grow=log2(2 * LONGEST))[0]))
bare = lambda t: add(*[x for k, x in t.items() if k in ("ext", "uf", "inner")])
check("the added terms and factors move no level by 0.05 bit", all(
    level(lambda w: bare(shown(w, c, n, "memory")[1]))[0] - level(lambda w: shown(w, c, n, "memory")[0])[0] < 0.05 for n in SHOWN for c in (40, 64)))
print("  calls of the check and of 2^54 registrations add to the error of the record, at 1,024 keys: 2^%.0f on held keys, 2^%.0f for two layers, 2^%.0f on registered flat keys"
      % (23 + error(13, 13), 23 + error(55, 55), 21.01 + error(78.01, 78.01)))

print("\nNo digest or a hidden one, at depth 2^40; 2^64, and at the prices", ", ".join(INNER))
READ = (("free record", lambda c: "free"), ("steps under the cap", lambda c: c - DEEP), ("2^54 steps", lambda c: 54), ("no cap on steps", lambda c: None))
row = lambda n, s, U=10, **k: "   ".join(both(lambda w, c: hidden(w, c, n, s(c), U, p, **k)[0]) for p in (INNER if n != "flat" else ["half"]))
BIG = log2(16128)
for n, U in (("flat", 10), ("flat", BIG), ("two layers", 10), ("two layers", BIG), ("two layers, ring", 10), (NEAR, 10)):
    for text, s in READ:
        print("  %-16s %6d keys, %-19s %s" % (n, round(2**U), text, row(n, s, U)))
print("  two layers at the margins' price of an inner call, 2^54 steps, 1,024 and 16,128 keys:", *[both(lambda w, c: hidden(w, c, "two layers", 54, U, "margins")[0]) + "," for U in (10, BIG)])
print("  the same with no cap on steps, 1,024 keys:", both(lambda w, c: hidden(w, c, "two layers", None, 10, "margins")[0]))
for U in (10, BIG):
    print("  processes on clocks of their own, %d keys, 2^54 steps: flat %s   two layers %s" % (round(2**U), row("flat", READ[2][1], U, twice=1), row("two layers", READ[2][1], U, twice=1)))
for text, s in READ[0], READ[2]:
    print("  two layers, the player reads the streams by Lemma 2, %s: %s" % (text, both(lambda w, c: hidden(w, c, "two layers", s(c), table_by="circuit")[0])))
check("a table from a shown key moves no level of two layers by 0.05 bit", all(abs(level(lambda w: hidden(w, c, "two layers", s(c), table_by="key")[0])[0]
      - level(lambda w: hidden(w, c, "two layers", s(c))[0])[0]) < 0.05 for c in (40, 64) for _, s in READ[1:]))
for n in ("flat", "two layers"):
    print("  growth in gates, and depth, at 2^117 and 2^93 gates and 2^54 steps, %s:" % n, *["%.1f, %.1f;" % hidden(LINES[1][c], c, n, 54)[1]["size"] for c in (40, 64)])
for U in (10, BIG):
    for text, s in READ:
        print("  terms alone, two layers, %d keys, %s:" % (round(2**U), text), *["%s %s," % (p, both(lambda w, c: hidden(w, c, "two layers", s(c), U)[1][p]))
                                                                              for p in (("uf", "lwe") if s(40) == "free" else ("uf", "lwe", "prf"))])
print("  prf alone, flat, 16,128 keys, 2^54 steps:", both(lambda w, c: hidden(w, c, "flat", 54, BIG)[1]["prf"]))
print("  hashed salts, two layers, 2^54 steps:", both(lambda w, c: hidden(w, c, "two layers", 54, hashed=True)[0]), " prf alone", both(lambda w, c: hidden(w, c, "two layers", 54, hashed=True)[1]["prf"]))
print("  one key, no cap on steps: the forger's own term reaches 1 at", both(lambda w, c: hidden(w, c, "flat", None, 0)[1]["uf"], 1))
print("  a flat form with no digest at category 3 would have its lattice term at", both(lambda w, c: 10 + lattice(add(w, record(w, c, FORMS["flat"], TREE)[0]))))

print("\nHonest provers counted apart, 2^54 steps, 1,024 keys")
for n, keys in (("flat", ("uf",)), ("two layers", ("uf", "inner"))):
    for c in (40, 64):
        w = c - D_P + G_P + 1                  # slots for all layers and all added sub-layers
        part = lambda h, x: add(*[hidden(x, c, n, 54, honest=h)[1][k] for k in keys])
        most = max(h / 2 for h in range(80, 180) if all(part(h / 2, x) <= add(-50, x - LINES[1][c]) for x in range(G_P, LINES[1][c])))
        print("  %s, depth 2^%d: 2^77 calls on first trees give %s at 2^%d gates, where AES-128 has 2^%d; they stay under this line plus 2^-50 up to 2^%.1f calls"
              % (n, c, ", ".join("%s 2^%.0f" % (k, hidden(w, c, n, 54, honest=77)[1][k]) for k in keys), w, w - LINES[1][c], most))
over = lambda n, U, s: [level(lambda w: hidden(w, c, n, s(c), U)[0])[0] >= LINES[1][c] for c in (40, 64)]
check("flat stays over AES-128 at both caps on steps", all(all(over("flat", 10, s)) for _, s in READ[1:3]))
check("so do two layers at the first price and 1,024 keys", all(all(over("two layers", 10, s)) for _, s in READ[1:3]))
check("control: with no cap on steps both fall under it", not any(over("flat", 10, READ[3][1]) + over("two layers", 10, READ[3][1])))
sys.exit(1 if bad else 0)
