"""Terms and margins of Rime with earned responses against quantum queries (section 7 of proofs/rime-earned-properties.md).

Run: python3 earned_quantum_terms.py   (about a minute)

Part 1 checks lengths and counts that the proof reads. Part 2 sums the terms in queries. Part 3 puts the stored prices of calc/margins into Theorem Q, by the programs there.
A database in a circuit pays the error of Theorem 1 of proofs/quantum-database.md and the rate C that the margins store for the row, which is tested against section 7 there.
As in that section, recorded calls are a list with a free look-up, the fixed work for honest calls is left out, and the lattice price is read with no cap on depth.
"""
import copy
import importlib
import os
import sys
from math import ceil, comb, log2, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "methods"))
mg = importlib.import_module("_margins")
circuit = importlib.import_module("_database_costs")
ok = []


def check(name, holds):
    ok.append(bool(holds))
    print("ok  " if holds else "FAIL", name)


# row: kind, format, T, N, h, K, candidates, m
ROWS = {1: (1, 65, 9, 9, 0, 9, 1024, 34), 2: (1, 65, 13, 13, 0, 68, 2048, 34), 3: (1, 65, 17, 17, 0, 556, 2048, 34), 4: (1, 65, 13, 13, 0, 186, 2048, 41), 5: (2, 65, 7, 10, 0, 9, 2048, 34),
        6: (2, 65, 11, 13, 0, 103, 2048, 41), 7: (1, 87, 13, 13, 0, 40, 1024, 41), 8: (1, 87, 17, 17, 0, 121, 1024, 41), 9: (1, 87, 17, 17, 0, 12, 1024, 41), 10: (1, 87, 17, 17, 0, 5, 512, 41),
        11: (1, 87, 25, 25, 0, 17, 1024, 34), 12: (2, 87, 13, 19, 0, 10, 4096, 34), 13: (3, 87, 13, 19, 3, 16, 4096, 34), 14: (3, 87, 17, 25, 5, 60, 4096, 41), 15: (3, 87, 17, 25, 5, 47, 4096, 41),
        16: (3, 87, 17, 25, 5, 250, 4096, 41)}

print("Part 1. Lengths and counts")
framed = lambda *parts: 64 + sum(8 + p for p in parts)
shown = lambda N: {framed(64, 2, 32), framed(64, 32*N), framed(64, 2, 48), framed(64, 2, 2, 0)}      # coin, rho, image, deal
check("no entry that key generation of kind 1 shows has 48, 64, 832 or 1,088 bytes, N <= 64; control: a head of 80 bytes meets 832",
      all(not shown(N) & {48, 64, 832, 1088} for N in range(2, 65)) and any(832 in {x + 16 for x in shown(N)} for N in range(2, 65)))
added = lambda secret, bits: 2*secret - 1 + 512 + 17 - bits      # pairs of strings, stems (name, place, label), bits of the added value
check("added values of 2,560 bits collide under 2^-1000 on seeds of 48 bytes (2^%d) and coins of 64 (2^%d); control: 2,048 bits" % (added(384, 2560), added(512, 2560)),
      max(added(384, 2560), added(512, 2560)) < -1000 < added(384, 2048))
worst, calls = -1e9, 0
for kind, fm, T, N, h, K, G, m in ROWS.values():
    g, k = N - T + 1, {65: 6, 87: 8}[fm]
    om = log2(2*G*g) + 64 + 4*((k - 1)*m - 256*k)
    worst = max(worst, log2(3) + (257 + om)/2)
    calls = max(calls, log2(g*(2.0**68*K*2**13 + 2.0**44*(2*G + 4*T))))
check("eps_rp lies under 2^%d for Q, n' <= 2^256 and Q_a <= 2^64" % (worst + 1), worst < -2400)
check("honest calls of sessions stay under 2^%.1f on each branch at Q_c = 2^68 (2^13 for a committed attempt), inside n = 2^104" % calls, calls < 100)
wide = {(g, h): comb(g - 2, h - 2) for g in (4, 7, 9) for h in range(2, 6) if h <= g}
check("hidden fields in the input of a root: at most %d (g = 9, h = 5), 7 at h = 3" % max(wide.values()), max(wide.values()) == 35 and wide[9, 3] == 7)


def terms(kind, T, N, h, lq, ld, runs=0, ln=104, lc=68, deal=False, pad=False, seed=384):
    """eps_once, the sum under the root, x_once and x_name of Theorem Q, with all advantages at zero, for 2^runs runs of each holder."""
    Q, D, n, R, Qc, g, k = 2.0**lq, 2.0**ld, 2.0**ln, 2.0**runs, 2.0**lc, N - T + 1, T - 1
    s, t = Q + n, lambda e: 2.0**-e
    B = lambda m, kap: (2*sqrt(D*Q*m) + sqrt(3*n*m))**2*t(kap/2)*t(kap/2)
    col = 4*(2*sqrt(2*D*Q) + sqrt(n))**2*t(256)*s*t(256)
    sr = 2*pi*sqrt(6*k*s*t(256))*(2*sqrt(k*D*Q) + k*n)*t(128)
    sd, salt = 2*g*Qc*t(seed), s*t(256)*t(256)
    name, x_name = B(g*Qc, 512) + g*Qc*Qc*t(385) + (3*n + s)*sd, 2*sqrt(D*Q*sd) + sqrt(s*sd) + sr
    if kind == 1:
        once, e, x = B(1, 256) + 2*B(R, 512) + R*R*t(255), 3.03*n*R*t(256), 2*sqrt(1.01*D*Q*R*t(256))
        name += 2*B(1, 256) + B(N, 512) + R*t(256) + N*N*t(511)
    elif kind == 2:
        once = B(2*R*g, 256) + B(R*g*g, 256) + 2*B(R, 256) + B(g, 512) + B(R*g, 512) + (R*N)**2*t(256)
        e, x, name, x_name = 3.03*n*R*t(256), 2*sqrt(1.01*D*Q*R*t(256)) + sr, name + salt, x_name + sqrt(salt)
    elif deal:
        once, e, x, R, name = 3*B(2, 512) + B(1, 256), 0, 0, 1, name + 2*B(1, 256) + B(1, 512) + N**3*t(256)
    else:
        once = B(g, 512) + 2*B(g*R, 512) + B(1, 256) + B(comb(g - 2, h - 2)*R, 256) + n*t(255) + N**3*R*R*t(256)
        hide = R*t(512) if pad else t(256)
        e, x, name, x_name = 3.03*n*hide, 2*sqrt(1.01*D*Q*hide) + sr, name + B(1, 256) + N**3*t(255) + t(200) + salt, x_name + sqrt(salt)
    return col + once, e + R*name, x, sqrt(R)*x_name


def total(*a, **k):
    once, e, x, y = terms(*a, **k)
    return once + (sqrt(e) + x + y)**2


def void(*a, ld, **k):
    lo, hi = ld, 260.0
    while hi - lo > .01:
        mid = (lo + hi)/2
        lo, hi = (mid, hi) if total(*a, mid, ld, **k) < 1 else (lo, mid)
    return lo


print("\nPart 2. log2 of the terms in queries at Q = 2^128, n = 2^104, Q_c = 2^68, all advantages at zero: sum over u = DQ 2^-256; sum at D = 2^40, 2^64; void from")
cases = [("fixed set, 17 of 17", (1, 17, 17, 0), {}), ("pieces, 13 of 19", (2, 13, 19, 0), {}), ("groups of 5, 17 of 25, a deal", (3, 17, 25, 5), dict(deal=True)),
         ("the same, runs", (3, 17, 25, 5), {}), ("the same, padded opening", (3, 17, 25, 5), dict(pad=True)), ("groups of 3, 17 of 25, runs", (3, 17, 25, 3), {})]
for name, a, k in cases:
    for runs in (0,) if k.get("deal") else (0, 20):
        v = [log2(total(*a, 128, d, runs=runs, **k)) for d in (40, 64)]
        print("   %s, 2^%d runs: %.0f u; %.1f, %.1f; 2^%.1f, 2^%.1f" % (name, runs, 2**(v[1] + 64), *v, *[int(10*void(*a, ld=d, runs=runs, **k))/10 for d in (40, 64)]))
a = (3, 17, 25, 5, 128, 64)
print("   in signing alone, squared, at 17 of 25 and D = 2^64: hiding of seeds %.1f, small range %.1f; the search among challenges %.1f and %.1f" % (
    2 + 192 + log2(2*9) + 68 - 384, log2(24*pi*pi*16) + 128 - 512 + 2*log2(2*sqrt(16*2.0**192) + 16*2.0**104), 2 + 192 - 225.35, 2 + 192 - 257.01))
check("at one run all sums lie 24 bits or more under the search among the challenges of ML-DSA-65; control: with seeds of 32 bytes in a session the bound is void",
      all(log2(total(*a, 128, 64, **k)) < -31.35 - 24 for _, a, k in cases) and total(3, 17, 25, 5, 128, 64, seed=256) > 1)
def priced(a, k):
    """Searches as calc/margins prices them: the keys of F under the root, identity keys and ML-KEM in eps_once. An identity key takes 4 for its seed and 2 for the challenges of ML-DSA-87."""
    (once, e, x, y), kind, g = terms(*a, 128, 64, **k), a[0], a[2] - a[1] + 1
    under, beside = 4*(2 if kind == 1 else g + comb(g, 2)), 0 if k.get("deal") else 6*g + 4*comb(g, 2)*(kind - 1)
    return (once + beside*2.0**-64 + (sqrt(e + under*2.0**-64) + x + y)**2)*2.0**64
print("   with the searches for 32-byte keys, and among challenges at identity keys, inside the advantages, over u:", ", ".join("%.0f" % priced(a, k) for _, a, k in cases))
bind = 2*log2(pi*sqrt(2*2.0**192) + 2*sqrt(2)*2.0**104) + 128 - 512
print("   a bare commitment adds 2^%.0f under the root of ST and 2^%.0f beside it, squared" % (bind, 6 + 256 + 4 - 512))

print("\nPart 3. Margins beside a stock ML-DSA-65 key at the depths 2^40; 2^64")
files = [os.path.join(mg.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = mg.load(files)
for f in ("65", "87"):
    instances["st-lattice-" + f] = dict(instances["stmsis-" + f], self_target=False)
base = next(x for x in designs if x["id"] == "rime-wider-st-database")
for f, bits in (("65", 225.35), ("87", 257.01)):
    d = copy.deepcopy(base)
    d.update(id="database-" + f)
    d["terms"][0]["instance"], d["hash"][0]["log2"] = "st-lattice-" + f, "2 + D + Qh - %.2f" % bits
    d["let"].update({x: "%s30 if D <= 30 else %s54" % (x, x) for x in ("cj", "ca", "cf")}, nb="log2(1 + 2**(Qh - 12))", dl="min(Qh, log2(2**D + 2**(12 + cj)*(ca + 1)/ca))")
    d["hash"] += [dict(log2="-999 if qa else " + x, short="error of the circuit", root=True) for x in (      # the first term, the next three for one level of f marks, and the last
        "2 + 2*dl + log2(max(ca, 2**(nb - cj))*2**-360 + 1.01*2**(nb - cj*(ca + 1) - cf))", "2 - 360 + 2*log2(2**Hn + sqrt(f + 1) + sqrt(2**Qh + 1))", "2 + bind")]
    designs.append(d)
SHAPE = {30: circuit.MORE, 54: circuit.ROWS[54]}      # j and places at the depths 2^40 and 2^64, for calls of depth 2^10


def lay(shape, held=designs[-2:]):
    for x in held:
        x["counts"].update({"%s%d" % (k, n): y for n, (j, a) in shape.items() for k, y in (("cj", j), ("ca", a), ("cf", circuit.lf(a + 1)))})


lay(SHAPE)
opened = lambda kind, fm: 64 + 8 + (64 + 64 + 2 if kind == 2 else 64 + 2) + 8*4 + 736*{65: 6, 87: 8}[fm] + 32      # bytes of the input of a bare commitment, with 104 to spare for a label and lengths
stored = {(x["setting"]["row"], x["setting"]["Cdb"]) for x in designs if x["id"] in ("rime-earned-any", "rime-earned-groups") and x["model"] == "QROM" and x["setting"].get("row") in ROWS}
RATE = dict(stored)
least = lambda row: [circuit.rate(layers, 8*opened(*ROWS[row][:2]), 512, shape) + 1.7 for layers, shape in SHAPE.items()]
check("each row with a bare commitment has one rate C, which covers the circuit at both depths (rows 5, 12, 14: %s); control: that of row 5 on the entries of row 12" % "; ".join("%.2f over %.2f, %.2f" % (RATE[r], *[ceil(100*x)/100 for x in least(r)]) for r in (5, 12, 14)),
      sorted(r for r, _ in stored) == [r for r in ROWS if ROWS[r][0] > 1] and all(RATE[r] >= max(least(r)) for r in RATE) and RATE[5] < max(least(12)))


def lifted(d, deal=0):
    """The stored entry of a row, with the terms of Theorem Q in place of those in classical queries."""
    kind, fm, T, N, h, K, G, m = ROWS[d["setting"]["row"]]
    d, ad = copy.deepcopy(d), "Ad*log2(binom(N, T - 1))"
    inp = opened(kind, fm)
    d.update(model="QROM", id="q-" + d["id"])
    unit, blocks = lambda w, a: 4*(w + 2*a)*a, (136 + inp)//136 + 1      # memory with quantum addresses, as in security/rime-wider-quantum.py
    mem = 2*unit(80*385, 180) + 2*unit(8*inp + 512, 187) + 2*unit(180 + 384 + 513, 90) + 2.0**22
    d["counts"].update(db=0, low=0, dealt=deal, cand=G, hh=h, rate=RATE.get(d["setting"]["row"], 0), kept=log2(1 + (mem + 2*(blocks - 1)*2.0**21)/2**22.7))
    run = {1: "G", 2: "Gk", 3: "Rg"}[kind]
    d["let"].update(g="N - T + 1", Hn="log2(g*(2**(Qc + 13)*att + 2**Qa*2*cand)) + " + run, s="log2(2**Qh + 2**Hn)", b="2*log2(2*2**((D + Qh)/2) + sqrt(3)*2**(Hn/2))",
                    sr="log2(24*9.8697*(T - 1)) + s + 2*log2(2*sqrt((T - 1)*2**(D + Qh)) + (T - 1)*2**Hn) - 512", up="kept if db == 2 else log2(1 + 2**(rate + D - 22.7))",
                    m256={1: "log2(1 + 2*2**G)", 2: "Gk + log2(2*g + g*g + 2)", 3: "log2(3) if dealt else log2(1 + 2**G*(1 + binom(g - 2, hh - 2)))"}[kind],
                    opens={1: "G + 0.02 - 256", 2: "Gk + 0.02 - 256", 3: "-999 if dealt else 0.02 - 256"}[kind])
    core = [t for t in d["terms"] if t["role"] == "core"]
    st = copy.deepcopy(core[1])
    core[1]["loss"]["off"], st["loss"]["off"] = "-999 if db else 0", "0 if db else -999"
    st.update({"instance": "design:database-%d" % fm, "with": {"f": "T - 1", "Hn": "Hn", "up": "up", "low": "low", "qa": "1 if db == 2 else 0"}})
    one = lambda inst, x: dict(instance=inst, role="machinery", loss={"count": x, "sets": ad})
    gone = "-999 if dealt else " if kind == 3 else ""
    d["terms"] = core + [st, one("mldsa-87", gone + "log2(g)"), one("key-256", run + " + log2(%s)" % ("2" if kind == 1 else "g + binom(g, 2)"))]
    d["terms"] += [one("mlkem-1024", gone + run + " + log2(binom(g, 2)*%d)" % (kind - 1))] if kind > 1 else []
    item = lambda x, short, root=False: dict(log2=x, short=short, root=root, under={"sets": ad})
    d["hash"] = [item("2 + 2*log2(2*sqrt(2*2**(D + Qh)) + 2**(Hn/2)) + s - 512", "collisions"), item("b + m256 - 256", "32-byte keys"), item("b + %s + log2(g) + Qc + 1 - 512" % run, "tokens"),
                 item("2 + D + Qh + opens", "32-byte keys", True), item("2 + D + Qh + %s + log2(2*g) + Qc - 384" % run, "seeds", True), item("s + %s + log2(2*g) + Qc - 384" % run, "seeds", True), item("sr", "collisions", True),
                 item("sr + " + run, "collisions", True), item("s - 512 + " + run, "salt", True)]
    return d


pr = {k: mg.Pricer(instances, designs, m) for k, m in mg.models().items()}
def margin(d, model, **over):
    level, _, binds, _ = pr[model].level(d, over)
    return level - mg.yardstick(pr[model], False), binds
two = lambda d, **over: "; ".join("%+.1f" % margin(d, x, **over)[0] for x in ("q40", "q64"))
pick = lambda ident, model, T: next(x for x in designs if x["id"] == ident and x["model"] == model and x["setting"]["T"] == T)
check("control, printed margins: Rime %s; the ramp %s, and %s with a database in a circuit" % (two(pick("rime", "QROM", 3)), two(pick("rime-majority", "QROM", 17)), two(pick("rime-majority", "QROM", 17), db=1)),
      (two(pick("rime", "QROM", 3)), two(pick("rime-majority", "QROM", 17)), two(pick("rime-majority", "QROM", 17), db=1)) == ("-0.6; -0.6", "-0.7; -2.8", "-30.6; -52.5"))
rows = sorted((x for x in designs if x["id"].startswith("rime-earned") and x["model"] == "ROM" and x["setting"].get("row") in ROWS), key=lambda x: x["setting"]["row"])
print("row: classical, in gates | approval win (what binds) | released win | 2^16 runs | a guess of the set | a bare commitment in a circuit, approval and released | a deal")
got = {}
for d in rows:
    r, q = d["setting"]["row"], lifted(d)
    kind = ROWS[r][0]
    got[r] = [margin(q, x)[0] for x in ("q40", "q64")]
    print("%2d: %+.1f | %s (%s; %s) | %s | %s | %s | %s | %s" % (r, margin(d, "gates")[0], two(q), margin(q, "q40")[1], margin(q, "q64")[1], two(q, Rl=1), two(q, G=16), two(q, Ad=1),
          two(q, db=1) + " and " + two(q, db=1, Rl=1) if kind > 1 else "-", two(lifted(d, 1)) if kind == 3 else "-"))
print("a bare commitment: released win at 2^13 and 2^16 runs in a circuit | memory with quantum addresses, approval and released | the same with ST of ML-DSA-65 lower by 5.74 bits")
for d in (x for x in rows if x["setting"]["row"] in (5, 6, 12, 13, 14, 16)):
    r, q = d["setting"]["row"], lifted(d)
    print("%2d: %s and %s | %s and %s | %s" % (r, two(q, db=1, Rl=1, G=13), two(q, db=1, Rl=1, G=16), two(q, db=2), two(q, db=2, Rl=1), two(q, db=2, low=5.74) + " and " + two(q, db=2, low=5.74, Rl=1) if r < 7 else "-"))
ends = max(pr[x].level(lifted(d), dict(db=1, Rl=i))[3] for d in rows if d["setting"]["row"] in RATE for x in ("q40", "q64") for i in (0, 1))
check("with the circuit each bound reaches 1 by the work 2^%.1f, inside the 2^190 queries that the circuit serves; control: 2^180 queries" % ends, 180 + 21 < ends < 190 + 21)
last = lifted(next(x for x in rows if x["setting"]["row"] == 16))
lay(SHAPE | {30: circuit.ROWS[30]})
fewer = [margin(last, "q40", db=1, Rl=x) for x in (0, 1)]
lay(SHAPE)
check("control seen to fail: with %d places for %d the error of the circuit binds on row 16 at the depth 2^40 (%+.1f and %+.1f)" % (circuit.ROWS[30][1], SHAPE[30][1], fewer[0][0], fewer[1][0]),
      all(b == "hash: error of the circuit" and x < margin(last, "q40", db=1, Rl=i)[0] - 5 for i, (x, b) in enumerate(fewer)))
seven = copy.deepcopy(next(x for x in rows if x["setting"]["row"] == 7))
seven["terms"] = [t for t in seven["terms"] if t["instance"] != "mlkem-1024"]
print("row 7, classical, with no term for ML-KEM: %+.1f; online errors of rows 2, 5, 12, 14: %s" % (margin(seven, "gates")[0], ", ".join("%.1f" % pr["q64"].online(lifted(d)) for d in rows if d["setting"]["row"] in (2, 5, 12, 14))))
check("the classical column meets the margins as printed at rows 2, 10 and 14", [round(margin(d, "gates")[0], 1) for d in rows if d["setting"]["row"] in (2, 10, 14)] == [0.2, 16.4, 16.4])
print("%d of %d checks hold" % (sum(ok), len(ok)))
