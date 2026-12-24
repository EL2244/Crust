"""Figures beside the bounds of strong, tracked and unaided Moulin.

Run: python3 moulin_strong.py
It serves proofs/moulin-strong.md, resets-moulin-tracked.md, moulin-unaided.md, resets-moulin-unaided.md and adaptive-moulin-unaided.md.
Counts and constants are those of the pages and of the outputs that a line names. Prices are the stored ones of ../margins, so each
figure in gates is an estimate. Logarithms are to base 2.
"""
import importlib
import os
import re
import sys
from math import comb, exp, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
e = importlib.import_module("_entries")  # the shared module of the folder margins

ok = True


def chk(name, x, lo, hi):
    """The page's figure is met if lo <= x <= hi."""
    global ok
    ok &= lo <= x <= hi
    print("%s %s: %.2f in [%g, %g]" % ("pass" if lo <= x <= hi else "FAIL", name, x, lo, hi))


def seen(name, x, lo, hi):
    """A control, which must miss the figure."""
    global ok
    ok &= not lo <= x <= hi
    print("%s control, %s: %.2f outside [%g, %g]" % ("MISSED" if lo <= x <= hi else "seen", name, x, lo, hi))


def read(name, pattern):
    return float(re.search(pattern, open(os.path.join(HERE, "..", name)).read().replace("\u2212", "-"))[1])


gates = e.pricers["gates"]
stock = e.mg.yardstick(gates, False)
kem, key = gates.price("mlkem-1024"), gates.price("key-256")
floor = -65.6  # the term for one key in Theorem 1 of moulin-unaided.md
chk("stored level of a stock key in gates, tables.out", stock, 203.75, 203.85)
chk("floor of one key, proof_bounds.out", read("moulin/proof_bounds.out", r"alpha 2\^14.*floor of one key 2\^(\S+)"), -65.7, floor)

print("moulin-strong.md, Proposition 5 (constants of ../security/strong-moulin.py)")
Qs, Qh, Qc, a = 2.0**60, 2.0**180, 2.0**22 + 1, 2**14


def strong(factor, core=2.0**-128):
    pi3 = (1 + 2.0**-178) * (core + 2.0**-254) * factor + Qh * Qh * 2.0**-513 + Qs * Qs * 2.0**-377
    inner = 2.0**-200 + exp(Qs * 2**-87.4) * (1.0022 * pi3 ** (511 / 512) + 2.0**-139)
    return log2(exp(Qc * (a - 1) * 2**-43.5 + Qc * 2**-88.5) * inner ** (1 - 1 / a))


chk("with 1/(1 - 0.607), as in strong-moulin.out", strong(1 / (1 - 0.607)), -126.4, -126.3)
chk("with Q_s + 1, a core advantage of 2^-128 becomes", strong(Qs + 1), -67.9, -67.8)
seen("the factor doubled", strong(2 * (Qs + 1)), -67.9, -67.8)

print("moulin-strong.md, section 7: the terms of the keys at the solvers' own calls (keyLoss in lean/MoulinMajority/Strong/Reduction.lean)")
column = {"core": 4, "quantum core": 5, "gates": 7}
rows = {l.split("|")[1].strip(): l.split("|") for l in open(os.path.join(HERE, "..", "margins/tables.out")) if l.startswith("| ML-DSA-65, ")}


def keys(work, model, count=23):
    """The sum over 2^count keys at 2^work calls of each solver, by the linear rule."""
    work += 18 if model == "gates" else 0
    y, z = (2.0 ** min(0, work - float(rows["ML-DSA-65, " + p][column[model]])) for p in ("MLWE", "MSIS"))
    return count + log2(1.07 * (2.55 * y) ** (511 / 512) + 1.03 * z ** (4095 / 4096) + 2.0**-133)


def ends(f):
    return next(w / 10 for w in range(500, 2600) if f(w / 10) >= 0)


own = lambda w, moves: log2(2**w * (2**moves + 2) + 3 * (2**64 + 1))
each_move = log2((1024 + 33 * (34 + 4 * (4130 + 3 * (2**64 + 1)))) * (2**90 + 2))  # the last step charged at each move
chk("a step of the solvers over ideal channels, under 2^20", log2(1024 + 33 * (34 + 4 * 4130)), 19, 20)
chk("own calls at 2^90 moves, ideal channels", own(20, 90), 110, 110.01)
chk("the same on bytes", own(50, 90), 140, 140.01)
for model, ideal, one, many, void1, c, void in (("gates", -50, -43, -20, 160, 1, 159), ("core", -43, -36, -13, 153, 1, 152), ("quantum core", -27, -20, 3, 137, 2, 135)):
    chk("%s, 2^23 keys at the own calls, ideal channels" % model, keys(own(20, 90), model), ideal - 0.5, ideal + 0.5)
    chk("%s, one key at the own calls, bytes" % model, keys(own(50, 90), model, 0), one - 0.5, one + 0.5)
    chk("%s, 2^23 keys there" % model, keys(own(50, 90), model), many - 0.5, many + 0.5)
    chk("%s, bits lower at 2^72 messages" % model, keys(own(50, 90), model) - keys(own(50, 72), model), 17.9, 18.1)
    chk("%s, calls that void the sum, at one call for each" % model, ends(lambda w: keys(w, model)), void1 - 0.5, void1 + 0.5)
    chk("%s, the same on bytes, at %d" % (model, 2**c), ends(lambda w: keys(w + c, model)), void - 0.5, void + 0.5)
    seen("%s, the last step charged at each move leaves a bound" % model, keys(each_move, model), -200, 0)
chk("quantum core, messages at which the own calls on bytes void the sum", ends(lambda m: keys(50 + m, "quantum core")), 86.5, 87.5)
chk("quantum core, 2^128 tests on pairs", 23 + log2(1.03) + (128 - float(rows["ML-DSA-65, MSIS"][5])) * 4095 / 4096, -9.5, -8.5)
chk("quantum core, 2^23 keys at the own calls on bytes, 2^72 messages", keys(own(50, 72), "quantum core"), -15.5, -14.5)
for model, void in (("gates", 139), ("quantum core", 100)):  # the points of all keys together number at most the attempts
    price = float(rows["ML-DSA-65, MLWE"][column[model]])
    chk("%s, calls whose scans of 2^63 points void the key-only term" % model, ends(lambda w: log2(1.07 * (2.55 * 2.0 ** (w + 63 - price)) ** (511 / 512))), void - 0.5, void + 0.5)
search = lambda count, c: ends(lambda w: count + log2(1.07 * (2.55 * 2.0 ** min(0, w + c - 225)) ** (511 / 512)))
chk("search among challenges, calls times layers that void the sum", search(23, 0), 200, 201)
chk("the same at four calls in four layers", search(23, 4), 196, 197)
chk("calls in full depth, 2^23 keys", search(23, 0) / 2, 100, 100.5)
chk("the same for one key", search(0, 0) / 2, 111.5, 112.5)
seen("the search alone as the price of 2^140 calls, one key in gates", log2(1.07 * (2.55 * 2.0 ** (140 - 225)) ** (511 / 512)), -43.5, -42.5)

print("moulin-strong.md, the figure 2.6 (Y + 2^-148)^0.9978 + 2^-71 of unaided Moulin, with Y priced")
ball = log2(comb(256, 49)) + 49
power = lambda y: log2(2.6) + 0.9978 * log2(2.0**y + 2.0**-148)
reach = lambda rate, level: next(x / 100 for x in range(10000, 28000) if power(x / 100 + rate - ball) >= level)
chk("calls times layers at which the search alone takes the power to 1, at 4DQ over the challenges", reach(2, 0), 221.9, 222.1)
chk("the same for Grover's search with four calls in four layers a round", reach(-2, 0), 225.9, 226.1)
chk("calls times layers at which the search alone takes it past 2^-71, at 4DQ", reach(2, -71), 150.5, 151)
own = lambda calls, moves: log2(2.0**calls + 6606 * 2.0**moves + 128)  # the calls of a solver, MoulinUnaided.Quantum.calls
lattices = lambda m, c, n: log2(sum(2.0 ** (n + c - e.pricers[m].price(x)) for x in ("mlwe-65", "stmsis-65", "msis-65")))
chk("calls of a solver at 2^140 calls and 2^128 moves", own(140, 128), 141.35, 141.45)
for model, call, at in (("gates", 18, -40), ("core", 0, -33), ("q40", 21, -26)):
    chk("%s, the power on MLWE, SelfTargetMSIS and MSIS there" % model, power(lattices(model, call, own(140, 128))), at - 0.5, at + 0.5)
chk("gates, calls of a solver at which it passes 2^-71", next(n / 10 for n in range(900, 1400) if power(lattices("gates", 18, n / 10)) >= -71), 110.5, 111)
seen("the power at 2^140 calls in as many layers, against a chance below 1", power(min(0, 280 - 2 - ball)), -148, 0)
seen("the power at 2^128 moves and no call, against the 2^-71", power(lattices("gates", 18, own(0, 128))), -148, -71)

print("resets-moulin-tracked.md, Theorems 2 and 3")
chk("reserve of ML-KEM-1024 in gates", kem - stock, 58, 59)
starts = lambda c: (58 - log2(c)) / 2  # c s^2 = 2^58
chk("starts per party at 128 parties, N_p s keys at (N_p - 1) N_p s places", starts(128 * 127 * 128), 18, 18.6)
chk("Nunatak, two keys and two ciphertexts a start, two honest parties", starts(4 * 4), 26.4, 27)
chk("the same, three honest parties", starts(6 * 6), 26.4, 27)
chk("failures, 2^58 2^-174.8", 58 - 174.8, -116.85, -116.75)
chk("Q_p at which 32 Q Q_p 2^-256 uses up the reserve of a 256-bit key", key - stock - 5, 64.5, 65.5)
chk("32 Q Q_p 2^-256 at Q = Q_p = 2^64", 5 + 64 + 64 - 256, -123, -123)

print("moulin-unaided.md, sections 7 and 9")
draws = read("moulin/engine_figures.out", r"one write of trapdoors (\S+) against")
chk("draws of one write, engine_figures.out", draws, 0, 25.9)
finite = (2 + exp(2.0 ** (64 - 75.78))) * (Qc + 1) * 2 ** (25.9 - 400)  # the change in B stands under the factor of Theorem 1
chk("three changes of sampler in Q_c + 1 writes", log2(finite), -351, -350)
chk("with the terms of Lemma 4", log2(Qc * Qh * 2.0**-512 + (Qc + 1) * 2.0**-294 + finite), -272.1, -271)
term = 38 + 2 - 256  # Q_ct 4 D Q_h 2^-256
chk("the term for ML-KEM at Q = 2^128, D = 2^30 (Table 2 of the quantum proof)", term + 128 + 30, -58, -58)
chk("queries at which it passes the floor, D = Q_h", (floor - term) / 2, 74.5, 75.5)
chk("depth at which it reaches 1, Q_h = 2^180", -term - 180, 36, 36)

print("moulin-unaided.md, section 10: the figure of active_numbers with every term priced, for G keys")
engines = ("moulin-escrow-mlwe-6", "moulin-escrow-mlwe-38", "moulin-engine-rlwe")
bits = {m: (e.mg.yardstick(e.pricers[m], False), e.pricers[m].price("mlkem-1024"), min(map(e.pricers[m].price, engines))) for m in ("core", "gates")}


def figure(calls, model, G=1, core=True):
    """The power on the core, the KEM's term, the engine's terms and the whole figure, at 2^calls hash calls."""
    work = calls + (18 if model == "gates" else 0)
    y, kem1, lwe = (min(1.0, 2.0 ** (work - b)) for b in bits[model])
    power = G * 1.03 * y**0.9978 if core else 0
    kems = 2.0**38 * kem1
    engine = 1.0003 * 2.0**93 * lwe
    rest = 3 * 2.0 ** (38 + calls - 256) + 2.0 ** (2 * calls - 512) + 2.0**-68 + G * 2.0**-71
    return power, kems, engine, power + kems + engine + rest


def void(model, G=1, core=True):
    """The count of calls, to a hundredth of a bit, at which the figure reaches 1."""
    return next(c / 100 for c in range(12800, 25600) if figure(c / 100, model, G, core)[3] >= 1)


for model, power, engine, ends, many, low, kems, beside in (("core", -1.0, -52.3, 181.0, 158.9, -52.8, -34.45, -34.1),
                                                             ("gates", -5.7, -54.2, 185.7, 163.7, -57.6, -26.3, -26.3)):
    x = figure(180, model)
    chk("%s, the power at 2^180 calls" % model, log2(x[0]), power - 0.05, power + 0.05)
    chk("%s, the whole figure there" % model, log2(x[3]), power - 0.05, power + 0.05)
    chk("%s, the engine's 2^93 terms there" % model, log2(x[2]), engine - 0.05, engine + 0.05)
    chk("%s, calls at which the figure reaches 1" % model, void(model), ends - 0.05, ends + 0.05)
    chk("%s, the same for 2^22 tries" % model, void(model, 2**22), many - 0.05, many + 0.05)
    chk("%s, the whole figure at 2^128 calls" % model, log2(figure(128, model)[3]), low - 0.05, low + 0.05)
    chk("%s, the KEM's term at 2^180 calls, with the search on seeds" % model, log2(x[1]), kems - 0.05, kems + 0.05)
    chk("%s, the terms beside the power there" % model, log2(x[3] - x[0]), beside - 0.05, beside + 0.05)
    seen("%s, the figure at 2^180 calls without the power" % model, log2(figure(180, model, core=False)[3]), power - 0.05, power + 0.05)
    seen("%s, calls at which it reaches 1 without the power" % model, void(model, core=False), 128, 190)
chk("gates, the terms beside the power at 2^186 calls (Refused.Level.beside, prices rounded down)", log2(figure(186, "gates", core=False)[3]), -20.5, -20)
chk("gates, the power there", log2(figure(186, "gates")[0]), 0, 0.05)

print("moulin-unaided.md, section 10: the figures with late approval, the terms under one key and the quantum bounds over the board")
late = lambda k, calls, model: log2(k) + 0.9978 * min(0, calls + (18 if model == "gates" else 0) - bits[model][0])
for k in (2.6, 2.61):
    chk("gates, %s Y^0.9978 at 2^180 calls" % k, late(k, 180, "gates"), -4.45, -4.35)
    chk("core, %s Y^0.9978 at 2^180 calls" % k, late(k, 180, "core"), 0.01, 0.45)
    chk("core, calls at which it reaches 1", next(c / 100 for c in range(12800, 19000) if late(k, c / 100, "core") >= 0), 179.55, 179.65)
seen("core, the late figure at 2^180 calls, against a chance below 1", late(2.6, 180, "core"), -199, 0)
chk("1,280 terms a step at 2^72 steps and 2^-76 a key", log2(1280) + 72 - 76, 6.25, 6.35)


def collide(q, d, h, M):
    """The term collide of Gains.quantum in Quantum.added."""
    H, n = h + 462 * M, 64 * (96 * M + 2)
    return 2 * log2(2 * (2.0 * (d + H)) ** 0.5 * (q + H) ** 0.5 + n) + log2(q + H + n) - 512


chk("the cubic term at 2^169 classical calls and 2^72 moves", collide(0, 0, 2**169, 2**72), -2.05, -1.95)
chk("at 2^170 classical calls", collide(0, 0, 2**170, 2**72), 0.95, 1.05)
chk("at 2^157 moves", collide(0, 0, 0, 2**157), -2.65, -2.5)
chk("at 2^152 moves on lists", collide(0, 0, 2**152, 64 * 2**152), 0.35, 0.5)
chk("over 2^22 keys at 2^149 moves", 22 + collide(0, 0, 39 * 2**149, 2**150), -1.65, -1.5)
chk("at 2^170 quantum calls in 2^64 layers", collide(2**170, 2**64, 0, 0), -105.05, -104.95)
chk("over 2^22 keys at 2^162 classical calls", 22 + collide(0, 0, 2**162, 0), -1.05, -0.95)
seen("the cubic term at 2^180 classical calls, against the 2^-71 of the classical bound", collide(0, 0, 2**180, 2**72), -512, -71)
chk("calls times layers at which Grover's search among the challenges, with four calls in four layers a round, puts 1.02 Y^0.9978 at 1",
    log2(comb(256, 49)) + 49 + 2 - log2(1.02) / 0.9978, 226.5, 227.5)

print("resets-moulin-unaided.md, size of the terms")
five = log2(5)
chk("Q_p (Q_ct + 1) 2^-248", 72 + log2(2**38 + 1) - 248, -138.05, -137.95)
chk("Q_h Q_p 2^-512", 180 + 72 - 512, -260, -260)
chk("price of a 256-bit key in gates", key, 273.95, 274.05)
prf = key - 72 - five
chk("what 5 PRF* leaves", prf, 199.65, 199.75)
for name, price, loss in (("KEM", kem, 38), ("MLWE_6", gates.price("moulin-escrow-mlwe-6"), 34), ("MLWE_38", gates.price("moulin-escrow-mlwe-38"), 94),
                          ("RLWE", gates.price("moulin-engine-rlwe"), 64 + five)):
    chk("price less factor on %s, above the core" % name, price - loss, round(stock, 1), 512)
fac, power = (read("moulin/proof_bounds.out", p) for p in (r"alpha 2\^14.*\((\S+) with the engine", r"alpha 2\^14: power (\S+),"))
chk("gates a step under which the plateau on 5 PRF* stays below the floor", prf + floor - 72, 62, 62.5)
chk("the same on the core, %.4f Core^%.6f" % (fac, power), stock + (floor - log2(fac)) / power - 72, 66, 66.5)
seen("2^73 steps on the core", stock + (floor - log2(fac)) / power - 73, 66, 66.5)
chk("clock in GHz at which 22 s are 2^37 cycles (22 s from benchmarks/designs/moulin-unaided.md)", 2**37 / 22e9, 6, 7)
chk("5 PRF* at 2^180 evaluations", five + 72 + 180 - 256, -1.75, -1.65)
chk("M at which it meets 2^(38 + 180 - 256)", 38 - five, 35.65, 35.75)
chk("decapsulations, 255 Q_p", log2(255) + 72, 79, 80)

print("adaptive-moulin-unaided.md, the two problems of rank 6")
loss = log2(2**12 * (Qc + 1) + 256 * (Qc + 1) * 2.0**64 * 65)
price = gates.price("moulin-escrow-mlwe-38")
chk("joint factor at the caps", loss, 99.95, 100.05)
chk("linear rule, %.2f less the factor, above a stock key" % price, price - loss - stock, 41, 41.5)
rule = e.mg.Pricer(e.instances, e.designs, gates.m, root_rule=True)
one = rule.level(e.entry("mldsa-65", "ROM"))[3]
d = e.entry("moulin-unaided-adaptive", "ROM", T=17)
void = rule.level(d)[3]
print("     root rule, 2^15 resharings: the term that leads where the bound reaches 1 is on " + max(rule.bound(d, void, {})[1])[1])
chk("root rule, bits of work before a stock key", one - void, 44.45, 44.55)
chk("the same in the static theorem, other_counts.out", -read("margins/other_counts.out", r"(\S+) for the 128 of the theorem"), 32.45, 32.55)
print("all pass" if ok else "FAILED")
sys.exit(0 if ok else 1)
