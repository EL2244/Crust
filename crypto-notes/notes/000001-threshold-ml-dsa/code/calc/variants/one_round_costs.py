"""Prices of Frazil in one round (ideas/test-hidden/one-round-on-seeds.md), on the counts of moulin_tables_costs.py.

Run:  python3 one_round_costs.py   (about a minute)

An entry gives kB sent by a party in the mean over turns / kB received / kB of these sent after the message, for a later signature,
at a mean number of rounds. All M holders prepare, and any T sign. A cell may mix two lengths of a list under one profile.
Ahead of a late approval a signer sends 64 bytes at List and, in three rounds, one Mask of three times 49 bits (83 bytes in all).
"""
import sys
from itertools import product
from math import ceil, comb, exp, log2, prod, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0])
from one_round_widths import hidden      # noqa: E402

SETS = (("3 of 4, 1", 4, 1, 3, 2), ("7 of 10, 3", 10, 3, 7, 4), ("9 of 13, 4", 13, 4, 9, 5), ("17 of 25, 8", 25, 8, 17, 9), ("17 of 17, 8", 17, 8, 17, 1))
CT, CALLS, STREAM = 99054, (712070, 613016), (36 * 3 ** 7 + 3 ** 4) * 3680      # one_round_tail_toy.py: ciphertexts, calls of garbler and evaluator, bytes of streams
HASH, KECCAK, PHI = 0.3e-6, 0.45e9, 34                 # seconds for a call, bytes of stream a second, fractional bits of the root
# one_round_constants.py: the level over B by C, k_2, G and p'; the chance of the format with the best offset and no filter; the chance that the circuit's bytes run out
LEVEL = {(260000, 90, 128, 809): 9.12, (260000, 92, 128, 809): 9.11, (296000, 90, 128, 809): 9.13, (296000, 92, 128, 809): 9.12, (296000, 90, 128, 401): 9.13, (296000, 92, 128, 401): 9.12,
         (296000, 90, 64, 401): 9.12, (296000, 92, 64, 401): 9.12, (350000, 90, 128, 809): 9.14, (350000, 92, 128, 809): 9.14}
PLAIN, OVER = dict(zip(range(17500, 21501, 500), (.9864, .9805, .9726, .9622, .9489, .9320, .9112, .8859, .8560))), 4.44e-4
fitting = lambda wide, narrow, table=FIT: float(np.interp(narrow, list(table), list(table.values()), right=0)) * (1 - 2 * ndtr(-(2 ** 19 - 196) / wide)) ** 1280
packed = lambda lab, p: ceil(ceil(8 * lab / log2(p)) * log2(p) / 8)      # bytes of a vector of residues modulo p that holds lab bytes
element = lambda M, slots: 32 if M + slots > 32 else 33      # bytes of an element of the check field
cell = lambda x: "-" if x is None else "%.0f/%.0f/%.1f" % (x["any"], x["down"], x["after"])


def batch(M, f, slots, n, bits, G, ring, pad=0):
    """Bytes sent and received, and seconds, for the gates, the kit and the check of one attempt in a batch of about 36."""
    size, keys, flat, (kg, kl, kp) = slots * round(36 / slots), comb(M - 1, f), M > 3 * f, KIT[G]
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if M + slots > 32 else (0.38e-9, 1.04e-9, 7e-9)
    t64 = 2 * t32
    t16, t32 = (t16, t32) if flat else (t64, t64) if pad else (t32, t32)
    show, kit = 1 / slots if slots > 1 else (2 * f + 1) / M, kg + kl + 22
    one = ring_check(M, f, slots, size * ((1280 + pad) * 65 + 1536 * 84 + kp), ring, size * ((2816 + pad) * 7 + 40))
    big = sum(c * sum(n - a - i > 16 for i in list(range(m)) + [0]) for a, (c, m) in enumerate(PARTS))
    secs = (bits + (1280 + pad) * 51 + 1536 * 63 + 1280 * 23 + 256 * ring + kit + 700) * keys / CO.AES + 2816 * 16e-6 + (one["stream"] / CO.AES + one["secs"]) / size
    secs += keys * (big * t32 + (1280 * 5 + 1536 * 6 - big) * t16 + pad * 5 * t64 + 3072e-9 + 40 * t32 + 2 * (f + 1) * tk)
    return (bits * (1.01 if slots > 1 else 1) + kit) * show / 8 + one["sent"] / size, (bits + kit) / 8 + one["down"] / size, secs, size, keys


def lists(test, fit, ahead, down, secs, tags, body, **more):
    a = 1 / (test * fit)
    for K in range(1, 10):
        steps = 1 / (1 - (1 - test) ** K) / fit
        after = steps * (tags + K * body)
        yield dict(any=(a * ahead + after) / 1e3, down=(a * down + 200 * steps) / 1e3, rounds=steps, after=after / 1e3, secs=a * secs, a=a, at=f"lists; of {K}", per=ahead / 1e3, test=test, fit=fit, **more)


def garbled(M, f, T, slots, C=296000, lab=25, ct=CT, tail=224):
    n0, lanes, PR = comb(M, f), T - f, (199, 211, 223) if comb(M, f) < 2 ** 15 else (241, 251, 257)
    residues = sum(packed(lab, p) for p in PR)
    beta, bits = (f + 1) * residues + 3, nonce_bits(18, GATES["deep"][0]) + 256 * (55 + lifts(18 + PHI, 4) + PHI) + tail // 4 * 10
    for (_, k2, G, pp), level in ((x, y) for x, y in LEVEL.items() if x[0] == C):
        step = k2 * Q / 2 ** 17
        B, L = sqrt(49 * C / 96) / step, 2 ** 14 / step
        eta = L * (10.9 * sqrt(n0 * (2.0 ** -44 + 49 / prod(PR) ** 2)) + 25 / prod(PR))
        test = exp(-level * B - eta - 1.5 * L / pp) * -np.expm1(-L / G) * G / L
        sent, down, secs, size, keys = batch(M, f, slots, 18, bits, G, 18 + PHI, 256)
        secs += keys * (257 * 10e-9 + M * (lab + residues) * (8 / CO.AES + slots * 1e-9) / size)
        state = ceil(1602 / lanes) * lab
        tables = sum(p - 1 for p in PR) * packed(lab, pp) + (pp - G) * lab + 2 * (M - 1) * 32      # a row of the last table is a key
        parts = dict(circuit=ct * lab, response=38 * 3680, test=256 * beta, tables=tables, patches=(M - T) * state + 32 * M)
        sums = ceil(256 / slots) * beta + ceil(tail / slots) * ((f + 1) * lab + 1)
        work = CALLS[0] * ct / CT * HASH + STREAM / KECCAK
        for T1, T2, r in product(sorted({f + 1, (3 * f + 3) // 2, 2 * f + 1, M}), sorted({2 * f + 1, M}), (13, 14)):
            wide = sqrt(36 * step ** 2 * (8 / 3 + 2.6 * T1 / (T1 - f)) + 32 * 1183 ** 2 * T1 / (T1 - f))
            narrow = sqrt(step ** 2 * (8 + 1.7 * T2 / (T2 - f)) + 1200 ** 2 * T2 / (T2 - f) + (Q / 2 ** r) ** 2 * T2 / 12)
            fit = fitting(wide, narrow, PLAIN) * (1 - OVER)      # a spoiled challenge that passes the test ends the list
            if fit > 0.8:
                ahead = sent + sums + (sum(parts.values()) * (f + 1) + (2 * f + 1) * (G * (f + 1) * element(M, slots) + beta) + 3680 * T1 + 192 * r * T2) / M
                yield from lists(test, fit, ahead, down + 2688 + (f + 1) * (M - T) / M * state, secs + work * (f + 1) / M, 32 * (T - 1), (f + 1) * state, profile=(k2, G, pp, T1, T2, r),
                                 parts=parts, base=sent, sums=sums, garbler=work, keeps=((f + 1) * sum(parts.values()) + M * sums) / 1e6, widths=(wide, narrow))


NEED = {}


def second(g, a, U):
    """The least narrow width of the second nonce, in steps of 10, for a mean of at most 2^-520."""
    if (g, a, U) not in NEED:
        NEED[g, a, U] = next((b for b in range(700, 2500, 10) if hidden((a, b), g, U) < -520), None)
    return NEED[g, a, U]


def nonces(M, f, T, slots, U=31):
    PR = primes(comb(M, f))
    for row in TWO:
        if (row["row"] == "2s") != (comb(M, f) < 2 ** 15) or row["p"] < 151:
            continue
        n, G, step = row["n"], row["G"], row["k"] * Q / 2 ** (row["n"] - 1)
        sent, down, secs, size, keys = batch(M, f, slots, n, nonce_bits(n, GATES["deep"][0]) - 1280 * (row["row"] == "2s"), G, 22)
        sent += EP * (M - 1) / size
        secs += keys * (385 * 10e-9 + 235 * (f + 1) * 1e-9 + 128 * 98 / CO.AES + 1280 * 23 / CO.AES + 2560e-9) + 2816 * 16e-6
        test = chances(row, M, f, f + 1, f + 1, 12, 1)[0]
        more = (f + 1) * (sum(p - 1 for p in PR) * 33 + (row["p"] - G) * 32 + 2 * (M - 1) * 32 + 784) + (2 * f + 1) * G * (f + 1) * element(M, slots)
        g = tuple(int(sqrt(s * x * x + y - 18)) for s, x, y in zip(row["s"], (6 * step, step), (32 * 1183 ** 2, 1200 ** 2)))
        some = sorted({f + 1, (3 * f + 3) // 2, 2 * f + 1, (M + 2 * f + 1) // 2, M})
        for a, T1, T2, T3, T4, (r, r2) in product((8000, 10000), some, some[-3:], some, some, ((12, 14), (12, 15), (13, 15), (13, 16))):
            b = second(g, a, U)
            wide = sqrt(12 * step ** 2 * row["v"] + g[0] ** 2 * T1 / (T1 - f) + U * a * a * T3 / (T3 - f))
            narrow = sqrt(step ** 2 * row["v"] + g[1] ** 2 * T2 / (T2 - f) + (Q / 2 ** r) ** 2 * T2 / 12 + U * (b * b * T4 / (T4 - f) + (Q / 2 ** r2) ** 2 * T4 / 12 + (Q / 2 ** 17) ** 2 / 12)
                          + (Q / 2 ** 14) ** 2 / 12 * (1 - 1 / 64))      # the last term rounds d w' from 17 bits to 14
            fit = fitting(wide, narrow)
            if fit > 0.88:
                yield from lists(test, fit, sent + (3680 * (T1 + T3) + 192 * (r * T2 + r2 * T4) + more) / M, down + 784 + 2688 + 3264, secs, 32 * (T - 1),
                                 len(PR) * (33 * (f + 1) + 1) + 736 * ceil(5 / min(5, T - f)), profile=(row["row"], row["p"], g, (a, b), T1, T2, T3, T4, r, r2), widths=(wide, narrow))


def best(res, at):
    by = {}
    for x in res:
        by.setdefault(x["profile"], []).append(x)
    return min(filter(None, (pick(own, at, "any") for own in by.values())), key=lambda x: x["any"], default=None)


print("1. Controls")
x = pick(rows(25, 8, 17, 9, 1), 2.15, "any")
check("Frazil in two rounds at 17 of 25 gives %s, printed 47 and 124" % show(x, "any"), show(x, "any") == "47/124")
y = batch(25, 8, 9, 18, nonce_bits(18, GATES["deep"][0]), 16, 22)
check("the batch of this file gives a nonce with its kit and check %.1f kB, against 6.1 + 0.01 + 0.6 there" % (y[0] / 1e3), abs(y[0] / 1e3 - 6.7) < 0.15)
z = best(list(garbled(25, 8, 17, 9)), 1.15)
print("   one circuit takes %.2f MB; from nine garblers in turns among 25 holders it is %.2f MB an attempt for each holder, %.0f%% of what the garbled tail sends for a signature at 17 of 25" % (CT * 25 / 1e6, CT * 9 / 1e6, CT * 9 / 10 * z["a"] / z["any"]))
check("control: with no turns this file's form would send %.1f MB" % (z := (lambda w: (w["any"] + w["a"] * sum(w["parts"].values()) / 1e3 * 16 / 25) / 1e3)(best(list(garbled(25, 8, 17, 9)), 1.15))), z > 5)

print("\n2. The garbled tail at 1.1, 1.15 and 1.25 rounds, and with lists of one")
all_of = lambda x, M, T: (M * (x["any"] - x["after"]) + T * x["after"]) / 1e3      # all M prepare, and only the T signers send after the message
for name, *s in SETS:
    res = list(garbled(*s))
    x = best(res, 1.15)
    print(f"   {name} | " + ", ".join(cell(best(res, r)) for r in (1.1, 1.15, 1.25, 3)))
    print(f"      at 1.15: k_2, G, p', panels, digits {x['profile']}; widths %.0f and %.0f; test {x['test']:.3f}, format {x['fit']:.3f}, {x['a']:.2f} attempts of {x['per']:.0f} kB; batch {x['base'] / 1e3:.1f}, sums {x['sums'] / 1e3:.0f}; a garbler sends " % x["widths"]
          + ", ".join(f"{k} {v / 1e3:.0f}" for k, v in x["parts"].items()) + f" and works {x['garbler']:.2f} s; {x['secs']:.2g} core-seconds; the coordinator keeps {x['keeps']:.1f} MB an attempt, receives {all_of(x, s[0], s[2]):.0f} MB a signature ({all_of(best(res, 3), s[0], s[2]):.0f} with lists of one) and evaluates for {(s[1] + 1) * (x['a'] * CALLS[1] * HASH + STREAM / KECCAK / x['fit']):.1f} s; rows {(2 * s[1] + 1) * x['profile'][1] * (s[1] + 1) * element(s[0], s[3]) / s[0] / 1e3:.0f}, Commit {(3680 * x['profile'][3] + 192 * x['profile'][5] * x['profile'][4]) / s[0] / 1e3:.1f}")
for name, kw in (("a tenth of the keys kept", dict(C=260000)), ("nine tenths kept", dict(C=350000)), ("labels of 256 bits", dict(lab=32)), ("a tail of 512 bits", dict(tail=512, ct=CT + 144)),
                 ("two permutations, a tail of 128 bits and labels of 136", dict(lab=17, tail=128, ct=CT - 30720 - 48))):
    print(f"   {name}, at 1.15: " + ", ".join(cell(best(list(garbled(*s, **kw)), 1.15)) for _, *s in SETS))

few = [dict(x, any=x["any"] - x["after"] * 16 / 25 - x["a"] * 9 / 25 * (x["parts"]["patches"] - 800) / 1e3, down=x["down"] - x["a"] * 9 * 16 / 25 * 40.05) for x in garbled(25, 8, 9, 9)]
x = best(list(garbled(25, 8, 17, 9)), 1.15)
garbler_calls = lambda b: sum(2 * 3 ** k for at in range(0, 256, b) for k in range(1, min(b, 256 - at)))      # two extensions for each further coefficient of a block
evaluator_calls = lambda b: garbler_calls(b) - 2 * (256 - ceil(256 / b))      # one call fewer for each ciphertext
check(f"control: blocks of seven take {garbler_calls(7):,} calls of the garbler, as the toy counts, and {evaluator_calls(7):,} of the evaluator", garbler_calls(7) == 78702 and garbler_calls(7) - evaluator_calls(7) == 438)
for b in (6, 5):
    n, leaves = ceil(256 / b), 256 // b * 3 ** b + 3 ** (256 % b)
    more, calls = x["a"] * 9 / 25 * ((n - 37) * 3680 + 25 * (2 * (256 - n) - 438)) / 1e3, CALLS[1] - evaluator_calls(7) + evaluator_calls(b)
    print(f"   blocks of {b} at 17 of 25: {more:.0f} kB more ({100 * more / x['any']:.1f}%), and the coordinator evaluates for {9 * (x['a'] * calls * HASH + leaves * 3680 / KECCAK / x['fit']):.1f} s")
print("   nine named signers of 25, with garblers chosen to level the load, at 1.15 and 1.25: " + ", ".join(cell(best(few, r)) for r in (1.15, 1.25)))

print("\n3. Two nonces at 1.1, 1.15 and 1.25 rounds")
for name, *s in SETS:
    res = list(nonces(*s))
    x = best(res, 1.15)
    print(f"   {name} | " + ", ".join(cell(best(res, r)) for r in (1.1, 1.15, 1.25)))
    print(f"      at 1.15: row, p', hidden widths, second nonce, four panels, digits {x['profile']}; widths %.0f and %.0f; test {x['test']:.3f}, format {x['fit']:.3f}, {x['a']:.2f} attempts; {x['secs']:.2g} core-seconds" % x["widths"])

print("\n4. A late approval: announced two rounds ahead, at 1.1 and 1.2 rounds after the approval | one round ahead, at 1.1 and 1.15")
for name, M, f, T, slots in SETS:
    got = [[pick(rows(M, f, T, slots, two), 2 - two + r, "any") for r in at] for two, at in ((0, (1.1, 1.2)), (1, (1.1, 1.15)))]
    print(f"   {name} | " + " | ".join(", ".join("-" if x is None else "%.0f/%.0f/%.1f" % (x["any"], x["down"], x["after"] - ahead / 1e3) for x in row) + ", %.2g s" % row[1]["secs"] for row, ahead in zip(got, (83, 64))))
# A listed position holds one attempt and one kit, so its price comes from the counts with as many kits as attempts.
text, old = (HERE / "moulin_tables_costs.py").read_text(), "kits, rounds = bodies + ahead * K * lists,"
assert text.count(old) == 1
single = dict(globals())
exec("def rows" + text.replace(old, "kits, rounds = a,").split("def rows")[1].split("def pick")[0], single)
for two, at in ((0, 3.2), (1, 2.15)):
    x = pick(rows(25, 8, 17, 9, two), at, "any")
    y = next(y for y in single["rows"](25, 8, 17, 9, two) if y["profile"] == x["profile"])
    row = next(r for r in (TWO if two else THREE) if (r["row"], r.get("p")) == x["profile"][:2])
    one = (y["any"] - y["after"]) * prod(chances(row, 25, 8, *x["profile"][2:], two)[:2])
    print(f"   at 17 of 25, announced {'one round' if two else 'two rounds'} ahead, a list of six or nine that is never approved spends {6 * one:.0f} or {9 * one:.0f} kB, {6 * one / x['any']:.1f} or {9 * one / x['any']:.1f} signatures")
check("the loss of a hidden verdict at the largest pass of 0.588 is %.2f bits" % -log2(1 - 0.588), abs(-log2(1 - 0.588) - 1.28) < 0.01)

print("\n5. Roads that cost more, at 17 of 25: bits sent by a party for each AND gate of the hash")
own = 200 * 0.8 * 9 / 25
print("   local circuits in turns %.0f; a hash of 200 gates on the engine, two calls a gate, %.0f sent and %d received; rows under LPN at three times the key's length and three gates a bit %.0f"
      % (own, (2 * 200 + 200) / 9, 600, 600 * 3 / 9))
local = lambda M: 160 * ((M - 1) // 3 + 1) / M
level = lambda cost: next(M for M in range(25, 999, 3) if cost(M) < local(M))
print("   with AES-256 in its place, two blocks of 8,832 gates with one key schedule for a label: %.0f sent" % ((2 * (2 * 8832 - 1664) + 200) / 9))
print("   by these counts the hash on the engine draws level at %d parties and rows under LPN at %d" % (level(lambda M: 600 / ((M + 2) // 3)), level(lambda M: 1800 / ((M + 2) // 3))))
# Each party holds 1 / k of the wires, two for a gate, at three bits in five, and each label takes M points that carry k values. The degree is 3 (k - 1) + f, or 2 (k - 1) + f at best.
for d in (3, 2):
    outer = lambda M: 2 * 5 / 3 * (M / ((M - (M - 1) // 3 - 1) // d + 1)) ** 2 * 200 / M
    print("   a packed evaluation garbled share by share, at the degree %d (k - 1) + f: %.0f; level at %d parties" % (d, outer(25), level(outer)))
print("   homomorphic tags, by hand: 72 rounds of 6,400 gates at three ring products of 0.3 to 2 ms are %.0f to %.0f minutes a circuit" % (72 * 6400 * 3 * 0.3e-3 / 60, 72 * 6400 * 3 * 2e-3 / 60))
whole = (CT + 5 * 30720) * 25 * 9 / 25 / 1e6
print("   all eight permutations: %.1f MB an attempt, %.0f MB at the standard's pass of 0.196; 40 secret slots for the tests add about %.0f MB" % (whole, whole / 0.196, 40 * (2 * 256 * 9 * 26 * (9 / 25 + 1 / 9) + 60 * 9 * 32 * 17 / 25 + 60 * 26 * 9 / 25) / 0.196 / 1e6))
print("   the term in c c* in the circuit: 1,176 pairs at 22 ciphertexts and 127 values on six wires add %.2f MB a garbler, where the pad costs %.2f" % ((1176 * 22 * 25 + 127 * 6 * 705) / 1e6, 2.7 * (1 - 0.53 / 0.60)))
print("   the floor of local circuits: 90,432 ciphertexts of 24 bytes from nine garblers among 25 are %.2f MB an attempt, and %.1f MB a signature at a pass of 0.6" % (90432 * 24 * 9 / 25 / 1e6, 90432 * 24 * 9 / 25 / 0.6e6))
sys.exit(1 if bad else 0)
