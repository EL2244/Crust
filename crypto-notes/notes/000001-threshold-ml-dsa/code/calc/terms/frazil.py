"""Sizes of terms that the proofs on Frazil state in passing, each with the page that prints it.

Run:  python3 calc/terms/frazil.py      (from code/; under a second; exit code 0 if each printed figure is met)

All figures are base-2 logarithms unless a line says otherwise. Inputs are read from the named outputs, or stated here with their page.
Prices of lattice problems are read from margins/tables.out.
"""
import contextlib
import io
import re
import sys
from math import ceil, comb, e, expm1, log2
from pathlib import Path

CALC, bad = Path(__file__).resolve().parent.parent, []
out = lambda name: (CALC / name).read_text()
up = lambda x, digits=0: ceil(x * 10 ** digits - 1e-9) / 10 ** digits


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    bad.extend([] if holds else [text])


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


source = CALC / "variants/engine_adaptive_frazil.py"      # its losses and the columns of Table 3, without its tests
EA = {"__file__": str(source), "__name__": "part"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(source.read_text().split("\n\nfor Q, D in ((96, 64)")[0], EA)


def loss(f, bits):
    """Bits that Theorem 1 of proofs/frazil-adaptive.md loses among 25 on key-only forgery, at an advantage of 2^-bits."""
    return max(EA["static"](row, bits) for row in EA["ROWS"]) + log2(comb(25, f)) / 256 + log2(1.0018)


print("1. proofs/second-committees-frazil.md, section 9: key-only forgery priced as the search among challenges, with 2^22 names of key generations")
check("control: the loss at 2^-128 is %.3f, as in variants/engine_adaptive_frazil.out" % loss(8, 128), "no guess +0.078: %.3f and" % loss(8, 128) in out("variants/engine_adaptive_frazil.out"))
TABLE = {40: -38.5, 64: -14.5}      # the largest entry of Table 1 there at each depth
for D, lost, term in ((40, 0.5, -34), (64, 0.4, -10)):
    search = D + 128 - 225
    x = 22 + search + loss(8, -search)
    check("depth 2^%d: search %d, loss %.2f bit (printed %.1f), term %.2f (printed %d, rounded up), above the entry %.1f" % (D, search, loss(8, -search), lost, x, term, TABLE[D]),
          round(loss(8, -search), 1) == lost and up(x) == term and x > TABLE[D])
check("depth 2^64: the term is 1 at %.2f names, before the printed 33" % (33 - loss(8, 33)), 32 < 33 - loss(8, 33) < 33)

print("2. proofs/frazil-adaptive.md, section 1: work of the forger at 2^65 attempts, 136 bytes and 2^18 gates for a permutation")
work, costs, tables = out("variants/frazil_work.out"), out("variants/moulin_tables_costs.out"), out("margins/tables.out")
price = float(re.search(r"^\| gates \| ([\d.]+)", tables, re.M)[1])
fast = float(re.search(r"on AES at ([\d.]+) GB/s", work)[1])
check("the price of ML-DSA-65 in gates is %.1f, and the plateau of its own proof is the printed -93" % price, re.search(r"its own proof \| MLWE-65 \|.*\$2\^\{-93\}\$", tables) is not None)
for f, cell, head, want in ((8, "17 of 25, 8", "17 of 25, 8", (116.5, 101.5, -87, 24)), (12, "25 of 25, 12", "25 sign, 12", (118.4, 104, -85, 22))):
    secs = re.search(cell + r" corrupt, slots \d+: (.*)", work)[1].split(" | ")
    tries = re.findall(r"^   " + head + r" corrupt \|.*\n.*?([\d.]+) attempts", costs, re.M)[:2]
    got = []
    for form, s, t in zip(("three", "two"), secs, tries):
        on_aes, slow = (float(x.split()[0]) for x in s.split("; ")[:2])
        gb = (slow - on_aes) / (1 / 0.45 - 1 / fast)      # the two counts differ in the rate of streams only
        each = log2(gb * 1e9 / float(t))
        gates, kept = each + log2(25 / 136) + 65 + 18, each + log2(25 / (25 - f)) + 65      # a holder has (25 - f)/25 of the seeds
        got.append((gates, kept, gates - price + loss(f, price - gates), price - 128 - (gates - 65)))
        print("     %d corrupt, %s rounds: %.0f GB for a party and signature of %s attempts; gates %.1f, bytes kept %.1f, plateau %.1f, attempts within the price of 2^-128 %.1f" % (f, form, gb, t, *got[-1]))
    check("%d corrupt: both forms lie within 0.2, 0.4, 0.5 and 0.5 of the printed %s, %s, %d and %d" % (f, *want), all(abs(x - w) <= d for g in got for x, w, d in zip(g, want, (0.2, 0.4, 0.5, 0.5))))
check("one expansion of each seed for its 17 or 13 holders saves %.1f and %.1f bits at most (printed: about four)" % (log2(17), log2(13)), round(log2(17)) == round(log2(13)) == 4)

print("3. proofs/frazil-adaptive.md, section 5: the column the guess of Table 3 with the factor of Lemma G on all terms")
sets = log2(sum(comb(25, j) for j in range(9)))
for Q, D, want in ((96, 64, -65.5), (128, 40, -57.6), (128, 64, -33.6)):
    x = EA["terms"](Q, D)[8]
    check("Q = 2^%d, D = 2^%d: %.2f + %.2f = %.2f (printed %.1f)" % (Q, D, x, sets, x + sets, want), round(x + sets, 1) == want)

print("4. proofs/other-sets-frazil-adaptive.md, opening: bits that adaptive corruption adds on key-only forgery")
rows = re.findall(r"at 2\^-\d+: ([\d.]+);.* 25, 12: ([\d.]+)", out("variants/sets_frazil_adaptive.out"))
most = max(float(b) - float(a) for a, b in rows)
check("with no guess at most %.3f over the %d rows of variants/sets_frazil_adaptive.out, under the printed 0.09" % (most, len(rows)), len(rows) == 8 and most + 0.001 < 0.09)
guess = [log2(sum(comb(25, j) for j in range(f + 1))) for f in (8, 12)]
check("the guess: %.2f and %.2f (printed 20.8 and 24.0)" % tuple(guess), [up(g, 1) for g in guess] == [20.8, 24.0])

print("5. proofs/frazil-alone.md, after the theorem: one coin and 16 kits for each of 24 signers and 2^65 attempts, at 2^-252 each")
x = log2(17 * 24) + 65 - 252
check("%.2f, under the printed -178" % x, -179 < x < -178)

print("6. proofs/frazil-as-specified.md, sections 1 and 7")
check("a page of 1,088 bytes holds %d strings of four bytes, and a call costs %.2f, under the printed -256" % (1088 // 4, log2(1088 // 4) - 265), 1088 // 4 == 272 and 272 < 2 ** 9)
check("2^128 calls at 2^-249: %d (printed -121)" % (128 - 249), 128 - 249 == -121)
x = 30 + log2(1.0018) + 25 * 2.0 ** (65 - 88.4) * log2(e) + 1 + 65 - 160
check("the far end under the factor for 2^30 key generations: %.2f (printed -64)" % x, round(x) == -64)
x = log2(0.66 / 3) + 128 - 226      # section 5 of proofs/frazil.md: three calls for a guess, under 2^226 challenges, 0.66 of keys
check("2^128 calls guess the challenge with %.2f, above the printed -101" % x, x > -101)

print("7. proofs/frazil-coverings-as-specified.md, section 1: the rule Search of proofs/quantum-lift.md at 2^-256, Q = 2^128 and D = 2^64")
for n in (100, 128):
    x = 2 * add((n - 256) / 2, 1 + (64 + 128 - 256) / 2)
    check("2^%d recorded queries: %.2f (printed -62)" % (n, x), round(x) == -62)

print("8. proofs/frazil-large.md, section 5: streams from AES at 2^128 calls of an ideal cipher, by Theorem 2 of proofs/serac-large-keys.md")


def aes(names, M, f, g, both):
    """The search for one hidden key, and sigma at 2^20 blocks a stream. With both, a pair key gives two streams."""
    keys = lambda n: names + log2((1 + both) * comb(n, 2) + (g > 2) * comb(n, g) + n)
    return add(128, keys(M)) + keys(M - f) - 256, keys(M - f) + log2(1.01) + 40 - 129


check("control: 2^62 names give the row for 100 holders in variants/serac_key_share.out", "100 holders, keys of 2: 73.2, %.1f," % up(aes(62, 100, 33, 2, 0)[0], 1) in out("variants/serac_key_share.out"))
for M, f, want in ((100, 33, -52.8), (200, 66, -50.8)):
    one, two = aes(64, M, f, 2, 0), aes(64, M, f, 2, 1)
    check("2^64 names, pair keys among %d: %.2f (printed %.1f), %.2f if labels name both ends (one bit more at most); factor 1 + 2^%.2f and 1 + 2^%.2f, under the printed 1 + 2^-10"
          % (M, one[0], want, two[0], *(log2(expm1(2 ** y[1])) for y in (one, two))), up(one[0], 1) == want and two[0] <= one[0] + 1 and expm1(2 ** two[1]) < 2 ** -10)
three = [aes(64, 100, 33, 3, both)[0] for both in (0, 1)]
check("2^64 names, keys of three among 100: %.2f and %.2f (printed -48.3)" % tuple(three), [up(y, 1) for y in three] == [-48.3, -48.3])
sys.exit(1 if bad else 0)
