"""Small figures of proofs/rime-variants.md, proofs/rime-wider.md and proofs/rime-wider-adaptive.md.

Run: python3 rime_variants.py
Prices in gates are read from margins/tables.out, the certified bounds of the matched tables from margins/_data/explored.json,
and the rows of renewal from rime/_options.py and rime/options.out. Nothing is priced here.
"""
import json
import re
import sys
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

CALC, Q, QS, good = Path(__file__).absolute().parents[1], 8380417, 64, []
text = lambda name: (CALC / name).read_text()
lsum = lambda xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))


def check(label, holds):
    good.append(holds)
    print("  check,", label + ":", "met" if holds else "MISSED")


print("1. rime-variants.md, Proposition V5: a 10-byte integer reduced mod q")
low = 2**80 // Q  # each residue has low or low + 1 preimages
print(f"  log2 of the least count of preimages {log2(low):.4f}; divergence of a shifted vector at most 2^{-2 * log2(low):.3f} (chi-square)")
print(f"  Pinsker: sqrt(n) 2^{-log2(low) - 0.5:.3f}; at n = 512 * 2^64 it is 2^{73 / 2 - log2(low) - 0.5:.3f}")
check("1 + 2^-57, 2^-114, 2^-57.5 and 2^-21", low >= 2**57)
check("control, nine bytes miss 1 + 2^-57", 2**72 // Q < 2**57)

print("2. rime-variants.md, Theorem P1: T of N, generations | Lambda_s | factor on SelfTargetMSIS: weak; released | widths at l = 1, 2, ...")
rows = re.findall(r'\("renewal", (\d), 1, "([^"]*)"', text("rime/_options.py"))
shown = re.findall(r"renewal, .*? \| \S+ \S+ \| (\S+) \| (\S+) \| (\S+) \|", text("rime/options.out"))
PRINTED = ((2.7, 5.4, 7.17, 1.470), (4.6, 7.3, 7.24, 1.484), (2.5, 4.4, 7.17, 1.470))
for (gen, line), (grid, m, lam), (weak0, rel0, *last) in zip(rows, shown, PRINTED, strict=True):
    gen, v = int(gen), [int(x) for x in line.split()]
    t, n, k, noises = v[0], v[1], v[4], comb(v[1] - v[0] + 1, 2)
    # Lemma 4 of proofs/rime.md, with the hidden piece and noises of each generation
    ls = (k * 2**QS * t + gen * (1 + noises)) * (2816 * 2**-92.43 + 2**-118.1) + k * 2**QS * comb(t, 2) * 1280 * 2**-105.1
    # printed digits are moved half a unit to the safe side; 2^-34 bounds the smoothing factor
    weak = gen * exp((float(lam) + 0.5) / 4096 + ls + 2 ** (float(grid) + 0.005) + 2**-34)
    rel, widths = weak * (1 + 1 / (float(m) - 0.0005 - 1)), []
    for seen in range(1, gen + 1):  # sigma_0 of Lemmas E1 and E2, as in rime/_options.py
        pair = []
        for prior, scale, noise in ((v[2] / 256, 1, v[12]), (v[3] / 256, 4, v[13])):
            post = 1 / (seen / prior + noises * seen * scale**2 / noise)
            pair.append(sqrt(post - max((scale * post / noise) ** 2, 2**-10)))
        widths.append(pair)
    print(f"  {t} of {n}, {gen} | {ls:.4f} | {weak:.3f}; {rel:.2f} | " + " ".join(f"({a:.2f}, {b:.3f})" for a, b in widths))
    check(f"under 0.003, {weak0} and {rel0}; the last widths are the narrowest and are {last[0]:.2f}, {last[1]:.3f}",
          ls < 0.003 and weak <= weak0 and rel <= rel0 and all(x[0] > y[0] and x[1] > y[1] for x, y in zip(widths, widths[1:]))
          and [round(widths[-1][0], 2), round(widths[-1][1], 3)] == last)

tables = text("margins/tables.out")
price = lambda name: float(re.search(r"\| " + re.escape(name) + r" \|(?:[^|]*\|){4} (\S+) \|", tables).group(1))
MLWE, ST, CALL = price("Hidden sum on a ramp"), price("SelfTargetMSIS-65, as MSIS"), 18
CHALLENGES = log2(comb(256, 49)) + 49
cells = next(d for d in json.loads(text("margins/_data/explored.json"))["designs"] if d["id"] == "rime-majority" and d["model"] == "ROM")["cells"]


def bound(c, work, sessions, terms):
    """log2 of the core terms of Theorem 2 of rime-wider.md for the released win, at R = 1 and the better of the two orders."""
    t, h, qs = c["T"], c["N"] - c["f"], 2.0**sessions
    qa = qs * c["att"]
    ls = (t * qa * (2820 * 2**-92.43 + 2 * 2**-118.1 + 2**-118) + (comb(h, t - 1 - c["f"]) + comb(h, 3)) * (2816 * 2**-92.43 + 2**-118.1)
          + (4 * t * t * qs * 1280 + comb(h, 2) * 1536) * 2**-105.1)
    inner = lsum([{"mlwe": work - MLWE, "st": lsum([work - ST, work - CALL - CHALLENGES]) - log2(1 - c["p"])}[x] for x in terms])
    core = min((4 * qs * 2 ** c[f"x{a}"] + t * qa * (2 ** c[f"f{a}"] + a * 2**-109)) / (a * log(2)) + (1 - 1 / a) * inner for a in (181, 256))
    return ls / log(2) + (1 - 2**-14) * core


print(f"3. rime-wider.md, section 7, margins: prices in gates {MLWE} (MLWE) and {ST} (SelfTargetMSIS), 2^{CALL} gates for a hash call")
print("  T of N | log2 of the work at which work over bound is least | log2 of the advantage on MLWE there | bits lost")
lost = []
for c in cells:
    ratio = lambda w: w - bound(c, w, min(QS, w - CALL), ("mlwe", "st"))
    at = min((w / 4 for w in range(4 * CALL, 4 * 200)), key=ratio)
    lost.append((at, MLWE - ratio(at)))
    print(f"  {c['T']} of {c['N']} | {at:.2f} | {at - MLWE:.1f} | {lost[-1][1]:.2f}")
check("2^82, 2^-121, and 0.85 to 0.95 bit", all(a == 82 for a, _ in lost) and round(82 - MLWE) == -121
      and [round(f(x for _, x in lost), 2) for f in (min, max)] == [0.85, 0.95])
stored = float(re.search(r"\[Rime on a ramp\].*?Hidden sum on a ramp, (\S+) \|", tables).group(1))
check(f"the loss at 17 of 25 lies within 0.06 of the {stored} of tables.out", abs(lost[-1][1] - stored) < 0.06)
print("  T of N, K | log2 of the trials of Game 10, 2,701 for each attempt | work at 16 calls a trial | plateau on MLWE; on SelfTargetMSIS")
for c, trials0, mlwe0, st0 in ((cells[0], 78.0, -102, -108), (cells[-1], 81.0, -99, -105)):
    trials = QS + log2(c["att"] * 2701)
    on = [bound(c, trials + 4 + CALL, QS, (x,)) for x in ("mlwe", "st")]
    print(f"  {c['T']} of {c['N']}, {c['att']} | {trials:.2f} | {trials + 4 + CALL:.2f} | {on[0]:.1f}; {on[1]:.1f}")
    check(f"2^{trials0}, and rounded up 2^{mlwe0} and 2^{st0}", round(trials, 1) == trials0 and [ceil(x) for x in on] == [mlwe0, st0])
print(f"  17 of 25 on the family, 103 (Table 4) | {QS + log2(103 * 2701):.2f}")
check("2^82.1", round(QS + log2(103 * 2701), 1) == 82.1)

print("4. rime-wider-adaptive.md, section 5.1: one key check at 17 of 25")
T, N, F, K = 17, 25, 8, 50
sets = comb(N - 1, T - 1)
direct, products = sets * sets * 2816, sets * 128 * 256 * 11  # KeyCheck forms 128 coefficients for each of 11 polynomials
sums = 2 * 2816 * sum(comb(N - 1, k) * k for k in range(N - T + 1))  # two steps, one party at a time (proofs/pingo-keys.md, section 6)
cycles = sums + 4 * products + 146 * 2**32  # our prices: 1 cycle an addition, 4 a product, 2^32 a second for the 146 s of benchmarks/designs/rime-majority.md
print(f"  sets {sets:,} | direct sums 2^{log2(direct):.2f} | sums over subsets {sums:.1e} | products {products:.2e} | cycles 2^{log2(cycles):.1f}")
check("735,471, 2^50.4, 5.3e10, 2.7e11 and at most 2^41", sets == 735471 and round(log2(direct), 1) == 50.4 and f"{sums:.1e}" == "5.3e+10" and f"{products:.1e}" == "2.7e+11" and 40.5 < log2(cycles) <= 41)

print("5. rime-wider-adaptive.md, section 5.3, at 17 of 25")
commit = 4 + 2 * K + (T - 1) * K  # tag, token, seed and digest; a nonce and a pad for each attempt; the veils
print(f"  trials for an attempt {2701 + F * 1500:,} | calls of a Commit {commit}")
honest = QS + log2(K * T) + 7  # the entry rime-majority-late of margins/_data/further-2.json: 128 calls for each party and attempt
hidden = log2(7 * comb(N, 2) + comb(N, T - 1) + comb(N, 3) + 5 * N)


def online(offers, commits):
    """The leading term, on the honest calls and these further ones, with the other terms that read Offers and Commits."""
    calls = lsum([honest, offers, commits + log2(commit)])
    return lsum([1 + calls + hidden - 256, 1 + 2 * log2(N) - 174, 1 + 2 * offers - 385, 1 + 2 * commits - 385, commits + log2(T) - 256])


base = online(0, 0)
print(f"  honest calls 2^{honest:.2f}, hidden values 2^{hidden:.2f}, online error 2^{base:.2f}")
print("  bits added by 2^x Offers, x = 68, 80, 81, 82, 90, 91:", ", ".join(f"{online(x, 0) - base:.2f}" for x in (68, 80, 81, 82, 90, 91)))
print("  bits added by 2^x Commits, x = 68, 70, 71, 72, 80, 81:", ", ".join(f"{online(0, x) - base:.2f}" for x in (68, 70, 71, 72, 80, 81)))
stored = float(re.search(r"\[Late-binding Rime on a ramp\].*?no theorem \| \$2\^\{(\S+?)\}", tables).group(1).replace("\u2212", "-"))
check("14,701, about 900 and the 2^-153 of tables.out", 2701 + F * 1500 == 14701 and round(commit, -2) == 900 and ceil(base) == stored == -153)
check("at most a doubling up to 2^80 Offers or 2^70 Commits, beside 2^68 of the other", max(online(80, 68), online(68, 70)) - base <= 1)
check("then at most a bit at each doubling, up to 2^100", all(online(x + 1, 68) - online(x, 68) <= 1 and online(68, x + 1) - online(68, x) <= 1 for x in range(70, 100)))
check("control, 2^81 Offers or 2^71 Commits pass a doubling", min(online(81, 68), online(68, 71)) - base > 1)
sys.exit(not all(good))
