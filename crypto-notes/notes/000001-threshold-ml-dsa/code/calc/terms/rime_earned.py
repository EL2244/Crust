"""Small terms of Rime with earned responses in proofs/rime-earned-premises.md and proofs/rime-earned-properties.md.

Run: python3 rime_earned.py   (a few seconds)
Terms in queries and stored prices come from variants/earned_quantum_terms.py and calc/margins, other inputs from the outputs that the labels name. Nothing is priced here.
"""
import contextlib
import copy
import importlib
import io
import json
import re
import sys
from math import comb, erfc, floor, log2, pi, sqrt
from pathlib import Path

CALC, ok = Path(__file__).absolute().parent.parent, []
sys.path.insert(0, str(CALC/"variants"))
with contextlib.redirect_stdout(io.StringIO()):
    EQ = importlib.import_module("earned_quantum_terms")
read = lambda name: (CALC/name).read_text(encoding="utf-8")
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)


print("1. rime-earned-premises.md, after Lemma W3: the assumption at small widths")
q, n = 8380417, 3840
miss = lambda rho: n*erfc(.5/rho/sqrt(2))
check("at the width 0.1 one of 3,840 errors reaches 1/2 with chance %.4f, under 0.0023; control: %.3f at 0.12" % (miss(.1), miss(.12)), miss(.1) < .0023 < miss(.12))
adv = 1 - miss(.1) - 256/(q - 1) - 2.0**-1000      # the last term is over the chance q^-1536 that uniform samples meet the relation
check("with a singular matrix (2^%.2f) the advantage is %.4f, over 0.997" % (log2(256/(q - 1)), adv), adv > .997)
rows = json.loads(read("variants/_rime_earned_integers.json"))["rows"]
width = lambda o: o["p2"]/1000 if o["kind"] == 3 else sqrt(o["x2" if o["kind"] == 1 else "p2"]/2**20 - 2**-18)      # the second part, as in variants/rime_earned_integers.py
check("second widths of the nine rows: %s; the least is 0.45" % ", ".join("%.3f" % width(o) for o in rows), len(rows) == 9 and round(min(map(width, rows)), 3) == .45 and all(o["x1"] > o["x2"] and o["p1"] >= o["p2"] for o in rows))

print("2. rime-earned-premises.md, after Lemma W7: the numbers for Theorem Q at n = 2^104 and 2^105 (Q = 2^128, D = 2^64)")
factors = lambda ln: [round(EQ.total(*a, 128, 64, ln=ln, **k)*2.0**64) for _, a, k in EQ.cases[:4]]
small = lambda ln: log2(24*pi*pi*16) + 128 - 512 + 2*log2(2*sqrt(16*2.0**192) + 16*2.0**ln)
plus = lambda ln: 2*log2(pi*sqrt(2*2.0**192) + 2*sqrt(2)*2.0**ln) + 128 - 512
check("factors on DQ 2^-256: %s and %s; control: %s at 2^150" % (factors(104), factors(105), factors(150)), factors(104) == factors(105) == [27, 264, 12, 160] != factors(150))
check("Small range 2^%.1f and 2^%.1f; the addition from ST+ 2^%.2f and 2^%.2f" % (small(104), small(105), plus(104), plus(105)), round(small(104)) == -156 and round(small(105)) == -154 and plus(104) < -172 and plus(105) < -170)

print("3. rime-earned-properties.md, section 4: equal values of 128 bits, and the factor of Theorem C3 (b)")
agree = lambda m: log2(comb(m, 2)) - 128
first = next(m for m in range(2, 99) if agree(m) > -124)
check("two of n values agree under 2^%d at n = 2^20 and 2^%d at 2^30, and over 2^-124 from n = %d on" % (floor(agree(2**20)) + 1, floor(agree(2**30)) + 1, first), agree(2**20) < -89 and agree(2**30) < -69 and first == 7)
cut = [log2(x) for T, N in ((13, 19), (17, 25)) for x in (comb(N, 2), comb(N, 2)/comb(N - T + 1, 2))]
check("pairs of parties, and pairs of parties over pairs of holders, in bits: %.1f and %.1f at 13 of 19, %.1f and %.1f at 17 of 25" % tuple(cut), ["%.1f" % x for x in cut] == ["7.4", "3.0", "8.2", "3.1"])

print("4. rime-earned-properties.md, sections 5 and 8: false names, from the terms of variants/earned_names_costs.out for one party")
names = [(int(N), float(x)) for N, x in re.findall(r"row \d+, \d+ of (\d+):.*two bits 2\^(\S+)", read("variants/earned_names_costs.out"))]
over = [x + log2(N) for N, x in names]
check("summed over N parties on rows 2, 10 and 14: 2^%.1f, 2^%.1f, 2^%.1f, at most 2^-43, 2^-39, 2^-42 also with 0.05 for the rounding" % tuple(over), all(x + .05 < y for x, y in zip(over, (-43, -39, -42))) and len(over) == 3)
P = comb(25, 16)
check("under falls at 17 of 25 the factor is 2^%.2f, and row 14 goes from 2^%.1f to 2^%.1f" % (log2(9*P/25), names[2][1], names[2][1] + log2(9*P/25)), 9*P == 25*comb(24, 16) and round(names[2][1] + log2(9*P/25), 1) == -27.5)

print("5. rime-earned-properties.md, after Table K3: all deposits, from part 1 of variants/earned_keys_costs.out")
keys = read("variants/earned_keys_costs.out")
got = [(N, T, *map(int, re.search(x + r": \d+; (\d+); \d+, (\d+);", keys).groups())) for x, T, N in (("17 of 25, h = 5", 17, 25), ("13 of 19, 18564 seeds", 13, 19))]
mb = [x/1e6 for N, T, d, s in got for x in (N*d, s)]
check("one copy and the parts at a seat, MB: %.1f and %.2f on groups of five at 17 of 25, %.1f and %.2f on pieces at 13 of 19" % tuple(mb),
      "%.1f %.2f %.1f %.2f" % tuple(mb) == "8.7 0.49 11.3 0.82" and all(s == (N - 1)*-(-d//T) for N, T, d, s in got))

print("6. rime-earned-properties.md, section 8, thin margins: 16 falls on groups of five at 17 of 25, flagged win at the depth 2^64")
EQ.instances["half"] = json.loads(read("margins/_data/quoted/narrow-keys.json"))["instances"]["narrow-half"]
bold = copy.deepcopy(next(x for x in EQ.rows if x["setting"]["row"] == 14))
cell = next(x["setting"] for x in EQ.designs if x["id"] == "rime-earned-groups" and x["setting"].get("kB") == 900)      # the bold row of Table J3, as the margins store it
bold["setting"].update({k: cell[k] for k in ("att", "Dr", "M", "best", "fit", "pp", "a", "R", "g0", "xa")})
bold["terms"][0]["instance"] = "half"
def margin(d, deal=0, only=None): return EQ.pr["q64"].level(EQ.lifted(d, deal), dict(Ad=1, Rl=1), only)[0] - EQ.mg.yardstick(EQ.pr["q64"], False)
rest = [margin(bold, x, ("half", "stmsis-87")) for x in (0, 1)]
other = margin(next(x for x in EQ.rows if x["setting"]["row"] == 14), 0, ("mlwe-glaze87-late", "stmsis-87"))
check("the terms outside the core stand at %+.1f for a run and %+.1f for a deal, and at %+.1f for a run on row 14" % (*rest, other), ["%+.1f" % x for x in rest + [other]] == ["+2.5", "+4.5", "+2.5"])
joined, core = margin(bold), margin(bold, 0, "core")
shown = re.search(r"227\|0\.7\|17\|25.*flagged \S+ \S+ (\S+) ", read("variants/earned_join_costs.out")).group(1)
check("the bold row has %+.1f (variants/earned_join_costs.out: %s), its core alone %+.1f, so they take %.1f bit" % (joined, shown, core, core - joined), ["%+.1f" % x for x in (joined, core, core - joined)] == [shown, "+2.2", "+0.9"] and shown == "+1.3")
a, k = (3, 17, 25, 5), dict(pad=True)
sums = [log2(P*EQ.total(*a, 128, 64, **k)), log2(P*EQ.priced(a, k)) - 64]
lo, hi = 64.0, 260.0
while hi - lo > .001:
    mid = (lo + hi)/2
    lo, hi = (mid, hi) if P*EQ.total(*a, mid, 64, **k) < 1 else (lo, mid)
check("under (Q1), times the 2^%.2f sets: the terms in queries 2^%.2f, with the searches 2^%.2f, the first void from 2^%.2f queries" % (log2(P), *sums, lo), -35.85 < sums[0] < -35.8 and -33.7 < sums[1] < -33.6 and int(10*lo) == 1638)

print("7. rime-earned-properties.md, section 8, state and set-up: ML-KEM-1024 for 2^10 devices at 17 of 25 after falls, from the reserves of margins/tables.out")
reserve = [float(x) for x in re.search(r"\| ML-KEM-1024 \| \+\S+ \| \+\S+ \| \S+ \| (\S+) \| (\S+) \|", read("margins/tables.out")).groups()]
count = 10 + log2(9) + log2(P)
key = float(re.search(r"\| a 256-bit key \|.* (\S+) \|", read("margins/tables.out")).group(1))
check("less the %.2f bits of devices, holders and sets: %+.1f and %+.1f at the depths 2^40 and 2^64, where the reserve is that of a 256-bit key (%+.1f)" % (count, *[x - count for x in reserve], key),
      [round(x - count) for x in reserve] == [18, -3] and key == reserve[1])
print("%d of %d checks hold" % (sum(ok), len(ok)))
sys.exit(0 if all(ok) else 1)
