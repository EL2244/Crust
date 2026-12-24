"""Bytes and life on one plane: helped Whiteout, the smoothed rounding, the capped window and their rivals under the same cap.

Run: python3 longer_caps.py
It serves ideas/across/longer-caps.md. All bytes are kB from the busiest party in eight rounds or fewer after
the message, but for rivals whose rounds are printed. Rivals come from _capped_level_rows.json (capped_level.py) and from the outputs and stored rows of the
scripts named below, the smoothed rounding from smoothed_table.out, and margins of the window from _window_rows.json. A rival with no row at a cap takes
its next row above. Rows of rivals under a cap are estimates by each design's model.
A rival is written if a note states its form at that row, with a proof or a sketch, and unwritten if only its model is sized for the cap or takes a centred row.
Keys of g are shared by each g holders, and seeds by each N - f. The rivals are Rime and its ramp, tests on masked sums and beside dealt noise, Glaze, Pingo, Moulin,
Frazil, Nunatak and Graupel in the forms that the tables name. Rime under two counts stands here at 17 signers alone (rime_capped_any.py and rime_levers_costs.py price
its other rows). So a cell shows where a rival sends less than a flooded signer, and it does not show that a flooded signer sends least.
"""
import json
import re
import sys
from math import ceil, log2
from pathlib import Path

import _capped_joint_glaze as GL
import _whiteout_helped as FH
import _rounding_costs as CE

HERE, OK, checks, KEYS = Path(__file__).resolve().parent, 0.976, [], ("keys of 2", "keys of 3", "keys of 7", "seeds")
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)
P = json.loads((HERE / "_window_rows.json").read_text())
RIV = [(st, rung, name, w, {x[0]: x[1:] for x in v}) for st, rung, name, w, v in json.loads((HERE / "_capped_level_rows.json").read_text())]
# Helped Moulin on lines is written for pair keys, which all holders have
RIV += [("13 of 25", 2, "helped Moulin on lines, pair keys", 1, v) for st, rung, name, w, v in RIV if st == "13 of 25, keys of 2" and "on lines" in name]
out = lambda name: (HERE / name).read_text()
def read(name, pattern, after=""):
    """The numbers that the groups of pattern find in the output of another script, below the text after."""
    return [float(x) for x in re.search(pattern, out(name).split(after, 1)[1] if after else out(name), re.M).groups()]
# Nunatak on cores in three stages and batches of 32, at any cap; at f = 8 packed, with nine in turns among 17
for st in ("3 of 5", "4 of 7", "5 of 9", "7 of 13", "9 of 17", *("13 of 25, " + k for k in KEYS), *("17 of 25, f 8, " + k for k in KEYS if k != "keys of 7")):
    k = st.split(", ")[-1] if "25" in st else "seeds"; k = "all seeds" if k == "seeds" else k
    row = "8 corrupt of 25, packed, %s, nine in turns among 17" % k if "f 8" in st else st.split(",")[0] + ", " + k
    RIV.append((st, 2, "Nunatak on cores", 1, {64: read("nunatak_cores_costs.out", r"^ +%s \|[^|]*\| (\d+)/\d+, \S+ s, (\S+) rounds" % row)}))
# Pingo in eight rounds with no cap, and at 17 of 25 for 2^28 and 2^38 attempts, read as 2^20 and 2^30 signatures as 2^72 is read as 2^64
for st, rung, row in (("5 of 7, f 2", 2, "planes 5 of 7, 2, 3"), ("9 of 13, f 4", 2, "cover 9 of 13, 4, 9"), ("5 of 7, f 2", 3, "ramp 5 of 7, 2, 3"), ("9 of 13, f 4", 3, "ramp 9 of 13, 4, 7"), ("17 of 25, f 8", 3, "ramp 17 of 25, 8, 17")):
    v = {64: read("pingo_costs.out", r"^%s \|.*\n +\S+ \S+ \S+ (\S+) \|" % row) + [8]}
    if "25" in st: v.update({c: read("wider_check_levers.out", r"^17 of 25, 8 corrupt \| %d \|.*; (\S+)$" % (c + 8), "\n3. ") + [8] for c in (20, 30)})
    RIV.append((st, rung, "Pingo", 1, v))
# Pingo with helpers ahead on a ramp, for any set: the rows of its proof for 2^44 attempts, at the signatures that they serve, and from 5 of 9 on the model of term_rivals.py at 2^20, 2^24 and 2^30.
# Tests beside dealt noise: the rows with tables (capped_noise.py).
TR = json.loads(out("_term_rivals_rows.json"))
tables = {(st, int(c)): float(x) for st, c, x in re.findall(r"(\d+ of \d+), 2\^(\d+): \d+, (\d+)", re.search(r"^kB of a signer within 4 and 8 rounds.*", out("capped_noise.out"), re.M)[0])}
PROVED, MODEL = {}, {}
for T, N in ((3, 5), (4, 7), (5, 9), (7, 13), (9, 17), (13, 25)):
    st = "%d of %d" % (T, N); v = next((v for k, v in TR.items() if k.startswith("helped, T answer|%s|Pingo with helpers ahead" % st) and "one set" not in k), [])
    proved = {}; plain, centred = ({c: [y[i], 8] for c, y in zip((20, 24, 30), v)} for i in (0, 1))
    if T < 13:
        row = re.search(r"^ +ramp %s, %d active \|.*" % (st, T), out("sized_pingo_helped.out").split("\n4. Ahead")[1], re.M)[0]
        kb, life = min((max(float(s), float(h)), float(x)) for r, s, h, x in re.findall(r", (\d+): [^>]*> (\S+), (\S+); \S+ \(\S+ \S+ ([\d.]+)\)", row) if int(r) <= 8)
        proved[int(life)] = PROVED[st] = [kb, 8]
        if v: MODEL[st] = v[3][0], v[2][0]
    at = st + ", seeds"*(T == 13)      # its masks take a seed for each set of N - f holders
    RIV += [(at, 3, "Pingo with helpers ahead", 1, proved), (at, 3, "Pingo with helpers ahead, sized for the cap", 0, plain), (at, 3, "Pingo with helpers ahead, centred", 0, centred)]
    RIV += [(st, 3, "dealt noise", 0, {c: [x, 8] for (s, c), x in tables.items() if s == st})]
# Frazil, on rung 1 and with no cap: with few signers in five rounds (7 of 13 by the model of moulin_alone_costs.py), on slots in 3.5 rounds, and for large groups at the rounds of its rows
FEW = {"__file__": str(HERE / "moulin_alone_costs.py"), "__name__": "few"}
exec(out("moulin_alone_costs.py").split('\nprint("1. Controls")')[0], FEW)
few = lambda T, rounds=5: FEW["best"](FEW["alone"](2*T - 1, T - 1, T, 1, 1, ["3", "3s"]), rounds)["top"]
RIV += [(st + ", seeds"*(st == "13 of 25"), 1, "Frazil with few signers", 1, {64: read("moulin_alone_costs.out", r"^ +%s \| \S+ \S+ \S+ (\d+)/" % st, "\n3. ") + [5]}) for st in ("3 of 5", "5 of 9", "9 of 17", "13 of 25")]
RIV += [("7 of 13", 1, "Frazil with few signers", 1, {64: [few(7), 5]})]
large = read("tables_few_costs.out", r"^ +13 of 25, 1 slots: (\d+); \d+ at (\S+); (\d+); \d+ at (\S+);")
RIV += [("13 of 25, " + k, 1, "Frazil for large groups", 1, {64: v}) for k, v in (("keys of 2", large[:2]), ("keys of 3", large[2:]), ("keys of 7", large[2:]))]
RIV += [("17 of 25, f 8, keys of %d" % g, 1, "Frazil for large groups", 1, {64: read("tables_large_costs.out", r"^ +17 of 25, .*keys of %d \S+ \| (\d+) \S+ at (\S+)" % g)}) for g in (2, 3)]
RIV += [(st, 1, "Frazil", 1, {64: read("moulin_tables_costs.out", r"^ +%s corrupt \| \S+ \S+ (\d+)/" % row, "\n2. ") + [3.5]}) for st, row in (("5 of 7, f 2", "5 of 7, 2"), ("9 of 13, f 4", "9 of 13, 4"), ("17 of 25, f 8, seeds", "17 of 25, 8"))]
# Rime under two counts at 17 signers and 2^20, with machinery on rung 1
two = {r: read("rime_capped_costs.out", r"^rung %d\|17 \|.*?\b20: (\S+) " % r)[0] for r in (2, 3)}
RIV += [("17 of 17, transfers", 2, "Rime under two counts, stock pieces", 1, {20: [two[2], 8]}), ("17 of 17, transfers", 3, "Rime under two counts", 1, {20: [two[3], 8]})]
SM = {}
for line in (HERE / "smoothed_table.out").read_text().splitlines():
    m = re.match(r"(.*?) \| engines (.*?) \|", line)
    if m:
        for rung, life, kb in re.findall(r"rung (\d): .*?([\d,]+) signatures, kB ([\d.; ]+),", line):
            for e, x in zip(m[2].split("; "), kb.split("; ")): SM[m[1], e, int(rung)] = (int(life.replace(",", "")), float(x))
# label, T, N, f, engine, row of the smoothed rounding, settings of the rivals
SET = [("2 of 3, pair seeds", 2, 3, 1, "three", "2 of 3, pair seeds", ["2 of 3"]), ("2 of 3, own pieces", 2, 3, 1, "three, own", "2 of 3, own pieces", ["2 of 3"])]
SET += [(s, T, 2*T - 1, T - 1, s, s, [s]) for T in (3, 4, 5, 7, 9) for s in ["%d of %d" % (T, 2*T - 1)]]
SET += [("13 of 25, " + k, 13, 25, 12, "13 of 25, " + k, "13 of 25", ["13 of 25", "13 of 25, " + k]) for k in KEYS]
SET += [(s, T, N, f, s, s, [s]) for s, T, N, f in (("5 of 7, f 2", 5, 7, 2), ("9 of 13, f 4", 9, 13, 4))]
SET += [("17 of 25, f 8, " + k, 17, 25, 8, "17 of 25, f 8, %s, packed 5" % k, "17 of 25, f 8", ["17 of 25, f 8", "17 of 25, f 8, " + k]) for k in ("keys of 2", "keys of 3", "seeds")]
S = {s[0]: s for s in SET}
_w = {}
def wcost(engine, m):
    if (engine, m) not in _w:
        f = (lambda lean: CE.three_window(m, engine != "three", lean=lean)) if engine.startswith("three") else (lambda lean: CE.window(CE.SET[engine], m, lean=lean))
        a = f(True); a = a if a["rounds"] <= 8.1 else f(False); _w[engine, m] = (a["kB"], a["rounds"])
    return _w[engine, m]
share = lambda s: 1/3 if s[4] == "three" else (s[2] - s[3])/s[2]
life_a = lambda s: share(s)*P["rung2"]["full_life"]*OK
def form_b(s, cap):
    rows = [r["m"][str(min(27, max(19, ceil(log2(1.25*2**cap/OK)))))] for r in P["rung3"] if r["a20"] < 5 and share(s)*r["full_life"]*OK >= 2**cap]
    return wcost(s[4], min(rows))[0] if rows else None
past = lambda y, top=GL.RANGE: len(y) > 2 and y[2] > top
def rival(names, rung, cap, written):
    """The least rival at this cap or the next one above. A row of Glaze past the range of its proof (B over 0.157) counts as unwritten."""
    c = []
    for st, r, name, w, v in RIV:
        k = min((x for x in v if x >= cap), default=None)
        if st in names and r <= rung and k and bool(w and not past(v[k])) == written: c.append((v[k][0], name + ", past its range"*past(v[k]), v[k][1]))
    return min(c, default=(None, "", 0))
least = lambda names, rung, cap: min(x[0] for x in (rival(names, rung, cap, w) for w in (True, False)) if x[0])
helped = lambda s, rung: (FH.life("one challenge, rung %d" % rung, s[2], s[3]), FH.sent("one challenge, rung %d" % rung, s[2], s[1], f=s[3])[0]/1e3)
smooth = lambda s, rung: SM[s[5], s[4], rung]
fmt = lambda x: "-" if x is None else "%.0f" % x if x >= 9.95 else "%.1f" % x
show = lambda x: "%s %s%s" % (x[1], fmt(x[0]), " (%.0f rounds)" % x[2] if x[2] > 8.1 else "") if x[0] else "-"
if __name__ == "__main__":
    check("control: the window sends 79 kB with stages and 83 in eight rounds at 5 of 9", round(CE.window(CE.SET["5 of 9"], 196)["kB"]) == 79 and round(wcost("5 of 9", 196)[0]) == 83)
    check("control: each price of the window takes 8.1 rounds or fewer", all(wcost(s[4], m)[1] <= 8.1 for s in SET for m in (196, 119, 90)))
    slack = [(float(b), max(float(x), float(y))) for b, x, y in re.findall(r"^ +(0\.\d+) \| (-[\d.]+) \| (-[\d.]+),", (HERE / "vole_relation.out").read_text(), re.M)]; covers = lambda top: all(x < -165 for b, x in slack if b <= top)
    check("the range of Glaze's proof ends at B = %.3f, where vole_relation.py keeps the failure of an honest proof under 2^-165; control, a range up to 0.16 (seen to fail)" % GL.RANGE, max(b for b, x in slack if x < -165) == GL.RANGE and covers(GL.RANGE) and not covers(.16))
    stored = {st: v[64][0] for st, r, name, w, v in RIV if name == "Frazil with few signers"}
    check("the model of Frazil with few signers gives %.1f kB at 7 of 13, and returns the stored rows for 5 of 9 and 9 of 17; control, in 4.2 rounds it misses them (seen to fail)" % few(7), all(round(few(T)) == stored[k] != round(few(T, 4.2)) for T, k in ((5, "5 of 9"), (9, "9 of 17"))))
    low = [[100*(1 - MODEL[k][i]/PROVED[k][0]) for k in MODEL] for i in (0, 1)]
    check("Pingo with helpers ahead sends %s kB on the rows of its proof from 3 of 5 to 9 of 17, and from 5 of 9 on, at 2^44 attempts, the model for caps lies up to %.0f%% under them; control, its rows for 2^30 lie up to %.0f%% under (seen to fail)" % (", ".join("%.1f" % y[0] for y in PROVED.values()), max(low[0]), max(low[1])), max(map(abs, low[0])) < 7 < max(low[1]) and {"5 of 9", "7 of 13", "9 of 17"} <= set(MODEL))
    print("\nrung 2: setting | helped | smoothed | window, stock form | written rival at 2^19; 2^22 | unwritten at 2^19; 2^22")
    lead2 = {}
    for s in SET:
        w = wcost(s[4], 196)[0]; a, b = rival(s[6], 2, 22, True), rival(s[6], 2, 22, False); lead2[s[0]] = (a[0]/w, least(s[6], 2, 22)/w)
        print(f"{s[0]} | {helped(s, 2)[0]:,.0f}; {helped(s, 2)[1]:.1f} | {smooth(s, 2)[0]:,}; {fmt(smooth(s, 2)[1])} | {life_a(s)/1e6:.2f} M; {fmt(w)} | {show(rival(s[6], 2, 19, True))}; {show(a)} | {show(rival(s[6], 2, 19, False))}; {show(b)}")
    print("\nrung 3: setting | helped | smoothed | window at 2^22 to 2^25 | written rival at the same caps | unwritten")
    lead3 = {}
    for s in SET:
        w = [form_b(s, c) for c in (22, 23, 24, 25)]; a, b = ([rival(s[6], 3, c, x) for c in (22, 23, 24, 25)] for x in (True, False))
        lead3[s[0]] = [(x[0]/v, least(s[6], 3, c)/v) if v else (0, 0) for c, v, x in zip((22, 23, 24, 25), w, a)]
        print(f"{s[0]} | {helped(s, 3)[0]/1e6:.2f} M; {helped(s, 3)[1]:.1f} | {smooth(s, 3)[0]/1e6:.2f} M; {fmt(smooth(s, 3)[1])} | {'; '.join(map(fmt, w))} | {'; '.join(map(show, a))} | {'; '.join(map(show, b))}")
    print("\nthe window at margins 196, 119 and 90 in eight rounds:", "; ".join(f"{s[0]}: " + ", ".join(fmt(wcost(s[4], m)[0]) for m in (196, 119, 90)) for s in SET))
    print("\nall but one corrupt: makers, machinery | helped | smoothed: lives on rungs 2 and 3, kB | window: life of the stock form, kB | rivals")
    U = {}
    for name, N, row, div in (("17 of 17", 17, "17 of 17", 1), ("17 of 25", 25, "17 of 17", 9), ("17 of 25, all prepare", 25, "17 of 25, f 16, all make pieces", 1)):
        n = 25 if "all" in name else 17; sh = (n - 16)/n/div; base = name[:8]
        for mach, eng, key in (("transfers", "ot", "transfers"), ("silent squares", "squares", "ring")):
            sm = [(SM[row, eng, r][0]/div, SM[row, eng, r][1]) for r in (2, 3)]
            w = 1e3*(CE.ot_window(17, 196)[0] if eng == "ot" else (CE.squares(17, "window") + .006)/(OK*CE.lowpass(32*196 + 256))); U[name, mach] = (sm, sh*P["rung2"]["full_life"]*OK, w)
            caps = [max(14, ceil(log2(x))) for x in (sm[0][0], sm[1][0], U[name, mach][1])]
            riv = "; ".join(f"rung {r}, 2^{c}: {show(rival([base + ', ' + key], r, c, True))}, {show(rival([base + ', ' + key], r, c, False))}" for r, c in zip((2, 3, 2), caps))
            print(f"{name}, {mach} | " + ", ".join(f"{FH.life('one challenge, rung %d' % r, n, 16, N, 64 if n > 17 else 1):,.0f}" for r in (2, 3)) + f" | {sm[0][0]:,.0f}, {sm[1][0]:,.0f}; {sm[0][1]:,.0f} | {U[name, mach][1]:,.0f}; {w:,.0f} | {riv}")
    print("Graupel with no key cycle:", show(rival(["17 of 25, FHE"], 2, 22, True)))
    print("\nall answer: setting | rung | all-live at the caps, plain and centred | the window when all sign")
    A = {}
    for st, eng, rung in (("4 of 7", "7 of 7, f 3", 2), ("5 of 9", "9 of 9, f 4", 2), ("5 of 9", "9 of 9, f 4", 3), ("7 of 13", "13 of 13, f 6", 3), ("13 of 25", "25 of 25, f 12, seeds", 3)):
        s = (st, 0, *S[st if st in S else st + ", seeds"][2:4], eng); caps = (22,) if rung == 2 else (23, 24, 25)
        rows = [[v[c][0] for c in caps] for x, r, name, w, v in RIV if x == st + ", all answer" and r == rung]; A[st, rung] = (rows, [wcost(eng, 196)[0] if rung == 2 else form_b(s, c) for c in caps])
        print(st, "|", rung, "|", " and ".join("; ".join(map(fmt, r)) for r in rows), "|", "; ".join(map(fmt, A[st, rung][1])))
    print("the window when all 13 sign, rung 2:", fmt(wcost("13 of 13, f 6", 196)[0]))
    print()
    check("rung 2: below four corrupt, written rivals send less than the window", all(lead2[s[0]][0] < 1 for s in SET if s[3] < 4))
    check("rung 2: a form of Frazil sends half of the window at 9 of 13, and among 25 it sends 15% less or better, but on keys of seven, where it is priced on keys of three", .45 < lead2["9 of 13, f 4"][1] < .55 and all(lead2[k][0] < .86 for k in lead2 if "of 25" in k and k != "13 of 25, keys of 7"))
    over = {k: [PROVED[k][0]/form_b(S[k], c) for c in (23, 24, 25)] for k in ("7 of 13", "9 of 17")}
    check("rung 3: on the row of its proof Pingo with helpers ahead sends %.2f, %.2f and %.2f times what the window sends at 2^23 to 2^25 for 7 of 13, and %.2f, %.2f and %.2f for 9 of 17; sized for the cap it sends less than the window in all six cells" % (*over["7 of 13"], *over["9 of 17"]),
          all(v[min(x for x in v if x >= c)][0] < form_b(S[k], c) for k, r, name, w, v in RIV if k in over and name.endswith("sized for the cap") for c in (23, 24, 25)))
    check("rung 3: a rival sends less than the window up to 9 of 17, at 5 of 7 and at 9 of 13", all(max(x[1] for x in lead3[k]) < 1 for k in lead3 if "of 25" not in k))
    check("rung 3: at 17 of 25 with 8 corrupt Pingo sends less on all keys and at each cap", all(x[0] < .8 for k in lead3 if k.startswith("17 of 25") for x in lead3[k]))
    ot = {name[20:]: v for st, r, name, w, v in RIV if name.startswith("Glaze on transfers")}; sm = U["17 of 17", "transfers"][0][0][1]
    print("Glaze on transfers at 17 of 17, kB at 2^17, 2^19, 2^20 and 2^22:", "; ".join("%s %s" % (k, ", ".join(fmt(v[c][0]) for c in (17, 19, 20, 22))) for k, v in ot.items()))
    check("unaided: at 17 of 17 Glaze on transfers sends two fifths less than the smoothed rounding at 2^17 on pools of 10,000, under half from 20,000 on, and under a sixth of the window", .57 < ot["pools of 10,000"][17][0]/sm < .63 and ot["pools of 20,000"][17][0] < sm/2 and 6*ot["pools of 10,000"][19][0] < U["17 of 17", "transfers"][2])
    check("unaided: at 2^20 it sends a fifth less than the smoothed rounding on pools of 10,000, and Rime under two counts sends under half on either rung", .77 < ot["pools of 10,000"][20][0]/sm < .83 and all(v[20][0] < sm/2 for st, r, name, w, v in RIV if name.startswith("Rime under two counts")))
    check("unaided: at 2^20 Rime under two counts on stock pieces sends less than Glaze on transfers on pools of 20,000, and more than it on long pools", ot["long pools"][20][0] < two[2] < ot["pools of 20,000"][20][0])
    check("unaided, rung 4a: Graupel sends less than both forms, and on rung 3 a rival on the ring sends less than the smoothed rounding", rival(["17 of 25, FHE"], 2, 22, True)[0] < 20 and all(U[k, "silent squares"][0][0][1] > least([k + ", ring"], 3, b) for k, b in (("17 of 17", 20), ("17 of 25", 17))))
    beyond = lambda top: ["%s, %s at 2^%s" % (st, name, ", ".join(str(c) for c in v if past(v[c], top))) for st, r, name, w, v in RIV if any(past(y, top) for y in v.values())]
    print("rows of Glaze past its range:", "; ".join(beyond(GL.RANGE)))
    at = {(st, name): v for st, r, name, w, v in RIV}; near = [at["17 of 25, ring", "Glaze, centred"][c] for c in (14, 16, 17)]; held = at["17 of 25, ring", "Glaze, centred, held to its range"][17]
    check("unaided: the cells of 220 to 268 kB at 17 of 25 all lie past the range; control, a line at 0.166 misses two of them (seen to fail)", all(map(past, near)) and sum(past(y, .166) for y in near) == 1)
    check("unaided: held to its range Glaze with a centred row sends %.0f kB at 17 of 25 on rung 3, still less than the smoothed rounding" % held[0], not past(held) and held[0] < U["17 of 25", "silent squares"][0][1][1])
    check("all answer: the all-live signer sends less on rung 3 and at 7 parties, and about as much at 9 on rung 2", all(max(a/b for a, b in zip(A[k][0][0], A[k][1])) < 1 for k in A if k != ("5 of 9", 2)) and A["5 of 9", 2][0][1][0] < A["5 of 9", 2][1][0] < A["5 of 9", 2][0][0][0])
    check("control: no form of ours serves 2^23 on rung 2", all(max(life_a(s), smooth(s, 2)[0], helped(s, 2)[0]) < 2**23 for s in SET))
    print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
