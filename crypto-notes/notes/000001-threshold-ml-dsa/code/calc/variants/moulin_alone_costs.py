"""Prices of the form in which f + 1 to 2f named signers sign alone (proofs/frazil-alone.md), on the counts of moulin_tables_costs.py.

Run:  python3 moulin_alone_costs.py              (about a minute)
      python3 moulin_alone_costs.py --controls   halves the deposits for a nonce; the first check must then fail

An entry gives kB sent by the busiest party (by a signer, by a helper) / kB received by a signer, for a later signature, at a mean number of rounds.
The blind lasts, so only a first batch carries the deposit for it. Helpers take turns from batch to batch, and a first batch has one panel of them.
"""
import contextlib
import io
import sys
from pathlib import Path

HERE, HALF = Path(__file__).resolve().parent, 2 if "--controls" in sys.argv else 1
sys.argv = sys.argv[:1]
exec((HERE / "moulin_tables_costs.py").read_text().split('\nprint("1. Controls")')[0])
text, K = (HERE / "moulin_tables_constants.py").read_text(), {"__file__": str(HERE / "moulin_tables_constants.py"), "__name__": "constants"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(text.split('print("1. The prime')[0], K)
    exec(next(x for x in text.splitlines() if x.startswith("ld = ")), K)
    exec("def coin" + text.split("def coin")[1].split('print("\\n4. The test')[0], K)
K["DIGITS"][64] = ((4, 25), (4, 29), (4, 33), (4, 37))
# rows: the tables of row 3 or of row 2s, read modulo P, with fewer cells
FORMS = {"3": ("3", 128, 4), "3s": ("2s", 32, 1), "3t": ("2s", 64, 2), "3u": ("2s", 16, 1)}
ROWS = {x: dict(row=x, G=G, level=K["ROW"][t][11], n=17, k=K["ROW"][t][4], v=float(K["ROW"][t][2]), s=(float(K["ROW"][t][6]), float(K["ROW"][t][8]))) for x, (t, G, _) in FORMS.items()}
geo = lambda x, n0: K["geometry"]((3,) + K["ROW"][FORMS[x][0]][1:9] + FORMS[x][1:] + K["ROW"][FORMS[x][0]][11:], n0)
NONCE = 256 * EP // HALF


def plans(p, four):
    """Means for one list: rounds after List, kits, opens, bodies, steps with bodies."""
    for a in range(1, 7):
        q, n = (1 - p) ** a, 1 / (1 - (1 - p) ** a)
        if not four:
            yield f"{a} a step", 2 * n, a * n, 0, a * n, n
            yield f"{a} a step, masks ahead", 1 + n, a * n + a, 0, a * n, n
            continue
        yield f"{a} a step", 3 * n, a * n, a * n, a * n, n
        yield f"{a} a step, the next masks on Answer", 1 + 2 * n, a * n + a, a * n, a * n, n
        yield f"{a} a step, two steps ahead", 2 + n, a * n + 2 * a, a * n + a, a * n, n
        for b in range(1, 5):
            r = (1 - p) ** b
            m = 1 / (1 - q * r)
            yield f"{a}, then {b} one step behind", m * (3 + q), m * (a + b), m * (a + b), m * (a + q * b), m * (1 + q)


def alone(M, f, T, slots, four, names, depth="deep", size=36, short=EP, first=0):
    show, keys, out, H = 1 / slots if slots > 1 else (2 * f + 1) / M, comb(M - 1, f), [], 2 * f + 1 - T
    size, wide8 = first or slots * round(size / slots), M + slots > 32
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if wide8 else (0.38e-9, 1.04e-9, 7e-9)
    t16, point = t16 if M > 3 * f else t32, 3680 / (T - f)
    EK = 32 if wide8 else 33      # bytes of an element of the check field, at 256 or 260 bits
    for x in names:
        row, (gates, extra) = ROWS[x], GATES[depth]
        G, n, bits = row["G"], 17, nonce_bits(17, gates) - 1280 * (x != "3")
        kg, kl, kp = KIT[G]
        kit, products = kg + kl + 22, sum(c * (g + extra) for (c, _), g in zip(PARTS, gates))
        work = (bits + 1280 * 74 + 1536 * 63 + 256 * n) * keys / CO.AES + keys * (2560 * t32 + (1280 * 3 + 1536 * 6) * t16 + 3072e-9) + 2816 * 16e-6
        for T1 in range(f + 1, min(M, f + 6) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, M}):
                for r in (11, 12, 13):
                    test, fit = chances(row, M, f, T1, T2, r, 0)[:2]
                    if fit < 0.8 or T2 > M:
                        continue
                    for late in (0,):
                        for plan, rounds, kits, opens, bodies, steps in plans(test, four):
                            lists, a = 1 / fit, 1 / (test * fit)
                            if first:
                                if plan != f"{first} a step" or late:
                                    continue
                                lists, a, kits, opens, bodies, steps = 1, first, first, first * four, first, 1
                            kits, opens, bodies, steps, rounds = (v * lists for v in (kits, opens, bodies, steps, rounds + 1 + late))
                            online = lists * (64 + EK + T * EK) + 7 * kits + short * (opens if four else kits) + EK * opens + steps * T * EP + bodies * (1 + four) * T * EK + (lists if late else bodies) * point
                            each = EP * T + EK * (G + 2 * T) if four else 2 * EP * T + EK * G * T
                            dep = a * (NONCE + bool(first) * 128 * EP / size) * short / EP + kits * (short + each) + lists * EK * (1 + (1 if four else 3) * T)
                            one = ring_check(M, f, slots, size * (products + kits / a * kp), 22, size * (2816 * 7 + kits / a * 40))
                            base = bool(first) * a * 32 * n * ((2 * f + 1) / M - show) + a * bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * one["sent"]
                            all_, cap, dh = a * (3680 * T1 + 192 * r * T2), a * (3680 + 192 * r), dep * H / (M - T)
                            lo, hi = max(0, a * (3680 * max(T1 - T, 0) + 192 * r * max(T2 - T, 0)) / (M - T)), a * (3680 * min(T1, M - T) + 192 * r * min(T2, M - T)) / (M - T)
                            y = min(hi, max(lo, (T * (online - dh) + all_) / M))
                            sg, hp = base + online + (all_ - (M - T) * y) / T, base + dh + y
                            fixed = base + level(((T, online), (H, dep), (M - T - H, 0)), a * 3680, a * 192 * r, T1, T2)      # one panel: Commit goes first to the preparers outside it
                            top = fixed if first else max(sg, hp)      # one batch has one panel, so no turns
                            elems = kits * (4 + (5 if four else 4) * T) + lists * (5 + (2 if four else 3) * T)
                            secs = a * work + kits * keys * ((kit + 700) / CO.AES + 40 * t32) + a / size * (one["stream"] / CO.AES + one["secs"]) + keys * tk * elems
                            out.append(dict(top=top / 1e3, turns=max(sg, hp) / 1e3, least=(base + dep) / 1e3, signer=sg / 1e3, helper=hp / 1e3, fixed=fixed / 1e3, rounds=rounds, after=online / 1e3, secs=secs, dep=dep / 1e3, profile=(x, T1, T2, r, late), signs=(1 - (1 - test) ** first) * fit,
                                            down=(a * (bits / 8 + 2688 + one["down"] / size) + kits * kit / 8 + 100 * kits + 200 * lists) / 1e3,
                                            at=f"row {x}, panels {T1} and {T2}, {r} digits, test {test:.3f}, format {fit:.3f}; {plan}; {a:.2f} attempts, {bodies:.2f} bodies, {kits:.2f} kits"))
    return out


def best(res, at):
    x = pick(res, at, "top")
    return x and dict(x, text="%.0f/%.0f" % (x["top"], x["down"]))


SIZES = (("2 of 3", 3, 1, 2, 1), ("3 of 5", 5, 2, 3, 1), ("5 of 9", 9, 4, 5, 1), ("9 of 17", 17, 8, 9, 1), ("13 of 25", 25, 12, 13, 1), ("3 of 7, 2 corrupt, three slots", 7, 2, 3, 3),
         ("4 of 10, 3 corrupt, four slots", 10, 3, 4, 4), ("5 of 13, 4 corrupt, five slots", 13, 4, 5, 5), ("9 of 25, 8 corrupt, nine slots", 25, 8, 9, 9), ("13 of 25, 8 corrupt, nine slots", 25, 8, 13, 9))
print("1. Controls")
check(f"a helper deposits {NONCE / 1e3:.1f} kB for a nonce, printed 9.5 for Serac", abs(NONCE / 1e3 - 9.5) < 0.05)
if HALF > 1:
    sys.exit(len(bad) != 1)
rng, p = np.random.default_rng(2), 0.55
at = rng.geometric(p, 400000) - 1
sim, got = (4 * (at // 5) + 3 + (at % 5 >= 3)).mean(), next(r for s, r, *_ in plans(p, 1) if s == "3, then 2 one step behind")
check(f"three, then two one step behind, at 0.55: {sim:.3f} rounds after List by simulation, {got:.3f} by the formula", abs(sim - got) < 0.01)
x, y = (alone(3, 1, 2, 1, 1, ["3s"], size=n) for n in (36, 72))
z = alone(3, 1, 2, 1, 1, ["3s"], first=3)[0]["dep"] - (3 * 256 * 37 + 3 * (37 * 3 + 33 * (32 + 4)) + 33 * 3) / 1e3
check(f"the deposits for a later signature do not read the size of the batch, and a first batch adds {z:.1f} kB for its blind", all(u["dep"] == v["dep"] for u, v in zip(x, y)) and abs(z - 4.736) < 1e-9)
print("\n2. Rows. Tables of | cells | for 3, 24,310 and 5,200,300 seeds: log2 of the chance beyond the far end, mean pass | log2 of the lack, of the coin's error and of eps_t")
GOOD = []
for x in FORMS:
    gs = [geo(x, n0) for n0 in (3, 24310, 5200300)]
    err = K["coin"](gs[0]["L"], *FORMS[x][1:])
    eps, holds = err + max(g["hid"] for g in gs), max(g["wrap"] for g in gs) < -160 and max(g["lack"] for g in gs) < 2.0 ** -68.1
    GOOD += [x] * (holds and eps < 2.0 ** -41)
    print(f"   {x}: {FORMS[x][0]} | {FORMS[x][1]} | " + "; ".join(f"{g['wrap']:.0f}, {g['mean']:.3f}" for g in gs) + f" | {log2(max(g['lack'] for g in gs)):.1f}, {log2(err):.1f}, {log2(eps):.1f}")
    if x == "3s":      # the loss at the printed bounds of the lemma on the tables: |N - 1| <= 2^-52 and a mean of Xi under 2^-61.4
        bits = [max(K["lost"](g, eps, 2.0 ** -52, 2.0 ** -61.4, 256, lv) for g in gs) for lv in (128, 192)]
        check("row 3s meets its printed bounds, eps_t <= 2^-42 and a far end under 2^-175, and loses %.2f and %.2f bit" % tuple(bits), eps <= 2.0 ** -42 and max(g["wrap"] for g in gs) < -175 and bits[0] < 0.71 and bits[1] < 0.96)
check("rows 3, 3s and 3t meet the bounds of the lemma on the tables, and 16 cells do not (control)", GOOD == ["3", "3s", "3t"])
GOOD = ["3", "3s"]
print("\n3. Four rounds at 4.1, 4.2, 4.5, 5 and 6 | three rounds at 3.2, 3.5 and 4")
over, short_of, moved = [], [], []
for name, M, f, T, slots in SIZES:
    four, three = alone(M, f, T, slots, 1, GOOD), alone(M, f, T, slots, 0, GOOD)
    print("  ", name, "|", ", ".join((best(four, r) or dict(text="-"))["text"] for r in (4.1, 4.2, 4.5, 5, 6)), "|", ", ".join((best(three, r) or dict(text="-"))["text"] for r in (3.2, 3.5, 4)))
    for form, res, r in ((1, four, 4.2), (0, three, 3.2)):
        x = best(res, r)
        over += [name] * bool(max(x["signer"], x["helper"]) > x["top"] + 1e-9)
        start = next(y for y in alone(M, f, T, slots, form, GOOD, "shallow", first=3) if y["profile"] == x["profile"][:4] + (0,))
        short_of += [name] * bool(start["top"] < start["least"] - 1e-9)
        moved += [slots > 1] * bool(abs(start["top"] - start["turns"]) > 0.01)
        print(f"      at {r}: {x['at']}; signer {x['signer']:.0f}, helper {x['helper']:.0f} ({x['fixed']:.0f} with no turns, {best(res, round(r + 0.3, 1))['fixed']:.0f} at {r + 0.3:.1f}), {x['after']:.1f} kB after the message, {x['dep']:.0f} kB of deposits from each helper of the panel, {x['secs']:.2g} core-seconds;"
              f" short circuits {best(alone(M, f, T, slots, form, GOOD, 'shallow'), r)['text']}; a first batch of three {start['top']:.0f}/{start['down']:.0f}, signs with {start['signs']:.2f}; a blind of half the length {best(alone(M, f, T, slots, form, GOOD, short=19), r)['text']}", flush=True)
check("on these lines no signer and no helper sends more than the busiest party", not over)
check(f"a first batch charges each helper of its panel all its deposits, which moves {len(moved)} lines, all on slots, from the mean over turns", not short_of and len(moved) == 10 and all(moved))
print("\n4. Serac in its first kind, by the model for blocks, at 4.2, 5, 7, 9 and 14 rounds")
B = {"__file__": str(HERE / "serac_blocks_costs.py"), "__name__": "blocks"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "serac_blocks_costs.py").read_text().split('\nprint("1. Controls')[0], B)
for x in ((7, 2, 3), (10, 3, 4), (13, 4, 5)):
    B["PK"]["FAM"].setdefault(x, B["PK"]["family"](*x))
for name, M, f, T, slots in SIZES[:1] + SIZES[5:8] + SIZES[9:]:
    res = B["sweep"](B["Slots"](M, f, T, slots), True, tops=("binary",), nonces=slots * round(34 / slots)) if slots > 1 else B["sweep"](B["Seeds"](M, f, T), True)
    print("  ", name, "|", ", ".join("%.0f/%.0f" % (y["kB"], y["down"]) for y in (B["at"](res, r) for r in (4.2, 5, 7, 9, 14))), flush=True)
sys.exit(1 if bad else 0)
