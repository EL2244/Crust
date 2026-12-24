"""Rows and costs of ideas/test-hidden/handed-nonces.md.

Run: python3 handed_costs.py              (about three minutes)
     python3 handed_costs.py --search     chooses the widths of each row afresh
     python3 handed_costs.py --controls   doubles the gates of each place of Frazil's nonce, lengthens Pingo's shift and changes the simulated pass rate; each check of section 1 must then fail
An entry gives kB sent by the busiest party, in the mean over turns, for a later signature, at a mean number of rounds after the message.
It takes the best of three sets of widths, chosen for 3.2, 3.1 and 5 rounds; sections 2 and 3 of the output print the one for 3.2. Up to 17 holders a set that misses a condition on sizes, moduli, scales or widths is left out, and the next one that is kept is printed and named.
A list has at most 64 positions and lies in one pool, so lists get short as a pool runs out. The step may follow the length of the list, and the last attempts of a pool may be dropped.
"""
import sys
from itertools import combinations

import _pingo as SC
from _handed import _fit
from _handed_prices import *

CONTROL, ROUNDS, failed = "--controls" in sys.argv, (3.1, 3.2, 3.5, 4.2, 5), []
num = lambda x, i=1: "-" if x is None else f"{x[i]:.0f}" if x[i] >= 99.5 else f"{x[i]:.1f}"
both = lambda x: x and (x[1] + x[2],)
best = lambda tables, r: min(filter(None, (at(x, r) for x in tables)), key=lambda x: x[1], default=None)
chosen = lambda g: "" if g["rounds"] == 3.2 else f"the set for {g['rounds']} rounds: "
run = lambda name, centred=False, **k: [schedules(ROWS[name], g["cell"], g["p"], g["c"], g["L"], g["p1"], g["p2"], **k) for g in sets(name, centred)]


def check(name, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", f"{name}: {found:.2f}, printed {printed}", flush=True)
    failed.extend([] if ok else [name])


def simulate(p, pool, longest, K, drop, pools=20000):
    """Lists, steps, bodies and masks ahead for each pass, by playing pools to their end."""
    rng, n = np.random.default_rng(2), np.zeros(5)
    for good in rng.random((pools, pool)) < p:
        at_ = 0
        while pool - at_ >= drop:
            size_ = min(longest, pool - at_)
            hit = int(good[at_:at_ + size_].argmax()) if good[at_:at_ + size_].any() else None
            steps = -(-size_ // K) if hit is None else hit // K + 1
            n += (1, hit is not None, steps, min(size_, K * steps), min(size_, K * (steps + 1)))
            at_ += size_ if hit is None else hit + 1
    return n / n[1]


print("1. Controls")
FZ["TWICE"] = 2 if CONTROL else 1
for M, f, T, slots, printed in ((4, 1, 3, 2, 59), (13, 4, 9, 5, 29), (5, 2, 5, 1, 109)):
    check(f"Frazil, {T} of {M} at 3.2 rounds", FZ["pick"](FZ["rows"](M, f, T, slots, 0), 3.2, "any")["any"], printed, 0.012)
for key, t, N, f, a, printed in (("ramp 5 7 3", 5, 7, 2, 3, 10.0), ("ramp 9 13 7", 9, 13, 4, 7, 17.7)):
    b, top, n, first, second = json.loads((HERE / "_pingo_rows.json").read_text())[key]
    check(f"Pingo, {t} of {N} at five rounds", at_rounds(SC.schedules(t, f, a, top * (1.1 if CONTROL else 1), HINTS(second) * z_rate(PS, first) - _fit.MARGIN, n), 5), printed, 0.01)
check("a chain of six at 0.35 on a list of 64, bodies", float(walks(0.35 * (1.2 if CONTROL else 1), 64)[3][63, 5]), round(6 / (1 - 0.65**6), 2), 0.005)
for p, pool, longest, K, drop in ((0.3, 36, 64, 6, 3), (0.1, 100, 16, 7, 1)):
    w, passes, *more = (x[drop - 1:] for x in walks(p, pool, longest))
    seen, model = simulate(p * (1.2 if CONTROL else 1), pool, longest, K, drop), [w @ x / (w @ passes[:, 0]) for x in [np.ones(len(w)), passes[:, 0]] + [x[:, K - 1] for x in more]]
    check(f"pass {p}, pools of {pool}, lists of {longest}, steps of {K}, under {drop} dropped: lists, steps, bodies and masks sum by simulation to", float(seen.sum() - 1), round(sum(model) - 1, 2), 0.005)
if CONTROL:
    sys.exit(len(failed) != 8)

print("\n2. Rows. setting, name, rung | cell, deviations, B, level, pass, format, attempts | sent at", ROUNDS, "| at 3.2: received, after the message, attempts made, bodies, seconds, seconds after the message, (form, step, masks ahead, least list)"
      " | received at 4.2 and 5 | sent plus received at 3.2 and 5 | pools of 4,096 at 3.2 and 5 | two rounds, estimate: sent at 2.15 and 2.25, received at 2.15")
cell = {}
for name, row in ROWS.items():
    for centred in (False, True):
        gs = sets(name, centred, "--search" in sys.argv)
        if not gs:
            print(f"{row[0]}, {name}{', centred' * centred}, {row[-1]} | no set of widths meets the conditions on sizes, moduli, scales and widths")
            continue
        g, main, large, pair = gs[0], run(name, centred), run(name, centred, pool=4096), [t for h in gs for t in two_rounds(row, h["cell"], h["level"], h["c"], h["L"], h["p1"], h["p2"], h["k0"])]
        cell |= {(name, centred, r): best(main, r) for r in ROUNDS} | {(name, centred, 2.15): best(pair, 2.15), (name, centred): 1 / (g["p"] * g["c"])}
        x, y = cell[name, centred, 3.2], cell[name, centred, 5]
        print(f"{row[0]}, {name}{', centred' * centred}, {row[-1]} | {chosen(g)}{g['cell']}, {list(g['dev'])}, {g['b']:.4f}, {g['level']:.3f}, {g['p']:.3f}, {g['c']:.3f}, {1 / (g['p'] * g['c']):.2f} | "
              + "; ".join(num(cell[name, centred, r]) for r in ROUNDS) + (f" | {num(x, 2)}, {num(x, 3)}, {x[5]:.2f}, {num(x, 6)}, {x[4]:.2f}, {x[7]:.2f}, {tuple(map(int, x[8:]))}" if x else " | -")
              + f" | {num(cell[name, centred, 4.2], 2)}, {num(y, 2)} | {num(both(x), 0)}, {num(both(y), 0)} | {num(best(large, 3.2))}, {num(best(large, 5))} | {num(best(pair, 2.15))}, {num(best(pair, 2.25))}, {num(best(pair, 2.15), 2)}", flush=True)
print("   lists of 32 in place of 64, at 3.1 and 3.2:", "; ".join(f"{x}: {num(best(run(x, longest=32), 3.1))}, {num(best(run(x, longest=32), 3.2))}" for x in ("7 of 10, covering", "9 of 13, 5 stock teams", "13 of 13, 5 stock teams")))

print("   Rows of teams, stock teams and settings A and B, to two places: row | attempts | 3.1 | 3.2 | 3.5 | 4.2 | 5 | centred: 3.2; 5 | received at 3.2 | after the message; seconds | two rounds, 2.15")
for name in [f"{t}, {k}" for k, ts in (("teams", ("3 of 4, 2", "5 of 7, 3", "7 of 10, 5", "9 of 13, 6", "11 of 16, 8")), ("stock teams", ("3 of 4, 2", "5 of 7, 3", "7 of 10, 4", "9 of 13, 5"))) for t in ts] + [x for x in ROWS if ROWS[x][0] == "A"] + [x for x in ROWS if ROWS[x][0] == "B"]:
    name = name.replace(", teams", " teams").replace(", stock", " stock")
    if cell.get((name, False, 3.1)):
        c, x = lambda r, centred=False: f"{cell[name, centred, r][1]:.2f}", cell[name, False, 3.2]
        print(f"   {name} | {cell[name, False]:.2f} | " + " | ".join(map(c, ROUNDS)) + f" | {c(3.2, True)}; {c(5, True)} | {x[2]:.2f} | {x[3]:.2f}; {x[4]:.2f} | {c(2.15)}")

print("\n3. Parts, in bytes. name | a pool: sent by an active party, by another, received; on a frame the same | an attempt: entries, high part of the nonce, cells; received | a kit: sent, received, kept | the point"
      " | kept for an attempt: by a preparer, with U formed ahead, by the coordinator; kept for a pool or frame | a pool of 1,000: core-minutes, MB kept, MB sent by an active party | the set-up"
      " | a first signature on a pool of K attempts and kits in one list: K, sent by an active party, received, chance that it signs; sent and received if U opens under a mask in place of the products (estimate)")
SP = {"combinations": combinations}
exec("def family" + (HERE / "seed_packed_costs.py").read_text().split("\ndef family")[1].split('\nprint("1. Families')[0], SP)
for name, row in ROWS.items():
    gs, (_, N, M, T, f, n) = sets(name, False), row[:6]
    if not gs:
        print(f"{name} | no set of widths meets the conditions on sizes, moduli, scales and widths")
        continue
    g, covers = gs[0], SP["family"](N, f, row[10])[1] * (row[10] - 1) if row[10] > 1 else 0      # a key for covers has slots + 1 holders, and its maker sends it to all but two of them
    x, idle = (parts(row[:6] + (load,) + row[7:], g["cell"], g["L"], g["p1"], g["p2"], 1000) for load in (1, 0))
    K = ceil(log(0.1) / log(1 - g["p"]))
    y, batch = parts(row[:6] + (1,) + row[7:], g["cell"], g["L"], g["p1"], g["p2"], K), ring_check(M, f, row[10], K * KIT[128][2], 22, K * 40)
    up = y["fixed"][0] + K * (y["attempt"][0] + x["gates"] * x["show"] / 8 + 9 + T * x["E"] + x["point"]) + batch["sent"] + 64 + T * x["E"] + (f + 1) * 36
    down, rest_ = y["fixed"][1] + K * (y["attempt"][1] + x["gates"] / 8 + 109) + batch["down"], x["point"] + 192 * g["cell"]
    state = (128 * n + 1) * 36 * (M - T + f + 1) + 128 * 9 * (n + 1) + (T - f)**2 * x["point"]
    print(f"{name} | {chosen(g)}{x['fixed'][0]:.0f}, {idle['fixed'][0]:.0f}, {x['fixed'][1]:.0f}; {x['later'][0]:.0f}, {idle['later'][0]:.0f}, {x['later'][1]:.0f} | {x['each']:.0f}, {x['high']:.0f}, {192 * g['cell']}; {x['attempt'][1]:.0f} | "
          f"{x['kit'][0]:.0f}, {x['kit'][1]:.0f}, {G * x['E']} over {row[10]} | {x['point']:.0f} | {256 * 9 * n + rest_:.0f}, {256 * (9 + 36 * (M - T + f + 1)) + rest_:.0f}, {x['high'] + 192 * g['cell']:.0f}; {state:.0f} | "
          f"{x['work'] * 1000 / 60:.1f}, {(1000 * (256 * 9 * n + rest_) + state) / 1e6:.0f}, {(x['fixed'][0] + 1000 * x['attempt'][0]) / 1e6:.1f} | {(comb(N, f) * (N - f - 2) + covers) * 32 / N + 64 + 32 * (N - 1):.0f} | "
          f"{K}, {up / 1e3:.0f} kB, {down / 1e3:.0f} kB, {(1 - (1 - g['p'])**K) * g['c']:.2f}; {(up - x['macs'] + K * 2304 * x['show']) / 1e3:.0f} kB, {(down - x['macs'] + K * 2304) / 1e3:.0f} kB")

LV, POOLS = {"__file__": str(HERE / "frazil_levers_costs.py"), "__name__": "levers"}, (36, 64, 100, 150, 240, 1000)
exec((HERE / "frazil_levers_costs.py").read_text().split('\nprint("1. Controls')[0].replace('"--controls" in sys.argv', "False"), LV)
rival = lambda M, f, T, slots, on, r=3.2, size_=36: LV["pick"](LV["rows"](M, f, T, slots, M, 0, on, size_), r, "any")
print("\n4. Pools, at 3.2 rounds, with kits in batches of twice the pool (64 to 1,024). name | pools of", POOLS, "| the same at 5 rounds | Frazil and its five levers, in batches of 36 and of 1,000 | the least pool at which this form sends less than the levers")
for name in ("5 of 7, 3 teams", "7 of 10, 5 teams", "9 of 13, 6 teams", "11 of 16, 8 teams", "5 of 7, 3 stock teams", "7 of 10, 4 stock teams", "9 of 13, 5 stock teams", "7 of 10, ramp", "9 of 13, ramp", "10 of 10, 5 teams", "13 of 13, 6 teams"):
    _, N, M, T, f, *_, slots, _ = ROWS[name]
    pts, goal = {k: run(name, pool=k) for k in POOLS}, rival(M, f, T, slots, "DHAYI")["any"]
    under = lambda k: (best(run(name, pool=k), 3.2) or (0, 1e9))[1] < goal
    print(name, "|", ", ".join(f"{best(pts[k], 3.2)[1]:.2f}" for k in POOLS), "|", ", ".join(num(best(pts[k], 5)) for k in POOLS), "|", "; ".join(", ".join(f"{rival(M, f, T, slots, on, 3.2, k)['any']:.1f}" for k in (36, 1000)) for on in ("", "DHAYI")),
          "|", least(under, 4, 4096) if under(4096) else "none", flush=True)
print("   the five levers, sent and received at 3.2 and at 5 rounds:", "; ".join(f"{T} of {M}: " + ", ".join("%.1f/%.0f" % (x["any"], x["down"]) for x in (rival(M, f, T, s, "DHAYI", r) for r in (3.2, 5))) for M, f, T, s in ((7, 2, 5, 3), (10, 3, 7, 4), (13, 4, 9, 5), (16, 5, 11, 6), (19, 6, 13, 7), (7, 3, 7, 1))))

print("\n5. Pools on a frame, at 3.2 rounds. name | one pool of 1,000 | pools of 36, 64, 100 and 240 on a frame that serves 1,000 attempts, each list in one pool | the same if a list may mix the pools of a frame | pools of 36 on a frame of 240, 500 and 10,000 | at 5 rounds: one pool, pools of 36, mixed")
for name in ("3 of 4, 2 teams", "5 of 7, 3 teams", "7 of 10, 5 teams", "9 of 13, 6 teams", "5 of 7, 3 stock teams", "7 of 10, 4 stock teams", "9 of 13, 5 stock teams", "7 of 10, ramp", "9 of 13, ramp"):
    on = lambda k, r=3.2, frame=1000, mix=False: f"{best(run(name, pool=k, frame=frame, mix=mix), r)[1]:.2f}"
    print(name, "|", f"{cell[name, False, 3.2][1]:.2f}", "|", ", ".join(on(k) for k in (36, 64, 100, 240)), "|", ", ".join(on(k, mix=True) for k in (36, 64, 100, 240)), "|", on(36, frame=240), on(36, frame=500), on(36, frame=10000), "|", f"{cell[name, False, 5][1]:.2f}", on(36, 5), on(36, 5, mix=True), flush=True)

print("\n6. With only T, where the lead ends. rounds: this form, best of its two keys |", "; ".join(f"{a}: " + ", ".join(f"{r}: {num(best(run(a + ', ramp') + run(a + ', ramp, ' + b + ' active'), r))}" for r in (3.2, 3.5, 3.7, 4)) for a, b in (("7 of 10", "five"), ("9 of 13", "seven"))))

print("\n7. Options and forms that lose (estimates): kB sent at 3.2 rounds, attempts, and both over the form as written. name | as written | a mean over challenges for honest scores | a norm alone, on field masks; on integer masks | direction and latent as entries | no shells"
      " | seconds with one rotation for 64 attempts")
for name in ("3 of 4, 2 teams", "3 of 4, 2 stock teams", "5 of 7, 3 teams", "5 of 7, 3 stock teams", "7 of 10, 5 teams", "7 of 10, 4 stock teams", "9 of 13, 6 teams", "9 of 13, 5 stock teams", "5 of 7, ramp", "7 of 10, ramp", "9 of 13, ramp", "7 of 10, covering"):
    row = ROWS[name]
    n, f, N = row[5], row[4], row[1]
    worst = lambda bad, good: (lambda b, typ: sqrt(max(bad(k, b, typ) + (n - k) * good(b, typ)**2 for k in range(min(f, n - 1) + 1))))
    plain, full = (lambda k, b, typ: k * b * b), (lambda b, typ: b)
    aligned = worst(lambda k, b, typ: (k * 1.175 * typ)**2, lambda b, typ: 1.03 * b)
    cells = (variant(row, worst(plain, full)), variant(row, worst(plain, lambda b, typ: 1.09 * typ)), variant(row, aligned, 750), variant(row, aligned, size(EACH, N, f) - 32),
             variant(row, worst(lambda k, b, typ: k * (1.02 * b)**2, full), size(((9, 257), (8, 256), (31, 2), (0, 16), (15, 8), (64, 1), (33, 3)), N, f)), variant(row, worst(lambda k, b, typ: k * (1.47 * b)**2, full), entries=((4, 256), (6, 3))))
    x = cells[0]
    print(name, "|", " | ".join(f"{num(c)}, {num(c, 5)}" + (f" ({c[1] / x[1]:.3f}, {c[5] / x[5]:.2f})" if c and c is not x else "") for c in cells), f"| {x[4] - x[5] * (n * TURN + row[6] * GRAM) * 63 / 64:.2f} for {x[4]:.2f}", flush=True)
sys.exit(bool(failed))
