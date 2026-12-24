"""Rows and costs of proofs/pingo-wider-check.md, beside the rivals in the session model of _few.py.

Run: python3 wider_check_costs.py              (about a minute)
     python3 wider_check_costs.py --controls   lengthens every shift by a fifth; each check of section 1 must then fail
Rounds count from the message on. As in that model, spare commitments wait for the repeats of failed sessions and blocks.
"""
from _all_live import SENT
from _ramp_rows import ATTEMPTS
from _wider_check import *

STRETCH, ROUNDS, failed = (1.2 if "--controls" in sys.argv else 1.0), (4.5, 5, 6, 8), []
show = lambda pts: "; ".join("-" if x is None else f"{x:.1f}" for x in (at_rounds(pts, r) for r in ROUNDS))


def check(name, found, printed, within):
    ok = abs(found / printed - 1) <= within
    print("ok  " if ok else "FAIL", name, round(float(found), 1), "printed", printed)
    failed.extend([] if ok else [name])


print("1. The model beside printed rows (the rows of _shared_first.py; code/calc/all-live/sessions.out)")
for t, n, f, a, printed in ((5, 5, 2, 3, 9.6), (17, 25, 8, 17, 36.4)):
    r = fit_row(Design(t, f, a), n * comb(n - 1, a - 1), ramp(a, n, f), cells=(10,), stretch=STRETCH)
    check(f"Pingo, {t} of {n}: kB at five rounds", at_rounds(r["points"], 5), printed, 0.02)
for n, f, hidden, K in ((9, 4, 22589, 8), (10, 6, 23283, 17), (15, 10, 23773, 63), (19, 12, 24188, 106), (25, 16, 24868, 374)):
    p, c, size = all_live(n, f, stretch=STRETCH, at=hidden)[2]
    check(f"all-live signer, {f + 1} of {n}: kB in sessions of {K}", session(K, p, c, size, RESPONSE, 0.12, want=2)[1], SENT["narrow", f + 1], 0.11)
check("Rime on a ramp, 17 of 25: attempts", all_live(17, 8, stretch=STRETCH, variance=ramp(17, 25, 8) / 1.01, rests=25 * comb(24, 16))[0], ATTEMPTS[17], 0.12)
if STRETCH > 1:
    print(len(failed), "of 8 checks fail")
    sys.exit(len(failed) != 8)


FOUND = {}


def row(name, d, rests, variance, more=(), key=GAUSS):
    r = fit_row(d, rests, variance, key)
    pts, r["cpoints"] = r["points"], fit_row(d, rests, variance, key, centred=True)["points"]
    coin, pool, proof, keys, _ = d.parts(r["n"], int(other(pts, 5, 7)), 13 + (r["top"] > d.wide_at))
    cheats, over, wide = min(d.f, d.A - 1), d.margin(r["b"]), r["top"] > d.wide_at
    z = max(exp(lack(r["top"], d.A, c, r["b"], MASS, over, pi * STEP**2 / 2) + 72 * log(2)) for c in (0, cheats)) + 0.01 + d.A * 2.0**72 * CUT
    tail = far_tail(d.A, cheats, r["b"], over, 18.4 if wide else 7.3)
    assert z <= 0.28
    print(f"{name} | {variance:.3f} | {r['first']}; {r['second']} | {r['bits']} | {r['b']:.4f} | {r['top']:.2f} | {r['n']} | {r['passes']:.3f} | {r['attempts']:.1f} | {z:.3f} | {tail:.0f}"
          f" | {proof[0] / 1e3:.1f} | {coin[0]:.0f}; {coin[1]:.0f} | {pool[0] / 1e3:.0f}; {pool[1] / 1e3:.0f}")
    print(f"   {show(pts)} | " + ", ".join(f"{other(pts, 5, k):.1f}" for k in (3, 4, 5)) + f", {at_rounds(r['cpoints'], 5):.1f}, {other(pts, 5, 6):.1f}")
    for label, e in more:
        q = hull(e.schedules(r["top"], r["passes"], r["n"], r["bits"]))
        c2, p2, pr2, *_ = e.parts(r["n"], int(other(q, 5, 7)), 13 + (r["top"] > e.wide_at))
        print(f"   {label}: {show(q)} | " + ", ".join(f"{other(q, 5, k):.1f}" for k in (3, 4, 5)) + f" | proof {pr2[0] / 1e3:.1f}, coin {c2[0]:.0f}; {c2[1]:.0f}, fixed {p2[0] / 1e3:.0f}; {p2[1] / 1e3:.0f}")
    sys.stdout.flush()
    FOUND[name] = r
    return r


print("\nEach row: variance | deviations | bits of a cell | B | level | chain | format passes | attempts | 2^72 (Z - 1) | log2 of a total beyond 7.3 nats (18.4 where scores take 14 bits, at levels over 3.2) | proof, kB | coin, B sent; received | fixed part of a pool, kB sent; received")
print("then kB sent by the busiest party, in the mean over turns, at 4.5; 5; 6; 8 rounds | at 5 rounds: received, with f readers, sent after the message, centred row, attempts used")
print("\n2. Helped, on seeds for all sets: f + 1 of 2f + 1, all present; a key for T' of 2f + 1, and T' draw nonces in turn")
for f, actives in ((2, (3, 4, 5)), (3, (4, 5, 7)), (4, (5, 6, 7, 9)), (6, (9, 11, 13)), (8, (13, 15, 17))):
    n = 2 * f + 1
    for a in actives:
        named = [("named signers, no turns", Design(n, f, a, load=1, gates=False, kappas=1))] if a == f + 1 else []
        row(f"{f + 1} of {n}, T' = {a}", Design(n, f, a), n * comb(n - 1, a - 1), ramp(a, n, f), named)

print("\n3. Teams of two or more hold one piece each and take turns by pool. Checked by 2f + 1 on all seeds, or by all N on a covering")
# C(24,16,8) <= 174 (the La Jolla tables); C(18,12,6) <= 48; C(24,20,4) = 5
for n, f, teams, load, cover in ((25, 8, 12, 1 / 2, 174), (26, 8, 13, 1 / 2, None), (19, 6, 9, 1 / 2, 48), (25, 6, 8, 1 / 3, None), (25, 4, 6, 1 / 4, 5), (25, 4, 8, 1 / 3, 5)):
    t = 2 * f + 1
    idle = max(0, t - teams) / (n - teams)
    base = Design(max(t, teams), f, teams, load, load + (1 - load) * idle, kappas=1)
    more = [(f"all {n} check, {cover} sets", Design(n, f, teams, load, pieces=cover, kappas=1))] if cover else []
    more.append(("a party in each set", Design(max(t, teams), f, teams, load, 1, kappas=1)))
    row(f"{teams} teams of {n}, f = {f}", base, teams, 1.01 / (teams - f), more)
meet = sum((-1)**(i + j) * comb(11, i) * comb(25 - 2 * i - 3 * j, 17) for i in range(5) for j in (0, 1) if 25 - 2 * i - 3 * j >= 17) / comb(25, 17)
row(f"12 teams of 25, f = 8, one fixed set of 17 (a share {meet:.2f} of all sets meets each team)", Design(17, 8, 12, 1, 1, kappas=1), 12, 1.01 / 4)
row("all 25 draw nonces, f = 8, 174 sets", Design(25, 8, 25, pieces=174), 25, 1.01 / 17)

print("Stock pieces, f + 1 draw nonces: f - 1 pairs and a triangle among 2f + 1 parties, or f + 1 pairs; scores take 13 bits and the tail is at 7.3 nats on all these rows")
for f in (3, 4, 6, 8):
    row(f"pairs and a triangle, {2 * f + 1} parties, f = {f}", Design(2 * f + 1, f, f + 1, 2 / 3, sets=6, wide_at=9), f + 5, 1.25, key=STOCK)
    row(f"{f + 1} pairs, f = {f}", Design(2 * f + 1, f, f + 1, 1 / 2, (2 * f + 1) / (2 * f + 2), kappas=1, wide_at=9), f + 1, 1.0, key=STOCK)

print("\n4. The dealt check; a is the number of receivers that share a key with the dealer")
for name, t, f, act, (load, checks), rests, v, sizes in (
        ("13 of 25, all present", 25, 12, 25, (1, 1), 25, 1.01 / 13, (4, 1, 2, 6, 7)), ("11 of 21", 21, 10, 21, (1, 1), 21, 1.01 / 11, (4, 2, 6)),
        ("17 of 33", 33, 16, 33, (1, 1), 33, 1.01 / 17, (4, 1, 2, 3)), ("13 of 40, 20 pairs, 25 check", 25, 12, 20, (1 / 2, 5 / 8), 20, 1.01 / 8, (4, 2, 6)),
        ("17 of 50, 25 pairs, all check", 50, 16, 25, (1 / 2, 1), 25, 1.01 / 9, (2, 1, 3)), ("17 of 50, 25 pairs, 33 check", 33, 16, 25, (1 / 2, 0.66), 25, 1.01 / 9, (3, 2)),
        ("34 of 67", 67, 33, 67, (1, 1), 67, 1.01 / 34, (3, 1, 2)), ("34 of 100, 50 pairs, all check", 100, 33, 50, (1 / 2, 1), 50, 1.01 / 17, (2, 1)),
        ("any 17 of 25, f = 8", 17, 8, 17, (1, 1), 25 * comb(24, 16), ramp(17, 25, 8), (4, 1, 2))):
    make = lambda a, pool=1000: Design(t, f, act, load, checks, a=a, pool=pool, kappas=1, gates=act < t)
    row(f"{name}, a = {sizes[0]}", make(sizes[0]), rests, v, [(f"a = {a}", make(a)) for a in sizes[1:]] + [(f"a = {sizes[0]}, pools of 4,000", make(sizes[0], 4000))]
        + ([("a party in each set", Design(t, f, act, load, 1, a=sizes[0], kappas=1))] if checks < 1 else []))

print("\n5. Set-up and work of the dealt check: T, f, a, holders | keys | set-up, MB sent | degree, values in a sharing, listed for a call | MB of streams and millions of products for a call; MB of streams at the dealer of a block")
source = (Path(__file__).absolute().parent / "helped_lines.py").resolve()
moulin = {"__file__": str(source)}
exec(source.read_text().split("def controls")[0], moulin)  # its prices, without its printing
for t, f, act, a, n in ((25, 12, 25, 2, 25), (25, 12, 25, 4, 25), (25, 12, 25, 6, 25), (33, 16, 33, 4, 33), (25, 12, 20, 4, 40), (33, 16, 25, 3, 50), (50, 16, 25, 2, 50), (67, 33, 67, 3, 67),
                        (100, 33, 50, 2, 100), (17, 8, 17, 4, 25)):
    count, e, k = plan(472, t, f, a)
    s, keys = t - 2 - e, sum(comb(n - 1, x) for x in range(1, a + 1))
    made = deals(-(-472 // k), s, a)
    assert sum(m * comb(s, x) for m, x in made) == count  # the deals are those of the listed count
    dealer = sum(m * comb(t - 1, x) for m, x in made)
    streams = dealer + sum(m * (act - 1) * comb(t - 2, x - 1) for m, x in made)
    products = streams + sum(m * act * moulin["replace"](t - 2, x - 1, s) for m, x in made) + act * (257**2 + ROWS * 292 + 3 * 4096)  # for each prover the rotation and the rows once, on residues, and about 12,000 for claim and folding in the extension, as in code/glaze/helped/src/dealt
    print(f"{t}, {f}, {a}, {n} | {keys:,} | {(sum(comb(n - 1, x) * (x - 1) / (x + 1) * 32 for x in range(2, a + 1)) + 64 * (n - 1)) / 1e6:.3g} | {e}, {k}, {count} | {streams * P_BYTES / 1e6:.3g}, {products / 1e6:.3g}; {dealer * P_BYTES / 1e6:.3g}")
r = FOUND["13 of 25, all present, a = 4"]
for a in (2, 4, 6):
    whole, first = whole_pool(Design(25, 12, 25, a=a, gates=False), r["n"], round(other(r["points"], 5, 7))), first_signature(Design(25, 12, 25, a=a, pool=45, gates=False), r)
    print(f"13 of 25, a = {a}: a pool of 1,000 attempts sends {whole[0]:.0f} and receives {whole[1]:.0f} kB; a first signature on a pool of 45 sends {first[0]:.0f} and receives {first[1]:.0f} kB")
for name, t, f in (("3 of 5, T' = 3", 5, 2), ("5 of 9, T' = 7", 9, 4), ("9 of 17, T' = 17", 17, 8)):
    r, a = FOUND[name], int(name.split("= ")[1])
    first = first_signature(Design(t, f, a, pool=round(3 * other(r["points"], 5, 6))), r)
    print(f"{name}: a first signature on a pool of three times the attempts used sends {first[0]:.0f} and receives {first[1]:.0f} kB")
print("on seeds, keys of one set of 9, 13 and 17 signers and MB sent to set them up:", "; ".join(f"{comb(2 * f, f):,}, {comb(2 * f, f) * (f - 1) / (f + 1) * 32 / 1e6:.2g}" for f in (4, 6, 8)))
one = sum(k * (16 + 2 * (m + 42) / 8) for m, k in ENTRIES.values()) + 21 * 32
print("on a covering, MB of streams for a call: 12 provers among 25 on 174 sets", f"{12 * 174 / 3 * one / 1e6:.3g}; among 17 on all sets {12 * comb(15, 8) * one / 1e6:.3g}")

print("\n6. Rivals. The all-live signer, all N or teams in turn: attempts | kB at 4.5; 5; 6; 8 rounds")
for n, f, load, name in ((5, 2, 1, "3 of 5"), (7, 3, 1, "4 of 7"), (9, 4, 1, "5 of 9"), (13, 6, 1, "7 of 13"), (17, 8, 1, "9 of 17"), (25, 8, 1, "9 of 25"), (12, 8, 0.5, "12 teams of 25, f = 8"),
                         (9, 6, 0.5, "9 teams of 19, f = 6"), (8, 4, 1 / 3, "8 teams of 25, f = 4"), (21, 10, 1, "11 of 21"), (25, 12, 1, "13 of 25"), (20, 12, 0.5, "20 pairs, f = 12"), (33, 16, 1, "17 of 33"), (25, 16, 0.5, "25 pairs, f = 16")):
    number, pts, _ = all_live(n, f, load)
    print(f"{name}: {number:.0f} | {show(pts)}")
print("Local tests in turns on a ramp key for T' of 2f + 1, with three or more honest among T': T'; attempts | kB")
for f in (3, 4, 6, 8):
    n = 2 * f + 1
    a, (number, pts, _) = min(((a, all_live(a, f, a / n, variance=ramp(a, n, f) / 1.01, rests=n * comb(n - 1, a - 1))) for a in range(f + 3, n + 1)), key=lambda x: at_rounds(x[1][1], 5))
    print(f"{f + 1} of {n}: {a}; {number:.0f} | {show(pts)}")
print("Both directions at five rounds: the check sent + received (with readers), local tests in this model | the same with a centred row on both sides, and the rival's bytes sent")
for name, n, f, load, turns in (("3 of 5, T' = 3", 0, 2, 0, 0), ("4 of 7, T' = 4", 6, 3, 6 / 7, 7), ("5 of 9, T' = 7", 8, 4, 8 / 9, 9), ("5 of 9, T' = 9", 9, 4, 1, 0), ("7 of 13, T' = 13", 13, 6, 1, 0), ("9 of 17, T' = 17", 17, 8, 1, 0),
                                ("6 teams of 25, f = 4", 8, 4, 1 / 3, 0), ("9 teams of 19, f = 6", 9, 6, 0.5, 0), ("12 teams of 25, f = 8", 12, 8, 0.5, 0), ("11 of 21, a = 4", 21, 10, 1, 0),
                                ("13 of 25, all present, a = 4", 25, 12, 1, 0), ("17 of 33, a = 4", 33, 16, 1, 0), ("13 of 40, 20 pairs, 25 check, a = 4", 20, 12, 0.5, 0),
                                ("17 of 50, 25 pairs, 33 check, a = 3", 25, 16, 0.5, 0), ("any 17 of 25, f = 8, a = 4", 17, 8, 1, 25)):
    r, out = FOUND[name], []
    for pts, centred in ((r["points"], False), (r["cpoints"], True)):
        if n:
            all_live(n, f, load, centred=centred, **(dict(variance=ramp(n, turns, f) / 1.01, rests=turns * comb(turns - 1, n - 1)) if turns else {}))
            up, down = both_ways(*all_live.last)
        else:  # three of five run Rime with estimates in turns; a centred row changes its exponent and pass as for three tests of its slope in this model
            (p0, c0, _), (p1, c1, _) = (all_live(3, 0, stretch=1.4, variance=1.5, rests=30, centred=x)[2] for x in (False, centred))
            up, down = both_ways(rime("_table").row("ESTIMATES_65", 3, 5).M**(-3 * log(p1) / log(p0)), 0.936 * c1 / c0, CELLS, 0.6, 3, 0.6 * 0.178 + 0.4 * 0.096)
        sent = at_rounds(pts, 5)
        out.append(f"{sent + other(pts, 5, 3):.0f} ({sent + other(pts, 5, 4):.0f}), {up + down:.0f}" + (f", {up:.1f}" if centred else ""))
    print(f"{name}: " + " | ".join(out))
print("Helped Moulin with f + 1 signers on pair keys, kB from the busiest party: N, f | values in a sharing | fresh signs (moulin/_majority_model.py); on lines (helped_lines.py)")
hm = moulin["importlib"].import_module("_majority_model")
for n, f in ((5, 2), (9, 4), (17, 8), (25, 8), (19, 6), (21, 10), (25, 12), (40, 12), (33, 16), (50, 16), (67, 33), (100, 33)):
    run = hm.Run(f + 1, n, f, n, 32, helped=True)
    lines = moulin["helped"](f + 1, f, 35)[0] if run.kappa == 1 else moulin["packed"](35, helped_by=f + 1, f=f, kappa=run.kappa, m=run.m, holders=run.holders)
    print(f"{n}, {f} | {run.kappa} | {max(run.sent) / 32 / hm.STANDARD / 1e3:.0f}; {lines / 1e3:.0f}")
sys.exit(bool(failed))
