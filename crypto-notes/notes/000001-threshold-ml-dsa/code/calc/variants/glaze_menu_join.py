#!/usr/bin/env python3
"""The joined menus of proofs/glaze-menu.md: rows, conditions and prices.
Run: python3 glaze_menu_join.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about ten minutes on two cores)

kB sent; received by one party (mean rounds). Controls: the count with no change returns four printed cells, and on each row a lower level, a shorter chain and a smaller B fail;
a reserve less two steps, counts less a tenth and a host at a third of the variance fail too.
"""
from multiprocessing import Pool

from _glaze_menu_join_checks import *
from _glaze_menu_checks import rise

ROWS = {x[0]: (made(*x), x[5]) for x in LISTED}
MORE = [(x[0], made(0, *x[1:6], **x[6]), x[5]) for x in STEPS]


def job(a):
    r, cells = ROWS[a] if a in ROWS else MORE[a][1:]
    x = cells_of(r, first=(16, 18, 22, 26, 35), later=(7.5, 10, 14))
    return conditions(r, cells), x


def lesser(no): return settle(constants.fine(ROWS[no][0], shape=128))


if __name__ == "__main__":
    ok = []
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    old = lift({r.no: r for r in sized.ROWS}[44])
    seen = [show(best(eng.firsts_e(old, True, eng.NONE), m)) for m in (22, 26)] + [show(eng.often_e(old, m, eng.NONE)) for m in (7.5, 10)]
    check([y.split(" (")[0] for y in seen] == ["485; 317", "452; 308", "449; 235", "398; 221"], "control: row 44 with no change gives " + ", ".join(seen))
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        jobs = dict(zip(list(ROWS) + list(range(len(MORE))), workers.map(job, list(ROWS) + list(range(len(MORE))), 1)))
        small = dict(zip((451, 452, 455, 457, 481), workers.map(lesser, (451, 452, 455, 457, 481), 1)))
    print("1. row, size | deviations | B; m_1; slack / 10^6; comb; D_0; omega^2 in units of 2^-12 | level; chain; block; bar | m_0; b; v | counts; bytes of an image | host: share, leaves, M")
    for no, (r, cells) in ROWS.items():
        print("    %d, %d | %d; %d; %d | %.5f; %d; %d; %d; %.4f; %d | %.3f; %d; %d; %d | %d; %d; %d | %s; %d | %s" % (no, r.signers, r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.comb, r.d0 / 1e4, r.omega2 * 4096, r.level / 1000, r.chain, r.k, r.bar,
              r.derived[0], r.derived[2], int(1000 * r.rest), cells or "none", r.cells, "%g, %d, %.2f" % (r.share, r.leaves, r.big) if isinstance(r, host.Hosted) else "none"))
    print("2. row | mu; loss, bits | a key fails; the leaf condition | log2: eps, event B; Lambda_r (at most 0.005) | log2: failed proof; terms; tails; ratios | log2: dual sum; fresh inputs; rounds of a loop; queries; plateau at 2^18 gates a call | eta_1; eta_2; an attempt | slope | host: nu, zeta, tried, the sum of its least numbers, log2 of a false mark in its longest call | fails")
    for no, (r, cells) in list(ROWS.items()) + [(i, y[1:]) for i, y in enumerate(MORE)]:
        x = jobs[no][0]
        check(not x["fails"] and x["cost"] <= 0.005, "%s | %.3f; %.3f | %.4f; %.4f | %.1f; %.0f; %.5f | %.1f; %.2f; %.0f; %.1f | %.0f; %.0f; %d; %.1f; %.1f | %.1f; %.1f; %.1f | %.3f | %s | %s" % (
            no if no in ROWS else MORE[no][0], rise(x["z"], 3), rise(x["loss"], 3), x["key"][0], x.get("union", 0), rise(x["ripple"][0]), rise(x["ripple"][1], 0), rise(x["cost"], 5), rise(x["fail"]), rise(x["terms"], 2), rise(x["wrap"], 0), rise(max(x["shift"], x["third"])),
            rise(x["dual"], 0), rise(x["fresh"], 0), x["rounds"], rise(x["queries"]), rise(x["plateau"]), rise(x["e1"]), rise(x["e2"]), rise(x.get("attempt", x["each"])), rise(x["slope"], 3),
            "%.3f, %.3f, %.2f, %.2f, %.1f" % (x["nu"], x["zeta"], x["tried"], x["level_host"], rise(x["mark"])) if "nu" in x else "none", x["fails"] or "none"))
    r, cells = ROWS[461]
    less = constants.dual(r.fmt, r.variances, float(r.omega2) - 2 / 4096)
    coarse, thin = tuple(min(gridded.COUNTS, key=lambda n: abs(n - 0.9 * c)) for c in cells), conditions(r._replace(share=3), cells)
    few = gridded.split(r, coarse, 1e-3 / r.rests)[0] * r.rests
    check(less > constants.GOOD and few > 1 and "tries" in thin["fails"], "controls on row 461: the dual sum two steps lower is 2^%.0f; on counts less a tenth the union reaches %.0f; a host at a third fails %s" % (less, few, thin["fails"]))
    print("3. row | first signature, pools repeat, within 16; 18; 22; 26; 35 rounds | chance 0.99 within 20 | a set that signs often, within 7.5; 10; 14")
    base = next(y for y in MENU if y.no == 401)
    print("    401 with the changes of the engine | %s" % text(cells_of(base, first=(16, 18, 22, 26, 35), later=(7.5, 10, 14))))
    for i, y in enumerate(MORE):
        print("    %s | %s" % (y[0], text(jobs[i][1])))
    for no in ROWS:
        print("    %d | %s" % (no, text(jobs[no][1])))
    print("4. row | within 22 rounds: stages x blocks x attempts, groups, program; pools; attempts; calls | kB: sessions; blocks; calls | log2 of first and later signatures in 2^44 attempts | products for a sample")
    for no in (451, 452, 453, 457, 461, 462, 463, 471, 481, 487):
        (r, _), x, y = ROWS[no], jobs[no][1]["again"][2], jobs[no][1]["often"][0]
        print("    %d | %d x %d x %d, %d, %s; %.2f; %.0f; %.2f | %s | %.1f; %.1f | %.1f, %.1f" % (no, x["stages"], x["j"], x["k"], x["groups"], x["program"], x["pools"], x["attempts"], x["calls"],
              "; ".join("%.0f, %.0f" % (a / 1e3, b / 1e3) for a, b in (x["parts"][0], x["parts"][1], np.add(x["parts"][2], x["parts"][3]))), 44 - log2(x["listed"]), 44 - log2(y["j"] * y["stages"] * y["k"] / y["made"]), x["ratio"], y["ratio"]))
    check(all(y["ratio"] <= 6 for x in jobs.values() for y in x[1]["again"] + x[1]["sure"] + x[1]["often"]), "each priced session has six products for a sample at most")
    worst = lambda nos: max(jobs[n][0]["loss"] - (jobs[n][0]["z"] + jobs[n][0]["cost"]) / LN2 for n in nos) + (max(jobs[n][0]["z"] for n in nos) + max(jobs[n][0]["cost"] for n in nos)) / LN2
    check(all(worst(nos) < (0.82 if name == "L" else 0.5) for name, nos in JOINED.items()), "with each constant at the worst row of a menu the loss stays under 0.5 bit, or 0.82 on menu L")
    for name, nos in JOINED.items():
        fail, fixed = sum(ROWS[n][0].opt.fail + 0.001 * bool(ROWS[n][1]) for n in nos), 2 * 192 / ORDER + log2(1.0003)      # the rest of the loss grows with the count
        print("5. menu %s: a run fails with %.3f at most; loss %.3f bit; after one run and one set-up, with 0.01 bit for eta', a room of 0.9 bit leaves %.3f, and the loss is 0.9 bit at 2^%.2f attempts and 0.4 bit at 2^%.2f"
              % (name, fail, worst(nos), 0.89 - worst(nos), *(44 + log2((room - 0.01 - fixed) / (worst(nos) - fixed)) for room in (0.9, 0.4))))
    r, x = ROWS[461][0], jobs[461][1]["again"][2]
    cells_, listed, handed = host.host_bytes(r)
    print("6. the host of row 461: in a call its proof lists %.1f kB and hands out %.1f, with masks at free places, and it opens the leaves and the path with %.1f; nonces for a first signature %.0f"
          % (listed / 1e3, (r.t - 1) * (handed - 20 * 5.5) / 1e3, (cells_ + 48 * (ceil(log2(r.k)) + x["node"])) / 1e3, x["listed"] * r.leaves))
    print("7. the level at omega^2 = 1/128, which no menu takes: " + "; ".join("row %d: %.3f for %.3f, omega sigma_2 %.0f" % (n, y.level / 1e3, ROWS[n][0].level / 1e3, sqrt(y.variances[1] / 128)) for n, y in small.items()))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
