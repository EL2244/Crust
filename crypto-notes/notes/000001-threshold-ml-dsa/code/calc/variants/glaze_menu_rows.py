#!/usr/bin/env python3
"""The classes and rows of the menus in _glaze_menu.py (proofs/glaze-menu.md): what Theorem H, Corollary H1, the sized rows and the proof on samples read of them.
Run: python3 glaze_menu_rows.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about ten minutes on two cores)
Controls: printed figures of four files return, and a lower level, a shorter chain, a smaller B, halved variances and a row of another size fail.
"""
from multiprocessing import Pool

from numba import njit

from _glaze_menu_checks import *
from glaze_joined_rows import check, failed


@njit
def unsent(n, m, h):
    """The pairs of a set of m parties and a member to whom no group of 2 to h parties inside the set is sent."""
    bad, x = 0, (1 << m) - 1
    while x < 1 << n:
        at, seen, i = np.empty(m, np.int64), 0, 0
        for u in range(n):
            if x >> u & 1:
                at[i], i = u, i + 1
        for sub in range(1, 1 << m):
            mask, s = 0, 0
            for a in range(m):
                if sub >> a & 1:
                    mask, s = mask | 1 << at[a], s + 1
            if 2 <= s <= h:
                seen |= 1 << chained._out(mask, s, n)
                if seen == x:
                    break
        bad += seen != x
        low = x & -x
        x = (x + low) | ((x ^ (x + low)) >> 2) // low
    return bad


if __name__ == "__main__":
    kinds = sorted({(r.fmt, r.rho, r.h, r.tune) for r in MENU})
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        jobs = workers.map(conditions, MENU, 1)
    got, sent = chained.loads(25, 9)
    rests = sum(comb(24, s - 1) for s in range(17, 26))
    print("1. class | budget by part | least squared steps | log2: draws; a weighted sum; Lambda_emb | rest at 17 to 25 | copies: in a rest at 17, inner, all | deviation of the key | seeds; store, kB; key generation, kB sent; received; a party checks %s rests" % f"{rests:,}")
    for fmt, rho, h, tune in kinds:
        x, (g, s) = key_figures(fmt, rho, h, tune), (a[2:h + 1].sum(0).max() for a in (got, sent))
        fixed, opening = 24 * 1664 + 8 * 640 * fmt.l, 736 * fmt.k + 32 + 4627
        check(not x["fails"], "%s, h = %d, %s | %.5f; %.5f | %d | %.1f; %.1f; %.1f | %s | %d, %d, %s | %.0f; %.0f | %s; %.0f; %.0f; %.0f %s" % (fmt.name, h, tune, *x["budget"], x["least"], rise(x["draws"]), rise(x["top"]), rise(x["embed"]),
              " ".join("%.3f" % v for v in x["rest"].values()), x["copies"][17], x["counts"][3], f"{x['counts'][2]:,}", *x["spread"], f"{g:,}", (32 * (25 + g) + 640 * fmt.l + 1712) / 1e3,
              (192 + fixed + 32 * s + opening) / 1e3, (4800 + fixed + 32 * g + 25 * opening) / 1e3, x["fails"] or ""))
    x = key_figures(F87, LESS, 6, "17")
    check(round(x["rest"][17], 2) == 2.57 and got[2:7].sum(0).max() == 9826 and 2 * stored(9, "17").budget() > 1 and unsent(25, 9, 6) == 0 < unsent(25, 9, 2),
          "controls: groups of six have the rest 2.57 and 9,826 seeds, as printed; halved variances break the budget; each member of each set of nine is sent the seed of a group inside it from h = 6 on (on pairs alone it is not)")
    print("2. row | deviations | B | m_1 | slack / 10^6 | comb; D_0 | level; chain; block | bar | m_0; b; v")
    for r in MENU:
        print("%d %s | %d; %d; %d | %.5f | %d | %d | %d; %g | %.3f; %d; %d | %d | %d; %d; %d" % (r.no, r.name, r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.comb, r.d0 / 1e4, r.level / 1e3, r.chain, r.k, r.bar, r.derived[0], r.derived[2], int(1000 * r.rest)))
    print("3. row | mu; at a level less 0.05; at a chain less 2 | omega^2 | log2: eps; event B; honest failure; tails; loops | Lambda_r | log2: eta_1; eta_2; an attempt; terms over attempts | B + t rho | values | loss, bits | a key fails; at 0.99 B")
    for r, x in zip(MENU, jobs):
        check(not x["fails"] and min(x["lower"], x["short"]) > MOST and x["tighter"] > 2 * r.opt.fail and x["loss"] < 0.5,
              "%d | %.3f; %.2f; %.3g | %.4f | %.1f; %.0f; %.1f; %.0f; %.1f | %.4f | %.1f; %.1f; %.1f; %.1f | %.3f | %d | %.3f | %.4f; %.4f %s" % (r.no, rise(x["z"], 3), x["lower"], x["short"], r.omega2, rise(x["ripple"][0]), rise(x["ripple"][1], 0), rise(x["fail"]),
              rise(x["wrap"], 0), rise(max(x["shift"], x["third"])), rise(x["cost"], 4), rise(x["e1"]), rise(x["e2"]), rise(x["each"]), rise(x["terms"]), x["slope"], x["values"], rise(x["loss"], 3), x["key"][0], x["tighter"], x["fails"] or ""))
    print("4. menu | rows | a key fails, by the union | mu; loss of the list, bits")
    for name, nos in MENUS.items():
        part = [(r, x) for r, x in zip(MENU, jobs) if r.no in nos]
        loss = max(x["loss"] - (x["z"] + x["cost"]) / LN2 for _, x in part) + (max(x["z"] for _, x in part) + max(x["cost"] for _, x in part)) / LN2
        check(len({(r.fmt, r.rho, r.h, r.tune) for r, _ in part}) == 1 and [r.signers for r, _ in part] == list(range(17, 26)) and sum(x["key"][0] for _, x in part) < 0.033 and loss < 0.5,
              "%s | %d to %d | %.3f | %.3f; %.3f" % (name, min(nos), max(nos), sum(x["key"][0] for _, x in part), rise(max(x["z"] for _, x in part), 3), rise(loss, 3)))
    old, a = conditions(lift({r.no: r for r in ROWS}[49])), {r.signers: r for r in MENU if r.no in MENUS["A"]}
    wrong = key_fails(a[19]._replace(signers=17, dev1=round(a[19].dev1 * sqrt(17 / 19)), dev2=round(a[19].dev2 * sqrt(17 / 19)), dev0=round(a[19].dev0 * sqrt(17 / 19))), 20000)(a[19].big_b)[0]
    check(not old["fails"] and rise(old["z"], 3) == 0.319 and abs(old["loss"] - 0.484) < 0.002 and wrong > 1 and Level(a[19]._replace(t=19)).total(a[19].level / 1000, a[19].chain, [1]) > MOST,
          "controls: row 49 returns mu %.3f and the loss %.3f (printed 0.319 and 0.484); rests for 17 fail the check of the row for 19; beside one honest signer that row exceeds its budget" % (rise(old["z"], 3), old["loss"]))
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
