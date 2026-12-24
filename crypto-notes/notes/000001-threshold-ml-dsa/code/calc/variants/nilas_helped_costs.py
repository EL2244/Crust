"""What a rejection test costs Nilas on committees with helpers, beside the same committees with no test. Run: python3 nilas_helped_costs.py

Loads come from the written families. The model of a rejection test is the head of tested_renewed.py.
"""
from functools import cache
from math import ceil, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
import scipy  # noqa: F401 (the head of tested_renewed.py needs it)

from _majority_rows import Q, SIG, TAU
from _nilas_helped import FAMILIES, blocks, every, pairs, path

LINK, PART, DAY = 64, 32, 1440


class Role:
    """One kind of party: how many, elements of w, elements of z modulo P or groups voiced, other bytes of a session, of a key."""
    def __init__(s, name, count, w, z, voices, fixed, key, got_key, reads=True):
        s.name, s.count, s.w, s.z, s.voices, s.fixed, s.key, s.got_key, s.reads = name, count, w, z, voices, fixed, key, got_key, reads


def roles(form, fam):
    """A role for each position. By request each position has two, as signer and as helper, with the share of requests in which it plays them."""
    out, t, nd = [], fam.T, fam.nd
    cut = dict(zip(fam.X, map(len, np.array_split(np.arange(96), t))))
    for p in range(nd):
        own, wit = [(g, x) for g, x in zip(fam.groups, fam.x) if p in g], p in fam.X
        led, to = [g for g, x in own if x == p], len({x for _, x in own} - {p})
        w = ceil(96 / fam.m) if fam.kind == "blocks" else 96 if not wit else cut[p] if fam.kind == "path" else 96 * (len(led[0]) == 1)
        key = LINK + sum(32 * len(g) for g in led) + 64 + 46 * w + 48 + PART * to + wit * (LINK + SIG)
        got = 128 * nd + 32 * len(fam.groups) + 32 * (len(own) - len(led)) + 4416 + (wit or form != "ahead") * (48 * nd + LINK * t)
        if form == "ahead":
            out.append(Role("signer" if wit else "helper", 1, w, 0, len(led), LINK * wit, key, got, wit))
            continue
        z, voices = (ceil(80 / fam.m), 0) if fam.kind == "blocks" else (0, 1)
        if form == "fixed":
            out.append(Role("signer" if wit else "helper", 1, w, z, voices, LINK * wit + PART * to, key, got))
        else:
            out += [Role("signer", t / nd, w, z, voices, LINK * wit + PART * (t - wit), key, got), Role("helper", 1 - t / nd, w, z, voices, LINK * wit + PART * to, key, got)]
    return out


def turned(rs):
    """The signers' roles turn from key to key: the helper of a pair is missing for each in its turn."""
    s = [r for r in rs if r.name == "signer"]
    mean = lambda k: sum(getattr(r, k) for r in s) / len(s)
    return [Role("signer", len(s), mean("w"), 0, 1, LINK, mean("key"), mean("got_key"))] + [r for r in rs if r.name == "helper"]


@cache
def shape(form, name):
    """Roles, number of groups, rounding errors in a coefficient, T and the number of holders."""
    kind, *a = name.split()
    if kind in ("path", "pairs", "alone"):
        fam = path(int(a[0])) if kind == "path" else pairs(int(a[0]), int(a[1]) if a[1:] else 0)
        rs = roles(form, fam)
        return turned(rs) if kind == "pairs" else rs, len(fam.groups), fam.T, fam.T, fam.nd
    fam = blocks(*MORE[name], goal="parts" if form != "ahead" and kind in ("3", "10", "44", "58", "128") or name == "30 fours" and form != "ahead" else "voices")
    return roles(form, fam), len(fam.groups), fam.nd, fam.T, fam.nd


MORE = {**FAMILIES, "22 triples": (every(4, 3),) * 3 + (every(5, 3),), "30 triples": (every(4, 3),) * 5 + (every(5, 3),), "27 pairs": (every(3, 2),) * 7 + (every(4, 2),)}
most_groups = lambda name: min(3, int(name[5:])) if name[:4] == "path" else 1 if name[:5] in ("pairs", "alone") else max(sum(p in g for g in b[1]) for b in MORE[name] for p in range(b[0]))
kb = lambda x: f"{x / 1e3:.2f}"
SIZES = {2: ["3 pairs"], 3: ["10 triples"], 5: ["30 fours", "126 fives"], 9: ["22 triples", "44 fours", "182 fives"], 13: ["30 triples", "58 fours", "238 fives"]}
MOULIN = {2: 736e3, 3: 985e3, 5: 1184e3, 9: 1318e3, 13: 1370e3}  # unpacked counts of moulin/majority-costs.out at f = T - 1
forms = lambda t: [("ahead", f"path {t}"), ("ahead", f"pairs {t} {t - 1}")] + [(f, x) for f in ("ahead", "fixed", "by request") for x in SIZES[t]]


M = {}  # the model of a test
exec(Path(__file__).with_name("tested_renewed.py").read_text().split("\nb0 = ")[0], M)
PARTS = (.05, .1, .25, .4, .6, .75, .9, .95)  # the share of 1.3 bits that goes to s1
posterior = lambda bits, n: sqrt(-log((2 ** (bits / n) - 1) / 2) * 81 / (2 * pi * pi))
KZ = (4.0, 4.2, 4.4, 4.6, 4.8)
turn = lambda lp, n: np.expm1(np.minimum(-n * lp, 600)) / -np.expm1(lp) / n  # groups test in turn: the mean of exp(-i lp) over i = 1, ..., n
budget_for = lambda uses: np.exp(np.interp(np.log(np.maximum(uses, 1)), np.log(np.maximum(M["LIFE"], 1e-9)), np.log(M["BUD"]), right=69))


def kept(out):
    x = [np.concatenate(c) for c in zip(*out)]
    keep = (x[0] < 60) & (x[4] >= 1) & (x[2] <= 125e3) & (x[3] > .3)
    return [c[keep] for c in x]


@cache
def on_s2(n, errors):
    """The test on s2 alone of that file, on n groups: commitments per signature, bits, deviation of z, pass of Combine, life."""
    h, bw = (x.ravel() for x in np.meshgrid(M["HS"], M["BW"][::2]))
    b = np.sqrt(TAU * 20 / 3 * 1536 / np.maximum((h**2 - errors * (Q / 2**bw) ** 2 / 12) / n, 1))
    h, bw, b = (x[b < .55] for x in (h, bw, b))
    fit, out = (1 - M["rime"](h))[:, None], []
    for part in PARTS:
        a = turn(.915 * M["ln_pass"](round(1.3 * (1 - part), 3), b)[:, :80], n) / fit
        lasts = 2.0 ** M["LQ"][:80] / a
        out.append([x.ravel() for x in np.broadcast_arrays(a, bw[:, None], M["wide"](posterior(1.3 * part, 1280), budget_for(lasts / fit), n), fit, lasts)])
    return kept(out)


@cache
def on_s1(n, errors):
    """A test on a stock s1 alone, with s2 flooded under the ledger."""
    z, bw = (x.ravel() for x in np.meshgrid(np.geomspace(1.15e3 * sqrt(n), 125e3, 40), np.arange(7, 12.1, .25)))
    out = []
    for part in PARTS:
        a = turn(.915 * M["ln_pass"](round(1.3 * part, 3), np.sqrt(TAU * 20 / 3 * 1280 * n) / z)[:, :80:2], n)
        shown = 2.0 ** M["LQ"][:80:2] / a
        fit = 1 - M["rime"](np.sqrt(M["wide"](posterior(1.3 * (1 - part), 1536), budget_for(shown), n) ** 2 + errors * (Q / 2 ** bw[:, None]) ** 2 / 12))
        out.append([x.ravel() for x in np.broadcast_arrays(a / np.maximum(fit, 1e-9), bw[:, None], z[:, None], fit, shown * fit)])
    return kept(out)


@cache
def on_both(n, errors):
    """A test on both parts of a stock key."""
    h, bw, z = (x.ravel() for x in np.meshgrid(M["HS"][::2], np.arange(7, 12.1, .25), np.geomspace(1.2e3 * sqrt(n), 125e3, 40)))
    b = np.sqrt(TAU * 20 / 3 * (1280 * n / z**2 + 1536 * n / np.maximum(h**2 - errors * (Q / 2**bw) ** 2 / 12, 1)))
    h, bw, z, b = (x[b < .59] for x in (h, bw, z, b))
    fit = (1 - M["rime"](h))[:, None]
    a = turn(.915 * M["ln_pass"](1.3, b)[:, ::2], n) / fit
    return kept([[x.ravel() for x in np.broadcast_arrays(a, bw[:, None], z[:, None], fit, 2.0 ** M["LQ"][::2] / a)]])


@cache
def no_test(n, errors):
    """No test at the same settings: Rime's steering, 1.3 bits lost, split in the same ways."""
    out, bw = [], np.arange(7, 13.5, .125)[None, :]
    for part in PARTS:
        z, d = (M["wide"](posterior(1.3 * x, k), M["BUD"], n)[:, None] for x, k in ((part, 1280), (1 - part, 1536)))
        fit = 1 - M["rime"](np.sqrt(d**2 + errors * (Q / 2**bw) ** 2 / 12))
        out.append([x.ravel() for x in np.broadcast_arrays(1 / np.maximum(fit, 1e-9), bw, z, fit, M["LIFE"][:, None] * fit)])
    return kept(out)


TESTS = {"s2": on_s2, "s1": on_s1, "both": on_both}


def priced(model, rs, n, root=0, most=1e18, per=0, where=False):
    """Least bytes of the busiest party, of the mean party and of the busiest signer alone, each at its own best choice. per is charged for each attempt in place of the link."""
    a, bw, z, fit, lasts = model
    best, at, kinds = [np.inf] * 3, None, {}
    for r in rs:
        kinds.setdefault((r.name, r.w, r.z, r.voices, r.fixed, r.key), []).append(r.count)
    for k in (KZ if any(r.z for r in rs) else (9,)) if a.size else ():
        ok = (1 - 2 * M["tail"](np.minimum(k, 524092 / z))) ** 1280
        w, bits, uses = 2 * a * bw / ok, np.log2(z), np.minimum(lasts * ok, most)
        cost = [(name, sum(c), w * x + ((2 * y * (bits + log2(2 * k)) if y else 160 * (bits + log2(v / n) / 2 + 2.15) if v else 0) + (0 if per else fixed)) / fit / ok + per * a * bool(fixed) + (key + root) / uses)
                for (name, x, y, v, fixed, key), c in kinds.items()]
        top = lambda names: np.max([c for x, _, c in cost if x in names], axis=0)
        got = top(("signer", "helper")), sum(m * c for _, m, c in cost) / sum(m for _, m, _ in cost), top(("signer",))
        if got[0].min() < best[0]:
            at = (lambda i: (a[i], lasts[i], log2(2 * k * z[i])))(got[0].argmin())
        best = [min(x, y.min()) for x, y in zip(best, got)]
    return at if where else best


def level(rs, n, err, i):
    """The least price of a root, in MB on a grid of 10% from 5 MB to 2 GB, at which some test draws level by count i (bisection)."""
    grid = np.geomspace(5e6, 2e9, 64)
    wins = lambda r: min(priced(x(n, err), rs, n, r)[i] for x in TESTS.values()) < priced(no_test(n, err), rs, n, r)[i]
    lo, hi = -1, len(grid)
    while hi - lo > 1:
        lo, hi = (lo, (lo + hi) // 2) if wins(grid[(lo + hi) // 2]) else ((lo + hi) // 2, hi)
    return f"{grid[hi] / 1e6:.0f}" if hi < len(grid) else "none"


def in_turn(t):
    """Trimmed Nilas on T holders, beside T - 1 that rest while keys take turns."""
    return shape("ahead", f"alone {t}")[0] + [Role("helper", t - 1, 0, 0, 0, 0, 0, 0)]


if __name__ == "__main__":
    turns = lambda t, f: (f + 1, (f + 1) / t, (112 + 32 * (t - f - 1)) * (f + 1) / t, 7837 * (f + 1) / t)
    print("control: the tested model gives 2355 and 2919:", *(int(M["tested"](M["cheapest"](n, s), x, k)[0]) for n, s, x, k in (turns(5, 2), turns(25, 12))),
          "| this file's grid on the same bytes:", *(f"{priced(on_s2(t, t), [Role('signer', t, 96, 0, 1, 112 + 32 * (t - 1), 7837, 0), Role('helper', t - 1, 0, 0, 0, 0, 0, 0)], t)[1]:.0f}" for t in (3, 13)))
    print("(C1) for 22 and 30 triples and 27 pairs:", *(blocks(*MORE[x], goal="voices").c1() for x in ("22 triples", "30 triples", "27 pairs")), "| control, one group less:", blocks(*MORE["22 triples"], goal="voices").without(0).c1())
    light = lambda t, f: [x for g, x in forms(t) if g == f and not x.startswith("pairs") and most_groups(x) <= 16]
    print("\nTests at the settings of tested_renewed.py. Each cell: busiest, mean, signer alone. Cells: vouches | roots at 0.23, 0.51, 1.37 MB on keys of a day")
    cells, show = [(0, 1e18)] + [(r, DAY) for r in (231e3, 509e3, 1370e3)], lambda v: " ".join(kb(x) if x < 1e5 else "-" for x in v)
    for t in SIZES:
        shapes = [("T in turn", (in_turn(t), t, t))] + [(f"{f}, {x}", shape(f, x)[:3]) for f, x in [("ahead", f"pairs {t} {t - 1}"), ("ahead", f"path {t}")] + [(f, x) for f in ("fixed", "by request") for x in light(t, f)]]
        found, margin = [], [np.inf] * 4
        for name, (rs, n, err) in shapes:
            got = {k: [priced(x(n, err), rs, n, *c) for c in cells] for k, x in TESTS.items() if k != "both" or n <= 13}
            low, no = np.min(list(got.values()), axis=0), np.array([priced(no_test(n, err), rs, n, *c) for c in cells])
            kind = min(got, key=lambda k: got[k][0][0])
            print(f"  {t}, {name}: best test", " | ".join(map(show, low)), "|| no test", " | ".join(map(show, no)), "|| under vouches %s, attempts %.2f, life %.0f" % (kind, *priced(TESTS[kind](n, err), rs, n, where=True)[:2]))
            found, margin = found + [low], np.minimum(margin, (low / no).min(1) - 1)
        print(f"  {t}, least tested, busiest and mean:", " | ".join(show(x[:2]) for x in np.min(found, axis=0)), "|| least margin over no test, %:", *(f"{100 * x:.0f}" for x in margin), flush=True)
    print("  the root's price in MB at which a test draws level at the best life (busiest, mean, signer alone):",
          *(f"{name} {' '.join(level(*y, i) for i in range(3))};" for t in (2, 3) for name, y in ((f"{t} in turn", (in_turn(t), t, t)), (f"pairs at {t}", shape("ahead", f"pairs {t} {t - 1}")[:3]), (SIZES[t][0], shape("fixed", SIZES[t][0])[:3]))))
    print("  pairs at T of 2T, a signer alone: no test; best test with 0 and 65 B charged for each attempt. Vouches | helped Moulin, a day | 1.37 MB, best life")
    for t in (2, 3, 12):
        rs, n, err = shape("ahead", f"pairs {t} {t}")[:3]
        print(f"    {t}:", " | ".join(f"{priced(no_test(n, err), rs, n, *c)[2]:.0f}; " + " ".join(f"{min(priced(x(n, err), rs, n, *c, per=p)[2] for x in TESTS.values()):.0f}" for p in (0, 65))
                                     for c in ((0, 1e18), (MOULIN.get(t, 1370e3), DAY), (1370e3, 1e18))))
