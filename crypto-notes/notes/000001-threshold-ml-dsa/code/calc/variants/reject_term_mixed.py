"""Totals for proofs/lower-bounds/reject-term.md and ideas/test-split/joint-term.md: local tests beside a term of signs, with the term's own bytes. All figures are estimates.

Run:  python3 reject_term_mixed.py              prints the tables and checks
      python3 reject_term_mixed.py --controls   halves the signs of a mixed term in the formula, drops the products from a sign's price,
                                                shortens the shifts of one length by a fifth and stops the search for the line after two passes; these checks must then fail
      python3 reject_term_mixed.py --search     finds the points again and rewrites _reject_term_mixed.json (about half an hour; --part I/N does one of N shares into a file of its own)
The model is the smooth one of reject_term_bytes.py, level with a stock key, with its fit of a centred row. Hints get no credit for signs. A term damps as a Gaussian share
1/J - 1, for the Fisher information J at one place. Own signs: each place has its own weighted signs. Mixed signs: a public matrix with
orthonormal rows mixes all signs, and J comes from the fixed point for such frames, which a Gibbs sampler checks at a quarter of the size.
On the line each figure takes the cap on passes at which Q times its own count is 2^44, and in eight rounds the count holds all attempts of the sessions.
The search leaves 1 to 2%. A term of signs takes shares up to 67. Above this the smooth count falls under Theorem 1 (reject_term_offsets.py, part 6).
"""
import json
import sys
import zlib
from functools import lru_cache
from importlib import import_module
from importlib.util import module_from_spec, spec_from_file_location

from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq
from scipy.special import ndtr

import _centred as CE
from _mixed_gibbs import chain, mixer, paley
from _mixed_signs import mixed
from _reject_term import *
from _rime_capped import G2, S0, _blur, _G, _H, hints, pz, schedule

here = Path(__file__).resolve().parent
sys.path.append(str(here.parent / "moulin"))
spec = spec_from_file_location("sharing", here.parent / "rime" / "_sharing.py")
sharing = module_from_spec(spec)
spec.loader.exec_module(sharing)
CONTROLS, SEARCH = "--controls" in sys.argv, "--search" in sys.argv
STORE = here / "_reject_term_mixed.json"
DATA = json.loads(STORE.read_text())
SETS = {"17": (17, 1.0), "14 of 20": (14, float(sharing.best(14, 20))), "13 of 25": (13, float(sharing.best(13, 25))), "17 of 25": (17, float(sharing.best(17, 25)))}
SHARES, SIGNS, SESSIONS, seen = [0.3, 0.6, 1, 1.5, 2, 3, 4, 6.5, 8, 10, 12, 16, 22, 30, 45, 70], range(1, 8), 1.2, []
LINE = []  # log2 of Q times the count, for each printed figure on the line
CELLS = []  # each printed cell


def check(name, holds, control=False):
    seen.append((bool(holds), control))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


# ---- the price of a sign: a source, its square and the opening, in a session at the caps of a block ----
def sign_price(form, ct, t=17, n=16384, prime=240 * 8380417 * 8192 + 1):
    costs, engine_modules, own_checks = import_module("costs"), import_module("engine_modules"), import_module("engine_layouts").own_checks
    costs.EXPECTED["pool"], c = (ct, ct), costs.HASHED
    up, key, products, first, response = (costs.engine if form == "ring" else engine_modules.engine)(t, "pool", ct * n)
    parts = [costs.listed(t, 2 * costs.NONCE + 3 * c["toss"]), up, costs.echo(t, c["opening"]), key, costs.final_check(t, c, first, response)] + [products] * (not CONTROLS)
    return costs.add(*parts)[0] / (ct * n) / ((1 - max(own_checks(t), 2e-4 * t)) * (1 - ct * n / prime))


# ---- damping ----
def own(w, rho):
    w = np.asarray(w) * math.sqrt(rho / (np.asarray(w) ** 2).sum())
    c, y = np.array(np.meshgrid(*[[-1, 1]] * len(w))).reshape(len(w), -1).T @ w, np.arange(0.02, w.sum() + 8, 0.04)
    g = np.exp(-(y[:, None] - c[None, :]) ** 2 / 2)
    return 1 / (2 * (((c[None, :] - y[:, None]) * g).mean(axis=1) ** 2 / np.maximum(g.mean(axis=1), 1e-300)).sum() * 0.04 / ROOT) - 1


TABLE = np.array([[own(DATA["weights"]["%d,%g" % (k, r)], r) for r in SHARES] for k in SIGNS])
eff = RegularGridInterpolator((np.array(SIGNS, float), np.log(SHARES)), np.log(np.maximum(TABLE, 1e-3)))


def gibbs(q, n, th, runs=6):
    """1/J - 1 on each group, by sampling from the true signs under rows of a Paley matrix of order q + 1. reject_term_gibbs.py makes more runs, also at full size."""
    rng, out = np.random.default_rng(5), []
    m = mixer(paley(q), n, th, rng)
    for run in range(runs):
        first, second = chain(*m, rng, run)[0]
        out.append([g.mean() for g in np.split(first * second, np.cumsum(n)[:-1])])
    return 1 / np.mean(out, axis=0) - 1


# ---- openings in two or three stages ----
@lru_cache(None)
def hints3(sa, sb, sc, f2, f3, lnj, n, extra):
    """The chance that 55 hints suffice after three stages: a share f2 of the places is refined past sa, and f3 past sb. Tilt and spread are those of hints()."""
    ha, hb, b2, w = _H(sa), _H(sb), math.sqrt(sa * sa - sb * sb), np.ones(_G)
    pc = _blur(_H(sc), math.sqrt(sb * sb - sc * sc))
    for _ in range(6):
        def at(l3):
            in3 = hb - pc > l3
            w2 = _blur(np.where(in3, pc + l3, hb), b2)
            order = np.argsort(w2 - ha)
            j, in2 = int(np.searchsorted(np.cumsum(w[order]) / _G, f2)), np.zeros(_G, bool)
            in2[order[:j]] = True
            return (w * in2 * _blur(in3 * 1.0, b2)).mean(), in2, in3, (ha - w2)[order[min(j, _G - 1)]], w2
        lo, hi = 0.0, (hb - pc).max()
        for _ in range(22):
            lo, hi = ((lo + hi) / 2, hi) if at((lo + hi) / 2)[0] > f3 else (lo, (lo + hi) / 2)
        _, in2, in3, l2, w2 = at(hi)
        v, s = np.where(in2, _blur(np.where(in3, pc, hb), b2), ha), np.where(in2, w2 + l2, ha)
        tilt = lambda t: (lambda u: u / u.mean())(np.exp(-t * (s - s.min())))
        w = tilt(brentq(lambda t: (tilt(t) * np.log(tilt(t))).mean() * n - (lnj - math.log(4 * math.pi * lnj) / 2 + 0.577), 0, 60, xtol=1e-4))
    mu, var = n * (w * v).mean() + extra + 0.6, n * (w * (v - v * v)).mean() + n * ((w * v * v).mean() - (w * v).mean() ** 2) * 0.35 + extra
    return float(ndtr((55.5 - mu) / math.sqrt(var)))


def shape(o, y):
    """Blocks (places, total deviation), the verifier's rate and the places that a basis fixes. y: widths, shares, pair, loss, places, signs."""
    s1, sa = 500 * round(2 * np.clip(y[0], 110, 150)), 500 * round(np.clip(y[1], 50, 200))
    sb, nb = 500 * round(np.clip(y[2], 20, sa / 500 - 4)), 12 * round(np.clip(y[7], 5, 70))
    fixed, row, wide, lnj, extra, rate, z = 0, 65000, 1.0, math.log(o.get("offsets", 65536)), 0.0, pz(s1) ** 1280, s1
    if o["row"] == "centred":
        fixed, wide, lnj, extra, rate = 256, CE.WIDER, math.log(o.get("offsets", 4096)), CE.spent(row), float(CE.box(s1))
    if o["row"] == "basis":
        fixed, row = 172, 1000 * round(np.clip(y[12], 40, 110))
        extra, rate = round(2 * fixed * ndtr(-G2 / math.sqrt(8500**2 + row**2 + S0**2)), 2), pz(s1) ** 830 * pz(np.hypot(s1, 20000)) ** 450
    n = 1536 - fixed
    if o["stages"] == 3:
        sc, nc = 500 * round(np.clip(y[10], 16, sb / 500 - 3)), min(12 * round(np.clip(y[11], 4, 40)), nb - 24)
        fit, blocks = hints3(wide * sa, wide * sb, wide * sc, nb / n, nc / n, lnj, n, extra), [(1280, z), (n - nb, sa), (nb - nc, sb), (nc, sc)]
    else:
        fit, blocks = hints(wide * sa, wide * sb, nb / n, lnj, n, extra), [(1280, z), (n - nb, sa), (nb, sb)]
    return blocks + [(fixed, row)] * (fixed > 0), max(fit * rate, 1e-3), fixed


def value(o, y, full=False):
    (t, m), (blocks, ok, fixed), cap, kind = SETS[o["set"]], shape(o, y), o["cap"], o["term"]
    top = o.get("top", 8 if kind in ("free", "whole") else 4.2)
    th = list(np.exp(np.clip(y[3:5], -0.38, top)))
    th.append(float(np.exp(np.clip(y[13], -0.38, top))) if o["row"] == "basis" else th[0])
    bits, x2, places = float(np.clip(y[6], 0.6, 3)), float(np.clip(y[5], math.log(1.4), math.log(2.65))), np.array([b[0] for b in blocks], float)
    damp, term, box, signs = None, 900.0 * (kind == "whole"), [0.0], 0.0
    if kind == "own":
        k = np.clip(y[8:10], 1, 7)
        each, signs = np.array([k[0]] + [k[1]] * (len(blocks) - 1), float), (1280 * k[0] + 1536 * k[1]) / 2816
        damp = lambda s: np.exp(eff(np.stack([each, np.log(np.clip(s, SHARES[0], SHARES[-1]))], axis=1)))
    if kind == "mixed":
        signs = float(np.clip(y[8], 1.0, 5))
        def damp(s):
            g2, box[0] = mixed(places, s, 2816 * signs)
            return np.maximum(s / g2, 1e-3)
    make = lambda lq: Staged(t, lq, bits, blocks, m, own=[len(blocks) - 1] if fixed else ())
    c = make(44)
    damped = damp(c.shares(th)) if damp else None  # shares and bytes do not read the cap
    r = lru_cache(None)(lambda lq: spread(make(lq), th, x2, credit=kind in ("free", "whole"), damp=damp and (lambda s: damped)))

    def at(f):
        """-ln of what one party keeps, at the cap or on the line of this count."""
        if cap != "line":
            return f(round(cap + math.log2(o["counts"]) - math.log2(ok), 1))
        lq, ln = on_line(lambda lq: t * f(lq) + math.log(o["sessions"]), 2 if CONTROLS else 30)
        LINE.extend([lq + ln / LN2] * full)
        return (ln - math.log(o["sessions"])) / t
    one = (lambda lq: o["count"](make(lq), th, x2)) if o.get("count") else lambda lq: r(lq)[3].min()
    each = c.bytes(th)
    if o["row"] == "basis":
        each -= fixed * (math.log2(8380417 * math.sqrt((t + th[2]) / (2 * math.pi * math.e * blocks[-1][1] ** 2))) - 4) / 8
    if kind == "floor":
        signs = float(places @ np.log2(1 + c.shares(th))) / 2 / 2816
    term += 2816 * signs * o["price"] / 1e3
    kb = lambda f: (math.exp(min(t * f, 50)) * o["sessions"] * each / 1e3 + term + o["response"]) / ok if f < math.inf else f
    if not full:
        return math.log(kb(at(one if o["aim"] == "one" else lambda lq: (r(lq)[3] + r(lq)[4]).min() / 2))) + 20 * max(0.25 - ok, 0) + 30 * max(box[0] - 0.8, 0)

    def pair(lq, short):
        """Two scores, on shifts less the discount for lengths or on shifts of one length."""
        shares, net, less, low, up = r(lq)
        i = int(np.argmin(low + up))
        return math.inf if up[i] <= 0.01 else max(low[i] * short, merged((less if short else net * (0.8 if CONTROLS else 1))[:, i], shares, best_ld(c.kind, lq))[0])
    two, level = (at(lambda lq: pair(lq, True)), at(lambda lq: pair(lq, False))) if o["aim"] == "two" else (math.inf, math.inf)
    f = at(one)
    return kb(f), kb(two), kb(level), math.exp(t * f) * o["sessions"] / ok, term / ok, signs


def search(o, more=()):
    cen, three, best = o["row"] != "plain", o["stages"] == 3, None
    act = list(range(8)) + {"own": [8, 9], "mixed": [8]}.get(o["term"], []) + [10, 11] * three + [12, 13] * (o["row"] == "basis")
    step = np.array([6, 6, 4, 0.6, 0.6, 0.06, 0.5, 4, 0.6 if o["term"] == "own" else 0.3, 0.8, 3, 3, 8, 0.6])
    def descend(y, act, size, calls):
        def g(v):
            z = y.copy()
            z[act] = v
            return value(o, z)
        res = minimize(g, y[act], method="Nelder-Mead", options=dict(maxfev=calls, xatol=0.02, fatol=1e-4, adaptive=True, initial_simplex=y[act] + size * np.vstack([np.zeros(len(act)), np.diag(step[act])])))
        y = y.copy()
        y[act] = res.x
        return res.fun, y
    starts = [[130, (112 if three else 78) + 4 * cen, (56 if three else 38) + 2 * cen, a, b, 0.5, 2.0, 52 if three else 20, 4.5 if o["term"] == "own" else 2.1, 4.5, 33 + 2 * cen, 15, 65, a]
              for a, b in ([(2.4, 2.9), (3.6, 3.4), (5.8, 3.5)] if o["term"] in ("free", "whole") else [(2.3, 2.8), (1.6, 2.0)])]
    for y in map(np.array, starts + list(more)):
        for size in (1.0, 0.5, 0.25):
            f, y = descend(y, act, size, 400)
        found = [(f, y)]
        if o["term"] == "own":
            found = [descend(np.concatenate([y[:8], k, y[10:]]), list(range(8)), 0.3, 200) for k in {(g(u), h(v)) for u, v in [np.clip(y[8:10], 1, 7)] for g in (np.floor, np.ceil) for h in (np.floor, np.ceil)}]
        best = min(found + [best] * (best is not None), key=lambda r: r[0])
    return [round(float(x), 3) for x in best[1]]


def cell(name, cap, row, term, aims, price=26.0, counts=1, sessions=1.0, stages=2, response=3.7):
    """kB on one score, on two scores and on two scores for shifts of one length; attempts, kB for terms and signs per place at the first figure."""
    out = []
    for aim in aims:
        o = dict(set=name, cap=cap, row=row, term=term, aim=aim, price=price, counts=counts, sessions=sessions, stages=stages, response=response)
        key = "|".join(str(v) for v in o.values())
        if key not in DATA["points"] or (SEARCH and key not in FRESH):
            if PART and zlib.crc32(key.encode()) % PART[1] != PART[0]:
                out.append((math.nan,) * 6)
                continue
            DATA["points"][key] = search(o)
            FRESH.add(key)
        out.append(value(o, np.array(DATA["points"][key]), True))
    CELLS.append((min(r[0] for r in out), min(r[1] for r in out), min(r[2] for r in out), *min(out, key=lambda r: r[0])[3:]))
    return CELLS[-1]


FRESH, PART = set(), [int(x) for x in sys.argv[sys.argv.index("--part") + 1].split("/")] if "--part" in sys.argv else None
down = lambda v: "-" if not math.isfinite(v) else "%d" % (10 ** (len(str(int(v))) - (3 if v >= 1000 else 2)) * (v // 10 ** (len(str(int(v))) - (3 if v >= 1000 else 2))))
price = {k: sign_price(*k) for k in (("modules", 648), ("modules", 176), ("ring", 656))}
print("bytes for a sign at 17 signers: %.1f on modules in a long session, %.1f in a short one, %.1f on the ring" % tuple(price.values()))
print("1/J - 1 at the shares 4, 8 and 12: own signs, 1 to 6 | mixed signs, 1, 1.5, 2, 2.25, 2.5 and 3 per place (bits that the view carries per sign)")
for r in (4, 8, 12):
    print("  %d: " % r + " ".join("%.1f" % TABLE[k - 1, SHARES.index(r)] for k in range(1, 7)) + " | " + " ".join("%.1f (%.2f)" % (r / g, i) for b in (1, 1.5, 2, 2.25, 2.5, 3) for g, i in [mixed([1000], [r], 1000 * b)]))
groups, shares = [320, 324, 60], [11, 2.7, 20]
model = np.array(shares) / mixed(groups, shares, 1424 * (0.5 if CONTROLS else 1))[0]
drawn = model if PART else gibbs(1423, groups, shares)
print("the sampler gives " + " ".join("%.1f" % x for x in drawn))
print("shares 11, 2.7 and 20 on 320, 324 and 60 places, 1,424 signs: the formula gives " + " ".join("%.1f" % x for x in model))
extra = [schedule(p, c, 4, 1550, 3700 + 160000, 224, 8.05, 1)[2] * p * c for p, c in ((1 / 200, 0.77), (1 / 300, 0.72), (1 / 650, 0.68))]
print("attempts in sessions for eight rounds over single attempts: " + " ".join("%.2f" % x for x in extra))
B2, ONE, R = ("one", "two"), ("one",), {}
ROWS = [("own signs, one count", (24, 30, "line"), dict(term="own", aims=ONE)), ("mixed, one count", (24, 30, "line"), dict(term="mixed", aims=B2)),
        ("mixed, nine counts", (24, 30), dict(term="mixed", aims=B2, counts=9)),
        ("mixed, nine counts, eight rounds", (20, 22, 24, 26, 30, "line"), dict(term="mixed", aims=B2, counts=9, sessions=SESSIONS)),
        ("the same, three stages", (20, 22, 24, 26, 30, "line"), dict(term="mixed", aims=B2, counts=9, sessions=SESSIONS, stages=3)),
        ("three stages, no sessions", ("line",), dict(term="mixed", aims=B2, stages=3)),
        ("mixed at 7.5 B, nine counts", (24, "line"), dict(term="mixed", aims=ONE, counts=9, price=7.5)),
        ("a whole nonce at 0.9 MB with credit, nine counts", (20, 24, "line"), dict(term="whole", aims=ONE, counts=9, price=0.0)),
        ("the least number of signs", ("line",), dict(term="floor", aims=ONE))]
text = lambda r: "%s; %s; %s (%s, %s, %.1f)" % (*map(down, r[:5]), r[5])
print("kB in all, rounded down: one score; two scores; two scores on shifts of one length (attempts per signature, kB for terms and signs per place, at the first figure)")
for row in ("plain", "centred"):
    for label, caps, kw in ROWS:
        for cap in caps:
            R[row, label, cap] = cell("17 of 25", cap, row, **kw)
        print("  17 of 25, %s, %s: " % (row, label) + " | ".join("%s: %s" % (c, text(R[row, label, c])) for c in caps), flush=True)
for label, caps, kw in (("two stages", ("line",), {}), ("three stages", ("line",), dict(stages=3)), ("three stages, nine counts, eight rounds", (24, "line"), dict(stages=3, counts=9, sessions=SESSIONS))):
    print("  17 of 25, 172 places fixed by a basis, mixed, %s: " % label + " | ".join("%s: %s" % (c, text(cell("17 of 25", c, "basis", "mixed", B2, **kw))) for c in caps), flush=True)
for name, counts in (("17", 1), ("14 of 20", 7)):
    print("  %s, plain, mixed, %d count(s): " % (name, counts) + " | ".join("%s: %s" % (c, text(cell(name, c, "plain", "mixed", B2, counts=counts))) for c in (24, 30, "line")), flush=True)
for label, kw in (("commitments only", dict(response=0.0)), ("eight rounds, with the response", dict(sessions=SESSIONS))):
    print("  13 of 25 on the line, a free term, %s: " % label + " | ".join("%s, %d stages: %s" % (row, s, text(cell("13 of 25", "line", row, "free", B2, price=0.0, stages=s, **kw))) for row, s in (("plain", 2), ("centred", 2), ("basis", 2), ("plain", 3), ("centred", 3))), flush=True)
text7 = (here / "reject_term.py").read_text()
W = {"__file__": str(here / "reject_term.py")}
exec(text7[:text7.index("show = lambda v")] + text7[text7.index("HALF = 523776"):text7.index("def wrapped")], W)


def wrapped(name, cap, nonce):
    """The wrapped form at the second width 30,000, with the five polynomials of z opened one at a time."""
    @lru_cache(None)
    def least(lq):
        found = []
        for bits in W["LOSSES"]:
            c = W["case"](name, lq, "level", W["WIDTHS"]["roomy"], bits, pts=W["LEAN"]["level"], blocks=(1,))
            for x, f, _ in W["leans"](c):
                n = (1 - W["margin"](round(math.exp(np.interp(x, c.x2, c.x1)) * widen(bits), 1), round(-20 - lq)) / W["HALF"]) ** -1280
                found.append((n * 1.5 * math.exp(c.t * f) + (n - 1) / (1 - n**-0.2) / 5 * nonce, n * math.exp(c.t * f)))
        return min(found)
    lq = on_line(lambda lq: math.log(least(lq)[1]), 2 if CONTROLS else 30)[0] if cap == "line" else float(cap)
    LINE.extend([lq + math.log2(least(lq)[1])] * (cap == "line"))
    return least(lq)[0]


if not PART:
    print("the wrapped form, one count, polynomials opened one at a time, at 2^24, 2^30 and the line: " + " | ".join("%s, %d kB a nonce: " % k + ", ".join(down(wrapped(k[0], c, k[1])) for c in (24, 30, "line")) for k in (("17 of 25", 730), ("13 of 25", 46))), flush=True)
if SEARCH or FRESH:
    out = STORE.with_suffix(".%d.json" % PART[0]) if PART else STORE
    out.write_text(json.dumps(dict(weights=DATA["weights"], points={k: DATA["points"][k] for k in sorted(FRESH if PART else DATA["points"])}), separators=(",", ":")).replace('],"', '],\n"'))
check("a sign costs 26 bytes on modules and 20.5 on the ring, within 2%", abs(price["modules", 648] / 26 - 1) < 0.02 and abs(price["ring", 656] / 20.5 - 1) < 0.02, True)
check("at one sign per place the formula returns own signs (0.86, 0.38, 0.06 at the shares 2, 4, 8)", all(abs(r / mixed([1000], [r], 1000)[0] - TABLE[0, SHARES.index(r)]) < 0.02 for r in (2, 4, 8)))
check("at this size the sampler lies within a fifth under the formula", np.all((drawn / model > 0.8) & (drawn / model < 1.05)), True)
check("sessions for eight rounds add a fifth or more", min(extra) >= SESSIONS - 0.01)
both = [r for r in CELLS if math.isfinite(r[1])]
check("two scores lie under two scores on one length, or within 3%%, in each of %d cells that print both" % len(both), all(r[1] <= 1.03 * r[2] for r in both), True)
check("on the line Q times the count is 2^44 within 0.05 bit for each of %d figures" % len(LINE), all(abs(x - 44) < 0.05 for x in LINE), True)
good, total = sum(a for a, c in seen if c or not CONTROLS), sum(1 for a, c in seen if c or not CONTROLS)
print("\n%d of %d checks hold" % (good, total))
sys.exit(0 if good == (0 if CONTROLS else total) else 1)
