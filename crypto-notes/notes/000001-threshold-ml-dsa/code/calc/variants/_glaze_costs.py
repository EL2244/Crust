"""Glaze's cost model, for glaze_costs.py, glaze_centred_costs.py, glaze_caps.py and the prices of other forms.

From the widths of the nonces it forms B, the level, the chain and the format pass, and from these the bytes, rounds and work of a later signature.
- The variance of a rest is the optimum over the split of the key's budget, with 1% more for recentring where the key is over 100 hard keys wide. The
  specification recentres from 13 of 19 on, so at 11 of 15 this is room.
- B carries two margins that no rule derives: the key 0.33% wider than its widths (ROOM), and B^2 larger by 0.5% (SLACK), of which the rounding of kappa takes 0.3
  to 0.4%. The specification's rows carry both. The tests of B are glaze_key_check.py and part 4 of glaze_caps.py, which run the check itself.
- The cap of the key check lets 98% of keys pass, for rests with normal coefficients. It is a quadratic in the normal quantile through sampled quantiles down to
  2e-5, and glaze_caps.py tests it in the far tail.
- The level keeps the clipped mass of the summed score under 0.25 over 2^72 attempts, with all signers but one cheating, and the chain keeps its cut under 0.03.
- The hint pass is simulated, with normal noise, and the box on z reads no key. The fitted pass follows Rime's rule of steering: on 65 a curve through eleven
  points from 21,000 to 26,000, under which Glaze's rule passes 0.1% less to 2.3% more often (glaze_hint_rates.py), and on 87 one through seven points of
  steered_hints.py. The measured pass is that of the crate's steering (grid.txt and spread.txt in code/glaze/centred/runs).
- The pool takes lines through four stored rows of the engine, and spreads what it sends once over 10,000 attempts.
- The proof with its leaf takes 55.5 kB (glaze_proof_size.py), and work is a fit to the crate's stored runs with the pool. kB is 1,000 bytes.
"""
import json
import re
from collections import namedtuple
from functools import cache
from math import ceil, comb, exp, log, sqrt
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq, nnls
from scipy.special import ndtr, ndtri

import _capped_joint_glaze as GL
import _glaze_rows as gr
import _steered_hints

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
F65, F87, Q, W, LN2 = gr.F65, gr.F87, gr.Q, 3.5, log(2)
WIDE, ONE, NARROW = (7.2, 1.475), (1.0, 1.0), (1.0, 0.663)
# D0 and the 63 shells of the radius (32, and 32 parts of the top one) are those of proofs/glaze.md, whose margin of 0.0038 on a cheater's score is rounded up.
# The reserve on the second part takes 1,200, above the smoothing bounds of both formats.
PROOF, D0, MARGIN, ROOM, SLACK, SPREAD = 55.5, 0.016, 0.004, 1.003275, 1.005, 10000
BETA = {"65": 196, "87": 120}
# dev0 is the centred row's deviation, or 0. block 0 stands for blocks of one expected pass of the joint test, in the limit of many attempts.
Row = namedtuple("Row", "fmt key t n signers bits dev1 dev2 dev0 b level chain block passes")
Price = namedtuple("Price", "sent received attempts prepared rounds")


def name(r):
    key = " (%g, %g)" % r.key if r.fmt == F87 else ""
    return "%s%s, %d of %d" % (r.fmt.name, key, r.t, r.n) + (", %d sign" % r.signers if r.signers > r.t else "")


# ---- the key
@cache
def split(t, n):
    kinds = [(g, 0) for g in range(1, n - t + 1)]
    return kinds, GL.opt(t, n, kinds, lambda p: GL.rest(t, n, t, kinds, p), seeds=4)[1]


@cache
def rest(t, n, signers):
    """The variance of a rest among that many signers, over the square of the key's width."""
    if t == n:
        return 1.0
    kinds, p = split(t, n)
    return GL.rest(t, n, signers, kinds, p) * (1.01 if comb(n, t - 1) / p[0] > 1e4 else 1)


def rests(t, n, all_sizes=True):
    """The rests that the key check reads, over the sets of all sizes from t on or of t alone."""
    return sum(k * comb(n, k) for k in range(t, n + 1 if all_sizes else t + 1))


# ---- the cap of the key check: a quantile of mean + ratio sd over 128 roots, in units of the mean
TAILS = np.array([.5, .2, .05, 1e-2, 1e-3, 1e-4, 2e-5])


@cache
def moments(fmt, count=1500000):
    """Means and covariances over the roots of three sums of squares: the first part, the other rows and one row."""
    rng, out = np.random.default_rng(2), []
    for _ in range(count // 50000):
        e = [rng.standard_gamma(s, (50000, 128), dtype=np.float32) for s in (fmt.l, fmt.k - 1, 1)]
        mean = [x.mean(1, dtype=np.float64) for x in e]
        c = [x - m[:, None].astype(np.float32) for x, m in zip(e, mean)]
        out.append(np.stack(mean + [(c[i] * c[j]).mean(1, dtype=np.float64) for i, j in ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))], 1).astype(np.float32))
    return np.concatenate(out).astype(np.float64)


@cache
def cap_fit(fmt, load, wide):
    x, a, b = moments(fmt), load / fmt.l, (1 - load) / (fmt.k - 1 + wide)
    c = b * wide
    spread = np.sqrt(a * a * x[:, 3] + b * b * x[:, 4] + c * c * x[:, 5] + 2 * (a * b * x[:, 6] + a * c * x[:, 7] + b * c * x[:, 8]))
    return np.polyfit(-ndtri(TAILS), np.quantile(a * x[:, 0] + b * x[:, 1] + c * x[:, 2] + fmt.spread / fmt.tau * spread, 1 - TAILS), 2)


def own_cap(fmt, load, wide, count):
    """The cap at a row's own shape. load: the first part's share of the shift; wide: the variance of the other rows over that of the centred one."""
    return float(np.polyval(cap_fit(fmt, round(load, 3), round(wide, 3)), -ndtri(0.02 / count)))


def coarse_cap(fmt, load, wide, count):
    return own_cap(fmt, round(load * 50) / 50, round(wide * 20) / 20, count)


def one_cap(fmt, load, wide, count):
    """One fit for all rows of 65 with no centred row, at a load of 0.42. At their own loads, 0.36 to 0.39, the cap lies up to 0.014 higher (key_check_cap.py)."""
    return GL.cap(count)


# ---- B, the level and the chain
def shape(fmt, key, signers, bits, dev1, dev2, dev0=0, narrow=1.0):
    """The squared shift over tau on the two parts, and the variances of one nonce on the other rows and on row 0. narrow: a factor on the width of column 0."""
    cell = (Q / 2 ** bits) ** 2 / 12
    v, v0 = dev2 ** 2 / signers - cell, (dev0 or dev2) ** 2 / signers - cell
    return 256 * key[0] ** 2 * signers * (fmt.l - 1 + 1 / narrow ** 2) / dev1 ** 2, 256 * key[1] ** 2 * ((fmt.k - 1) / v + 1 / v0), v, v0


def pad(fmt, key, signers, bits, dev1, dev2, dev0, var, count, cap=own_cap, smooth=None, d0=D0, room=ROOM, narrow=1.0):
    """B for rests of variance var, of which the check reads count. smooth: the smoothing bound, by default the format's."""
    one, two, v, v0 = shape(fmt, key, signers, bits, dev1, dev2, dev0, narrow)
    square = fmt.tau * var * (one + two) * room ** 2 * cap(fmt, one / (one + two), v / v0, count)
    omega2 = max(1200 ** 2 / v, 32 * (smooth or fmt.smooth) ** 2 * signers / (narrow * dev1) ** 2)
    return sqrt(max(square * SLACK / (1 - omega2), square + d0 ** 2))


def level(signers, b, margin=MARGIN, budget=0.25, cheaters=None, log2_attempts=72):
    lack = lambda x: GL.clip_mass(signers, b, x, (32, 2), margin, signers - 1 if cheaters is None else cheaters) + log2_attempts * LN2 - log(budget)
    return brentq(lack, 2.4 * sqrt(signers) * b, 30 * sqrt(signers) * b, xtol=1e-4)


def chain(signers, b, lam, log2_attempts=72):
    return GL.levels(b * sqrt(signers), lam, log2_attempts, 0.03) + 1


guess = lambda signers, b: 9.2 * b * sqrt(signers) + signers * b * b / 2 + 0.1  # a rough level, which ranks widths before the best ones are priced
expected = lambda lam: exp(lam) / (1 - exp(-W))  # attempts for one pass of the joint test
up = lambda x, digits: ceil(x * 10 ** digits) / 10 ** digits


# ---- the format pass
def box(fmt, dev, polys):
    return float(1 - 2 * ndtr(-(2 ** 19 - BETA[fmt.name]) / dev)) ** (256 * polys)


@cache
def fit_87():
    h, p = zip(*((k[2], x[0]) for k, x in _steered_hints.stored().items() if k[:2] == ("87", 0)))
    return np.polyfit(h, ndtri(p), 2)


def hints(fmt, dev2):
    return GL.p_hint(dev2) if fmt == F65 else float(ndtr(np.polyval(fit_87(), dev2)))


def fitted(fmt, dev1, dev2, dev0=0):
    """The pass with no centred row, on the fit of the format."""
    return hints(fmt, dev2) * box(fmt, dev1, fmt.l)


FIRST, ZERO = np.arange(100000, 140001, 2500.), np.arange(30000, 90001, 10000.)


@cache
def grid(fmt, rule, offsets=4096, file="grid.txt"):
    """Means over the keys, by dev2 and dev0, of the hint pass and of the joint pass of hints and column 0 at each dev1 of FIRST."""
    found = {}
    for x in (x.split() for x in (ROOT / "code/glaze/centred/runs" / file).read_text().splitlines() if x[:1].isdigit()):
        if (x[0], x[1], int(x[2])) == (fmt.name, rule, offsets):
            found.setdefault((float(x[4]), float(x[5])), []).append([float(x[6])] + [float(v) for v in x[8:25]])
    return {k: np.mean(v, 0) for k, v in found.items()}


@cache
def curves(fmt, kind, offsets=4096):
    """The range of dev2, and cubics in dev2 through the probits of the joint pass. kind: centred, even (a centred row with dev0 = dev2) or plain."""
    g = grid(fmt, "plain" if kind == "plain" else "centred", offsets)
    h = sorted({k[0] for k in g})
    z = ndtri(np.clip([[g[x, y][1:] for y in (ZERO if kind == "centred" else [x])] for x in h], 1e-6, 1 - 1e-6))
    return (h[0], h[-1]), np.polyfit(np.array(h) / 1e4, z.reshape(len(h), -1), 3)


@cache
def sheet(fmt, kind, offsets, dev2):
    z = np.array([(dev2 / 1e4) ** j for j in (3, 2, 1, 0)]) @ curves(fmt, kind, offsets)[1]
    return RegularGridInterpolator((ZERO, FIRST), z.reshape(len(ZERO), -1), method="cubic") if kind == "centred" else z


def joint(fmt, kind, dev1, dev2, dev0=0, offsets=4096):
    s = sheet(fmt, kind, offsets, dev2)
    return float(ndtr(s((dev0, dev1)) if kind == "centred" else np.interp(dev1, FIRST, s)))


def measured(kind, offsets=4096, narrow=1.0):
    """The pass under the crate's rule, as a function of format and deviations."""
    return lambda fmt, dev1, dev2, dev0=0: joint(fmt, kind, narrow * dev1, dev2, dev0, offsets) * box(fmt, dev1, fmt.l - 1)


def nine(fmt, dev1, dev2, dev0):
    """The pass of a centred row: the mean over nine keys where spread.txt has its widths, and else the grid on three keys."""
    x = grid(fmt, "centred", file="spread.txt").get((dev2, dev0))
    return measured("centred")(fmt, dev1, dev2, dev0) if x is None else float(np.interp(dev1, FIRST, x[1:])) * box(fmt, dev1, fmt.l - 1)


# ---- bytes, rounds and work
@cache
def stored(design):
    """The stored rows of a benchmark: a list of (setting, {cost: row})."""
    out = {}
    for row in map(json.loads, (ROOT / "benchmarks/rows" / (design + ".jsonl")).read_text().splitlines()):
        out.setdefault(json.dumps(row["setting"]), {})[row["what"]] = row
    return [(json.loads(k), v) for k, v in out.items()]


@cache
def lines():
    """kB for an attempt against the chain, sent and received, with 24 B for the links, and kB once for a pool against the signers, on Glaze's own four rows."""
    rows = [(s, v) for s, v in stored("glaze-engine") if "format" not in s]
    fit = lambda x, what, more: np.poly1d(np.polyfit([s[x] for s, _ in rows], [(v[what]["value"] + more) / 1e3 for _, v in rows], 1))
    return fit("chain", "bytes-attempt", 24), fit("chain", "in-bytes-attempt", 24), fit("t", "bytes-pool-fixed", 0), fit("t", "in-bytes-pool-fixed", 0)


def pool(n, signers, spread=SPREAD):
    """kB sent and received for one prepared attempt, at a chain of n, on the ring-LWE engine."""
    out, back, out_once, back_once = lines()
    return float(out(n) + out_once(signers) / spread), float(back(n) + back_once(signers) / spread)


def blocks(r):
    """Blocks and prepared attempts for one signature."""
    a = expected(r.level)
    count = 1 / (r.passes * (1 - ((1 - 1 / a) ** r.block if r.block else exp(-1))))
    return count, count * (r.block or a)


def price(r, parts="cheaper", proof=PROOF, engine=pool, verifiers=None, response=None):
    """kB per party and later signature. An attempt sends its cells and 10 B for score and digests. With the parts 'own', cells travel both ways, with 6 B from
    each signer, and responses have 23 bits a coefficient. With the parts 'cheaper', an attempt brings a challenge of 60 B, a call brings all cells with paths of
    ten digests, and responses have 20 bits. A party checks the proofs of 'verifiers' others: by default all of them under 'own' and T - 1 under 'cheaper', where
    27.5 B of the score list stand for each other proof."""
    (count, prepared), cells, (out, back), own = blocks(r), 32 * r.fmt.k * r.bits / 1e3, engine(r.chain, r.signers), parts == "own"
    checked = (r.signers if own else r.t) - 1 if verifiers is None else verifiers
    reply = proof + (response or 32 * r.fmt.l * (23 if own else 20) / 1e3)
    call = checked * proof + 0.0275 * (r.signers - 1 - checked) + (0 if own else r.signers * (cells + 0.64))
    return Price(prepared * (cells + 0.01 + out) + reply / r.passes, prepared * ((cells + 0.006 * r.signers if own else 0.06) + back) + call / r.passes,
                 expected(r.level) / r.passes, prepared, 2 * count + 2 / r.passes)


total = lambda p: p.sent + p.received


# ---- rows
def make(fmt, key, t, n, signers, bits, dev1, dev2, dev0, passes, whole=False, var=None, count=None, margin=MARGIN, cheaters=None, **options):
    """The row at given widths. passes is a number or a function. whole: B and the level are rounded up as in the tables, and a block holds a whole number."""
    b = pad(fmt, key, signers, bits, dev1, dev2, dev0, var or rest(t, n, signers), count or rests(t, n), **options)
    b = up(b, 4) if whole else b
    lam = level(signers, b, margin, cheaters=cheaters)
    lam = up(lam, 3) if whole else lam
    return Row(fmt, key, t, n, signers, bits, dev1, dev2, dev0, b, lam, chain(signers, b, lam), max(1, round(expected(lam))) if whole else 0,
               passes(fmt, dev1, dev2, dev0) if callable(passes) else passes)


def choose(fmt, key, t, n, signers, bits, widths, passes, cost, top, whole=False, quick=None, **options):
    """The row of least cost(row) among widths, a list of (dev1, dev2, dev0). All are ranked at a rough level, with the cap 'quick' if given and then
    at a chain of 16, and the best 'top' are priced in full."""
    var, count, ranked = options.get("var") or rest(t, n, signers), options.get("count") or rests(t, n), []
    rough = {k: v for k, v in options.items() if k not in ("var", "count", "margin", "cheaters")} | ({"cap": quick} if quick else {})
    for x in widths:
        if shape(fmt, key, signers, bits, *x)[2] > (4 if whole else 1.12) * 1200 ** 2:
            b = pad(fmt, key, signers, bits, *x, var, count, **rough)
            lam = guess(signers, b)
            r = Row(fmt, key, t, n, signers, bits, *x, b, lam, 16 if quick else chain(signers, b, lam), max(1, round(expected(lam))) if whole else 0, passes(fmt, *x))
            ranked.append((cost(r), x))
    return min((make(fmt, key, t, n, signers, bits, *x, passes, whole, **options) for _, x in sorted(ranked)[:top]), key=cost)


span = lambda a, b, step: range(int(a), int(b) + 1, step)
plain_widths = lambda first, second: [(x, y, 0) for x in span(*first, 2500) for y in span(*second, 250)]


own_price = lambda r, proof=PROOF, engine=pool: price(r, "own", proof, engine, response=3.7)


@cache
def plain(t, n, signers=None, bits=10, search=False):
    """A row on 65 with no centred row, at unrounded B and level and the fitted pass. With 10 bits it is a row of Glaze's own table, whose check reads the sets
    of T alone, and with 11 bits a row of the variants. It takes the widths of the specification's row if there is one, and else the best ones."""
    signers, options = signers or t, dict(cap=one_cap, count=rests(t, n, bits == 11))
    given = built().get((F65, WIDE, t, n, signers, bits))
    if given and not search:
        return make(F65, WIDE, t, n, signers, bits, given.dev1, given.dev2, 0, fitted, **options)
    return choose(F65, WIDE, t, n, signers, bits, plain_widths((105000, 140000), (20000, 27000)), fitted, lambda r: total((own_price if bits == 10 else price)(r)), 30, **options)


@cache
def again(fmt, key, t, n, signers, kind, offsets=4096, cost=lambda r: total(price(r)), top=8):
    """The row that the rule of the centred rows chooses: cells of 11 bits, the crate's pass, the cap of its own shape and whole blocks."""
    low, high = curves(fmt, kind, offsets)[0]
    widths = [(x, y, z) for y in span(low, high, 250 if kind == "plain" else 500) for z in (span(30000, 90000, 5000) if kind == "centred" else (0,))
              for x in span(100000, 140000, 2500)]
    return choose(fmt, key, t, n, signers, 11, widths, measured(kind, offsets), cost, top, True, coarse_cap)


@cache
def centred():
    """The rows with a centred row that the crate lists (list.rs), by number, at the crate's pass."""
    out, kinds = {}, {"G65": (F65, WIDE), "ONE": (F87, ONE), "RIME": (F87, NARROW)}
    for no, kind, rest_of_line in re.findall(r"listed\((\d+), (\w+), (.*)\),", (ROOT / "code/glaze/core/src/list.rs").read_text()):
        t, n, signers, bits, dev1, dev2, dev0, b, lam, m, block, _ = map(int, re.findall(r"\d+", rest_of_line.replace("_", "")))
        if dev0:
            out[int(no)] = Row(*kinds[kind], t, n, signers, bits, dev1, dev2, dev0, b / 1e4, lam / 1e3, m, block, nine(kinds[kind][0], dev1, dev2, dev0))
    return out


@cache
def built():
    """The rows with no centred row that the crate holds (params.rs), with its blocks and at the fitted pass, by format, key, T, N, signers and bits."""
    sizes = dict(re.findall(r"\n    (row\w+\(.*?, \d+, \d+), (\d+)\),", gr.PARAMS))
    out = {}
    for r in gr.table_3() + gr.TABLE_3B + gr.TABLE_3E:
        tail = "{:_}, {:_}, {}, {}, {}".format(r.dev1, r.dev2, *((r.b // 10, r.level // 10) if r.bits == 10 else (r.b, r.level)), r.chain)
        key = tuple(x / 1000 for x in r.widths)
        out[r.fmt, key, r.t, r.n, r.signers, r.bits] = Row(r.fmt, key, r.t, r.n, r.signers, r.bits, r.dev1, r.dev2, 0, r.b / 1e4, r.level / 1e3, r.chain,
                                                           next(int(v) for k, v in sizes.items() if k.endswith(tail)), fitted(r.fmt, r.dev1, r.dev2))
    return out


@cache
def runs():
    """The crate's stored runs of signing: the row as built, the setting and the costs."""
    out = []
    for design, fmt, key in (("glaze", F65, WIDE), ("glaze-keygen", None, None)):
        for s, v in stored(design):
            if "format-pass" in v:
                r = centred()[s["row"]] if "row" in s else built()[fmt, key, s["t"], s["n"], s.get("signers", s["t"]), s.get("cell-bits", 10)]
                out.append((r, s, {k: x["value"] for k, x in v.items()} | {"runs": v["blocks"]["runs"]}))
    return out


terms = lambda r, prepared, calls, checked: [prepared * (r.fmt == F65), prepared * (r.fmt == F87), prepared * (r.dev0 > 0), calls, calls * checked]


def timed():
    """The terms of each run with the pool, over its time. Counts are means over signatures, and a time is the median over the pools of a run."""
    return np.array([np.array(terms(r, v["blocks"] * r.block, 1 / v["format-pass"], r.signers - 1)) / v["cpu-party"] for r, s, v in runs() if s["coins"] == "engine"])


@cache
def rates():
    """ms of one core for a prepared attempt on 65 and on 87, more for one on a centred row, for a call, and for each other signer in a call, whose proof these
    runs check: least relative squares over the stored runs with the pool."""
    return nnls(timed(), np.ones(len(timed())))[0]


def work(r, verifiers=None):
    """Seconds of one core for a signature at the crate's rates, where each party steers each attempt. By default a party checks T - 1 proofs, which extends
    the fit where more than T sign."""
    return float(rates() @ terms(r, blocks(r)[1], 1 / r.passes, r.t - 1 if verifiers is None else verifiers)) / 1e3
