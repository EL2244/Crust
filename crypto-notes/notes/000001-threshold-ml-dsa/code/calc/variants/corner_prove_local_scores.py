"""What a rule on public values saves, against a blind toss and under a new listing (proofs/lower-bounds/local-rounds.md, sections 3 and 4).

Run: python3 corner_prove_local_scores.py [attempts in two stages [attempts in one stage]]   (about five minutes on four cores)
An attempt is drawn as in earned_nearer_shorter_rates.py, in two stages or in one, on stored rows for 17 of 25 on ML-DSA-87.
Its share is the exact chance, over the hidden noise, that the verifier takes the sum. A rule refuses the attempts with the most predicted hints or the highest score of low indices.
Attempts and images are counted as one over the share, with no schedule, so the mean of rounds only names the rows. Listings that are not tested serve later messages.
That a row keeps its pick under a new listing is a sketch: a refused listing has no test, so the sum in Lemma K4 (a) does not grow.
All parties follow the steps, admission is a coin apart from the hints, and no form or simulator stands behind a rule. Errors are deviations over 400 resamplings of the attempts.
"""
import json
import sys
from math import exp, sqrt
from multiprocessing import Pool

import numpy as np
from scipy.special import ndtr

import _corner_one_stage as OS
import _earned_shorter_attempt as SA
import _rime_earned as RE
import corner_one_stage_costs as OC
import earned_nearer_menus as EM
import earned_nearer_shorter_attempt as ES
import earned_nearer_shorter_rates as SR
import rime_earned_rates as RR
from _corner_earned_prices import front
from _corner_one_stage_rule import CELL, CT, ML, Q, Rule, Z, mat_vec
from _rime_capped_parts import times

PS, TOP, PARTS = ML.SETS[87], RE.F[87]["top"], 4
hints = lambda v, dev: ndtr((v - CELL/2)/dev) + ndtr((-v - CELL/2)/dev)
def picks(rng, r, u, a, dev, near, filt, share, k, g, admit, off):
    """For each admitted value among the best k of g fit candidates: predicted hints on all places and on the places off, and the share."""
    pool, t0, at, x = RE.fit_pool(87, *filt)[0], rng.integers(-4095, 4097, PS.n2), np.cumsum(rng.geometric(share, g)) - 1, []
    for j in at:
        v = a.copy(); mv = near[RE.SUBSETS[min(j, len(RE.SUBSETS) - 1)]]; v[mv] -= np.sign(v[mv])*CELL; x.append(v + times(pool[rng.integers(len(pool))], t0))
    h, good, box = np.array([hints(v, dev) for v in x]), rng.random(g) < admit, np.prod(ndtr((TOP - u)/r["s1"]) - ndtr((-TOP - u)/r["s1"]))
    return [(h[i].sum(), h[i, off].sum(), box*RR.fits(x[i], dev, PS.omega)) for i in np.lexsort((h.sum(1), ~good))[:k] if good[i] and at[-1] < RE.most(share, g)]
def two(job):
    r, seed, trials = job; rng, sa, sb, out = np.random.default_rng(seed), r["sa"], r["sb"], []
    pub = SR.Fast(PS, sa, sb, r["m"], r["grid"][0], r["grid"][3], 64, 0, 2)
    for t in range(trials):
        got, _ = pub.draw(rng)
        if got is None: continue
        u, a, I = got; score = pub.score[((a[256:] + pub.step//2)//pub.step).astype(int) % pub.n].sum()
        dev = np.repeat([float(r["sr"]), float(sa)], [256, PS.n2 - 256]); a[I] += rng.normal(size=len(I))*sqrt(sa*sa - sb*sb); dev[I] = sb; a = (a + CELL/2) % CELL - CELL/2
        off = np.ones(PS.n2, bool); off[I] = False
        out += [(seed*trials + t, x, y, score, v) for x, y, v in picks(rng, r, u, a, dev, I[np.argsort(CELL/2 - abs(a[I]))[:RE.NEAR]], tuple(r["filt"]), SA.share(87, tuple(r["filt"])), *r["pick"], r["admit"], off)]
    return out
def one(job):
    r, seed, trials = job; rng, (n, n0), out = np.random.default_rng(seed), r["grid"], []
    rule, ns, dev = Rule(PS, CT.H("rho", 0, n=32), r["sa"], n, n0, 2**(r["lnj"] - 15), 64, 2), np.repeat([n0, n], [256, PS.n2 - 256]), np.repeat([float(r["sr"]), float(r["sa"])], [256, PS.n2 - 256])
    for t in range(trials):
        low = rng.integers(0, ns); u = rule.off(low, rule(low)); o = mat_vec(rule.ahat, u, Z) % Q; a = (low*(CELL//ns) + o + CELL/2) % CELL - CELL/2
        out += [(t, x, y, rule.total(low, o), v) for x, y, v in picks(rng, r, u, a, dev, 256 + np.argsort(CELL/2 - abs(a[256:]), kind="stable")[:RE.NEAR], OS.FREE, 60/512, *r["pick"], 1, np.ones(PS.n2, bool))]
    return out
def kept(x, by, share):
    """The part of all shares that lies on the given share of the rows with the least values in the column by. Ties are split evenly."""
    o = np.argsort(x[:, by], kind="stable"); w, ends = np.cumsum(x[o, 4]), np.append(np.nonzero(np.diff(x[o, by]))[0], len(x) - 1)
    return np.interp(share*len(x), np.append(0, ends + 1), np.append(0, w[ends]))/w[-1]
def sampled(f, x):
    """A value with its deviation over resamplings of whole attempts."""
    rng, groups = np.random.default_rng(0), np.split(x, np.nonzero(np.diff(x[:, 0]))[0] + 1)
    return f(x), np.std([f(np.concatenate([groups[i] for i in rng.integers(len(groups), size=len(groups))])) for _ in range(400)])
def searched(base):
    """The row of one stage that the search of earned_nearer_shorter_attempt.py finds."""
    found, price = [], ES.price
    ES.price = lambda *a, **k: found.append(price(*a, **k)) or found[-1]
    ES.lanes((base, "one", 8.05)); ES.price = price
    return found[-1]
def longer(job):
    """The factor on attempts if the mean over challenges is multiplied by the mean number of listings, as corner_one_stage_costs.py counts it."""
    r, shares = job; S = OC.setting(OC.A, r["T"], "moment"); cv = OS.curves(r["nu"], *S.order, S.hs, tuple(r["tilt"][:2]))
    lm = [OS.least(cv, r["nu"], S.low, 0, r["D"], r["pick"][1]/r["pick"][0]/f, S.room) for f in (1, *shares)]
    return [exp(r["T"]*(x - lm[0])) for x in lm[1:]]
if __name__ == "__main__":
    N2, N1 = (int(x) for x in (sys.argv[1:] + ["2000", "2000"][len(sys.argv) - 1:])); ok, SHARES = [], (.9, .75, .5)
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    r = json.loads(EM.STORE.read_text())["6|17|17|none|0.45|two"]; rows = [OC.at(OC.A, s, "moment", "whole", 3.5) for s in OC.SIZES]; rows += [dict(w, pick=(1, 1)) for w in rows]
    with Pool(PARTS) as pool:
        a, b, c, d = pool.map_async(two, [(r, s, N2//PARTS) for s in range(PARTS)], 1), pool.map_async(one, [(x, x["T"], N1) for x in rows], 1), pool.map_async(longer, [(x, SHARES) for x in rows], 1), pool.map_async(searched, ("none", "sample"), 1)
        x, ys, more, found = np.array(sum(a.get(), [])), [np.array(y) for y in b.get()], c.get(), d.get()
    M = exp(r["lm"]); most = (sqrt(1 + 4*M*M) - 1)/2; keep = most/r["live"]; box = RE.box(87, r["s1"], sqrt(60*320)*r["pair"][0]); live = len(set(x[:, 0]))
    print("1. two stages, the row for 17 of the first menu: M %.4f, alpha %.3f, at most %.3f on two tests | %d attempts, %d with an offset and a pick | mean share %.3f (%.3f), %.3f in the row" % (M, r["live"], most, N2, live, *sampled(lambda y: y[:, 4].mean(), x), r["c"]))
    got = [sampled(lambda y: 1/kept(y, by, keep), x) for by in (1, 2, 3)]
    print("   the factor on attempts: a blind toss %.3f | hints at the pick %.3f (%.3f); the same off I %.3f (%.3f); the score of low indices %.3f (%.3f) | the model of the rank in _corner_earned_prices.py %.3f" % (1/keep, *sum(got, ()), r["c"]/box/(keep*front(r["c"]/box, keep)[0])))
    blind = x.copy(); blind[:, 1] = np.random.default_rng(1).random(len(x)); z = sampled(lambda y: 1/kept(y, 1, keep), blind)
    check("the rule on hints at the pick lies under the blind toss by three errors or more, and the mean share within 0.06 of the row", got[0][0] + 3*got[0][1] < 1/keep and abs(x[:, 4].mean() - r["c"]) < .06)
    check("control seen to fail: a rule that reads a coin pays %.2f" % z[0], abs(z[0] - 1/keep) < .01)
    print("2. one stage, whole rows by moments at 3.5 rounds, with their picks and with none; size, pick | attempts; mean share, model | % of images saved if the best", *SHARES, "of the listings are tested: by hints at the pick | the same at the larger M | by the score of low indices")
    for w, y, m in zip(rows, ys, more):
        save = lambda by: [sampled(lambda v: 100 - 100*f/kept(v, by, f), y) for f in SHARES]; model = OS.rate(87, w, OS.FREE, w["pick"], 100, 1, w["lnj"])*RE.box(87, w["s1"]); h = save(1)
        print("   %d, %d of %d | %d; %.3f, %.3f | %s | %s | %s" % (w["T"], *w["pick"], len(set(y[:, 0])), y[:, 4].mean(), model, " ".join("%.1f (%.1f)" % v for v in h), " ".join("%.1f" % (100 - (100 - v[0])*k) for v, k in zip(h, m)), " ".join("%.1f (%.1f)" % v for v in save(3))), flush=True)
        ok.append(abs(y[:, 4].mean() - model) < .05)
    check("the mean shares lie within 0.05 of the model", all(ok[2:]))
    blind = ys[0].copy(); blind[:, 1] = np.random.default_rng(1).random(len(blind)); z = sampled(lambda v: 100 - 50/kept(v, 1, .5), blind); check("control seen to fail: a rule that reads a coin saves nothing within three errors", abs(z[0]) < 3*z[1])
    print("3. rows of one stage in the search of earned_nearer_shorter_attempt.py, with no check and after one: %s" % "; ".join("%.0f kB, M %.3f, alpha %.3f" % (v["kB"], exp(v["lm"]), v["live"]) for v in found))
    print("all checks hold" if all(ok) else "FAILED"); sys.exit(0 if all(ok) else 1)
