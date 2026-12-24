"""Rounds and bytes of a signer set with no spare session, for Rime with earned responses (section 6 of proofs/rime-earned.md).

Run: python3 earned_new_set_costs.py   (about two minutes)
A stored row counts rounds after the message, with spare sessions ready. A new set opens each session in three more rounds: Commit, Open and Refine.
Part 1 counts by session() of _rime_capped.py, on processes that hold credit, since a credit belongs to key and account and not to a set.
Parts 2 to 4 start at credit zero, by lot. A coordinator starts with one session or with ceil(D / K) side by side. After a wait it opens ceil(D / K) sessions side by side, the most that the specification allows,
or only those that the credit lacks, and asks again. Sessions that stay unused are paid. The coordinator of the benchmarks starts with one and opens the most.
Rates of flags and of Combine are those of the stored row, which are models, and in part 4 those of the later signatures in benchmarks/rows.
"""
import json
import sys
from math import exp, log2, sqrt
from pathlib import Path

import numpy as np
from numba import njit
from scipy.stats import binom

import _earned_nearer as NR
from _rime_capped import session

here, checks, RESP, LIM, LOTS, RUNS = Path(__file__).resolve().parent, [], 4480, 8.05, 100000, 10000
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
load = lambda f: json.loads((here/f).read_text())
fixed = lambda T: 224 + 32*(T - 1)
def count(r, K=None, ask=None, turn=1, side=1):
    """kB, rounds in all, attempts and responses for a signature of a new set, on side sessions of K attempts that run side by side."""
    s = session(r["live"]*exp(-r["T"]*r["lm"]), r["c"], side*(K or r["K"]), side*(ask or r["ask"]), r["b"], RESP, side*fixed(r["T"]), turn); return s[0]/1e3, s[1] + 3*s[6], s[2], s[3]
def free(r, K, ask=4, turn=1):
    """As count() in turn, where any four flagged attempts of a session may be asked for, as the specification has it. The four slots of session() err high, more so at a large K."""
    p, c, j = r["live"]*exp(-r["T"]*r["lm"]), r["c"], np.arange(5); pm = binom.pmf(j, K, p); pm[4] = binom.sf(3, K, p); s = 1/(1 - pm @ (1 - c)**j)
    return (s*(fixed(r["T"]) + (r["b"] + 1/4)*K) + RESP/c)/1e3, 5*s + 1/c, s*K, 1/c
def least(r, lim, turn, how=count): return min((*x, K, a) for K in range(r["K"], 12*r["K"]) for a in (1, 2, 4) for x in [how(r, K, a, turn)] if x[1] <= lim)[:5]
def ahead(p, c, most, att, resp, fix, lim, turn):
    """schedule() of _rime_capped.py with three more rounds for each session."""
    s = min(x for x in (session(p, c, k, a, att, resp, fix, turn) for k in {max(1, round(y/p)) for y in np.arange(.05, 3.5, .01)} for a in (1, 2, 4)) if x[1] + 3*x[6] <= lim); return s[0], s[1] + 3*s[6], *s[2:]
@njit
def lots(seed, n, run, N, T, K, D, p, c, early, late, resp, credit, first=1, few=False, side=1, slots=False, wait=3):
    """n times, run signatures in a row, each on a new uniform set of T among N: bytes, rounds, waits and sessions that stay unused. early and late are the bytes of a session up to Refine and after it.
    first sessions open at the start, and side sessions are revealed together. With slots, attempt j lies in slot j mod 4, as session() has it. A wait adds wait rounds."""
    np.random.seed(seed); out = np.zeros((n, run, 4))
    for i in range(n):
        cr = np.full(N, credit)
        for j in range(run):
            S, stock, done, o = np.random.permutation(N)[:T], 0, False, out[i, j]
            while not done:
                if stock < side: more = (side if o[1] else max(side, first)) - stock; stock += more; cr[S] = np.minimum(16*D, cr[S] + more*K); o[0] += more*early; o[1] += 3
                stock -= side; o[0] += side*late; o[1] += 2; f = 0
                for _ in range(side):
                    if not slots: f += min(4, np.random.binomial(K, p)); continue
                    for s in range(4): f += np.random.random() < 1 - (1 - p)**((K - s + 3)//4)
                for _ in range(f):
                    low = cr[S].min()
                    if low < D: more = -((low*few - D)//K); stock += more; cr[S] = np.minimum(16*D, cr[S] + more*K); o[0] += more*early + 16; o[1] += wait; o[2] += 1
                    cr[S] -= D; o[0] += resp; o[1] += 1
                    if np.random.random() < c: done = True; break
            o[3] = stock
    return out
def start(r, credit=0, n=LOTS, run=1, **how):
    """Means and errors, for each place in the run."""
    x = lots(1, n, run, 25 if run > 1 else 1, r["T"] if run > 1 else 1, r["K"], r["D"], r["live"]*exp(-r["T"]*r["lm"]), r["c"], 176 + (r["b"] + 1/8)*r["K"], fixed(r["T"]) - 176 + r["K"]/8, RESP, credit, **how); return x.mean(0), x.std(0)/sqrt(n)
def received(r, unused):
    """kB received: those of the row for each used session, at its mean number, and for an unused one the requests of Open and Refine (list, sum of coarse indices, seeds, offsets)."""
    coarse = 224*log2(16*r["grid"][0]) + 32*log2(16*r["grid"][3]); return free(r, r["K"])[2]/r["K"]*r["down"]/r["sessions"] + unused*((coarse + 2.1)*r["K"] + 176*r["T"])/1e3
if __name__ == "__main__":
    E = load("_rime_earned_rows.json"); some = [E[k + "|17|25|groups 5"] for k in ("narrower|two", "narrower|level", "wider|level")]; r = some[0]      # rows 14, 15 and 16
    print("1. row 14, K = %d, D = %d: %.0f kB in %.1f rounds with spare sessions, in %.1f for a new set, and in %.1f on Commits in stock" % (r["K"], r["D"], r["kB"], r["rounds"], count(r)[1], r["rounds"] + 2*r["sessions"]))
    print("   a new set in fewer rounds, responses asked for in turn unless named | kB sent; rounds in all; attempts; responses; attempts for a response over D | K")
    for n in (3, 4, 5): x = count(r, side=n); print("   %d sessions of the row side by side | %.0f; %.2f; %.0f; %.2f; %.2f | %d x %d" % (n, *x, x[2]/x[3]/r["D"], n, r["K"]))
    for text, lim, turn, how in (("eight, a longer session at the M and D of the row", LIM, 1, count), ("the same, with no slots", LIM, 1, free), ("the same, on slots and asked together", LIM, 0, count), ("eleven, with no slots", LIM + 3, 1, free)):
        x = least(r, lim, turn, how); print("   %s | %.0f; %.2f; %.0f; %.2f; %.2f | %d" % (text, *x[:4], x[2]/x[3]/r["D"], x[4]))
    at = lambda s: NR.price(87, 17, 25, 44, (((.7, .45), 2.0),), 222.1, m0=2.737, wide=320, check="none", filters=NR.FILTERS[3:4], admit=(.96,), only=(118000, 42000, 22000, 65000, 41), fine=180, lever=(*NR.PLAIN[:5], s))
    x = at(ahead); print("   eight, with K, D and M chosen again on the widths of the row, at two bits lost | %.0f; %.2f; %.0f; %.2f; %.2f | %d, D = %d, M = %.3f" % (x["kB"], x["rounds"], x["attempts"], x["rel"], x["attempts"]/x["rel"]/x["D"], x["K"], x["D"], exp(x["lm"])))
    check("control: session() returns the stored bytes and rounds of rows 14 to 16, and the search returns row 14 (%.0f kB)" % at(NR.schedule)["kB"],
          all(abs(count(y)[0]/y["kB"] - 1) < 1e-3 and abs(count(y)[1] - 3*y["sessions"] - y["rounds"]) < .01 for y in some) and abs(at(NR.schedule)["kB"] - r["kB"]) < 1.5)
    cell = lambda y, m: "%.0f; %.0f (%.1f)" % (m[0]/1e3, received(y, m[3]), m[1]); worst = 0
    print("2. the first signature on new processes, on rows 14 to 16, %d by lot in each cell: signers, kB of the row, K, D | kB sent; received (rounds): with credit | a start with one session, and the most or the fewest after a wait | the same after a start with ceil(D / K) | more bytes sent, least to most" % LOTS)
    for y in some:
        a = start(y, 16*y["D"])[0][0]; b = [start(y, first=f, few=x) for f in (1, -(-y["D"]//y["K"])) for x in (False, True)]; worst = np.maximum(worst, np.max([e[0, :2]/m[0, :2] for m, e in b], 0))
        print("   %d, %.0f, %d, %d | %s | %s, %s | %s, %s | %.0f to %.0f%%" % (y["T"], y["kB"], y["K"], y["D"], cell(y, a), *[cell(y, m[0]) for m, _ in b], *[100*(f(m[0, 0] for m, _ in b)/a[0] - 1) for f in (min, max)]))
    print("   errors are under %.1f%% of the bytes and %.1f%% of the rounds" % tuple(np.ceil(1000*worst)/10))
    m, e = start(r, side=4); print("   row 14 on four sessions side by side, from credit zero: %.0f +- %.1f kB in %.2f +- %.2f rounds, %.3f waits" % (m[0, 0]/1e3, e[0, 0]/1e3, m[0, 1], e[0, 1], m[0, 2]))
    got = [(start(y, 16*y["D"], slots=s), count(y) if s else free(y, y["K"])) for y in some for s in (True, False)]
    check("control: with credit the lots return both counts, on four slots and with none, within four errors", all(abs(a[0, 0]/1e3 - x[0]) < 4*e[0, 0]/1e3 and abs(a[0, 1] - x[1]) < 4*e[0, 1] for (a, e), x in got))
    print("3. forty signatures in a row after a start of all 25 parties, each on a new set and with one session at the start, %d runs: signers, kB of the row | kB in both directions at signature 1, 5, 10, 20 and in the mean of 31 to 40, with the most after a wait; with the fewest | waits at 31 to 40" % RUNS); worst = 0
    for y in some:
        b = [start(y, n=RUNS, run=40, few=x) for x in (False, True)]; both = lambda m: m[0]/1e3 + received(y, m[3]); worst = max(worst, max((e[:, 0]/m[:, 0]).max() for m, e in b))
        print("   %d, %.0f | %s | %.3f" % (y["T"], y["kB"], "; ".join(", ".join("%.0f" % both(v) for v in (*m[[0, 4, 9, 19]], m[30:].mean(0))) for m, _ in b), max(m[30:, 2].mean() for m, _ in b)))
    print("   errors are under %.1f%% of the bytes sent" % (np.ceil(1000*worst)/10))
    print("4. all first signatures of the crate, on new processes: row, T of N, key check | K, D | later signatures: kB, flags, responses | by lot at these rates: kB, rounds | runs: count, kB, rounds, with the errors that the lots give a mean of this count | runs less lots, in errors")
    rows = [json.loads(x) for x in (here/"../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines()]; base = load("_rime_earned_integers.json")["rows"]; z, w, other = [], [], []
    for x in rows:
        s = x["setting"]
        if x["what"] != "rounds-first": continue
        of = lambda what, spare: next(y["value"] for y in rows if y["what"] == what and y["setting"] == dict(s, spare=spare))
        o = next(y for y in base if y["number"] == s["row"]); K, D, T, n, later, masked = o["k"], o["price"], o["t"], x["runs"], of("bytes-later", 3), o["n"] > o["t"]
        resp = 32*{65: 5, 87: 7}[o["format"]]*(19 + masked) + 16; whole = (later - of("responses", 3)*resp)/of("sessions", 3); late = fixed(T if masked else 1) - 176 + K/8; seen = of("bytes-first", 0), x["value"]
        def by(credit, wait=3): v = lots(2, LOTS, 1, 1, 1, K, D, of("accept", 3), 1/of("responses", 3), whole - late, late, resp, credit, wait=wait)[:, 0]; return v.mean(0), v.std(0)/sqrt(n)
        (m, e), (m1, e1), (m2, e2) = by(0), by(16*D), by(0, 0); z.append([(seen[i] - m[i])/e[i] for i in (0, 1)]); other.append(((seen[0] - m1[0])/e1[0], (seen[1] - m2[1])/e2[1])); w.append((n, m[0]/later, seen[0]/later, e[0]/later, m[1], seen[1], e[1]))
        print("   %d, %d of %d, %s | %d, %d | %.0f, %.4f, %.2f | %.0f, %.1f | %d, %.0f +- %.0f, %.1f +- %.1f | %+.1f, %+.1f" % (s["row"], T, o["n"], s.get("check", "short" if o["nc"] else "none"), K, D, later/1e3, of("accept", 3), of("responses", 3), m[0]/1e3, m[1], n, seen[0]/1e3, e[0]/1e3, seen[1], e[1], *z[-1]))
    z, w, other = map(np.array, (z, w, other)); n = w[:, 0]; mean, err, pooled = lambda i: n @ w[:, i]/n.sum(), lambda i: sqrt(n**2 @ w[:, i]**2)/n.sum(), lambda v: v.sum(0)/sqrt(len(v))
    print("   over all %d first signatures: bytes over those of a later one %.2f by lot and %.2f +- %.2f in the runs; rounds %.1f and %.1f +- %.1f" % (n.sum(), mean(1), mean(2), err(3), mean(4), mean(5), err(6)))
    check("the runs meet the lots within three errors, in each cell and in all (%+.1f and %+.1f)" % tuple(pooled(z)), abs(z).max() < 3 and (abs(pooled(z)) < 3).all())
    check("control seen to fail: lots with credit in hand lie %.1f errors under the bytes of the runs" % pooled(other)[0], pooled(other)[0] > 3)
    print("   the runs test rounds less well: lots with no round for a wait lie %.1f errors under them" % pooled(other)[1])
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
