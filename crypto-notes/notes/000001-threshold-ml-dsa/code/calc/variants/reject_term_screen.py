"""Screened keys with the screen's bits repaid, for the paragraph on screened keys in section 6 of proofs/lower-bounds/reject-term.md.

Run:  python3 reject_term_screen.py   (about four minutes on four cores)
T = 17 and challenges under Rime's filter unless stated. The line is the cap at which Q times the count is 2^44. A signer that keeps a share pi of its key parts costs a proof log2(1/pi) bits,
which a key repays that is wider by 3.15% for each bit, by the rule for widths of _reject_term.py (widen). Each count is the lower bound of Theorem 1 at the point that the smooth
model finds, as in reject_term.py, and this search has a grain of about 2%. Rows at two bits take its hard pairs and lose two bits on the responses. Level rows take its level pairs
and the best of five losses. The theorem allows any exponent r in Hoelder's step for screened keys. Here r runs over 16 values, and over the four of reject_term.py in one check.
"""
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

text = (Path(__file__).resolve().parent / "reject_term.py").read_text()
exec(text[:text.index("show = lambda v")])
KEEP, LOSS, POWERS, STORED, coarse = (1.0, 0.8, 0.25), (1, 1.5, 2, 2.5, 3), tuple(np.geomspace(6, 200, 16)), dict(POINTS), case


def one(job):
    """Attempts and log2 of the cap, for a loss of bits on the responses and a key that is wider by the factor wide."""
    global case
    w, level, bits, wide, keep, term, fine, cap = job

    def case(*a, **more):
        c = coarse(*a, **more)
        c.powers = POWERS if fine and c.keep < 1 else c.powers
        return c
    R.clear(), POINTS.clear(), POINTS.update({} if fine and 0 < keep < 1 else STORED)
    more = dict(keep=keep, filtered=True) if keep else {}
    r = count("17", cap, ("R", bits), tuple(x / wide for x in WIDTHS[w]) if wide != 1 else WIDTHS[w], term, pts=GATES if level else HARD, **more)
    return r[0], r[2]


def ways(w, level, keep, repaid, term, fine=True, cap="line"):
    """keep = 0 stands for all keys and all challenges."""
    cost = -math.log2(keep or 1) * repaid
    return [(w, level, bits, widen(bits + cost if level else 0.6 + cost), keep, term, fine, cap) for bits in (LOSS if level else (2,))]


if __name__ == "__main__":
    kinds = (("ref", False), ("ref", True), ("roomy", True))
    rows = [(*kind, keep, repaid, term) for kind in kinds for keep in (0,) + KEEP for repaid in (0, 1) for term in (True, False)]
    rows += [("ref", False, 0.25, -1, True)] + [("ref", False, keep, 0, term, False) for keep in KEEP for term in (True, False)]
    rows += [("ref", False, keep, 0, term, True, cap) for keep in KEEP[1:] for term in (True, False) for cap in (24, 30, "line", 64)]
    jobs = sorted({job for row in rows for job in ways(*row)}, key=str)
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(one, jobs)))
    least = {row: min(got[job][0] for job in ways(*row)) for row in rows}
    print("attempts on the line, with a term; with none (per cent against all keys under the filter, and against all keys on all challenges)")
    for w, level in kinds:
        print("  widths %d and %d, %s, all keys: %.0f; %.0f under the filter, %.0f; %.0f on all challenges" % (*WIDTHS[w], "level" if level else "2 bits", *(least[w, level, k, 0, term] for k in (1.0, 0) for term in (True, False))))
        for keep in KEEP[1:]:
            show = lambda repaid: "; ".join("%.0f (%+d, %+d)" % (x, *(round(100 * (x / least[w, level, k, 0, term] - 1)) for k in (1.0, 0))) for term in (True, False) for x in [least[w, level, keep, repaid, term]])
            print("    a share %.2f, %.2f bit: left out %s | repaid %s" % (keep, -math.log2(keep), show(0), show(1)))
    print("the bits left out, widths 124000 and 24500, 2 bits, at 2^24, 2^30, the line and 2^64")
    for keep in KEEP[1:]:
        print("    a share %.2f: " % keep + " | ".join("%.4g; %.4g" % tuple(least["ref", False, keep, 0, term, True, cap] for term in (True, False)) for cap in (24, 30, "line", 64)))
    stored = [float(x) for line in (here / "reject_term.out").read_text().splitlines() if line.startswith("  ref, 2 bits, a share") and "T = 17" in line for x in line.split("|")[2].split(";")]
    check("with the bits left out and four values of r the rows at two bits are those of reject_term.py", np.allclose(stored, [least["ref", False, keep, 0, term, False] for keep in KEEP for term in (True, False)], rtol=1e-3))
    check("repaid bits raise each count", all(least[w, l, k, 1, t] > least[w, l, k, 0, t] for w, l in kinds for k in KEEP[1:] for t in (True, False)))
    check("control: a key that is narrower by the same rule lowers the count", least["ref", False, 0.25, -1, True] < least["ref", False, 0.25, 0, True])
    check("on the line Q times each count is 2^44 within 0.05 bit", all(abs(lq + math.log2(n) - 44) < 0.05 for job, (n, lq) in got.items() if job[-1] == "line"))
    print("\n%d of %d checks hold" % (sum(a for a, _ in seen), len(seen)))
    sys.exit(0 if all(a for a, _ in seen) else 1)
