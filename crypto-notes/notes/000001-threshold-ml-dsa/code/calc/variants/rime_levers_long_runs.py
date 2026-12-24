"""Long runs of three toys of Rime under two counts: bytes sent per signature with their errors, beside a count at the same parameters.

Run: python3 rime_levers_long_runs.py [--all]

Serves ideas/test-split/rime-capped-levers.md.
The toys are rime_levers_centred_toy.py and rime_levers_basis_toy.py at 2^12 offsets and rime_capped_toy.py at 2^16, each on its own rows and on one key for each size of group.
--all signs 16 parts of 300, 60 and 24 messages at 9, 13 and 17 signers (about seven core-hours) and writes _rime_levers_long_runs.txt. Part 0 is the run that the toy makes with the
arguments T and signatures, and the other parts start from other tokens and messages. The default run reads this file and signs the first messages of two parts again.
The count takes M^-T for the chance that all accept, and the chance that a response combines from the rate function of the toy, which is exact over the hidden noise and runs here
on the t0 of the key. It reads two figures from the runs, the share of live attempts and the bytes of a session, which thousands of attempts fix. The toys have no Omega, key check, exact samplers or counts.
"""
import os
import sys
from math import prod, sqrt
from multiprocessing import Pool
from pathlib import Path
from unittest.mock import patch

import numpy as np

import rime_capped_rates as plain_rates
import rime_capped_toy as plain
import rime_levers_basis_toy as basis
import rime_levers_centred_toy as centred
from _rime_capped import pz

STORE = Path(__file__).resolve().parent / "_rime_levers_long_runs.txt"
TOYS, SIZES, PARTS, RESPONSE, TRIALS = {"centred": centred, "basis": basis, "plain": plain}, {9: 300, 13: 60, 17: 24}, 16, 3040, 400


def group(name, T): return plain.Group(T, outer=128) if name == "plain" else TOYS[name].Group(T, TOYS[name].load())
def run(job):
    """Signs the messages of one part. Totals of attempts, live ones, passing ones, responses and accepted signatures, and the bytes of the busiest party after each signature."""
    name, T, part, count = job; toy, g = TOYS[name], group(name, T)
    L, good, sent = dict(rounds=0, live=0, asked=0, hints=0, seen=[], **{"pass": 0}), 0, [0]
    for p in g.parties: p.count = part * 10**6
    for m in range(part * SIZES[T], part * SIZES[T] + count):
        msg = b"message %d" % m; good += plain.ML.stock_verify(plain.ps, g.pk, b"", msg, toy.sign(g, msg, L)); sent.append(max(p.sent for p in g.parties))
    return name, T, part, g.parties[0].opened, L["live"], L["pass"], L["asked"], good, np.diff(sent)
def combines(job):
    """The chance that hints and z fit at the row of a toy, with the error of the rate of hints. The rate functions multiply the challenge by a fresh t0, and here by that of the key."""
    name, T = job; r, t0, home = TOYS[name].ROWS[T], plain.ML.power2round(sum(group(name, T).t) % plain.Q)[1], plain_rates if name == "plain" else TOYS[name]
    with patch.object(home, "times", lambda c, _: plain.times(c, t0)):
        if name == "centred": x = centred.rate(centred.load(), *r[:7], 8, 1, TRIALS); return x[1] * x[3], x[2] * x[3]
        if name == "basis": x = basis.rate(basis.load(), *r[:3], basis.SW, *r[3:5], 32, TRIALS); return x[2] * x[4], x[3] * x[4]
        x = plain_rates.rate(*r[1:5], 128, TRIALS); return x[1] * pz(r[0]) ** 1280, x[2] * pz(r[0]) ** 1280
def count(K, slots, good, c, session):
    """Mean bytes of a signature. A slot is asked if one of its attempts is live and all accept, slots are asked in turn until one combines, and a failed session is repeated."""
    return session / (1 - prod(1 - c * (1 - (1 - good) ** len(range(s, K, slots))) for s in range(slots))) + RESPONSE / c


if __name__ == "__main__":
    if "--all" in sys.argv:
        with Pool(os.cpu_count()) as pool: got = pool.map(run, [(n, T, p, k) for T, k in SIZES.items() for n in TOYS for p in range(PARTS)], 1)
        head = "# python3 rime_levers_long_runs.py --all\n# toy, signers, part, attempts, live, all accept, responses, accepted by the stock verifier; then the bytes sent for each signature\n"
        STORE.write_text(head + "".join(" ".join(map(str, [*x[:8], *x[8]])) + "\n" for x in got)); sys.exit(0)
    ok, R = [], {}
    def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)
    for x in (line.split() for line in STORE.read_text().splitlines() if line[0] != "#"): R[x[0], int(x[1]), int(x[2])] = np.array(x[3:], np.int64)
    cells = [(n, T) for n in TOYS for T in SIZES]; again = [(n, T, p, k) for n in TOYS for T, k in ((17, 1), (13, 2), (9, 8)) for p in (0, 11)]
    with Pool(os.cpu_count()) as pool: slices, rates = pool.map_async(run, again, 1), pool.map_async(combines, cells, 1); slices, rates = slices.get(), dict(zip(cells, rates.get()))
    check("the file holds %d parts of each run, and the stock verifier accepted all %d signatures" % (PARTS, sum(len(v) - 5 for v in R.values())),
          sorted(R) == sorted((*c, p) for c in cells for p in range(PARTS)) and all(len(v) - 5 == v[4] == SIZES[k[1]] for k, v in R.items()))
    same = lambda shift: [(x[8] == R[x[0], x[1], x[2] + shift][5:5 + len(x[8])]).all() for x in slices]
    check("the first signatures of parts 0 and 11 take the stored bytes again in %d of %d runs; beside the next part in %d (seen to fail)" % (sum(same(0)), len(again), sum(same(1))), all(same(0)) and sum(same(1)) <= 2)
    print("toy, signers: kB of part 0 (error) | signatures, mean kB (error), attempts | live; all accept (error; M^-T); combined (error), by the rate function (error) | bytes of a session | count in kB; mean less count, in errors")
    out = {}
    for n, T in cells:
        M, K, slots = TOYS[n].ROWS[T][-3:]; v = [R[n, T, p] for p in range(PARTS)]; att, live, acc, asked, _ = np.sum([x[:5] for x in v], 0); b = np.concatenate([x[5:] for x in v]); first = v[0][5:]
        session, (c, ce), err = (b.sum() - RESPONSE * asked) * K / att, rates[n, T], lambda x: x.std(ddof=1) / sqrt(len(x))
        due = lambda m=M**-T, r=c: count(K, slots, live / att * m, r, session); both = np.hypot(err(b), due(r=c - ce) - due()); p, s = acc / live, len(b) / asked
        out[n, T] = dict(mean=b.mean(), err=err(b), due=due(), gap=(b.mean() - due()) / both, less=(b.mean() - due(M**(1 - T))) / both, acc=(p - M**-T) / sqrt(p * (1 - p) / live), comb=(s - c) / np.hypot(ce, sqrt(s * (1 - s) / asked)))
        print("  %s, %d: %.1f (%.0f%%) | %d, %.1f (%.1f%%), %.1f | %.3f; %.4f (%.4f; %.4f); %.3f (%.3f), %.3f (%.3f) | %.0f | %.1f; %+.1f" % (n, T, first.mean() / 1e3, 100 * err(first) / first.mean(), len(b), b.mean() / 1e3, 100 * err(b) / b.mean(), att / len(b),
              live / att, p, sqrt(p * (1 - p) / live), M**-T, s, sqrt(s * (1 - s) / asked), c, ce, session, due() / 1e3, out[n, T]["gap"]))
    check("each mean lies within three errors of its count, and so do the shares that all accept and that combine", all(abs(x[k]) < 3 for x in out.values() for k in ("gap", "acc", "comb")))
    check("control: a count that leaves out the test of one signer lies %.1f errors or more under each mean (seen to fail)" % min(x["less"] for x in out.values()), all(x["less"] > 3 for x in out.values()))
    for a, b in (("centred", "plain"), ("basis", "plain"), ("basis", "centred")):
        print("%s over %s at 9, 13 and 17 signers: means %s; counts %s" % (a, b, ", ".join("%.2f (%.2f)" % (r, r * np.hypot(x["err"] / x["mean"], y["err"] / y["mean"])) for T in SIZES for x, y in [(out[a, T], out[b, T])] for r in [x["mean"] / y["mean"]]),
              ", ".join("%.2f" % (out[a, T]["due"] / out[b, T]["due"]) for T in SIZES)))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
