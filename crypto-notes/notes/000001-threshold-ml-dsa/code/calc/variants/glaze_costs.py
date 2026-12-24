"""Attempts, bytes, rounds and work of Glaze with no centred row: Table 1 and Figure 3 of ideas/test-hidden/glaze.md.

Run: python3 glaze_costs.py   (needs numpy and scipy; about a minute)

The model and its ideal parts are in _glaze_costs.py. 1. The lines of the pool, fitted to four stored rows of the engine, beside nine others. 2. Glaze's own table. B, rounded up, and the
chain must return the crate's rows. 3. What moves these rows: the crate's level and blocks, the pass under the protocol's own rule (glaze_format.py, and the
crate's examples, whose reports are in code/glaze/core/runs) and the best widths. 4. Rows with cells of 11 bits and the cheaper parts. 5. The model at the rows as built,
beside the stored runs. 6. The fitted hint pass on 87 beside the protocol's rule. 7. Work.
Controls: the lines miss the nine rows at a chain longer by one, a rest wider by 2% in variance misses B, lower shares miss the formats of the runs,
and one rate for each attempt misses the times.
"""
from multiprocessing import Pool

import _steered_hints
from _glaze_costs import *

OWN = [(5, 7), (6, 9), (7, 10), (8, 12), (9, 13), (11, 15), (13, 19), (14, 20), (8, 8), (12, 12), (16, 16), (20, 20)]
FINER = [(17, 25, 17), (17, 25, 18), (17, 25, 25), (13, 19, 13), (13, 19, 19)]
checks = []
kb = lambda p: "{:,.{}f}; {:,.0f}".format(p.sent, 1 if p.sent < 1000 else 0, p.received)
few = lambda x: "{:,.{}f}".format(x, 1 if x < 20 else 0)
label = lambda r: "%d of %d" % (r.t, r.n) + (", %d signers" % r.signers if r.signers > r.t else "") + (", wider key" if r.key == ONE else "")  # as the simulations name a row


def pair(job):
    return plain(*job), plain(*job, search=True)


def check(text, holds):
    checks.append(bool(holds))
    print("ok  " if holds else "FAIL", text)


def simulated(script, column):
    """A column of the output of a simulation of the format, by the name of its row. The longer run of a row comes last and counts."""
    return {x.split("|")[0].rsplit(",", 2)[0]: float(x.split("|")[column].split(",")[0]) for x in (HERE / script).read_text().splitlines() if x[0].isdigit()}


def example():
    """Count, total and standard error over keys of the crate's example, by row."""
    found = re.findall(r"ML-DSA-(\d+), (\d+) of (\d+), (\d+) sign, (\d+) bits, \[(\d+), (\d+)\]: (\d+) of (\d+), \S+ \+- (\S+), keys (\S+) to (\S+)", (ROOT / "code/glaze/core/runs/format.txt").read_text())
    return {((F65, F87)[x[0] == "87"], (int(x[5]) / 1e3, int(x[6]) / 1e3), *map(int, x[1:5])): (int(x[7]), int(x[8]), *map(float, x[9:])) for x in found}


if __name__ == "__main__":
    with Pool(4) as workers:
        found = workers.map(pair, OWN + [(3, 5), (17, 25)] + [x + (11,) for x in FINER])
    print("1. The pool, in B: an attempt sends %.1f n + %.0f and receives %.1f n + %.0f; a pool sends %.2f MB once and receives %.3f T' + %.2f MB" %
          (*(1e3 * x for line in lines()[:2] for x in line.coeffs), lines()[2](14) / 1e3, *(lines()[3].coeffs / 1e3)))
    print("   signers, chain, attempts | B per attempt with the links | the lines | whole pool per attempt | the model's price over it")
    gaps, far, over = {True: [], False: []}, [], []
    for s, v in stored("glaze-engine"):
        each = [v[x + "bytes-attempt"]["value"] + 24 for x in ("", "in-")]
        whole = [v[x + "bytes-pool"]["value"] / s["attempts"] + 24 for x in ("", "in-")]
        line, priced = [1e3 * x(s["chain"]) for x in lines()[:2]], [1e3 * x / y - 1 for x, y in zip(pool(s["chain"], s["t"]), whole)]
        gaps["format" in s].append([abs(x - y) for x, y in zip(each, line)])
        far += [max(abs(x - 1e3 * y(s["chain"] + 1)) for x, y in zip(each, lines()))] if "format" in s else []
        over.append(priced)
        print("   %d, %d, %d | %.0f; %.0f | %.0f; %.0f | %.0f; %.0f | %+.1f%%; %+.1f%%" % (s["t"], s["chain"], s["attempts"], *each, *line, *whole, *(100 * x for x in priced)))
    check("the lines meet the four rows within %.1f B, and the nine others within %.0f B sent and %.0f B received; control, at a chain longer by one they miss these by %.0f B or more" %
          (np.max(gaps[False]), *np.max(gaps[True], 0), min(far)), np.max(gaps[True]) < 35 < min(far))
    print("   the price lies %.1f to %.1f%% over these pools in bytes sent and %.1f to %.1f%% in bytes received" % tuple(100 * f(x[j] for x in over) for j in (0, 1) for f in (min, max)))

    print("2. T of N | attempts | kB sent; received | rounds | prepared | deviations | rest | cap | B | level | chain | format passes | kB of the pool per attempt | work, s")
    for (r, _) in found[:14]:
        p = own_price(r)
        print("   %d of %d | %s | %s | %.1f | %s | %d; %d | %.3f | %.3f | %.4f | %.3f | %d | %.3f | %.2f; %.2f | %s" % (
            r.t, r.n, few(p.attempts), kb(p), p.rounds, few(p.prepared), r.dev1, r.dev2, rest(r.t, r.n, r.t), GL.cap(rests(r.t, r.n, False)), r.b, r.level, r.chain, r.passes,
            *pool(r.chain, r.t), few(work(r))))
    crate = [built()[F65, WIDE, t, n, t, 10] for t, n in OWN]
    wider = lambda r: pad(F65, WIDE, r.t, 10, r.dev1, r.dev2, 0, 1.02 * rest(r.t, r.n, r.t), rests(r.t, r.n, False), one_cap)
    check("B rounded up and the chain are those of the crate's twelve rows; control, at 2% more variance B passes each row's",
          all((up(r.b, 3), r.chain) == (c.b, c.chain) and wider(r) > c.b for (r, _), c in zip(found, crate)))

    lean = [make(F65, WIDE, r.t, r.n, r.t, 10, r.dev1, r.dev2, 0, fitted, cap=one_cap, count=rests(r.t, r.n, False), room=1) for r, _ in found[:12]]
    print("   the margin of 0.33%% on the key adds %.1f%% to the bytes sent at 5 of 7 and %.1f%% at 14 of 20" % tuple(100 * (own_price(found[j][0]).sent / own_price(lean[j]).sent - 1) for j in (0, 7)))
    full = [[x / y - 1 for x, y in zip(f(r)[:2], f(r, engine=lambda n, s: pool(n, s, 16400))[:2])] for (r, _), f in zip(found, [own_price] * 14 + [price] * 5)]
    print("   these rows and those of part 4 lie up to %.1f%% over pools of 16,400 attempts in bytes sent, and %.1f%% in bytes received" % tuple(100 * max(x[j] for x in full) for j in (0, 1)))

    rule, shown = simulated("glaze_format.out", 3), example()
    print("3. T of N | the crate's level less the model's; attempts there | the crate's block; prepared attempts over the factor 1.58 at its level, and over part 2; rounds | pass: fit, rule, example | kB at the rule's pass | best widths: kB, sum")
    for (r, best), c in zip(found, crate):
        p, q, z, e = own_price(r), own_price(c), rule["%d of %d" % (r.t, r.n)], shown[F65, WIDE, r.t, r.n, r.t, 10]
        print("   %d of %d | %+.3f; %+.1f%% | %d; %+.0f%%, %+.0f%%; %.1f | %.3f, %.3f, %.3f +- %.3f | %s | %s, %+.1f%%" % (
            r.t, r.n, c.level - r.level, 100 * (exp(c.level - r.level) - 1), c.block, 100 * (q.prepared / own_price(c._replace(block=0)).prepared - 1), 100 * (q.prepared / p.prepared - 1), q.rounds, r.passes, z, e[0] / e[1], e[2],
            kb(own_price(r._replace(passes=z))), kb(own_price(best)), 100 * (total(own_price(best)) / total(p) - 1)))
    rates_17 = [[float(y) for y in re.findall(r"[\d.]+", x)] for x in (HERE / "glaze_hint_rates.out").read_text().splitlines() if x.startswith("17, ")]
    gain, error = (np.interp(found[13][0].dev2, [x[1] for x in rates_17], [x[j] / x[2] for x in rates_17]) for j in (6, 7))
    p = own_price(found[13][0]._replace(passes=gain * found[13][0].passes))
    print("   17 of 25 at the hint pass of Glaze's rule for 17 signers (glaze_hint_rates.py), %.1f%% over the fit: %s kB, %s attempts, %.1f rounds; error %.0f kB sent" % (
        100 * (gain - 1), kb(p), few(p.attempts), p.rounds, p.sent * error / gain))
    check("the fitted pass lies within 0.01 of the rule's on these rows", all(abs(r.passes - rule["%d of %d" % (r.t, r.n)]) < 0.01 for r, _ in found[:12]))

    print("4. Row | attempts | kB sent; received, T - 1 proofs | received, all proofs | rounds | deviations | B | level | chain | format passes | best widths: kB, sum")
    for r, best in found[14:]:
        p = price(r)
        print("   %s | %s | %s | %s | %.1f | %d; %d | %.4f | %.3f | %d | %.3f | %s, %+.1f%%" % (
            name(r), few(p.attempts), kb(p), few(price(r, verifiers=r.signers - 1).received), p.rounds, r.dev1, r.dev2, r.b, r.level, r.chain, r.passes, kb(price(best)),
            100 * (total(price(best)) / total(p) - 1)))
    check("B rounded up and the chain are those of the crate's four rows, B within 0.0001",
          all(abs(up(r.b, 4) - c.b) < 1.5e-4 and r.chain == c.chain for r, c in ((r, built()[F65, WIDE, r.t, r.n, r.signers, 11]) for r, _ in found[15:])))

    print("5. Run with the pool, signatures | joint test: run; model | format: run; model | attempts: run; model | prepared: run; model | kB: run | model | model at the run's counts")
    near = []
    for r, s, v in runs():
        if s["coins"] == "engine":
            p, calls = price(r, "own"), 1 / v["format-pass"]
            cells, (out, back), made = 32 * r.fmt.k * r.bits / 1e3, pool(r.chain, r.signers, s["pool"]), v["blocks"] * r.block
            at = made * (cells + 0.01 + out) + calls * (PROOF + 2.6 + 0.736 * r.fmt.l), made * (cells + 0.006 * r.signers + back) + calls * (r.signers - 1) * (PROOF + 2.6)
            near += [at[0] * 1e3 / v["bytes-later"] - 1, at[1] * 1e3 / v["in-bytes-later"] - 1]
            print("   %s%s, %d | %.3g; %.3g | %.3f; %.3f | %s; %s | %s; %s | %s; %s | %s | %s; %s" % (
                name(r), ", centred" * bool(r.dev0) + ", no dealer" * ("sets" in s), v["runs"], v["accept"], 1 / expected(r.level), v["format-pass"], r.passes, few(v["attempts"]), few(p.attempts),
                few(made), few(p.prepared), few(v["bytes-later"] / 1e3), few(v["in-bytes-later"] / 1e3), kb(p), few(at[0]), few(at[1])))
    check("at the counts of each run, with its pool and replies 2.6 kB longer, the model's bytes lie within %.1f%% of the run's" % (100 * max(map(abs, near))), max(map(abs, near)) < 0.03)
    spread = {k: sqrt(max(x[1] ** 2 - x[2] ** 2, 0)) for f, file in ((F65, "glaze_format.out"), (F65, "glaze_format_65_finer.out"), (F87, "glaze_format_87.out"))
              for k, x in (((f, file[-9:-4] == "finer", y.split("|")[0].rsplit(",", 2)[0]), [float(z) for z in y.split("|")[1].split(",")]) for y in (HERE / file).read_text().splitlines() if y[0].isdigit())}
    print("   the format in all runs with no centred row: row | coins, keys | signatures of calls | the crate's example | deviation over keys | gap in errors of counts and keys")
    gap, low, pooled = [], [], {}
    for r, s, v in runs():
        if not r.dev0:
            e, calls, keys = shown[r.fmt, r.key, r.t, r.n, r.signers, r.bits], round(v["runs"] / v["format-pass"]), s.get("keys", 1 if s["coins"] == "engine" else 3)
            mean, sd = e[0] / e[1], spread[r.fmt, r.fmt == F65 and r.bits == 11, label(r)]
            gap.append((v["format-pass"] - mean) / sqrt(mean * (1 - mean) / calls + sd ** 2 / keys + e[2] ** 2))
            low.append(gap[-1] + 0.02 / sqrt(mean * (1 - mean) / calls + sd ** 2 / keys + e[2] ** 2))
            pooled.setdefault(r, []).append((v["runs"], calls))
            print("   %s | %s, %d | %d of %d, %.3f | %.3f | %.3f | %+.1f" % (name(r), s["coins"], keys, v["runs"], calls, v["format-pass"], mean, sd, gap[-1]))
    check("these %d runs lie within %.1f errors of the example, with a mean square of %.1f; control, %.1f against shares lower by 0.02" %
          (len(gap), max(map(abs, gap)), np.mean(np.square(gap)), np.mean(np.square(low))), max(map(abs, gap)) < 3 < np.mean(np.square(low)))
    r, e = built()[F65, WIDE, 17, 25, 18, 11], shown[F65, WIDE, 17, 25, 18, 11]
    done, calls = map(sum, zip(*pooled[r]))
    print("   18 signers on 65: fit %.3f; rule %.3f; example, with no joint test, %d of %d, %.3f +- %.3f; runs with the test %d of %d, %.2f +- %.2f; sessions in the window: %s" % (
        r.passes, simulated("glaze_format_65_finer.out", 3)["17 of 25, 18 signers"], *e[:2], e[0] / e[1], e[2], done, calls, done / calls, sqrt(done * (calls - done) / calls ** 3),
        "; ".join((ROOT / "code/glaze/core/runs/window.txt").read_text().splitlines()[1:])))

    print("6. The hint pass: the fit gives %.3f at 22,000 on 65 and %.4f at 21,000 on 87, where steered_hints.py has %.4f and %.4f. On 87, the protocol's rule less the fit, in points" % (
        hints(F65, 22000), hints(F87, 21000), *(_steered_hints.stored()[f, 0, x, x][0] for f, x in (("65", 22000), ("87", 21000)))))
    points = [(k[0], 100 * (v[0] - hints(F87, k[0]))) for k, v in sorted(grid(F87, "plain").items()) if 18000 <= k[0] <= 24000]
    share = simulated("glaze_format_87.out", 2)
    rows = [(r.dev2, 100 * (share[label(r)] - hints(F87, r.dev2))) for r in built().values() if r.fmt == F87]
    print("   the crate's steering, by deviation: " + "; ".join("%d %+.1f" % x for x in points))
    print("   glaze_format_87.py, on the crate's rows: " + "; ".join("%d %+.1f" % x for x in sorted(rows)))
    print("   attempts on the crate's rows, at the fit and at the crate's pass: " + "; ".join(
        "%s %.1f, %.1f" % (name(r), price(r).attempts, price(r._replace(passes=measured("plain")(F87, r.dev1, r.dev2))).attempts) for r in built().values() if r.fmt == F87 and r.t > 8))

    a, used = timed(), [x for x in runs() if x[1]["coins"] == "engine"]
    errors = np.sqrt((len(a) - 1) * np.var([nnls(np.delete(a, j, 0), np.ones(len(a) - 1))[0] for j in range(len(a))], 0))
    print("7. Work in ms, from %d runs, with errors by leaving out one run at a time: a prepared attempt %.1f +- %.1f on 65 and %.1f +- %.1f on 87, and %.1f +- %.1f more on a centred row;"
          " a call %.0f +- %.0f, and %.1f +- %.1f for each other signer, whose proof the argument checks in %.1f" % (len(a), *np.ravel([rates(), errors], "F"), stored("glaze")[0][1]["verify-ms"]["value"]))
    off, each = a @ rates() - 1, [v["cpu-party"] / v["attempts"] for *_, v in used]
    print("   run with the pool | s | attempts | ms per attempt | the fit over the run")
    for (r, s, v), x, y in zip(used, off, each):
        print("   %s%s%s | %.3g | %s | %.0f | %+.0f%%" % (name(r), ", centred" * bool(r.dev0), ", no dealer" * ("sets" in s), v["cpu-party"] / 1e3, few(v["attempts"]), y, 100 * x))
    check("the fit meets all runs within %.0f%%; control, a time per attempt spreads from %.0f to %.0f ms" % (100 * max(abs(off)), min(each), max(each)), max(abs(off)) < 0.15 and max(each) > 2 * min(each))
    print("%d of %d checks hold" % (sum(checks), len(checks)))
