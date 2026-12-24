#!/usr/bin/env python3
"""Conditions of Moulin on a lasting engine key.

Run: python3 moulin_lasting_rows.py   (a few minutes)
Lemma 10 is that of proofs/moulin-unaided-engine.md, and Lemma SM2 that of proofs/glaze-lasting-setup-modules.md.
Part 1 tests each condition on each class in long arithmetic, and part 2 changes one constant at a time, which must fail a condition.
The chances that honest sessions fail, and their parts, are estimates in double precision, on normal values and with the tests taken as independent.
Part 3 plays the programs on the layouts slot by slot (_moulin_lasting_audit.py), with planted faults. Logarithms are base 2.
"""
import mpmath as mp

import _lasting_modules as SM
import _moulin_lasting_audit as audit
import _moulin_lasting_fit as fit
from _moulin_lasting import *
from lasting_pool_rows import L2, is_prime, sm, two, weights, width

mp.mp.prec = 300
m = mp.mpf
kinds = lambda k: KINDS[:3] if k[0] == 0 else (k[0],)
SIGMA0, IOTA, LOSS = m("3.92"), -76, m("-130.2")
FAILS = {(0, 32): "0.018", (4, 10): "0.0065", (4, 17): "0.017", (4, 32): "0.0385", (8, 10): "0.0115", (8, 17): "0.0205", (8, 32): "0.0545"}


def moment(a, M):
    """E exp(a E^2) on E <= M, plus the chance of E > M, in closed form."""
    r = mp.sqrt(a)
    return mp.sqrt(mp.pi) / (2 * r) * mp.e ** (-1 / (4 * a)) * (mp.erfi(r * M - 1 / (2 * r)) + mp.erfi(1 / (2 * r))) + mp.e ** -M


@lru_cache(None)
def shells(kind):
    w, out = fit.shells(kind)
    with mp.workprec(3000):
        return [(v, min(m(1), sum(w.values()) * mp.e ** -M + mp.e ** (-m(x) * v + sum(k * mp.log(moment(m(x) * m(c), M)) for c, k in w.items())))) for v, (_, M, x) in out]


def margin(kind, mu, s):
    """The bound on Margin. The factor on the root of W pays for the rounding of the normals, and 1.001 and 2^-160 for samplers and long roundings."""
    claims, half = (ROWS, 1) if kind == "probe" else (CLAIMS, 2)
    sh = shells(kind)
    terms = [p * 2 * claims * mp.e ** (-m(mu) ** 2 / (half * 512 * v * s**4 * (1 + two(-28)) ** 2)) for p, (v, _) in zip([m(1)] + [x[1] for x in sh], sh)]
    return m("1.001") * (sum(terms) + sh[-1][1]) + two(-160)


def figures(key, r):
    out = []
    hold = lambda what, v, b, less=True: out.append((what, v, b, v < b if less else v > b))
    q, S, n, pairs, cs = r["Q"], r["top"], D * r["samples"], r["pairs"], [counts(k) for k in kinds(key)]
    hold("Q or P not prime, not 1 modulo 512, or too long", (not is_prime(q)) + (not is_prime(P)) + (q % 512 != 1) + (P % 512 != 1) + (q >= 2 ** r["w"]) + (P >= 2**44), 1)
    hold("L1'': a layout passes a cap, has a pair twice or under two samples", sum((c["samples"] > r["samples"]) + (c["pairs"] > pairs) + (c["samples"] < 2) for c in cs)
         + sum(len({tuple(sorted(p)) for p in layout(k)["pairs"]}) != len(layout(k)["pairs"]) for k in kinds(key)), 1)
    hold("L1'': norm of B on read pairs", max(m(norm(k).numerator) / norm(k).denominator for k in kinds(key)), m(str(r["B"])))
    hold("the largest row sum of B on read pairs", max(int(c["degree"].max()) for c in cs), 10)
    hold("numbers of streams", 4 * pairs + 3, 2**16)
    s, X0, R = width(r["nz"]), mp.sqrt((S - 1) * m(r["bz"])) / 5, mp.sqrt(r["br"])
    F, g, t = X0 + R + r["bn"], m(str(r["g"])), m(str(r["t"]))
    decay = lambda d: -n * (d - mp.log(1 + d)) / 2 if d > 0 else m(0)
    hold("tails, Gram", (256 * mp.log(41) + decay(g * 9 / 5 - 1)) / mp.log(2), -138)
    hold("tails, Tail", decay(m(r["bn"]) ** 2 / (n * s * s) - 1) / mp.log(2), -138)
    lanes, probe = max(margin(k, r["mu"], s) for k in kinds(key)), margin("probe", r["mu2"], s)
    hold("tails, Margin: lanes 2^%s, probe 2^%s" % (mp.nstr(L2(lanes), 5), mp.nstr(L2(probe), 5)), L2(lanes + probe), -138)
    hold("tails, the rounding of the normals against the least root of W", L2(10240 * 12 * r["bn"] / (mp.sqrt(512 * shells("probe")[0][0]) * s * s)), -28)
    hold("tails, Long", L2(2 * CLAIMS * mp.e ** (-t * t / 2)), -138)
    hold("early test, 4 X0 against Q; log2 X0 %s, F %s" % (mp.nstr(L2(X0), 5), mp.nstr(L2(F), 5)), L2(4 * X0), L2(q))
    hold("false value, the probe: root(128) F^2 over Q", mp.sqrt(128) * F * F / q, m(q) ** (m(255) / 256) / (2 * q) - m(1) / 4)
    hold("false value, a lane over Q / 2", (r["bL"] + t * mp.sqrt(128) * F * F + mp.sqrt(n) * P * F / 2) / (m(q) / 2), 1)
    hold("margins against half-widths", max(m(r["mu"]) / r["h"], m(r["mu2"]) / r["h2"]), m("0.001"))
    chains = {"nz": n, "y": ROWS, "pm": D * pairs, "lg": CLAIMS, "lg2": ROWS}
    hold("last weights above the next weight of the chain", sum(r[x][1] > weights(r[x][0] + 1)[-1] for x in chains), 1)
    prec = lambda op2, ch: P * P * op2 / (width(ch) ** 2 - m("6.25"))
    hints = [prec(g * n, r["y"]), prec(512 * X0**2, r["pm"]), prec(CLAIMS * (128 * mp.sqrt(2) * m(str(r["B"])) * (X0 + R) + mp.sqrt(n) * P / 2) ** 2, r["lg"]), prec(2**26 * (X0 + R) ** 2, r["lg2"])]
    s0 = 1 / mp.sqrt((P / s) ** 2 + sum(hints))
    hold("sigma_0; width of nz over P %s; precisions %s" % (mp.nstr(s / P, 4), ", ".join(mp.nstr(x, 2) for x in hints)), s0, SIGMA0, less=False)
    flat = mp.sqrt(max(min(s0, SIGMA0) ** 2 - m("10.24"), m("1e-9")))
    iH = (sum(chains.values()) - n) * sm(m("2.5")) + n * (sm(m("3.2")) + sm(flat) + m("1.01") * sm(min(s0, SIGMA0)) + m("1.01") * sm(m("3.2") * flat / min(s0, SIGMA0)))
    iS = m("1.01") * sum(k * ((r[x][0] + 1) * two(m("-104.04")) + r[x][0] * two(m("-104.62"))) for x, k in chains.items())
    hold("iota_S + iota_H, at sigma_0 = 3.92", L2(iS + iH), IOTA)
    hold("Lemma 10: the widest mask", L2(max(width(r[x]) for x in chains)), 150)
    hold("Lemma 10: normals in a centre", L2(sum(chains.values())), 24)
    hold("Lemma 10: 17 changes of the finite draws of a run", L2(17 * (7 * n + 2 * (sum(chains.values()) - n))) - 400, -350)
    hold("the losses of a run", L2(4 * two(-138) + 2 * two(m("-136.66")) + m(P) ** -LANES + 2 / m(q) + 31 * two(-244) + two(-220) + two(-320)), LOSS)
    ph = s * s + m(4) ** r["cut"] / 12
    hold("honest: widths of a product's masks inside Q / 4T", m(q) / (4 * S) / mp.sqrt(S * width(r["pm"]) ** 2 + 512 * S * S * ph * ph), 12, less=False)
    hold("honest: widths of an entry of z inside its bits", two(r["zbits"] - 1) / mp.sqrt(width(r["y"]) ** 2 + n * ph / 2), 6, less=False)
    worst = max(fit.fails(r, S, k) for k in kinds(key))
    hold("honest: a session fails, at %d signers" % S, worst, m(FAILS[key]))
    return out


PLANTS = dict(Q=2**132 - 10237, w=131, samples=1329, pairs=1505, B=5.1, g=0.61, t=14.1, cut=51, nz=(16, 61 * 2**36), y=(19, 70 * 2**46), pm=(40, 0), lg=(43, 0), lg2=(43, 0),
              br=895 * 2**108, bz=14 * 2**119, bn=145 * 2**48, bL=79 * 2**124, h=35 * 2**122, mu=87 * 2**103, mu2=22 * 2**101, h2=32 * 2**122, zbits=59, top=32)
MORE = [("nz", (15, 2**43)), ("br", 890 * 2**105), ("bz", 12 * 2**119), ("h", 2**122), ("samples", 9 * 2576), ("pairs", 17000), ("bz", 2**127), ("pm", (41, 0)), ("pm", (45, 0))]


def drawn(s, edge, count=20000):
    """The chance that K3 fails at some party, from draws of the parts of the projections across their sum. The length of the sum is integrated exactly."""
    rng, centre = np.random.default_rng(s), np.eye(s) - 1 / s
    along, across = rng.standard_normal((count, s)) @ centre, np.tril(rng.standard_normal((count, s, s)), -1)
    across[:, range(s), range(s)] = np.sqrt(rng.chisquare(ROWS - 1 - np.arange(s), (count, s)))
    reach = (along + np.sqrt((s - 1) * edge - ((centre @ across) ** 2).sum(2))).min(1)
    return fit.stats.chi2.sf(reach**2 * s / (s - 1) ** 2, ROWS).mean()


def main():
    bad = 0
    print("Part 1, conditions")
    for key, r in CLASSES.items():
        print("class", key, "cut", r["cut"], "bits of a slot", r["w"] - r["cut"])
        for what, v, b, ok in figures(key, r):
            print("  %-4s %s: %s (bound %s)" % ("ok" if ok else "FAIL", what, mp.nstr(m(v), 6), mp.nstr(m(b), 6)))
            bad += not ok
    print("counts: samples, pairs, read pairs, opened squares, later keys, openings")
    for k in KINDS:
        c = counts(k)
        print("  %s: %d, %d, %d, %d, %d, %d; largest row sum of B %d" % (k, c["samples"], c["pairs"], len(c["read"]), c["opened"], c["later"], c["openings"], c["degree"].max()))
    print("honest failures in percent, by signers:")
    for k in KINDS:
        print("  %s: %s" % (k, ", ".join("%d: %.2f" % (s, 100 * fit.fails(klass(k, s), s, k)) for s in (2, 3, 7, 10, 13, 17, 19, 25, 32) if klass(k, s))))
    print("parts of the failures in each class, at its most signers; K6 and K7 on lanes, K6p and K7p on the probe:")
    shares = []
    for key, r in CLASSES.items():
        k = max(kinds(key), key=lambda k: fit.fails(r, r["top"], k))
        part = fit.failures(r, r["top"], k)
        shares.append((1 - (1 - part["K6"]) * (1 - part["K6p"])) / fit.fails(r, r["top"], k))
        print("  %s, %s: %s; the two tests of K6 make %.2f of all" % (key, k, ", ".join("%s %.1e" % x for x in part.items()), shares[-1]))
    edge = fit.stats.chi2.isf(1e-4, ROWS)
    more = [("the largest share of failures outside K6", m(1 - min(shares)), m("0.2"))]
    more += [("control: K3 at some party of %d, by draws against the integral, in percent apart" % s, m(round(100 * abs(drawn(s, edge) / fit.long_sum(s, edge) - 1))), 10) for s in (7, 17)]
    more += [("a weak sid, for each query", 2 * L2(2 / m(Q)), m("-261.9")),
            ("iota_X of the samples of sessions, 2^64 runs of 32 signers", 64 + L2(LISTED * 621 + HANDED * 31 * 21) - m("99.7"), -17),
            ("iota_X of the further samples of 2^15 set-ups", L2((NV - D * RANK) * 621 * 2**15) - m("99.7"), -58),
            ("iota_X in all", L2(2**15 * two(m("-24.3")) + two(-17) + two(-57)), L2(m("0.002"))),
            ("iota_W at 2^15 runs, the worst size", L2(max(SM.conditions(SM.Form(parties=n, signers=t), runs=2**15)["shifts"] for n in (25, 31, 32) for t in range(2, n + 1))), L2(m("0.1"))),
            ("a false mark in a session, 17 signers", L2((LISTED + HANDED) * 20 * 17 * 16) - m("64.7"), m("-42.9")),
            ("the same at 32 signers", L2((LISTED + HANDED) * 20 * 32 * 31) - m("64.7"), -41),
            ("keys that miss in a set-up of 32 (the run ends)", L2((NV + 4) * 20 * 32 * 31) - m("64.7"), -33),
            ("eta at 2^64 runs", mp.e ** two(64 + IOTA), m("1.0003"))]
    for what, first, runs, size, t, b in (("the caps", 2**10, 2**15, 32, 32, ("-79.8", "-193.5")), ("one set-up at 17 of 25", 1, 25, 25, 17, ("-91.1", "-204.2"))):
        store = first * two(-109) + runs * two(m("-103.8")) + m("1.12") * (runs * (t - 1) * two(-100) + runs * (4 / m(Q) + (t - 1) * two(m("-114.5")) + size * two(-158)))
        call = two(-255) + m("1.12") * (runs * size * 5 * two(-216) + 2 * m(8380417) ** -10 + two(-253)) + m("1.11") * (two(-254) + two(m("-261.9"))) + two(-320)
        more += [("the terms of the store with no query, " + what, L2(store), m(b[0])), ("all terms for each query, " + what, L2(call), m(b[1]))]
    sigma2 = (two(60) + 2 * two(64) + 2 + 3 * two(22)) / m(P) ** 3
    more += [("the term for one key at the caps, with no query", L2(two(m("-79.8")) + m("1.11") * (two(64 - m("130.2")) + m("1.0003") * (sigma2 + two(-129)))), m("-65.2")),
             ("bits lost to hops at the caps: set-up", L2(64 * 2**10 + 26 * 2**15), m("19.82")), ("own secrets", L2(2**15), m("15.01")),
             ("hops of one set-up at 17 of 25 with 25 honest runs", L2(64 + 25 * 22), m("9.3")), ("own secrets there", L2(25), m("4.7")),
             ("Lemma SM2 with 32 honest parties", L2(31 * (two(m("-114.5")) + 1 / m(Q)) + (2 + 2 * 32 * 32) * two(m("-136.6")) + 1025 / m(Q)), -109),
             ("all terms for each query at the caps, at 2^128 queries", 128 - m("193.5"), m("-65.2"))]
    for what, v, b in more:
        print("  %-4s %s: %s (bound %s)" % ("ok" if v < b else "FAIL", what, mp.nstr(v, 6), mp.nstr(m(b), 6)))
        bad += not v < b
    print("Part 2, controls on the class (4, 17)")
    for name, v in list(PLANTS.items()) + MORE:
        failed = [x[0].split(";")[0].split(": lanes")[0] for x in figures((4, 17), dict(CLASSES[4, 17], **{name: v})) if not x[3]]
        print("  %-4s %s changed: %s" % ("ok" if failed else "FAIL", name, failed[0] if failed else "no condition failed"))
        bad += not failed
    print("Part 3, the programs on the layouts")
    bad += audit.main()
    print("FAILED" if bad else "all conditions hold, and all controls fail a condition")
    raise SystemExit(int(bad > 0))


if __name__ == "__main__":
    main()
