#!/usr/bin/env python3
"""Figures for proofs/rime-answered.md.
Run, from code/: python3 calc/security/rime-answered.py      (under a minute)

Part 1 checks the chances of the blanks. Part 2 gives, for each row of parameter set 2, the factor on SelfTargetMSIS and the bits
that Proposition R7 forces. Part 3 plays the count in its proof on all patterns of small sessions. Part 4 puts the
factors into the entries of calc/margins, on the stored prices, and gives the plateaus that the solver's own work adds. Part 5 plays
the test of that proposition on code/rime/reference."""
import importlib
import json
import sys
from fractions import Fraction as Fr
from itertools import product
from math import ceil, comb, e as E, erfc, exp, expm1, lcm, log2, sqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / "margins"), str(HERE.parent / "rime")]
entries, table = importlib.import_module("_entries"), importlib.import_module("_table")
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
factor = lambda K, per, Qs: log2(min(E * (per * 2.0**Qs + 1), K * 2.0**Qs + 1))

print("Part 1. The chance that n answered attempts are not blank and one more is")
chance, UNDER_E = lambda n, p: (1 - p)**n * p, Fr(2718281828, 10**9)
print("at 1/(n + 1) it is at least 1/(e (n + 1)):", word(all(chance(n, Fr(1, n + 1)) * (n + 1) * UNDER_E >= 1 for n in (1, 2, 4, 8, 40, 400, 4000))))
print("control, at 1/2 and n = 40 it is:", must_fail(chance(40, Fr(1, 2)) * 41 * UNDER_E >= 1))

print("\nPart 2. T of N | K, M | flags of a lone honest signer | bits on ST: flagged; answered at 2^64, 2^40 sessions; with decoys |"
      " items in a session | log2 chance that an honest response fails at 724,481; at 1,047,554 | bits forced at 2^64: at 724,481; at 1,047,554")
PICK, G2, ST, FAR = 0.9885, 261888, 724481, 1047554
tail = lambda x: erfc(x / sqrt(2))
rows, smooth = {}, -999
for T, N, _, _, _, V, _, lnMZ, *_, K in table.lines("STOCK_65"):
    M = exp(lnMZ / (64 * lcm(*range(1, min(T, N - T + 1) + 1))**2 * V))
    p, known = PICK / M, 196 * comb(N, T - 1)
    items = sum(min(4, j) * comb(K, j) * p**j * (1 - p)**(K - j) for j in range(K + 1))
    # First part: the offset and the shares of the cheaters. Second part: two intervals, rounding of phases and cells, the same shares.
    miss = lambda b: 1280 * tail((b - 1 - known) / sqrt(32 * V)) + 1536 * tail((b - 2 * G2 - 200 - 4100 * T - known) / sqrt(V))
    forced = lambda b: log2(-expm1(-miss(b) * 0.999 * items * 2.0**64) / miss(b))
    rows[T, N] = r = dict(K=K, flags=K * p, a64=factor(K, 4, 64), a40=factor(K, 4, 40), decoy=log2(1 + 8 / (M - 1)), flagged=log2(M / (M - 1)),
                          low=forced(ST), high=forced(FAR), miss=log2(miss(ST)), far=log2(miss(FAR)))
    smooth = max(smooth, log2(expm1(2 * K * 2.0**64 * 2.0**-109 * (1 + 2.0**-100))))
    print(f"  {T} of {N} | {K}, {M:.3f} | {K * p:.1f} | {r['flagged']:.1f}; {r['a64']:.1f}, {r['a40']:.1f}; {r['decoy']:.1f} | {items:.2f} |"
          f" {r['miss']:.1f}; {r['far']:.0f} | {r['low']:.1f}; {r['high']:.1f}")
span = lambda key, keep=lambda T: True: "%.1f to %.1f" % (min(x[key] for (T, N), x in rows.items() if keep(T)), max(x[key] for (T, N), x in rows.items() if keep(T)))
print("  all rows: answered", span("a64"), "| flagged", span("flagged"), "| decoys", span("decoy"), "| forced at 1,047,554", span("high"), "| log2 chance of a failure there", span("far"))
print("  forced at 724,481: T = 2", span("low", lambda T: T == 2), "| T = 3", span("low", lambda T: T == 3), "| T > 3", span("low", lambda T: T > 3))
print("  the bound passes the forced bits at 1,047,554 by at most %.2f" % max(x["a64"] - x["high"] for x in rows.values()))
print("  with clones after Sign, log2(Q_a + 1) at 2^64: %.1f to %.1f" % (64 + log2(min(x["K"] for x in rows.values())), 64 + log2(max(x["K"] for x in rows.values()))))
print(f"  the smoothing factor to the power 2 Q_a lies under 1 + 2^{smooth:.1f}: {word(smooth < -34)}")
print("  six deviations of the smoothing widths: %.0f and %.0f; a coset has mass outside them at most %.1e" % (6 * 1183 * sqrt(32), 6 * 1183, 2816 * 2 * exp(-18)))
print("  ramp: T of N, K | bits at 2^64:", "; ".join(f"{T} of {N}, {K} | {factor(K, 2, 64):.1f}" for T, N, K in ((7, 10, 6), (9, 13, 9), (13, 19, 20), (17, 25, 50), (17, 25, 103))))

print("\nPart 3. Values of k* at which the reduction succeeds and the solver does not")


def serving(sizes, true, others):
    """An item is true if it has the oracle's challenge. A response to a true item is a win of the solver."""
    n, start = 0, 0
    for s in sizes:
        own = true[start:start + s]
        n += sum(x and not any(true[:start]) and (not others or sum(own) == 1) for x in own)
        start += s
    return n


most = lambda others: max(serving(sizes, true, others) for sizes in product(range(5), repeat=3) for true in product((0, 1), repeat=sum(sizes)))
print(f"most over all patterns on three sessions of up to four items: {most(True)}, {word(most(True) == 1)}")
print(f"control, with no request for the other items of the session of k*: {most(False)}")

print("\nPart 4. Levels and margins, at one run of key generation")
BLANK = "log2(min(2.718282*(%d*2**Qs + 1), 2**Qa + 1))"


def with_factor(d, bits, key="loss"):
    """The entry with these bits in place of the flip on SelfTargetMSIS."""
    for t in d["terms"]:
        if t["instance"] == "stmsis-65":
            t[key] = {**t.get(key, {}), "conditioning": bits}
    return d


def line(label, make, **counts):
    weak, strong, quantum = (make(*x) for x in (("ROM", False), ("ROM", True), ("QROM", False)))
    print(f"  {label}: gates {entries.levels(weak, **counts)[0]:.1f} ({entries.signed(entries.margins(weak, **counts), 1)}, {entries.binds(weak, **counts)})"
          + (f"; strong {entries.levels(strong, **counts)[0]:.1f} ({entries.signed(entries.margins(strong, **counts), 1)})" if strong else "")
          + f"; depths 2^40 and 2^64: {'; '.join('%.1f' % x for x in entries.levels(quantum, **counts))} ({entries.signed(entries.margins(quantum, **counts), 1)})")


for T, N in ((2, 3), (3, 5)):
    form = lambda bits: lambda oracle, strong: with_factor(entries.entry("rime-flags", oracle, strong, T=T, N=N), "pw*(%s)" % bits)
    print(f" accept bits first, {T} of {N}")
    line("flagged, 2^64", form("log2(M/(M - 1))"))
    for Qs in (64, 40, 20):
        line(f"answered, 2^{Qs}", form(BLANK % 4), Qs=Qs, Qc=Qs + 4)
    line("no answered attempt on the message, 2^64", form("log2(2**Qs + 1)"))
    line("decoys, 2^64", form("log2(1 + 8/(M - 1))"))
print(" ramp, 17 of 25")
ramp = lambda bits: lambda oracle, strong: None if strong else with_factor(entries.entry("rime-majority", oracle, False, T=17, N=25), bits, "loss_in")
line("flagged, 2^64", ramp("-log2(1 - p)"))
for Qs in (64, 40):
    line(f"answered, 2^{Qs}", ramp(BLANK % 2), Qs=Qs, Qc=Qs + 4)
stored = entries.entry("rime-flags", "ROM", True, T=3, N=5)
again = with_factor(entries.entry("rime-flags", "ROM", True, T=3, N=5), "pw*log2(M/(M - 1))")
print("check: the flip put in by this script gives the stored strong entry:", word(abs(entries.levels(stored)[0] - entries.levels(again)[0]) < 1e-9))

print(" log2 of the plateau: the term on SelfTargetMSIS at the solver's own work. Work in gates | in gates; at the depths 2^40; 2^64")
COUNT = next(c for c in json.load(open(HERE.parent / "margins" / "_counted.json")) if c["name"] == "Rime")
counted = lambda Qs: COUNT["steps"] + log2(72) - (64 - Qs)  # the count for the two-round form, taken as linear in the sessions


def plateau(label, make, calls, Qs):
    """calls: for each attempt, at 2^18 gates each; None takes the count."""
    out, counts = [], dict(Qs=Qs, Qc=Qs + 4)
    for oracle, model in (("ROM", "gates"), ("QROM", "q40"), ("QROM", "q64")):
        d, p = make(oracle, False), entries.pricers[model]
        work = p.env(d, None, counts)["Qa"] + log2(calls) + 18 if calls else counted(Qs)
        out.append(p.bound({**d, "terms": [t for t in d["terms"] if t["instance"] == "stmsis-65"], "hash": []}, work, counts)[0])
    print(f"  {label}, 2^{Qs}, {'%d calls for each attempt' % calls if calls else 'the count'}: {work:.1f} | " + "; ".join("%.1f" % x if x < 0 else "void" for x in out))


for label, bits, sessions in (("flagged", "log2(M/(M - 1))", (64,)), ("answered", BLANK % 4, (64, 40)),
                              ("no answered attempt on the message", "log2(2**Qs + 1)", (64,)), ("decoys", "log2(1 + 8/(M - 1))", (64,))):
    for Qs, calls in product(sessions, (37296, None)):
        plateau("3 of 5, " + label, form(bits), calls, Qs)
for Qs in (64, 40):
    plateau("ramp, answered", ramp(BLANK % 2), 43216, Qs)
on_mlwe = lambda more: ceil(COUNT["loss"] + counted(64) + more - entries.pricers["gates"].price("mlwe-65") - 0.05)
print(f"check: the count on MLWE gives the 2^-79 of the margins: {word(on_mlwe(0) == -79)}; control, with one more bit of work: {must_fail(on_mlwe(1) == -79)}")

print("\nPart 5. The test of the adversary of Proposition R7, on the reference: T of N | responses | largest entries of z and e | within 724,481")
sys.path[:0] = [str(HERE.parents[1] / "rime" / "reference")]
np, core, keygen, suites, honest, sign = map(importlib.import_module, "numpy core keygen suites honest sign".split())


class Cheater(sign.Signer):
    """Nonces of zeros, and a flag on each attempt with a pick."""

    def nonce(self, s, k, variances=None): return np.zeros(self.P.n1 + self.P.n2, np.int64)

    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        s.flags = np.array([bool(x) for x in s.picks], np.int64)
        return core.pack(s.flags, 1)


for T, N, sessions in ((2, 3, 6), (3, 5, 2)):
    world = honest.World(b"answered %d" % T)
    seeds, data = world.make_key(suites.params(suites.suite_of(2), T, N))
    signers = {i: (Cheater if i > 1 else sign.Signer)(keygen.recover(seeds[i], world.description, data)) for i in range(1, T + 1)}
    g, sizes, spoiled = signers[1].g, [], []
    handles = {i: x.offer(world.handle_bytes(i)) for i, x in signers.items()}
    for s in range(sessions):
        co, ask = sign.Session(g, handles), lambda requests, call: {i: call(signers[i], b) for i, b in requests.items()}
        handles = co.take_commitments(ask(co.commit_requests({i: world.fresh(f"salt/{i}/{s}") for i in signers}), lambda x, b: x.commit(b, world.handle_bytes(x.i))))
        flags = ask(co.sign_requests(ask(co.reveal_requests(b"", b"m"), lambda x, b: x.reveal(b, honest.yes))), lambda x, b: x.sign(b))
        requests = co.respond_requests(flags)
        if requests:
            co.read(ask(requests, lambda x, b: x.respond(b)), co.take_responses)
            for k in co.m[1].z:
                for into, parts in ((sizes, co.m.values()), (spoiled, [co.m[1]])):
                    z = core.centred((co.picks[k].offset + sum(m.z[k] for m in parts)) % core.q)
                    e = core.centred((2 * G2 * co.picks[k].w1 - core.image(g.P, g.rho, np.concatenate([z, -core.times(co.picks[k].c, g.t) % core.q]))) % core.q)
                    into.append((int(np.abs(z).max()), int(np.abs(e).max())))
    print(f"  {T} of {N} | {len(sizes)} | {max(x for x, _ in sizes)}, {max(x for _, x in sizes)} | {word(all(max(x) <= ST for x in sizes))};"
          f" control, with the masks left on: {must_fail(any(max(x) <= ST for x in spoiled))}")
