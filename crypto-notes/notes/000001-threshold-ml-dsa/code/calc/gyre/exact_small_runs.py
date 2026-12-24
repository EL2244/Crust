"""The five forms of the small circuit with secret tests, run in the clear (ideas/test-hidden/exact-tests.md).

Run: python3 exact_small_runs.py      (about ten minutes on four cores; it needs a C compiler)
_exact_small.c runs each form on true values beside a plain pass of FIPS 204 on the same nonce, with keys from KeyGen, SHAKE and the constants of
_exact_constants.json, which exact_constants.py checks. Its head lists the steps, and each value carries the round at which it is ready.
Ideal or rough: there are no parties. Masks and slots are drawn at need, so caps on pools and spares play no part. Nonces, masks and messages come
from a generator with fixed seeds. The polynomial I is read from a table, apart from part 3. The form with no product after the message is run for its rounds only.
1. 50,000 attempts of each form: departures from the standard, with the counts that the chances predict. A library checks the keys and verifies ten signatures under each.
2. Rounds, values and openings of these attempts, against exact_small_counts.out.
3. Edges, which random attempts seldom meet, and planted faults.
"""
import json
import re
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from math import sqrt
from pathlib import Path

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA65PublicKey

HERE = Path(__file__).resolve().parent
C = {k: v["values"] for k, v in json.loads((HERE / "_exact_constants.json").read_text()).items() if isinstance(v, dict) and "values" in v}
Q, N = 8380417, 50000
FORMS = ["placing; window 2^14", "sorting; window 2^14", "arcs; window 2^15", "placing; arcs", "sorting; arcs"]
ARCS = [0, 0, 1280, 1536, 1536]      # arc tests in an attempt
EDGES = [("low part, window 2^14", "low", 14, 0), ("low part, window 2^15", "low", 15, 0), ("low part, arcs", "low", 0, 0), ("response", "response", 0, 0),
         ("count of near coefficients, 0 to 41", "count", 0, 4200), ("comparisons on all thresholds", "compare", 0, 0), ("packed hints", "hints", 0, 2000),
         ("placing; window 2^14, with I on the powers of zeta", "expanded", 0, 200), ("placing; arcs, with I on the powers of zeta", "expanded", 3, 200)]
PLANTED = [("B1_UP", "B1 one higher", "low", 14, 0), ("B2_DOWN", "B2 one lower", "low", 14, 0), ("B3_UP", "B3 one higher for e0 > 0", "low", 14, 0),
           ("B3_DOWN", "B3 one lower for e0 < 0", "low", 15, 0), ("NO_CELL_ZERO", "no term for w1 = 0, window", "low", 14, 0), ("NO_CELL_ZERO", "no term for w1 = 0, arcs", "low", 0, 0),
           ("NO_SHIFT", "no shift by 15", "low", 14, 0), ("WRAP_SKIPS_BITS", "the wrap skips seven bits, window", "low", 14, 0), ("WRAP_SKIPS_BITS", "the wrap skips seven bits, arcs", "low", 0, 0),
           ("WRAP_OFF_BY_ONE", "the wrap compares with q - D + 1, window", "low", 14, 0), ("WRAP_OFF_BY_ONE", "the wrap compares with q - D + 1, arcs", "low", 0, 0),
           ("BORROW_NO_WRAP", "the borrow leaves out the wrap", "low", 14, 0), ("STEP_SWAPPED", "the two further bits of a step change places", "low", 14, 0),
           ("NO_BIT_SEVEN", "no product on bit 7", "low", 15, 0), ("ARC_STARTS_EARLY", "the arc starts 16 earlier", "low", 0, 0), ("ARC_STARTS_LATE", "the arc starts 16 later", "low", 0, 0),
           ("ARC_ENDS_LATE", "the arc ends 16 later", "low", 0, 0), ("ARC_ENDS_EARLY", "the arc ends 16 earlier", "low", 0, 0), ("ARC_SMALL_WEIGHT", "weight 1 in an arc test, low part", "low", 0, 0),
           ("ARC_SMALL_WEIGHT", "weight 1 in an arc test, response", "response", 0, 0), ("ARC_DROPS_BLOCK", "no fourth middle block, low part", "low", 0, 0),
           ("ARC_DROPS_BLOCK", "no fourth middle block, response", "response", 0, 0), ("ZERO_FROM_THREE_BITS", "the borrow with arcs reads three bits", "low", 0, 0),
           ("HINT_UP", "the end for hints 16 higher", "low", 0, 0), ("HINT_DOWN", "the end for hints 16 lower", "low", 0, 0), ("PACK_23", "23 hints to an opening", "hints", 0, 200),
           ("Z_SHIFTED", "the response shifted by one", "response", 0, 0), ("Z_SHIFTED", "the response shifted by one, in 5,000 attempts", "attempts", 0, 5000),
           ("NARROW_KEEPS_SLOT", "no new slot under 1,416", "response", 0, 0), ("NARROW_CORNERS", "the other three pairs in the test of a cell", "response", 0, 0),
           ("SORT_NO_PARITY", "no parity at level 2", "count", 0, 420), ("PLACE_NO_COUNT", "places without the count", "count", 0, 420)]
bad = []


def check(name, ok, control=False):
    """control: the same test on a case that must not pass."""
    print("pass" if ok and not control else "FAIL", name)
    bad.extend([] if ok and not control else [name])


def header():
    row = lambda v: "{" + ", ".join(map(str, v)) + "}"
    step = ",\n".join("[%s][%s][%s] = " % tuple(k.split(",")) + row(v) for k, v in C["step"].items())
    count = ",\n".join('"%s"' % format(int(h, 16), "0164b") for h in C["count"])
    return (f"static const u32 NON_RESIDUE = {C['nonSquare']}, ZERO = {C['zero']}, ENDS = {C['ends']}, PARITY = {C['parity']};\n"
            f"static const u32 STEP[16][16][4][3] = {{{step}}};\nstatic const u32 TOP[32][4] = {{{', '.join(map(row, C['top']))}}};\n"
            f"static const u32 BORROW[3] = {row(C['borrow'])}, ROW[256] = {row(C['row'])};\nstatic const char *COUNT[41] = {{{count}}};\n")


def run(program, mode, x, n, seed, fault="NONE", *more):
    out = subprocess.run([program, mode, str(x), str(n), str(seed), fault, *more], capture_output=True, text=True, check=True).stdout
    lines = dict(line.split(" ", 1) if " " in line else (line, "") for line in out.splitlines())
    r = {k: dict(map(int, p.split(":")) for p in v.split()) if k.startswith("rounds") else int(v) for k, v in lines.items()}
    r["mismatches"] = sum(v for k, v in r.items() if k.startswith("bad_") or k in ("zero_forms", "no_plan"))
    return r


def library(path):
    """Keys that equal the library's, signatures that it accepts, and signatures that it accepts on a message with one bit changed."""
    data, at, n = path.read_bytes(), 0, dict(keys=0, same=0, signatures=0, accepted=0, changed=0)
    while at < len(data):
        if data[at:at + 1] == b"K":
            seed, pk = data[at + 1:at + 33], data[at + 33:at + 1985]; at += 1985
            n["keys"] += 1; n["same"] += MLDSA65PrivateKey.from_seed_bytes(seed).public_key().public_bytes_raw() == pk; key = MLDSA65PublicKey.from_public_bytes(pk)
            continue
        mu, sig = data[at + 1:at + 65], data[at + 65:at + 3374]; at += 3374; n["signatures"] += 1
        for name, m in (("accepted", mu), ("changed", bytes([mu[0] ^ 1]) + mu[1:])):
            try:
                key.verify_mu(sig, m); n[name] += 1
            except InvalidSignature:
                pass
    return n


with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(4) as pool:
    (Path(d) / "constants.h").write_text(header()); program = d + "/small"
    subprocess.run(["cc", "-O2", "-I", d, "-o", program, str(HERE / "_exact_small.c")], check=True)
    jobs = [pool.submit(run, program, "attempts", f, N, 101 + f, "NONE", f"{d}/{f}") for f in range(5)]
    edges = [pool.submit(run, program, *e[1:], 201 + i) for i, e in enumerate(EDGES)]
    planted = [pool.submit(run, program, *p[2:], 301 + i, p[0]) for i, p in enumerate(PLANTED)]
    tilted = run(program, "attempts", 0, 200, 401, "PLACE_NO_COUNT")
    runs = [j.result() for j in jobs]; seen = [library(Path(d) / str(f)) for f in range(5)]
    edges, planted = [j.result() for j in edges], [j.result() for j in planted]

# w1 moves where x + u < 15. The map from w to x is one to one, so this holds for 15 + 14 + ... + 1 of the 16 q pairs (w, u).
move = 1 - (1 - sum(range(16)) / (16 * Q)) ** 1536
text = (HERE / "exact_small_counts.out").read_text()
rate, void = (float(re.search(x + r" ([\d.]+)", text)[1]) for x in ("the standard signs with", "distinct places"))
print(f"1. {N:,} attempts of each form. Each count stands beside the mean and deviation that its chance predicts")
for name, r, arcs in zip(FORMS, runs, ARCS):
    rows = [("the standard signs", r["signs"], N * rate, N * rate * (1 - rate)), ("near coefficients", r["near"], N * 1.25, N * 1.25)]
    rows += [(a, r[b], m, m) for a, b, m in (("void and made again", "voids", N * void * ("placing" in name)), ("w1 moved", "moved", N * move * ("window" in name)),
                                              ("a zero mask in an arc test", "with_zero", N * (1 - (1 - 1 / Q) ** arcs))) if m or r[b]]
    print(f"{name}: " + "; ".join(f"{a} {x} ({m:.1f} +- {sqrt(v):.1f})" for a, x, m, v in rows) + f". The circuit accepts {r['accepted']}, and a zero mask refused {r['refused']} that the standard signs")
    check("marks, verdicts, hints and signatures are the standard's but for zero masks, and w1 moves only where LowBits(w) = gamma2", r["mismatches"] == 0 and r["signs"] - r["accepted"] == r["refused"])
    check("each count lies within four deviations", all(abs(x - m) <= 4 * sqrt(v) for _, x, m, v in rows))
check(f"control, places without the count: 200 attempts have {tilted['near']} near coefficients (250.0 +- {sqrt(250):.1f}), which lies further off", abs(tilted["near"] - 250) > 4 * sqrt(250))
refused = N * rate * sum(ARCS) / Q
print(f"w1 moves in one attempt of {1 / move:.0f} under a window; zero masks refuse one attempt of {Q / 1280:.0f} with arcs on z and one of {Q / 1536:.0f} with arcs on the low part")
print(f"in all, {sum(r['with_zero'] for r in runs)} attempts met a zero mask, which marks its coefficient as failed ({refused / rate:.1f} +- {sqrt(refused / rate):.1f}), and the standard signs {sum(r['refused'] for r in runs)} of them ({refused:.1f} +- {sqrt(refused):.1f})")
total = {k: sum(s[k] for s in seen) for k in seen[0]}
check(f"the library makes the same public key from {total['same']} of {total['keys']} seeds and accepts {total['accepted']} of {total['signatures']} signatures; control, on a changed message it accepts {total['changed']}",
      total["same"] == total["keys"] == 5 * N // 1000 and total["accepted"] == total["signatures"] == 10 * total["keys"], total["changed"] > 0)

print("\n2. Rounds (ahead; rejected; accepted; accepted with masks made ahead), and the largest share of attempts that took longer | values | openings, rejected and accepted | under a window, comparisons and coefficients with one")
counts = {m[1]: list(map(int, m.groups()[1:])) for m in re.finditer(r"^(.*): (\d+) \| \d+ \| (\d+) \| (\d+), (\d+) \| (\d+), (\d+)$", text, re.M)}
worst = {int(m[1]): (int(m[2]), int(m[3])) for m in re.finditer(r"window of 2\^(\d+), worst key: (\d+) comparisons on (\d+)", text)}
for name, r, arcs in zip(FORMS, runs, ARCS):
    values, spare, rejected, accepted, *rounds = counts[name]
    bits = int(name[-2:]) if "window" in name else 0      # the count takes the worst key, and two tests in each arc
    less = arcs / 128 + (worst[bits][1] - r["compared"] / N + (bits - 12) * (worst[bits][0] - r["comparisons"] / N) if bits else 0)
    kinds = [r["rounds_" + k] for k in ("ahead", "rejected", "accepted", "masks_ahead")]; least = [min(h) for h in kinds]
    got, late = r["values"] / N, (r["late_rejected"] / r["rejected"], r["late_accepted"] / r["accepted"])
    print(f"{name}: {'; '.join(map(str, least))}, {max(1 - h[min(h)] / sum(h.values()) for h in kinds):.2%} | {got:.0f} | {late[0]:.0f}, {late[1]:.0f}"
          + f" | {r['comparisons'] / N:.1f}, {r['compared'] / N:.1f} ({r['compared'] / N / 1536:.1%})" * ("window" in name))
    near = lambda x: abs(got / x - 1) < 0.0015
    check(f"rounds are those of the count, and values lie within 0.15% of {values} less {spare} spares; control, with the spares they lie further off", least[1:3] == rounds and near(values - spare), near(values))
    check(f"openings lie within 3 of {rejected} and 12 of {accepted}, less {less:.0f} for true keys and skipped tests; control, with these they lie further off",
          abs(late[0] - rejected + less) < 3 and abs(late[1] - accepted + less) < 12, abs(late[0] - rejected) < 3)

print("\n3. Edges: cases and mismatches")
for e, r in zip(EDGES, edges):
    more = f"; held against > in place of >=, {r['strict']} cases differ" if "strict" in r else f"; arcs with four middle blocks {r['four_blocks']}" if r["four_blocks"] and "cases" in r else ""
    check(f"{e[0]}: {r.get('cases', r.get('attempts'))}, {r['mismatches']}{more}", r["mismatches"] == 0, r.get("strict", 1) == 0)
print("Controls: each planted fault shows mismatches")
for p, r in zip(PLANTED, planted):
    check(f"control, {p[1]}: {r['mismatches']}", r["mismatches"] > 0)
sys.exit(1 if bad else 0)
