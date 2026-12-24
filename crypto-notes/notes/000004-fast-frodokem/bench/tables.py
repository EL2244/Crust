#!/usr/bin/env python3
"""tables.py: writes RESULTS.md and kernels/RESULTS.md from raw/, or with --check compares them."""
import math
import statistics
import sys

import design
import summary
from data import BUILDS, CPUS, RAW, ROWS, SETS, ghz, kcycles, lost, us

HELD, BYTES = ("keygen", "encaps", "decaps"), ("keygen", "import+encaps", "decaps")
AES, SHAKE, MID = SETS[:3], SETS[3:], ["976-AES", "976-SHAKE"]
out = []


def table(title, heads, cell, digits=0, cpus=CPUS):
    """One row for each processor. cell(cpu, head) is a list of numbers."""
    found = [(name, [cell(cpu, h) for h in heads]) for cpu, name in cpus]
    found = [r for r in found if not all(any(map(math.isnan, c)) for c in r[1])]
    out.extend(["", f"### {title}", "", "| CPU | " + " | ".join(heads) + " |", "|---" * (len(heads) + 1) + "|"])
    for name, cells in found:
        each = lambda c: digits if isinstance(digits, tuple) else [digits] * len(c)
        text = ("" if any(map(math.isnan, c)) else " / ".join(f"{round(x, d) + 0.0:.{d}f}" for x, d in zip(c, each(c))) for c in cells)
        out.append(f"| {name} | " + " | ".join(text) + " |")


def ops(f, names):
    return lambda c, s: [f(c, f"{s} {o}") for o in names]


def time(lib, mode="solo"):
    return lambda c, op: us(c, mode, lib, op)


def over(a, b):
    return lambda c, op: a(c, op) / b(c, op)


def more(a, b):
    return lambda c, op: 100 * (a(c, op) / b(c, op) - 1)


def cycles(lib):
    return lambda c, op: kcycles(c, "solo", lib, op)


def whole():
    three = "key generation / encapsulation / decapsulation"
    out.extend(["# Results", "", "Written by `tables.py` from `raw/`. [README.md](README.md) has the method and the machines.",
                f"Three numbers in a cell are for {three}.", "", "## Repeated calls"])
    table("This implementation, µs, keys loaded", SETS, ops(time("ours"), HELD))
    table("This implementation, thousands of cycles", SETS, ops(cycles("ours"), HELD))
    table("liboqs 0.15, best build, µs, encapsulation from the encoded key", SETS, ops(time("oqs"), BYTES))
    table("liboqs time ÷ this implementation's time, encapsulation from the encoded key on both sides", SETS,
          ops(over(time("oqs"), time("ours")), BYTES), 1)
    table("Encapsulation from the encoded key, µs / what the load adds, µs", SETS,
          lambda c, s: [us(c, "solo", "ours", f"{s} import+encaps"),
                        us(c, "solo", "ours", f"{s} import+encaps") - us(c, "solo", "ours", f"{s} encaps")])
    for op, text in (("load", "the draft's encoding"), ("seed", "the seed form")):
        table(f"Load of a private key from {text} and decapsulation, µs / liboqs decapsulation ÷ that", SETS,
              lambda c, s: [us(c, "solo", "ours", f"{s} {op}+decaps"),
                            us(c, "solo", "oqs", f"{s} decaps") / us(c, "solo", "ours", f"{s} {op}+decaps")], (0, 2))
    table("Load of a public key / of a private key from the draft's encoding, µs", SETS, ops(time("ours"), ("import", "load")))
    out.extend(["", "## Comparison with other libraries", "", "From `raw/others/`: the fastest build in each cell, repeated calls unless stated, encapsulation from the encoded key, decapsulation with a loaded key in this implementation and wolfSSL.",
                "The clock of the Zen 5 machine drifted, so its ratios for repeated calls are of time multiplied by clock."])
    beside = lambda lib, mode="solo": lambda c, op: us(f"others/{c}", mode, lib, op)
    least = lambda lib, op: min(r["kest"] for b in BUILDS.get(lib, [lib]) for r in ROWS.get(("others/zen5", "solo", b, op), []))
    ratio = lambda lib: lambda c, op: least(lib, op) / least("ours", op) if c == "zen5" else beside(lib)(c, op) / beside("ours")(c, op)
    table("This implementation, µs", SETS, ops(beside("ours"), BYTES))
    for lib, name in (("oqs", "liboqs 0.16"), ("team", "PQCrypto-LWEKE")):
        table(f"{name} time ÷ this implementation's time", SETS, ops(ratio(lib), BYTES), 1)
    table("liboqs 0.16 time ÷ this implementation's time, single calls after 10 ms of scalar code", MID,
          ops(over(beside("oqs", "pause"), beside("ours", "pause")), BYTES), 2)
    table("wolfSSL 5.9.4 time ÷ this implementation's time; the fourth number is for decapsulation from the encoded private key",
          SETS, ops(ratio("wolf"), (*BYTES, "load+decaps")), 2)
    table("wolfSSL 5.9.4 time ÷ this implementation's time, single calls after 10 ms of scalar code", MID,
          ops(over(beside("wolf", "pause"), beside("ours", "pause")), BYTES), 2)
    out.extend(["", "## Single calls", "", "Encapsulation is from the encoded key."])
    for mode, text in (("pause", "after 10 ms of scalar code"), ("coldL2", "with a cold L2"), ("cold", "with nothing cached")):
        table(f"liboqs time ÷ this implementation's time, {text}", SETS, ops(over(time("oqs", mode), time("ours", mode)), BYTES), 2)
        table(f"This implementation, % more than in repeated calls, {text}", SETS, ops(more(time("ours", mode), time("ours")), BYTES))
    for lib, name in (("ours", "this implementation"), ("oqs", "liboqs")):
        table(f"What an 896 KB workload on the same core loses after one call of {name}, µs", SETS,
              ops(lambda c, op: lost(c, "mixL", lib, op), BYTES))
    for mode, text in (("after1", "one decapsulation"), ("after10ms", "10 ms of decapsulations")):
        heads = [f"{lib} {s}" for s in MID for lib in ("ours", "ours-512", "oqs")] 
        key = lambda c, h: (c, mode, h.split()[0], h.split()[1] + " decaps")
        table(f"Scalar code after {text}: GHz before / in the first 0.5 ms / in the second / µs lost in 4 ms", heads,
              lambda c, h: [*ghz(*key(c, h))[:3], lost(*key(c, h))], (2, 2, 2, 0))
    table("976-AES decapsulation by variant, µs: repeated calls / after 10 ms of scalar code / lost by the scalar code that follows that call",
          ["vnni", "wino", "vl", "512", "inner", "no-inner"],
          lambda c, v: [us(c, "solo", f"ours-{v}", "976-AES decaps"), us(c, "pause", f"ours-{v}", "976-AES decaps"),
                        lost(c, "after1", f"ours-{v}", "976-AES decaps")])
    out.extend(["", "## Other choices of routines", "", "From `ours-options.so` and `ours-madd.so`."])
    table("Baseline routines (AVX-512 and VAES hidden on x86-64, the SHA-3 instructions on Arm), µs", SETS, ops(time("ours-baseline"), HELD))
    table("512-bit routines where the crate chooses 256 bits, µs", SETS, ops(time("ours-512"), HELD))
    clocks = lambda c, lib: sorted(r["GHz"][0] for r in ROWS.get((c, "solo", lib, "976-AES decaps"), [])) or [math.nan]
    table("Clock at 976-AES decapsulation, GHz: lowest / highest of the repeats",
          ["ours", "ours-512", "ours-vnni", "ours-wino", "ours-inner", "ours-no-inner", "ours-madd"],
          lambda c, lib: [clocks(c, lib)[0], clocks(c, lib)[-1]], 1)
    table("Variants of the product, 976-AES, µs", ["vnni", "wino", "vl", "mla"],
          lambda c, v: ops(time(f"ours-{v}"), HELD)(c, "976-AES"))
    table("Time saved by the interleaved Keccak, %", AES,
          ops(lambda c, op: 100 * (1 - us(c, "solo", "ours-inner", op) / us(c, "solo", "ours-no-inner", op)), HELD))
    same = [us("zen5", "solo", lib, "976-AES decaps") for lib in ("ours-inner", "ours")]
    out.extend(["", f"On Zen 5 `ours-options.so` takes {same[0]:.0f} µs at 976 where `ours.so`, with the same routines, takes {same[1]:.0f}. "
                "The next table finds such times in a few of the copies of either library."])
    design.pages(out)
    design.clocks(out, table)
    table("Without `VPDPWSSD`, µs", MID, ops(time("ours-madd"), HELD))
    table("Without `VPDPWSSD`, % more cycles", MID, ops(more(cycles("ours-madd"), cycles("ours")), HELD))
    design.sibling(out, table)
    out.extend(["", "## Noise"])
    spread = lambda c, modes: sorted(
        100 * (max(r["us"] for r in v) / min(r["us"] for r in v) - 1)
        for k, v in ROWS.items() if k[0] == c and k[1] in modes and (k[2] == "ours" or k[2].startswith("oqs")))
    groups = {"repeated": ["solo"], "pause": ["pause"], "cold": ["coldL2", "cold"]}
    table("Slowest repeat over fastest repeat, %: median / nine cells in ten are within / largest", list(groups),
          lambda c, g: (lambda s: [statistics.median(s), s[9 * len(s) // 10], s[-1]])(spread(c, groups[g])), 1)
    gap = lambda c, libs: sorted(100 * (min(r["kest"] for r in v) / min(r["kcyc"] for r in v) - 1) for k, v in ROWS.items()
                                 if k[:2] == (c, "solo") and k[2] in libs)
    groups = {"routines": ["kernels", "kernels-madd", "s2n", "ports"], "operations": ["ours"]}
    table("Cycles from time and clock against the counter, % more: least / median / largest over the cells", list(groups),
          lambda c, g: (lambda s: [s[0], statistics.median(s), s[-1]] if s else [math.nan])(gap(c, groups[g])), 1)
    summary.write(out, table)


def routines():
    k = lambda c, op, lib="kernels": kcycles(c, "solo", lib, op)
    t = lambda c, op: us(c, "solo", "kernels", op)
    blocks, steps = 976 * 976 // 8, 12
    out.extend(["# Routines", "", "Written by `../tables.py` from `../raw/`, at n = 976. [README.md](README.md) says what is timed.",
                "", "## x86-64"])
    variants = ["vnni", "wino", "vl", "vaes", "aesni"]
    pair = lambda f, count, *lib: lambda c, v: [f(c, f"aes_{p}_{v}/{count}", *lib) for p in ("as", "sa")]
    table("A·S / S′·A, thousands of cycles", variants, pair(k, 0))
    table("The same with `VPMADDWD` and `VPADDD` (../alt)", variants[:3], pair(k, 0, "kernels-madd"))
    table("The same variants, % more cycles with `VPMADDWD` and `VPADDD`", variants[:3],
          lambda c, v: [100 * (a / b - 1) for a, b in zip(pair(k, 0, "kernels-madd")(c, v), pair(k, 0)(c, v))])
    table("A·S / S′·A, cycles for 32 entries", variants, lambda c, v: [x * 4000 / blocks for x in pair(k, 0)(c, v)], 1)
    table("A·S / S′·A with 116 blocks squeezed inside, thousands of cycles", variants, pair(k, 116))
    table("S′·A without / with the 116 blocks, µs", variants, lambda c, v: [t(c, f"aes_sa_{v}/{b}") for b in (0, 116)])
    table("S′·A without / with the 116 blocks, GHz", variants,
          lambda c, v: [ghz(c, "solo", "kernels", f"aes_sa_{v}/{b}")[0] for b in (0, 116)], 2)
    table("Serial Keccak, cycles a block (`sponge2`, with input and output) or a call",
          ["sponge2_both", "sponge2_absorb", "sponge2_squeeze", "keccak_f1600_x1_avx512", "keccak_f1600_x1_scalar", "keccak_f1600_x2_avx2"],
          lambda c, r: [k(c, r) * 1000 / 116 if "sponge" in r else k(c, r + "/100") * 10 * (k(c, "rows_as_avx2") > 0 or math.nan)])
    lanes = {"shake_rows8": 8, "shake_rows4_vl": 4, "shake_rows4_avx2": 4}
    table("Rows from SHAKE128: cycles a step of all lanes / a round / thousands for A", list(lanes),
          lambda c, r: [k(c, r) * 1000 * lanes[r] / 976 / steps, k(c, r) * 1000 * lanes[r] / 976 / steps / 24, k(c, r)], (0, 1, 0))
    table("Products with stored rows, A·S / S′·A, thousands of cycles for 976 rows", ["vnni", "vl", "avx2"],
          lambda c, v: [k(c, f"rows_{p}_{v}") for p in ("as", "sa")])
    mixes = list(dict.fromkeys(key[3] for key in ROWS if key[0] == "zen5" and key[2] == "ports"))
    for title, part in (("alone", [m for m in mixes if "+" not in m]), ("mixed", [m for m in mixes if "+" in m])):
        table(f"512-bit instructions {title}, cycles for one of each", part, lambda c, m: [k(c, m, "ports") / 56], 2)
    out.extend(["", "## aarch64"])
    tiles = ["sa_mla", "as_mla", "sa_dot", "as_dot"]
    table("Products, thousands of cycles / cycles a block", tiles, lambda c, r: [k(c, r + "/0"), k(c, r + "/0") * 1000 / blocks], (0, 1))
    table("Cycles that a permutation inside a tile adds", ["sa_mla/1", "sa_mla/2", "as_mla/1", "as_mla/2", "sa_dot/1", "sa_dot/2", "as_dot/1"],
          lambda c, r: [(k(c, r) - k(c, r[:-1] + "0")) * 1000 / int(r[-1]) / (244 if r[:6] == "as_dot" else 122)])
    table("Keccak on one state, cycles a call", ["keccak_f1600_x1_scalar", "keccak_f1600_x1_sha3"],
          lambda c, r: [k(c, r + "/100") * 10 * (k(c, "prep_mla") > 0 or math.nan)])
    table("Rows from SHAKE128: cycles a step of all states / a round / a permutation", ["squeeze2", "squeeze3", "squeeze4"],
          lambda c, r: [k(c, r + "/100") * 10 / steps / d for d in (1, 24, int(r[-1]))], (0, 1, 0))
    table("Products with stored rows, A·S / S′·A, thousands of cycles for 976 rows", ["mla", "dot"],
          lambda c, v: [k(c, f"rows_{p}_{v}") for p in ("as", "sa")])
    out.extend(["", "## s2n-bignum"])
    table("Its Keccak routines on one, two and four states, cycles a call",
          [f"keccak{n}_f1600{v}" for n, vs in (("", 3), (2, 2), (4, 3)) for v in ("", "_alt", "_alt2")[:vs]],
          lambda c, r: [k(c, r + "/100", "s2n") * 10])
    four = lambda c: min((k(c, f"keccak4_f1600{v}/100", "s2n") for v in ("", "_alt", "_alt2")), key=lambda x: (math.isnan(x), x)) * 2.5
    each = lambda c, r: k(c, r + "/100") * 10 / steps / int(r[-1]) if r[1] == "q" else k(c, r) * 1000 / 976 / steps
    table("Its fastest routine on four states", ["cycles a permutation"], lambda c, h: [four(c)])
    table("Row routines, cycles a permutation with its stores / % fewer than its fastest routine on four states",
          ["shake_rows4_avx2", "squeeze2", "squeeze3", "squeeze4"], lambda c, r: [each(c, r), 100 * (1 - each(c, r) / four(c))])
    other = [("other-arm", "Neoverse N3")]
    out.extend(["", "## A core with the SHA-3 instructions on both vector ports", "",
                "Neoverse N3 at 3.4 GHz. The crate chooses `squeeze2` and `keccak_f1600_x1_sha3` there."])
    states = {"squeeze2": 24, "squeeze3": 36, "squeeze4": 48, "keccak_f1600_x1_sha3": 1, "keccak_f1600_x1_scalar": 1}
    table("Cycles a permutation", list(states), lambda c, r: [k(c, r + "/100") * 10 / states[r]], cpus=other)
    states = {"keccak_f1600_alt": 1, "keccak2_f1600": 2, "keccak4_f1600_alt2": 4}
    table("s2n-bignum, cycles a permutation", list(states), lambda c, r: [k(c, r + "/100", "s2n") * 10 / states[r]], cpus=other)
    table("Key generation / encapsulation / decapsulation, µs, with the SHA-3 instructions and with them hidden (`ours-baseline`)", [f"{lib} {s}" for s in MID for lib in ("ours", "ours-baseline")],
          lambda c, h: ops(time(h.split()[0]), HELD)(c, h.split()[1]), cpus=other)
    out.extend(["", "## Shares"])
    chosen = {"ice-lake": "aes_sa_vl", "cascade-lake": "aes_sa_aesni", "zen5": "aes_sa_wino", "zen4": "aes_sa_wino", "zen3": "aes_sa_vaes",
              "graviton4": "sa_mla", "graviton3": "sa_mla", "graviton2": "sa_dot"}
    serial = lambda c: min(k(c, "sponge2_absorb"), k(c, "keccak_f1600_x1_scalar/100") * 1.16, key=math.isnan)
    table("Thousands of cycles, in the variants that the processor runs", ["S′·A", "116 serial permutations", "three such ÷ S′·A, %", "sampler, 8n words"],
          lambda c, h: [{"S": k(c, chosen.get(c, "aes_sa_vnni") + "/0"), "1": serial(c),
                         "t": 300 * serial(c) / k(c, chosen.get(c, "aes_sa_vnni") + "/0"), "s": k(c, "sample")}[h[0]]])
    out.extend(["", "## Port bounds", "", "| Part | CPU | Measured | Bound | Count |", "|---|---|---|---|---|"])
    names, entries = dict(CPUS), 976 * 976
    both = lambda c, v: "–".join(sorted({f"{x:.0f}" for x in pair(k, 0)(c, v)}))
    a_round = lambda c: f"{k(c, 'shake_rows8') * 8000 / 976 / steps / 24:.1f}"
    for row in (
        ("AES product, thousands of cycles", "granite-rapids", both("granite-rapids", "vnni"),
         f"{entries / 32 * 17 / 2e3:.0f}–{976 * 992 / 32 * 18 / 2e3:.0f}", "17 operations for 32 entries, 2 ports; S′·A 18, on 992 columns"),
        ("", "zen4", both("zen4", "wino"), f"{entries / 64 * 25 / 1e3:.0f}", "16 AES and 9 `VPDPWSSD` for 64 entries, 2 ports of 256 bits"),
        ("", "zen5", both("zen5", "wino"), f"{entries / 64 * 25 / 2e3:.0f}", "the same, 2 ports of 512 bits"),
        ("", "graviton4", f"{k('graviton4', 'sa_mla/0'):.0f}", f"{blocks * 17 / 4e3:.0f}", "S′·A: rounds 3 to 10, 1 `EOR` and 8 `MLA` a block, 4 ports"),
        ("Serial Keccak, cycles a block", "granite-rapids", f"{k('granite-rapids', 'sponge2_both') * 1000 / 116:.0f}", f"{80 * 24 / 3:.0f}",
         "80 operations a round besides moves, 3 ports"),
        ("", "graviton4", f"{k('graviton4', 'keccak_f1600_x1_scalar/100') * 10:.0f}", f"{101 * 24 * design.scalar_rate('graviton4'):.0f}",
         f"101 operations a round, {1 / design.scalar_rate('graviton4'):.2f} a cycle as measured"),
        ("SHAKE rows, cycles a round", "granite-rapids", a_round("granite-rapids"), "47.5", "95 operations besides moves and loads, 2 ports"),
        ("", "zen4", a_round("zen4"), "47.5", "the same, 4 ports of 256 bits"),
        ("", "zen5", a_round("zen5"), "23.8", "the same, 4 ports of 512 bits"),
        ("", "graviton4", f"{k('graviton4', 'squeeze3/100') * 10 / steps / 24:.1f}", "31", "31 SHA-3 instructions, 1 port"),
    ):
        out.append("| " + " | ".join((row[0], names[row[1]], *row[2:])) + " |")
    design.ports(out, table)
    design.counts(out)


if sys.argv[1:] not in ([], ["--check"]):
    sys.exit("tables.py [--check]")
stale = []
for write, path in ((whole, RAW.parent / "RESULTS.md"), (routines, RAW.parent / "kernels" / "RESULTS.md")):
    out.clear()
    write()
    text = "\n".join(out) + "\n"
    if "--check" not in sys.argv:
        path.write_text(text)
    elif path.read_text() != text:
        stale.append(str(path.relative_to(RAW.parent)))
sys.exit(f"stale: {stale}" if stale else 0)
