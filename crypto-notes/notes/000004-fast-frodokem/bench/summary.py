"""The last sections of RESULTS.md: ranges over the tables, comparisons of the runs, and arithmetic."""
import collections
import math
import statistics

import design
from data import BUILDS, CPUS, ROWS, SETS, kcycles, lost, rows, us

NAME = dict(CPUS)
ALL = list(NAME)
INTEL, ZEN, X86 = ALL[:4], ["zen5", "zen4"], ALL[:8]
BESIDE = [c for c in ALL if any(key[0] == f"others/{c}" for key in ROWS)]
AES, SHAKE, MID = SETS[:3], SETS[3:], ["976-AES", "976-SHAKE"]
FAMILIES = (("AES", AES), ("SHAKE", SHAKE))
HELD, BYTES, ENCODED = ("keygen", "encaps", "decaps"), ("keygen", "import+encaps", "decaps"), ("keygen", "import+encaps", "load+decaps")
ROWS_OF_A = {"ice-lake": "shake_rows4_vl", "cascade-lake": "shake_rows4_vl", "zen3": "shake_rows4_avx2",
             "graviton4": "squeeze3", "graviton3": "squeeze3", "graviton2": "squeeze4"}


def cells(cpus, sets, operations):
    return [(c, f"{s} {o}") for c in cpus for s in sets for o in operations]


def products(cpus):
    return [(c, p) for c in cpus for p in ("as", "sa")]


def main(lib, mode="solo"):
    """liboqs always starts from the encoded key."""
    return lambda c, op: us(c, mode, lib, op.replace("load+", "") if lib == "oqs" else op)


def second(lib, mode="solo", drift=True):
    """The run in raw/others. Repeated calls on Zen 5 are time multiplied by clock, if drift."""
    def f(c, op):
        op = op.replace("load+", "") if lib in ("oqs", "team") else op
        if drift and (c, mode) == ("zen5", "solo"):
            return min(r["kest"] for b in BUILDS.get(lib, [lib]) for r in ROWS.get(("others/zen5", mode, b, op), []))
        return us(f"others/{c}", mode, lib, op)
    return f


def over(a, b):
    return lambda c, op: a(c, op) / b(c, op)


def more(a, b):
    return lambda c, op: 100 * (a(c, op) / b(c, op) - 1)


def less(a, b):
    return lambda c, op: 100 * (1 - a(c, op) / b(c, op))


def k(c, routine, lib="kernels"):
    return kcycles(c, "solo", lib, routine)


def product(variant, lib="kernels"):
    return lambda c, p: k(c, f"aes_{p}_{variant}/0", lib)


def number(x, digits):
    return f"{round(x, digits) + 0.0:,.{digits}f}"


def ranges(out, title, rows):
    """A row is a text, f(cpu, what), the pairs (cpu, what), and digits."""
    out.extend(["", f"### {title}", "", "| | least | median | largest |", "|---|---|---|---|"])
    for text, f, where, digits in rows:
        found = sorted((f(*w), w) for w in where if not math.isnan(f(*w)))
        end = lambda x, w: f"{number(x, digits)} ({NAME[w[0]]}, {w[1]})"
        out.append(f"| {text} | {end(*found[0])} | {number(statistics.median(x for x, _ in found), digits)} | {end(*found[-1])} |")


def values(out, title, rows):
    """A row is a text, how it is computed, a number or several, and digits."""
    out.extend(["", f"### {title}", "", "| | from | value |", "|---|---|---|"])
    for text, how, x, digits in rows:
        out.append(f"| {text} | {how} | " + " / ".join(number(y, digits) for y in (x if isinstance(x, (list, tuple)) else [x])) + " |")


def span(f, where):
    found = [f(*w) for w in where]
    return [min(found), max(found)]


def repeated(out, table):
    ours, oqs = main("ours"), main("oqs")
    ratio = over(oqs, ours)
    text = {"keygen": "key generation", "import+encaps": "encapsulation from the encoded key",
            "load+decaps": "decapsulation from the encoded key", "decaps": "decapsulation with a loaded key"}
    ranges(out, "liboqs 0.15 time ÷ this implementation's time, repeated calls",
           [(f"{g}, {text[o]}", ratio, cells(ALL, sets, [o]), 2) for g, sets in FAMILIES for o in text]
           + [(f"{g}, the three operations from encoded keys", ratio, cells(ALL, sets, ENCODED), 2) for g, sets in FAMILIES]
           + [("AES, all four, without Cascade Lake", ratio, cells([c for c in ALL if c != "cascade-lake"], AES, text), 2)])
    by_shake = lambda c, op: ours(c, op.replace("AES", "SHAKE")) / ours(c, op)
    ranges(out, "This implementation at n = 976, repeated calls", [
        ("AES, µs, keys loaded, the six cores with AVX-512 and VAES", ours, cells(INTEL + ZEN, ["976-AES"], HELD), 0),
        ("SHAKE time ÷ AES time, the same", by_shake, cells(INTEL + ZEN, ["976-AES"], HELD), 2),
        ("load of a public key, µs", ours, cells(ALL, MID, ["import"]), 0),
        ("load of a private key, µs", ours, cells(ALL, MID, ["load"]), 0),
        ("without `VPDPWSSD`, % more cycles, AES", lambda c, op: 100 * (k(c, op, "ours-madd") / k(c, op, "ours") - 1),
         cells(INTEL + ZEN, ["976-AES"], HELD), 1),
    ])
    table("SHAKE time ÷ AES time at n = 976", ["encapsulation from the encoded key", "decapsulation"],
          lambda c, h: [by_shake(c, "976-AES " + ("import+encaps" if h[0] == "e" else "decaps"))], 2)
    table("976-AES decapsulation, % less time than `ours-options.so` without the interleaved Keccak", ["ours", "ours-inner"],
          lambda c, lib: [less(main(lib), main("ours-no-inner"))(c, "976-AES decaps")], 1)
    table("976-AES on Arm, % less time than `ours-options.so` without the interleaved Keccak",
          ["key generation", "encapsulation", "decapsulation"],
          lambda c, h: [less(ours, main("ours-no-inner"))(c, "976-AES " + {"k": "keygen", "e": "encaps", "d": "decaps"}[h[0]])], 1, CPUS[8:])
    block = lambda c: min(k(c, "sponge2_absorb") / 116, k(c, "keccak_f1600_x1_scalar/100") / 100, key=math.isnan)

    def rows_of_a(c):
        r = ROWS_OF_A.get(c, "shake_rows8")
        return k(c, r) if r[1] == "h" else k(c, r + "/100") / 100 / int(r[-1]) * 976

    share = {"rows of A in a 976-SHAKE decapsulation": lambda c: rows_of_a(c) / k(c, "976-SHAKE decaps", "ours"),
             "3 × 116 serial permutations against the same": lambda c: 348 * block(c) / k(c, "976-SHAKE decaps", "ours"),
             "115 permutations in the load of a private key": lambda c: 115 * block(c) / k(c, "976-AES load", "ours")}
    table("Routines timed alone against whole operations, % of the cycles", list(share), lambda c, h: [100 * share[h](c)])
    vnni, wino, vl, vaes, madd = (product(*v.split()) for v in ("vnni", "wino", "vl", "vaes", "vl kernels-madd"))
    ranges(out, "Variants of the product (as: A·S, sa: S′·A), % of the cycles", [
        ("`wino` less than `vnni`, Zen 4 and Zen 5", less(wino, vnni), products(ZEN), 1),
        ("`wino` more than `vnni`, Intel", more(wino, vnni), products(INTEL), 1),
        ("`vl` less than `vaes`, Intel", less(vl, vaes), products(INTEL), 1),
        ("`vl` less than `vaes`, Zen 4 and Zen 5", less(vl, vaes), products(ZEN), 1),
        ("`vl` without `VPDPWSSD` less than `vaes`, Intel", less(madd, vaes), products(INTEL), 1),
        ("part of the gain of `vl` on Intel that `VPDPWSSD` brings",
         lambda c, p: 100 * (madd(c, p) - vl(c, p)) / (vaes(c, p) - vl(c, p)), products(INTEL), 0),
    ])
    kept = lambda lib: lambda c, op: us(f"trim/{c}", "solo", lib, op)
    out.extend(["", "From `raw/trim/`; five numbers in a cell, for key generation / encapsulation and decapsulation from encoded keys / "
                "the same with loaded keys."])
    table("Time saved when glibc keeps freed memory, %", SETS,
          lambda c, s: [less(kept("ours-kept"), kept("ours"))(c, f"{s} {o}") for o in (*ENCODED, *HELD[1:])])


def single(out, table):
    slow = ["granite-rapids", "sapphire-rapids", "ice-lake", "zen3"]
    seven = [c for c in ALL if c not in slow]
    ratio = lambda run, lib, mode: over(run(lib, mode), run("ours", mode))
    spread = lambda x: [min(x), statistics.median(x), max(x)] if x else [math.nan]
    longer = lambda c, lib, what: [100 * (r["us"] / us(c, "solo", lib, op) - 1) for op in what for r in rows(c, "pause", lib, op)]
    three = lambda s: [f"{s} {o}" for o in BYTES]
    out.extend(["", "In the next five tables a cell has the least / median / greatest of the repeats. A percentage is over the least time of "
                "repeated calls. The clock of the second run's Zen 5 machine drifted, and calls after a pause record no clock."])
    table("A call after 10 ms of scalar code, % more than in repeated calls, the three operations together", SETS,
          lambda c, s: spread(longer(c, "ours", three(s))))
    table("The same in the second run", [f"{lib} {s}" for s in MID for lib in ("ours", "wolf", "oqs", "team")],
          lambda c, h: spread(longer(f"others/{c}", h.split()[0], three(h.split()[1]))))
    for run, folder in (("main", ""), ("second", "others/")):
        table(f"The same for each operation at n = 976, {run} run", [op for s in MID for op in three(s)],
              lambda c, op: spread(longer(folder + c, "ours", [op])))
    table("976-AES decapsulation after the pause by variant, µs", ["ours", "ours-512", "ours-vnni", "ours-vl", "ours-inner", "ours-no-inner"],
          lambda c, lib: spread([r["us"] for r in rows(c, "pause", lib, "976-AES decaps")]), cpus=CPUS[:4])

    def middle(folder, lib):
        """The median repeat after the pause; of several builds, the least such."""
        each = lambda c, op: (ROWS.get((folder + c, "pause", b, op)) for b in BUILDS.get(lib, [lib]))
        return lambda c, op: min(statistics.median(r["us"] for r in v) for v in each(c, op) if v)

    late = more(middle("", "ours"), main("ours"))
    ranges(out, "The median repeat after the pause", [
        ("% more than in repeated calls, n = 976, without " + ", ".join(NAME[c] for c in slow), late, cells(seven, MID, BYTES), 1),
        ("the same, all sizes", late, cells(seven, SETS, BYTES), 1),
        ("the same, Arm", late, cells(ALL[8:], SETS, BYTES), 1),
        *[(f"µs added, {name}, Ice Lake, AES", lambda c, op, lib=lib: middle("", lib)(c, op) - main(lib)(c, op), cells(["ice-lake"], AES, BYTES), 0)
          for lib, name in (("ours", "ours"), ("oqs", "liboqs 0.15"))],
        *[(f"liboqs 0.15 ÷ ours, {g}", over(middle("", "oqs"), middle("", "ours")), cells(ALL, sets, BYTES), 2) for g, sets in FAMILIES],
        *[(f"liboqs 0.15 ÷ ours, {g}, {NAME[c]}", over(middle("", "oqs"), middle("", "ours")), cells([c], dict(FAMILIES)[g], BYTES), 2)
          for c, g in zip(slow, ("SHAKE", "SHAKE", "AES", "AES"))],
        *[(f"wolfSSL ÷ ours, {s}", over(middle("others/", "wolf"), middle("others/", "ours")), cells(BESIDE, [s], BYTES), 2) for s in MID],
        *[(f"wolfSSL ÷ ours, 976-AES, {NAME[c]}", over(middle("others/", "wolf"), middle("others/", "ours")), cells([c], MID[:1], BYTES), 2)
          for c in slow[2:]],
    ])
    out.extend(["", "The next two tables take the least repeat of each cell."])
    table("liboqs 0.15 time ÷ this implementation's time, least / largest over operations and sizes",
          [f"{g}, {m}" for g in ("AES", "SHAKE") for m in ("repeated calls", "after the pause")],
          lambda c, h: span(ratio(main, "oqs", "solo" if "calls" in h else "pause"), cells([c], dict(FAMILIES)[h.split(",")[0]], BYTES)), 2)
    cold = lambda mode: more(main("ours", mode), main("ours"))
    ranges(out, "Single calls", [
        *[(f"liboqs 0.15 ÷ ours after the pause, {g}, {text}", ratio(main, "oqs", "pause"), cells(cpus, sets, BYTES), 2)
          for g, sets in FAMILIES for text, cpus in (("eleven processors", ALL), (", ".join(NAME[c] for c in slow), slow))],
        *[(f"{name} ÷ ours after the pause, {s}", ratio(second, lib, "pause"), cells(BESIDE, [s], BYTES), 2)
          for lib, name in (("wolf", "wolfSSL"), ("oqs", "liboqs 0.16"), ("team", "PQCrypto-LWEKE")) for s in MID],
        ("% more with a cold L2", cold("coldL2"), cells(ALL, SETS, BYTES), 1),
        ("% more with nothing cached", cold("cold"), cells(ALL, SETS, BYTES), 1),
        *[(f"the same, {s}", cold("cold"), cells(ALL, [s], BYTES), 1) for s in AES],
        ("µs lost by the 896 KB workload, without Cascade Lake and Graviton 2", lambda c, op: lost(c, "mixL", "ours", op),
         cells([c for c in ALL if c not in ("cascade-lake", "graviton2")], SETS, BYTES), 0),
    ])


def beside(out, table):
    ours, wolf, oqs, team = map(second, ("ours", "wolf", "oqs", "team"))
    x86, arm = [c for c in BESIDE if c in X86], [c for c in BESIDE if c not in X86]
    ranges(out, "Other libraries, time ÷ this implementation's time, repeated calls", [
        *[(f"wolfSSL, {g}, from encoded keys, {text}", over(wolf, ours), cells(cpus, sets, ENCODED), 2)
          for text, cpus in (("x86-64", x86), ("Arm", arm)) for g, sets in FAMILIES],
        *[(f"wolfSSL, {g}, three operations, decapsulation with a loaded key", over(wolf, ours), cells(BESIDE, sets, BYTES), 2) for g, sets in FAMILIES],
        *[(f"wolfSSL, {s}, decapsulation from the encoded key alone", over(wolf, ours), cells(BESIDE, [s], ["load+decaps"]), 2) for s in MID],
        *[(f"PQCrypto-LWEKE, {g}, {text}", over(team, ours), cells(BESIDE, sets, o), 2)
          for text, o in (("from encoded keys", ENCODED), ("three operations, our decapsulation with a loaded key", BYTES)) for g, sets in FAMILIES],
    ])
    best = lambda *builds: lambda c, op: min(second(f"wolf-{b}")(c, op) for b in builds)
    ranges(out, "The other libraries among themselves", [
        ("liboqs 0.16 time ÷ wolfSSL time, AES", over(oqs, wolf), cells(BESIDE, AES, BYTES), 2),
        ("PQCrypto-LWEKE time ÷ wolfSSL time, AES", over(team, wolf), cells(BESIDE, AES, BYTES), 2),
        ("wolfSSL with default options, % more than its fastest build", more(best("plain"), wolf), cells(BESIDE, SETS, BYTES), 1),
        ("wolfSSL, encapsulation with a loaded key, % less than from the encoded key",
         lambda c, s: 100 * (1 - wolf(c, f"{s} encaps") / wolf(c, f"{s} import+encaps")), [(c, s) for c in BESIDE for s in SETS], 1),
    ])
    cpus = [(c, NAME[c]) for c in BESIDE]
    each = {
        "liboqs 0.16 less than wolfSSL, SHAKE": (less(oqs, wolf), SHAKE, BYTES),
        "the same, key generation": (less(oqs, wolf), SHAKE, BYTES[:1]),
        "PQCrypto-LWEKE less than liboqs 0.16, 976-AES without key generation": (less(team, oqs), MID[:1], BYTES[1:]),
        "the same, SHAKE, three operations": (less(team, oqs), SHAKE, BYTES),
        "liboqs 0.16 ÷ ours above liboqs 0.15 ÷ ours": (more(over(oqs, ours), over(main("oqs"), main("ours"))), SETS, BYTES),
        "ours, second run above main run": (more(second("ours", drift=False), main("ours")), SETS, BYTES),
    }
    table("By processor, % of time, least / largest", list(each), lambda c, h: span(each[h][0], cells([c], *each[h][1:])), 1, cpus)
    table("wolfSSL without AVX-512, % less time than with it", MID,
          lambda c, s: [less(best("ymm", "ymm-bmi"), best("plain", "clang", "bmi"))(c, f"{s} {o}") for o in BYTES],
          cpus=[(c, NAME[c]) for c in x86 if c != "zen3"])
    solo = lambda c: [v for key, v in ROWS.items() if key[:2] == (f"others/{c}", "solo")]

    def above(c):
        f = "kest" if c == "zen5" else "us"
        s = sorted(100 * (statistics.median(r[f] for r in v) / min(r[f] for r in v) - 1) for v in solo(c))
        return [statistics.median(s), s[9 * len(s) // 10], s[-1]]

    table("Repeats in a cell of the second run, repeated calls", ["fewest / most"],
          lambda c, h: [min(map(len, solo(c))), max(map(len, solo(c)))], 0, cpus)
    noise = {"median repeat over fastest, %: median / nine cells in ten are within / largest": above,
             "clock, GHz: lowest / highest": lambda c: (lambda s: [min(s), max(s)])([r["GHz"][0] for v in solo(c) for r in v])}
    table("Noise of the second run, repeated calls", list(noise), lambda c, h: noise[h](c), 1, cpus)
    count = collections.Counter(len(v) for key, v in ROWS.items() if key[0] in NAME)
    out.extend(["", "Cells of the main run by number of repeats: " + ", ".join(f"{count[r]:,} with {r}" for r in sorted(count)) + "."])


def arithmetic(out):
    n, sizes, up = 976, (640, 976, 1344), lambda a, b: -(-a // b)
    squeezed, hashed = 2 * (16 * n + 64), 16 * n + 128 + 48 + 24
    values(out, "Sizes and counts at n = 976", [
        ("entries of A; AES blocks; registers of four blocks", "n²; n²/8; n²/32", (n * n, n * n // 8, n * n // 32), 0),
        ("multiply-adds of a product, millions", "8n²", 8 * n * n / 1e6, 1),
        ("bytes of SHAKE256 squeezed for S′, E′, E″; absorbed with the ciphertext; both", "2(16n + 64); 16n + 128 + 48 + 24",
         (squeezed, hashed, squeezed + hashed), 0),
        ("permutations for S′; for E′ and E″; for the hash of the ciphertext; of the public key", "rate 136",
         (up(16 * n, 136), up(squeezed, 136) - up(16 * n, 136), hashed // 136 + 1, (16 * n + 16) // 136 + 1), 0),
        ("entries of F and G; their bytes", "n + n/8; 16 bytes each", (n + n // 8, 16 * (n + n // 8)), 0),
        ("A stored whole at the three sizes, MB; a third of it at n = 976", "2n² bytes", [2 * m * m / 1e6 for m in sizes] + [2 * n * n / 3e6], 1),
        ("SHAKE128 permutations a row at the three sizes; for A at n = 976", "⌈2n/168⌉", [up(2 * m, 168) for m in sizes] + [n * up(2 * n, 168)], 0),
        ("bytes of a private key; of its seed form", "24 + 16 + 16n + 16n + 24; 24 + 48 + 16 + 24", (64 + 32 * n, 112), 0),
        ("one level of Strassen's method: multiply-adds saved; additions on A (Winograd's form; Strassen's), in n²",
         "8 · 1/8; 4 or 5 sums of quarters", (1, 1, 1.25), 2),
    ])
    four = lambda c, r: k(c, r) * 32000 / n / n
    values(out, "Port bounds of the product, cycles for four blocks", [
        ("Intel: ten rounds fused; in two loops", "10 AES on one port; 10 + 8/2", (10, 14), 2),
        ("Intel: two rounds shared, A·S; S′·A; S′·A on 992 columns", "17/2; 18/2; 18/2 · 992/976", (8.5, 9, 9 * 992 / n), 2),
        ("Intel: with Winograd's product", "45/2 for eight blocks", 45 / 4, 2),
        ("Zen 5: ten rounds; shared; Winograd; Winograd with ten rounds", "18/2; 16/2; 25/4; 29/4", (9, 8, 6.25, 7.25), 2),
        ("Zen 4: the same", "twice Zen 5", (18, 16, 12.5, 14.5), 2),
        ("Graviton 4: ten rounds; shared", "19 and 17 operations a block, 4 ports", (19, 17), 2),
        ("% saved by shared rounds: Intel A·S; Intel S′·A; Zen; Zen with Winograd; Graviton 4", "",
         [100 * (1 - a / b) for a, b in ((8.5, 10), (9, 10), (16, 18), (25, 29), (17, 19))], 1),
        ("measured on Graviton 4, A·S / S′·A", "`as_mla`, `sa_mla`", [four("graviton4", f"{p}_mla/0") for p in ("as", "sa")], 2),
    ])
    gap = lambda c, r, bound: 100 * (four(c, r) / bound - 1)
    a_round = lambda c: k(c, "shake_rows8") * 8000 / n / 12 / 24
    alone = lambda m: k("zen4", m, "ports") / 56
    values(out, "Measured loops, % above their port bounds", [
        ("product, Granite Rapids, A·S / S′·A", "`vnni`", [gap("granite-rapids", "aes_as_vnni/0", 8.5), gap("granite-rapids", "aes_sa_vnni/0", 9 * 992 / n)], 1),
        *[(f"product, {NAME[c]}", "`wino`", [gap(c, f"aes_{p}_wino/0", bound) for p in ("as", "sa")], 1) for c, bound in (("zen4", 12.5), ("zen5", 6.25))],
        ("product, Graviton 4", "`mla`", [gap("graviton4", f"{p}_mla/0", 17) for p in ("as", "sa")], 1),
        ("SHAKE rows, Granite Rapids / Zen 4 / Zen 5", "`shake_rows8`, output included",
         [100 * (a_round(c) / bound - 1) for c, bound in (("granite-rapids", 47.5), ("zen4", 47.5), ("zen5", 23.75))], 1),
        ("Zen 4, cycles a round at the rates that `ports.so` shows; % above that", "29 ternlog+rol, 6 ternlog, 31 xor",
         (lambda x: (x, 100 * (a_round("zen4") / x - 1)))(29 * alone("ternlog+rol") + 6 * alone("ternlog") + 31 * alone("xor")), 1),
    ])
    whole = lambda lib, op: us("zen5", "solo", lib, f"976-AES {op}")
    part = lambda r: us("zen5", "solo", "kernels", r)
    squeeze, absorb, both, plain, wino, full = map(part, ("sponge2_squeeze", "sponge2_absorb", "sponge2_both", "aes_sa_vnni/0", "aes_sa_wino/0", "aes_sa_wino/116"))
    bound, dec = lambda cycles: cycles * n * n / 32 / 4500, whole("ours", "decaps")
    rest, chains = dec - both - full, 2 * squeeze + absorb
    enc = k("zen5", "976-AES import+encaps", "ours")
    values(out, "A 976-AES decapsulation on Zen 5, µs", [
        ("port bound of the product with ten rounds, thousands of cycles", "9 · n²/32", 9 * n * n / 32e3, 0),
        ("port bounds at 4.5 GHz: ten rounds; shared; Winograd", "9; 8; 6.25 cycles", (bound(9), bound(8), bound(6.25)), 1),
        ("products timed: `vnni`; `wino`; `aesni`", "S′·A", (plain, wino, part("aes_sa_aesni/0")), 1),
        ("a chain of 116 blocks: squeezed; absorbed; both at once; three in series", "`sponge2`", (squeeze, absorb, both, chains), 1),
        ("what the interleaved Keccak adds to the product", "`aes_sa_wino`, 116 blocks less none", full - wino, 2),
        ("the rest", "decapsulation less `sponge2_both` and the product", rest, 1),
        ("steps in series: ten rounds at the bound; shared rounds; Winograd", "product + three chains + the rest",
         [x + chains + rest for x in (bound(9), plain, wino)], 1),
        ("timed whole: without interleaving; with", "`ours-no-inner`; `ours`", (whole("ours-no-inner", "decaps"), dec), 1),
        ("steps in series with ten rounds ÷ timed whole", "", (bound(9) + chains + rest) / dec, 2),
        ("encapsulation: key loaded; from the encoded key; the difference", "`ours`",
         (whole("ours", "encaps"), whole("ours", "import+encaps"), whole("ours", "import+encaps") - whole("ours", "encaps")), 1),
        ("976-SHAKE: rows of A; decapsulation", "`shake_rows8`; `ours`", (part("shake_rows8"), us("zen5", "solo", "ours", "976-SHAKE decaps")), 1),
        ("thousands of cycles: that encapsulation from the encoded key; P-384 key generation and ECDH in AWS-LC; in note 000002's code",
         "[note 000002](../../000002-fast-p521-p384/bench/results/zen-5/README.md#p-384-back-to-back), ecdhe", (enc, 556, 105.8), 0),
        ("AWS-LC in µs: at 4.5 GHz; at the clock of that encapsulation; note 000002's code at that clock", "",
         (556 / 4.5, *(x / enc * whole("ours", "import+encaps") for x in (556, 105.8))), 1),
    ])
    op = lambda c, o, s="976-AES": k(c, f"{s} {o}", "ours")
    faster = {"granite-rapids": 565, "sapphire-rapids": 563}
    chain = {c: 115 * (k(c, "sponge2_absorb") / 116 - x / 1000) for c, x in faster.items()}
    share = lambda times, *what: [100 * times * chain[c] / op(c, *what) for c in chain]
    third = (k("zen5", "aes_sa_wino/0") - k("zen5", "rows_sa_vnni")) / 3
    dot = k("graviton4", "rows_as_mla") - k("graviton4", "rows_as_dot")
    scalar = lambda c: k(c, "keccak_f1600_x1_scalar/100") * 10
    values(out, "Estimates and differences", [
        ("Zen 5, a third of A buffered: thousands of cycles saved; % of a 976-AES decapsulation", "(`aes_sa_wino` − `rows_sa_vnni`)/3",
         (third, 100 * third / op("zen5", "decaps")), 1),
        ("a chain at note 000003's 565 and 563 cycles a block, Granite Rapids / Sapphire Rapids: thousands of cycles saved",
         "115 · (`sponge2_absorb` − [that](../../000003-fast-mlkem-mldsa/writeup/keccak.md#cost-of-a-call))", list(chain.values()), 1),
        ("that in % of 976-AES key generation", "", share(1, "keygen"), 1),
        ("of encapsulation", "", share(1, "encaps"), 1),
        ("of 976-SHAKE key generation", "", share(1, "keygen", "976-SHAKE"), 1),
        ("of the load of a public key", "", share(1, "import"), 1),
        ("two chains in % of an encapsulation from the encoded key", "", share(2, "import+encaps"), 1),
        ("a ninth state beside eight, % of the time for A", "1/9", 100 / 9, 1),
        ("Graviton 4, A·S with stored rows: thousands of cycles saved by `dot`; % of 976-SHAKE key generation", "`rows_as_mla` − `rows_as_dot`",
         (dot, 100 * dot / op("graviton4", "keygen", "976-SHAKE")), 1),
        ("Zen 3, cycles for two states: two scalar calls; `keccak_f1600_x2_avx2`", "", (2 * scalar("zen3"), k("zen3", "keccak_f1600_x2_avx2/100") * 10), 0),
        ("% above the port bound: `sponge2_both` on Granite Rapids; `squeeze3` and the scalar permutation on Graviton 4", "640; 31 · 24; 101 · 24 at the measured rate",
         [100 * (x / y - 1) for x, y in ((k("granite-rapids", "sponge2_both") * 1000 / 116, 640), (k("graviton4", "squeeze3/100") * 10 / 12, 31 * 24),
                                         (scalar("graviton4"), 101 * 24 * design.scalar_rate("graviton4")))], 1),
        ("rotations saved, % of the operations in a scalar round on Arm", "3/104", 300 / 104, 1),
        ("1344-AES, µs that the load adds to an encapsulation beyond its own time, least / largest: x86-64; Arm", "",
         [x for cpus in (X86, ALL[8:]) for x in span(lambda c, s: us(c, "solo", "ours", f"{s} import+encaps") - us(c, "solo", "ours", f"{s} encaps")
                                                     - us(c, "solo", "ours", f"{s} import"), [(c, "1344-AES") for c in cpus])], 0),
    ])


def write(out, table):
    out.extend(["", "## Summaries", "", "Ranges over the tables above and over `raw/`. The second run is the one in `raw/others/`."])
    repeated(out, table)
    beside(out, table)
    single(out, table)
    out.extend(["", "## Arithmetic"])
    arithmetic(out)
