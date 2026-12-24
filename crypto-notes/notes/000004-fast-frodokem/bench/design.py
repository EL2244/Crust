"""Sections on the design of the routines: counts read from the assembly, Arm ports, pages and clocks."""
import collections
import math
import re
import statistics

from data import CPUS, RAW, ROWS, ghz, kcycles, us

SRC = RAW.parent.parent / "code" / "src"
ARM = [("ports/graviton4", "Graviton 4"), ("ports/graviton3", "Graviton 3"), ("ports/graviton2", "Graviton 2"),
       ("ports/other-arm", "Neoverse N3")]
SIZES = (640, 976, 1344)


def lines(arch, routine):
    path, = SRC.glob(f"*/asm/{arch}/{routine}.s")
    return [line.strip() for line in path.read_text().splitlines()]


def block(arch, routine, start, end=r"// part |// }|\.L.*:$"):
    """The instructions after the first line that ends in start, up to a line that matches end."""
    text = lines(arch, routine)
    text = text[next(i for i, line in enumerate(text) if line.endswith(start)) + 1:]
    text = text[:next(i for i, line in enumerate(text) if re.match(end, line))]
    return [line for line in text if line and line[0] not in "./"]


def names(code):
    return collections.Counter(line.split()[0] for line in code)


def x86(routine, part):
    return block("x86_64", routine, f"part {part}")


def arm(routine, label):
    return block("aarch64", routine, f"_{label}:")


def vector(code):
    """Arm instructions on vector registers, without loads and stores; AESE with its AESMC is one."""
    return [line for line in code if re.match(r"(?!aesmc|dup)\w+ v", line)]


def listing(out, title, rows):
    out.extend(["", f"### {title}", "", "| Code | Covers | Instructions | Registers, vector / general | By name |", "|---|---|---|---|---|"])
    for name, covers, code in rows:
        text = " ".join(code)
        wide = set(re.findall(r"%[xyz]mm(\d+)|\b[vqd](\d+)\b", text))
        general = set(re.findall(r"%(r(?!sp)\w+)|\b[xw](\d+)\b", text))
        each = ", ".join(f"{n} {m}" for m, n in sorted(names(code).items(), key=lambda p: (-p[1], p[0])))
        out.append(f"| `{name}` | {covers} | {len(code)} | {len(wide)} / {len(general)} | {each} |")


def room(routine, n):
    """Blocks of 24 rounds that fit in a product: a round for every five steps but the last of a pass."""
    text = "\n".join(lines("x86_64", routine))
    log, advance = int(re.search(r"shr \$(\d), %rbp", text)[1]), int(re.search(r"part aes_advance(\d+)", text)[1])
    passes = -(-2 * n * (8 if "shl $3, %r11\nmov $" in text else 1) // advance)
    return passes * ((2 * n - 1 >> log) // 5) // 24


def counts(out):
    steps = {"as_vnni": "8 × 8", "sa_vnni": "2 × 32", "as_wino": "8 × 8", "sa_wino": "4 × 16", "as_vl": "4 × 8", "sa_vl": "4 × 16"}
    ride = [line for p in ("theta", *(f"{s}{y}" for y in range(5) for s in ("rho", "chi"))) for line in x86("aes_sa_wino", f"ride_{p}")]
    out.extend(["", "## Instruction counts", "", "Read from the assembly in `../../code/src`."])
    listing(out, "x86-64 loops", [
        *((f"aes_{r}", f"a step, {size} entries", x86(f"aes_{r}", f"{r}_step")) for r, size in steps.items()),
        ("aes_*_vaes", "a step, 4 × 16 entries, AES only", x86("aes_sa_vaes", "vaes_step")),
        ("aes_*_aesni", "a step, 4 × 8 entries, AES only", x86("aes_sa_aesni", "aesni_step")),
        ("aes_*", "a round of the interleaved Keccak", ride),
        ("sponge2", "a round", block("x86_64", "sponge2", "_round:", r"add \$32")),
        ("shake_rows8", "a round", x86("shake_rows8", "rows8_even")),
        ("shake_rows4_avx2", "a round", x86("shake_rows4_avx2", "rows4a_even")),
        ("keccak_f1600_x1_avx512", "a round", block("x86_64", "sha3_keccak_f1600_x1_avx512", "_round:", "addq")),
        ("keccak_f1600_x1_scalar", "a round", x86("sha3_keccak_f1600_x1_scalar", "scalar_even")),
        ("keccak_f1600_x2_avx2", "a round", x86("sha3_keccak_f1600_x2_avx2", "x2_even")),
        ("sample", "16 words", block("x86_64", "sample", "_word:", "jne")),
    ])
    listing(out, "aarch64 loops", [
        *((r, "8 blocks", arm(r, "group")) for r in ("sa_mla", "as_mla")),
        ("sa_dot", "4 blocks, high bytes", arm("sa_dot", "group")), ("sa_dot", "8 blocks, low bytes", arm("sa_dot", "low")),
        ("as_dot", "4 blocks", arm("as_dot", "group")),
        *((r, f"{b} blocks and a Keccak round", arm(r, "round")) for r, b in (("sa_mla", 8), ("as_mla", 8), ("sa_dot", 12), ("as_dot", 12))),
        *((r, "a round", arm(r, "round1")) for r in ("squeeze2", "squeeze3")),
        ("squeeze4", "a vector round and two scalar rounds", arm("squeeze4", "round1")),
        *((r[5:], "a round", arm(r, "round1")) for r in ("sha3_keccak_f1600_x1_scalar", "sha3_keccak_f1600_x1_sha3")),
        ("sample", "16 words", arm("sample", "loop")),
    ])
    out.extend(["", "### Other counts", "", "| | value |", "|---|---|"])
    files = lambda arch, folder: sorted(p.stem for p in SRC.glob(f"{folder}/asm/{arch}/*.s"))
    reads = lambda code: sum(bool(re.match(r"vpbroadcastq \d+\(%rsp\)", line)) for line in code)
    aes = [r for r in files("x86_64", "frodo") if r.startswith("aes")]
    between = lambda r, a, b: reads(block("x86_64", r, a, b))
    per = {(len({line.split()[-1] for line in lines("x86_64", r) if re.match(r"mov %\w+, \d+\(%rsp\)", line)}),
            between(r, "_outer:", "jne .*_outer") - between(r, "part ride_end", r"\.L.*_on:"),
            between(r, "part ride_end", r"\.L.*_on:"), between(r, "_ride:", "// part ride_end") + between(r, "_step:", "jne .*_step"),
            reads(lines("x86_64", r))) for r in aes}
    scalar = "sha3_keccak_f1600_x1_scalar"
    offset = lambda x: 64 - int(re.findall(rf"ror {x}, {x}, #(\d+)", "\n".join(lines("aarch64", scalar)))[-1])
    up = lambda a, b: -(-a // b)
    rate, packed, salt = {640: 168, 976: 136, 1344: 136}, {640: 15, 976: 16, 1344: 16}, {640: 32, 976: 48, 1344: 64}
    after = lambda n, lead: up(32 * n + 128, rate[n]) - max(up(16 * n, rate[n]), lead)
    for text, value in (
        ("routines for FrodoKEM / Keccak permutations, x86-64", [len(files("x86_64", f)) for f in ("frodo", "keccak")]),
        ("the same, aarch64", [len(files("aarch64", f)) for f in ("frodo", "keccak")]),
        (f"each of the {len(aes)} `aes_*` routines: words in the frame / read back in a pass / in a Keccak block / in a step / places that read", *per),
        ("x86-64 scalar permutation: read back in two rounds / places that read",
         [between(scalar, "_round:", "jne"), reads(lines("x86_64", scalar))]),
        ("x86-64 routines that read no word back", [sum(not reads(lines("x86_64", r)) for f in ("frodo", "keccak") for r in files("x86_64", f))]),
        ("rotation offsets of x2 / x7 in the aarch64 scalar round", [offset("x2"), offset("x7")]),
        ("blocks of noise after S′ at the three sizes, encapsulation", [after(n, 0) for n in SIZES]),
        ("the same in decapsulation on x86-64 (standard sets), where no fewer blocks are squeezed first than the ciphertext has",
         [after(n, (packed[n] * (n + 8) + salt[n]) // rate[n]) for n in SIZES]),
        *((f"blocks that fit in `{r}`", [room(r, n) for n in SIZES]) for r in aes),
    ):
        out.append(f"| {text} | " + " / ".join(map(str, value)) + " |")


def rate(cpu, mix):
    return kcycles(f"ports/{cpu}", "solo", "ports", mix) / 56


def scalar_rate(cpu):
    """Cycles for a scalar EOR with a rotated operand. The counter of the loop is a 29th operation on those ports."""
    return rate(cpu, "eor-ror") * 28 / 29


def ports(out, table):
    out.extend(["", "## aarch64 ports", "", "From `../raw/ports/`, a separate run on other machines with the same cores."])
    mixes = list(dict.fromkeys(key[3] for key in ROWS if key[0] == ARM[0][0] and key[2] == "ports"))
    for title, part in (("alone", [m for m in mixes if "+" not in m]), ("mixed", [m for m in mixes if "+" in m])):
        table(f"Instructions {title}, cycles for one of each", part, lambda c, m: [rate(c[6:], m)], 2, ARM)
    k = lambda c, r: kcycles(c, "solo", "kernels", r)

    def bound(c, code, shares):
        """The most of: all vector operations at the rate of EOR, and each kind in shares at its own."""
        return max(len(vector(code)) * rate(c[6:], "eor"), *(sum(names(code)[m] for m in ms) * rate(c[6:], ms[0][:3]) for ms in shares))

    tile = {"sa_mla": arm("sa_mla", "group"), "as_mla": arm("as_mla", "group"),
            "sa_dot": 2 * arm("sa_dot", "group") + arm("sa_dot", "low"), "as_dot": 2 * arm("as_dot", "group")}
    table("Products, cycles a block: this run / main run / bound at these rates", list(tile),
          lambda c, r: [k(c, r + "/0") * 8000 / 976 ** 2, k(c[6:], r + "/0") * 8000 / 976 ** 2, bound(c, tile[r], [["aese"], ["mla"]]) / 8], 2, ARM)
    sha3 = [["xar", "bcax", "eor3", "rax1"], ["shl", "sri"]]
    table("Rows from SHAKE128, cycles a vector round: this run / main run / bound at these rates", ["squeeze2", "squeeze3", "squeeze4"],
          lambda c, r: [k(c, r + "/100") / 28.8, k(c[6:], r + "/100") / 28.8, bound(c, arm(r, "round1"), sha3[r[-1] == "4":])], 1, ARM)
    table("Scalar permutation, cycles: this run / main run / 24 × 101 at the rate of scalar `EOR`; s2n-bignum: main run / 24 × 104",
          ["keccak_f1600_x1_scalar", "keccak_f1600"],
          lambda c, r: [k(c, r + "/100") * 10, k(c[6:], r + "/100") * 10, 2424 * scalar_rate(c[6:])] if "x1" in r
          else [kcycles(c[6:], "solo", "s2n", r + "/100") * 10, 2496 * scalar_rate(c[6:])], 0, ARM)
    table("Cycles that a permutation inside a tile adds, this run", ["sa_mla/2", "as_mla/2", "sa_dot/2", "as_dot/1"],
          lambda c, r: [(k(c, r) - k(c, r[:-1] + "0")) * 1000 / 244], 0, ARM)


def pages(out):
    copies, single, file, places = collections.defaultdict(list), collections.defaultdict(list), {}, collections.defaultdict(list)
    for f in (line.split() for line in (RAW / "pages" / "zen5.txt").read_text().splitlines()):
        if f[0] == "routine":
            places[f[1]].append((f[2], int(f[3], 16), int(f[3], 16) + int(f[4], 16)))
        elif f[0] in ("copy", "page"):
            (copies if f[0] == "copy" else single)[f[1], f[2][9:]].append((f[4], float(f[5]), float(f[6])))
    out.extend(["", "### Decapsulation on Zen 5 from 200 copies of the code in other pages, thousands of cycles", "",
                "From `raw/pages/` ([pages.c](pages.c)). A copy is slow if both of its times are over 1% above the median. The last column has the pages",
                "of which each, taken from the fastest copy, removes at least half of what the slowest takes more.", "",
                "| Library | Set | Main run | Median | Slow copies | Slowest | Its two times differ, % | Pages |", "|---|---|---|---|---|---|---|---|"])
    median = {}
    for (lib, s), rows in copies.items():
        both = sorted((min(a, b), max(a, b)) for _, a, b in rows)
        mid = median[lib, s] = statistics.median(a for a, _ in both)
        slow, top = sum(a > 1.01 * mid for a, _ in both), both[-1]
        cure = [int(at, 16) for at, _, t in single[lib, s] if slow and t < (mid + top[0]) / 2]
        held = [r for r, a, b in places["ours" if lib == "ours" else "ours-options"] if cure and all(a < p + 4096 and p < b for p in cure)]
        out.append(f"| {lib} | {s} | {kcycles('zen5', 'solo', lib, s + ' decaps'):.0f} | {mid:.0f} | {slow} | {top[0]:.0f} | "
                   f"{100 * (top[1] / top[0] - 1):.1f} | " + (f"{len(cure)}" + "".join(f", of `{r}`" for r in held) if slow else "") + " |")
    saved = " / ".join(f"{100 * (1 - median['ours-inner', f'{n}-AES'] / median['ours-no-inner', f'{n}-AES']):.0f}" for n in SIZES)
    out.extend(["", f"Between the medians the interleaved Keccak saves {saved}% at the three sizes."])


def clocks(out, table):
    table("Clock at 976-AES, GHz, key generation / encapsulation / decapsulation", ["ours", "ours-512", "ours-vnni"],
          lambda c, lib: [ghz(c, "solo", lib, f"976-AES {o}")[0] for o in ("keygen", "encaps", "decaps")], 1, CPUS[:5])
    table("Scalar code after one 976-AES decapsulation, GHz before and in eight slices of 0.5 ms", ["ours-inner", "ours-no-inner"],
          lambda c, lib: ghz(c, "after1", lib, "976-AES decaps"), 2, CPUS[:4])
    table("116 blocks through `sponge2`, µs", ["sponge2_both", "sponge2_absorb", "sponge2_squeeze"],
          lambda c, r: [us(c, "solo", "kernels", r)], 1)


def sibling(out, table):
    loads, cpus = ["idle", "chain", "wide", "sort", "same"], [(f"sibling/{c}", n) for c, n in CPUS]
    mid = lambda c, load, v, s, key: statistics.median([r[key] for r in ROWS.get((c, load, f"ours-{v}", f"{s} decaps"), [])] or [math.nan])
    both = lambda s, key: lambda c, load: [mid(c, load, v, s, key) for v in ("inner", "no-inner")]
    saved = lambda s: lambda c, load: (lambda a, b: [100 * (1 - a / b)])(*both(s, "us")(c, load))
    out.extend(["", "## A busy sibling thread", "",
                "From `raw/sibling/` ([sibling.c](sibling.c)): decapsulation beside each load on the other thread of the core, medians of the repeats.",
                "The SHAKE sets do not interleave, so their pairs of numbers show the noise."])
    for s in ("976-AES", "976-SHAKE"):
        table(f"{s} beside a load, µs with / without interleaving", loads, both(s, "us"), cpus=cpus)
        table(f"{s} beside a load, % less time with interleaving", loads, saved(s), 1, cpus)
        table(f"{s} beside a load ÷ beside an idle thread, with / without interleaving", loads[1:],
              lambda c, load: [a / b for a, b in zip(both(s, "us")(c, load), both(s, "us")(c, "idle"))], 2, cpus)
        table(f"Speed of the load beside {s}, % of its speed alone, with / without interleaving", loads[1:], both(s, "speed"), cpus=cpus)
    table("Decapsulations by both threads of a core, % more in the same time than by one thread, with / without interleaving",
          ["976-AES", "976-SHAKE"], lambda c, s: [100 * (2 * a / b - 1) for a, b in zip(both(s, "us")(c, "idle"), both(s, "us")(c, "same"))], cpus=cpus)
    spread = lambda v: 100 * (max(r["us"] for r in v) / min(r["us"] for r in v) - 1)
    table("976-AES beside a load, slowest repeat over fastest, %, with / without interleaving / fewer repeats of the two", loads,
          lambda c, load: (lambda a, b: [spread(a), spread(b), min(len(a), len(b))] if a and b else [math.nan])(
              *(ROWS.get((c, load, f"ours-{v}", "976-AES decaps"), []) for v in ("inner", "no-inner"))), (1, 1, 0), cpus)
