#!/usr/bin/env python3
"""Write the aarch64 routines of FrodoKEM, in `aarch64/*.s`, and the Keccak permutations of one state.

Matrices are arrays of 16-bit words, and all arithmetic is modulo 2^16. S has 8 rows of n small
entries, at most 12 from zero, and is secret. It is S' of the FrodoKEM specification, or the
transpose of its S. A has n rows of n entries and is public.

The table. `prep` lays S out for the products, beside terms of AES. Block (i, j) of A is AES-128 of a
block whose first column is i and j and whose others are zero. With E the state after two rounds,
before the third key, E(i, j) = E(i, 0) ^ E(0, j) ^ E(0, 0). The table holds E(index) ^ E(0, 0) for
each row or each column, a tile computes E of its own index once, and AESE, which begins with an
exclusive or, joins the two: a block takes rounds 3 to 10 only.

The products. With MLA a word of one operand multiplies eight words of the other. With SDOT an entry
of S is one signed byte, an entry of A is split in two, and the sums over the low and the high bytes
are joined at the end. A low byte has to be read as signed too. The tiles flip its top bit in the
last round key, which takes 128 from it, and add back 128 times the sum of the row of S, which the
table holds. The products on stored rows add 128 to an entry before they take its high byte.

The tiles compute the AES of one group of blocks while they multiply the group before, so they read
up to 256 bytes past the last group, which the table has. While they run on the vector registers, the
interleaved Keccak permutes states in the general registers, one round beside each pass of the loop.
The squeeze routines run that round beside two states in vector registers, but for `squeeze2`, which
is for cores whose vector ports all have the SHA-3 instructions.

The round in general registers. EOR and BIC rotate their second operand at no cost, so rotations are
put off, after Becker and Kannwischer (ePrint 2022/1243): a register holds its word up to a rotation
that it is owed, its rotation offset, and a result is owed what its first operand is. The round
constant is owed nothing, and every rotation owed descends from it, so each round leaves the lanes
owed what the last one did and has no rotation of its own: 76 EOR and 25 BIC. It fits in 30
registers, since one column can take its term of theta before the last column parity begins.

The order. `SCHEDULE` reorders the inner blocks, and the script refuses an order that swaps two
instructions of which one writes what the other reads or writes. A name with % is a word that gets
its general register once the order is known.

Only public counts and addresses steer the code. The script writes in the crate's folders, or in the
directory that it is given.
"""

import dataclasses
import itertools
import pathlib
import re
import sys
import textwrap
from collections.abc import Callable, Iterable, Sequence

HERE = pathlib.Path(__file__).resolve().parent
SCHEDULE = HERE / "schedule_aarch64.txt"
SHA3_ROUNDS = HERE / "sha3_rounds_aarch64.txt"

Code = list[str]


def read_schedule() -> dict[tuple[str, str], list[int]]:
    """The numbers of `SCHEDULE`, by routine and by name."""
    found: dict[tuple[str, str], list[int]] = {}
    numbers: list[int] = []
    for line in SCHEDULE.read_text("ascii").splitlines():
        if line.startswith(" "):
            numbers.extend(map(int, line.split()))
        elif line and not line.startswith("#"):
            kernel, name = line.split()
            numbers = found[kernel, name] = []
    return found


def chain(parts: Iterable[Code]) -> Code:
    return list(itertools.chain.from_iterable(parts))


# A register, "flags", or the bytes from an offset to another of a base register.
Place = str | tuple[str, int, int]


def touched(line: str) -> tuple[list[Place], list[Place]]:
    """What the instruction writes and what it reads."""
    name, _, operands = line.partition(" ")
    head, _, address = operands.partition(", [")
    registers: list[Place] = [
        word or ("x" if file in "xw" else "v") + number
        for file, number, word in re.findall(r"\b([xwvqd])(\d+)|(%\w+)", head)
    ]
    if address:
        found = re.match(r"(%?\w+)(?:, #(\d+))?\]", address)
        assert found, line
        base, start = found[1], int(found[2] or 0)
        end = start + len(registers) * (16 if head[0] == "q" else 8)
        moved = [base] if "], #" in address else []
        # The copies of the pointer into a table hold one address.
        part = (re.sub(r"^%table\d+", "%table", base), start, end)
        if name.startswith("ld"):
            return [*registers, *moved], [base, part]
        return [part, *moved], [*registers, base]
    if name == "cmp":
        return ["flags"], registers
    if name in ("mla", "sdot", "sri", "ins", "aese"):
        return registers[:1], registers
    return registers[:1] + (["flags"] if name == "subs" else []), registers[1:]


def overlap(a: Place, b: Place) -> bool:
    """Whether two places may be one. The frame is apart from the arrays."""
    if isinstance(a, str) or isinstance(b, str):
        return a == b
    if a[0] == b[0]:
        return a[1] < b[2] and b[1] < a[2]
    return "sp" not in (a[0], b[0])


def depend(first: Code, second: Code) -> bool:
    """Whether two pieces of code have to keep their order."""
    for (w1, r1), (w2, r2) in itertools.product(
        map(touched, first), map(touched, second)
    ):
        pairs = itertools.chain(
            itertools.product(w1, w2 + r2), itertools.product(r1, w2)
        )
        if any(overlap(a, b) for a, b in pairs):
            return True
    return False


def units(block: Code) -> list[Code]:
    """The instructions, with each AESMC kept after its AESE, which the cores fuse with it."""
    found: list[Code] = []
    for line in block:
        if line.startswith("aesmc"):
            found[-1].append(line)
        else:
            found.append([line])
    return found


def reordered(block: Code, order: list[int]) -> Code:
    """The units of `block` in the order given."""
    parts = units(block)
    if sorted(order) != list(range(len(parts))):
        raise ValueError("not an order of the block")
    for a, b in itertools.combinations(order, 2):
        if a > b and depend(parts[a], parts[b]):
            raise ValueError(f"{parts[a]} cannot come before {parts[b]}")
    return chain(parts[i] for i in order)


def vec(name: str, shape: str, d: int, a: int, b: int) -> str:
    return f"{name} v{d}.{shape}, v{a}.{shape}, v{b}.{shape}"


def eor(d: int, a: int, b: int) -> str:
    return vec("eor", "16b", d, a, b)


def zero(registers: Iterable[int]) -> Code:
    return [f"movi v{r}.2d, #0" for r in registers]


def transpose(shape: str, a: int, b: int, spare: int) -> Code:
    """The even elements of `a` and `b` go to `spare`, and the odd ones to `b`."""
    return [vec("trn1", shape, spare, a, b), vec("trn2", shape, b, a, b)]


def aes_round(blocks: Iterable[int], key: int, *, last: bool = False) -> Code:
    code = []
    for b in blocks:
        code.append(f"aese v{b}.16b, v{key}.16b")
        if not last:
            code.append(f"aesmc v{b}.16b, v{b}.16b")
    return code


def aes_input(block: int, index: int) -> Code:
    """The block whose low 64 bits are a general register and whose others are zero."""
    return [*zero([block]), f"ins v{block}.d[0], x{index}"]


def words_of_128(register: int) -> Code:
    return ["mov x9, #128", f"dup v{register}.8h, w9"]


def frame(size: int, saved: int, *, general: bool = True) -> tuple[Code, Code]:
    """The entry and the exit of a routine that saves the caller's registers at `saved`."""
    pairs = [f"d{r}, d{r + 1}, [sp, #{saved + 8 * (r - 8)}]" for r in range(8, 16, 2)]
    if general:
        at = saved + 64
        pairs += [
            f"x{r}, x{r + 1}, [sp, #{at + 8 * (r - 19)}]" for r in range(19, 31, 2)
        ]
    enter = [f"sub sp, sp, #{size}", *(f"stp {p}" for p in pairs)]
    return enter, [*(f"ldp {p}" for p in pairs), f"add sp, sp, #{size}", "ret"]


# The rotation of lane (x, y), at x + 5 y.
RHO = (
    *(0, 1, 62, 28, 27),
    *(36, 44, 6, 55, 20),
    *(3, 10, 43, 25, 39),
    *(41, 45, 15, 21, 8),
    *(18, 2, 61, 56, 14),
)
# The register of each lane, and those left. x18 is the platform's.
LANE = (*range(1, 18), *range(19, 27))
SPARE = (0, 27, 28, 29, 30)


def source(x: int, y: int) -> int:
    """The lane that pi takes to (x, y)."""
    return (x + 3 * y) % 5 + 5 * x


def owed() -> tuple[list[int], list[int]]:
    """The rotation to the right that each lane is owed between rounds, and the lane of each column
    that the column parity takes it from: lane 0, and those that come from column 1, whose term of
    theta is owed what the parity of column 0 is."""
    first = [0, *(x + 5 * (2 * (1 - x) % 5) for x in range(1, 5))]
    sums = [-RHO[source(i % 5, i // 5)] for i in first]
    made = (source(i % 5, i // 5) for i in range(1, 25))
    return [0, *((sums[(i - 1) % 5] - RHO[i]) % 64 for i in made)], first


OWED, FIRST = owed()


def scalar_round(tag: str, constant: Code) -> Code:
    """A round, with `constant` to load the round constant into %k. The names end in `tag`."""
    code = list(constant)
    owes = {f"x{r}": bits for r, bits in zip(LANE, OWED, strict=True)} | {"%k": 0}

    def put(name: str, d: str, a: str, b: str, left: int = 0, then: int = 0) -> int:
        """d from a and from b rotated left, the whole to be rotated left by `then`."""
        bits = (owes[b] - left - owes[a]) % 64
        code.append(f"{name} {d}, {a}, {b}, ror #{bits}")
        return (owes[a] - then) % 64

    for x in range(5):
        total = f"x{LANE[x]}"
        for y in range(1, 5):
            pair = [total, f"x{LANE[x + 5 * y]}"]
            total = f"%c{x}{y - 1}"
            owes[total] = put("eor", total, *pair[:: -1 if x + 5 * y == FIRST[x] else 1])
    for x in range(5):
        owes[f"%d{x}"] = put("eor", f"%d{x}", f"%c{(x - 1) % 5}3", f"%c{(x + 1) % 5}3", 1)
    for x, y in itertools.product(range(5), repeat=2):
        i = source(x, y)
        owes[f"%b{x}{y}"] = put("eor", f"%b{x}{y}", f"%d{i % 5}", f"x{LANE[i]}", 0, RHO[i])
    owes["%i"] = put("eor", "%i", "%k", "%b00")
    for y, x in itertools.product(range(5), repeat=2):
        n = f"%n{x}{y}"
        owes[n] = put("bic", n, f"%b{(x + 2) % 5}{y}", f"%b{(x + 1) % 5}{y}")
        left = put("eor", f"x{LANE[x + 5 * y]}", f"%b{x}{y}" if x or y else "%i", n)
        assert left == OWED[x + 5 * y]
    return [re.sub(r"%\w+", rf"\g<0>{tag}", line) for line in code]


def allocated(block: Code) -> Code:
    """The block with a register for each name. The register of a lane is free from the last read of
    the lane to the write of its next value. A name takes the free register that is wanted soonest
    after the last use of the name."""
    last = {w: at for at, line in enumerate(block) for w in re.findall(r"%\w+", line)}
    uses = [touched(line) for line in block]
    # The places in the block from which and up to which each register is free.
    gaps = [[0, len(block), r] for r in SPARE]
    for r in LANE:
        read = 0
        for at, (writes, reads) in enumerate(uses):
            read = at if f"x{r}" in reads else read
            if f"x{r}" in writes:
                gaps.append([read, at, r])
    given: dict[str, str] = {}
    for at, line in enumerate(block):
        for word in re.findall(r"%\w+", line):
            if word not in given:
                # A load does not write the register of its address.
                now = at - line.startswith("ld")
                fits = [g for g in gaps if g[0] <= max(now, 0) and last[word] <= g[1]]
                if not fits:
                    raise ValueError(f"no register for {word}")
                gap = min(fits, key=lambda g: g[1:])
                given[word], gap[0] = f"x{gap[2]}", max(last[word], at + 1)
    return [re.sub(r"%\w+", lambda m: given[m[0]], line) for line in block]


def lanes(verb: str, base: str) -> Code:
    """Loads ("ld") or stores ("st") the 25 lanes as they are."""
    pairs = [
        f"{verb}p x{LANE[i]}, x{LANE[i + 1]}, [{base}, #{8 * i}]"
        for i in range(0, 24, 2)
    ]
    return [*pairs, f"{verb}r x{LANE[24]}, [{base}, #192]"]


def rotations(*, back: bool) -> Code:
    """Gives the lanes the rotations that they are owed, or takes these away."""
    pairs = ((r, k) for r, k in zip(LANE, OWED, strict=True) if k)
    return [f"ror x{r}, x{r}, #{k if back else 64 - k}" for r, k in pairs]


def load_state(base: str) -> Code:
    return lanes("ld", base) + rotations(back=False)


def store_block(base: str) -> Code:
    """Stores the first 21 lanes, through x29 and x30 where they are owed a rotation."""
    code = []
    for k in range(0, 21, 2):
        stored = []
        for lane, spare in zip(range(k, min(k + 2, 21)), (29, 30), strict=False):
            if OWED[lane]:
                code.append(f"ror x{spare}, x{LANE[lane]}, #{OWED[lane]}")
            stored.append(f"x{spare if OWED[lane] else LANE[lane]}")
        verb = "stp" if len(stored) == 2 else "str"
        code.append(f"{verb} {', '.join(stored)}, [{base}, #{8 * k}]")
    return code


def sample() -> Code:
    # With t an entry of the table, r / 2 > t is r > 2 t + 1. v16 to v27 hold the twelve bounds.
    code = ["ldr q0, [x2]", "ldr x3, [x2, #16]", "dup v1.2d, x3"]
    code += ["mov x3, #1", "dup v31.8h, w3", *zero([30])]
    for r in (0, 1):
        code += [vec("add", "8h", r, r, r), vec("add", "8h", r, r, 31)]
    code += [f"dup v{16 + i}.8h, v{i // 8}.h[{i % 8}]" for i in range(12)]
    code += ["loop:", "ldp q0, q1, [x0]"]
    # The sign as a mask m, and then (m + count) ^ m, which is the count or its negative.
    for u in (0, 1):
        code += [vec("and", "16b", 2 + u, u, 31), vec("sub", "8h", 2 + u, 30, 2 + u)]
    for i in range(12):
        for u in (0, 1):
            code.append(vec("cmhi", "8h", 6 + u, u, 16 + i))
            code.append(vec("sub", "8h", 4 + u, (4 if i else 2) + u, 6 + u))
    code += [eor(4 + u, 4 + u, 2 + u) for u in (0, 1)]
    return [*code, "stp q4, q5, [x0], #32", "subs x1, x1, #32", "b.ne loop", "ret"]


def prep(*, dot: bool) -> Code:
    # x6 to x13 point into the rows of S, x5 is the index, and v18 is E(0, 0).
    code = ["lsl x5, x3, #1", "mov x6, x1"]
    code += [f"add x{7 + k}, x{6 + k}, x5" for k in range(7)]
    code += [
        "ldp q16, q17, [x2]",
        *zero([18]),
        *aes_round([18], 16),
        *aes_round([18], 17),
    ]
    code.append("mov x5, #0")
    if dot:
        code += [*zero([28, 29]), "movi v30.16b, #1"]
    code += ["loop:", *(f"ldr q{k}, [x{6 + k}], #16" for k in range(8))]
    terms = range(20, 28)
    for r in terms:
        code += [*aes_input(r, 5), "add x5, x5, x4"]
    code += aes_round(terms, 16) + aes_round(terms, 17) + [eor(r, r, 18) for r in terms]
    if dot:
        # The low bytes, four columns of four rows to a vector, and the sums of the rows.
        code += [vec("uzp1", "16b", r, r, r + 1) for r in (0, 2, 4, 6)]
        code += [vec("uzp1", "4s", 1, 0, 2), vec("uzp1", "4s", 3, 4, 6)]
        code += [vec("uzp2", "4s", 5, 0, 2), vec("uzp2", "4s", 7, 4, 6)]
        for r in (1, 3, 5, 7):
            code.append(f"sdot v{28 + r // 2 % 2}.4s, v{r}.16b, v30.4b[0]")
        for q in (0, 1):
            code.append(f"stp q{20 + 4 * q}, q{21 + 4 * q}, [x0, #{128 * q}]")
            code.append(f"stp q{22 + 4 * q}, q{23 + 4 * q}, [x0, #{128 * q + 32}]")
            code.append(f"stp q{1 + 4 * q}, q{3 + 4 * q}, [x0, #{128 * q + 64}]")
    else:
        # The transpose of eight rows of eight words.
        at, spare = list(range(8)), 19
        for shape, step in (("8h", 1), ("4s", 2), ("2d", 4)):
            for a in (a for a in range(8) if not a & step):
                code += transpose(shape, at[a], at[a + step], spare)
                at[a], spare = spare, at[a]
        code += [f"stp q{20 + i}, q{at[i]}, [x0, #{32 * i}]" for i in range(8)]
    code += ["add x0, x0, #256", "subs x3, x3, #8", "b.ne loop"]
    if dot:
        code += [vec("uzp1", "8h", 28, 28, 29), "shl v28.8h, v28.8h, #7"]
        code.append("str q28, [x0, #240]")
    return [*code, "ret"]


TILE_FRAME = 464
# Where the frame of a tile holds round keys, the terms of its rows, and the caller's registers.
KEYS, ROWS, SAVED = 80, 176, 304


def beside(group: Code, count: int, loans: list[int]) -> Code:
    """`count` groups, whose pointer into the table lives at 32 of the frame, since a round leaves no
    register to it throughout. `loans` says how many instructions use each copy of it."""
    *body, last = group
    step = int(last.removeprefix("add x5, x5, #"))

    def moved(line: str, by: int) -> str:
        return re.sub(r"(?<=x5, #)\d+", lambda m: str(int(m[0]) + by), line)

    vector = [moved(line, step * g) for g in range(count) for line in body]
    copies = itertools.chain.from_iterable([i] * uses for i, uses in enumerate(loans))
    code: Code = []
    seen = -1
    for line in [*vector, f"add x5, x5, #{step * count}", "str x5, [sp, #32]"]:
        if "x5" in line:
            copy = next(copies, seen)
            if copy != seen:
                code.append(f"ldr %table{copy}, [sp, #32]")
            seen = copy
        code.append(line.replace("x5", f"%table{seen}"))
    return code


def tile(name: str, setup: Code, group: Code, finish: Code, per_round: int) -> Code:
    """The loops of a tile: `per_round` groups beside each round of each state, then the groups that
    are left. x5 points into the table, and in `finish` x0 is the output, x5 the table and x6 the
    end of its groups."""
    enter, leave = frame(TILE_FRAME, SAVED)
    code = [*enter, "add x8, x1, x3, lsl #5", "add x9, x7, #192"]
    code += ["str x5, [sp]", "str x9, [sp, #16]", "stp x1, x8, [sp, #32]"]
    code += ["stp x6, x7, [sp, #48]", "stp x0, x1, [sp, #64]", "mov x5, x1", *setup]
    code += ["cbz x6, plain", "state:", "ldr x0, [sp]"]
    code += ["ldr x27, [sp, #56]", "str x27, [sp, #8]", *load_state("x0"), "round:"]
    constant = ["ldp %at, %end, [sp, #8]", "ldr %k, [%at], #8", "str %at, [sp, #8]"]
    code += scalar_round("", [*constant, "cmp %at, %end"])
    code += beside(group, per_round, read_schedule()[name, "loans"])
    code += ["b.ne round", "ldr x0, [sp]", *rotations(back=True), *lanes("st", "x0")]
    code += ["add x0, x0, #200", "str x0, [sp]", "ldr x27, [sp, #48]"]
    code += ["subs x27, x27, #1", "str x27, [sp, #48]", "b.ne state"]
    code += ["plain:", "ldp x5, x6, [sp, #32]", "group:", *group]
    code += ["cmp x5, x6", "b.ne group", "ldp x0, x5, [sp, #64]"]
    return code + finish + leave


def round_keys(held: dict[int, int], *, flip: bool) -> tuple[Code, dict[int, int]]:
    """Loads the keys of the eight rounds after the table's term, numbered from 1, into the
    registers of `held` or the frame. Also gives the offsets of those in the frame. `flip` flips
    bit 7 of each word of the last."""
    code: Code = []
    at: dict[int, int] = {}
    for t in range(1, 9):
        code.append(f"ldr q{held.get(t, 0)}, [x2, #{32 + 16 * t}]")
        if t not in held:
            at[t] = KEYS + 16 * len(at)
            if t == 8 and flip:
                code += [*words_of_128(1), eor(0, 0, 1)]
            code.append(f"str q0, [sp, #{at[t]}]")
    return code, at


def own_terms(registers: Sequence[int], *, column: bool) -> Code:
    """E of the tile's column, or of its rows, with the third round key. Those of rows go to the
    frame."""
    code = ["ldp q0, q1, [x2]", *(["lsl x4, x4, #16"] if column else [])]
    for i, r in enumerate(registers):
        code += [*(["add x4, x4, #1"] if i else []), *aes_input(r, 4)]
    code += aes_round(registers, 0) + aes_round(registers, 1) + ["ldr q0, [x2, #32]"]
    code += [eor(r, r, 0) for r in registers]
    if not column:
        code += [f"str q{r}, [sp, #{ROWS + 16 * i}]" for i, r in enumerate(registers)]
    return code


def eight_rounds(
    blocks: Sequence[int], key: Callable[[int], int], at: dict[int, int]
) -> Code:
    """The rounds with the keys `key(0)` to `key(7)`, each loaded a round ahead if the frame has it,
    and the load of `key(8)`."""
    code = []
    for t in range(8):
        if t + 1 in at:
            code.append(f"ldr q{key(t + 1)}, [sp, #{at[t + 1]}]")
        code += aes_round(blocks, key(t), last=t == 7)
    return code


def tile_mla(*, sa: bool) -> Code:
    # A group is eight blocks: the next eight rows in S A, the tile's rows at new columns in A S^T.
    sums, blocks, done, small, term = (
        range(24, 32),
        range(16, 24),
        range(8, 16),
        (0, 1),
        2,
    )
    held = {4: 5, 5: 6, 6: 7}
    keys, at = round_keys(held, flip=False)

    def key(t: int) -> int:
        return term if t == 0 else held.get(t, 3 + t % 2)

    def start(offset: int) -> Code:
        if sa:
            return [f"ldr q{b}, [x5, #{offset + 32 * t}]" for t, b in enumerate(blocks)]
        return [f"ldr q{b}, [sp, #{ROWS + 16 * t}]" for t, b in enumerate(blocks)]

    def rounds(offset: int) -> Code:
        first = [] if sa else [f"ldr q{term}, [x5, #{offset}]"]
        return first + eight_rounds(blocks, key, at)

    group = []
    for d, b, load in zip(done, blocks, start(256), strict=True):
        group += [eor(d, b, key(8)), load]
    group += [*rounds(256), f"ldr q{small[0]}, [x5, #16]"]
    for t in range(8):
        if t < 7:
            group.append(f"ldr q{small[(t + 1) % 2]}, [x5, #{32 * t + 48}]")
        for k in range(8):
            a, b, lane = (
                (done[t], small[t % 2], k) if sa else (small[t % 2], done[k], t)
            )
            group.append(f"mla v{sums[k]}.8h, v{a}.8h, v{b}.h[{lane}]")
    group.append("add x5, x5, #256")
    setup = keys + own_terms([term] if sa else blocks, column=sa)
    setup += start(0) + rounds(0) + zero(sums)
    finish = [f"stp q{24 + k}, q{25 + k}, [x0, #{16 * k}]" for k in range(0, 8, 2)]
    return tile("sa_mla" if sa else "as_mla", setup, group, finish, 1)


def dots(entries: Sequence[int], small: Sequence[int], sums: int) -> Code:
    """Adds to 16 registers from `sums` the products of four columns of each row of S, in `small`,
    with bytes of four rows of A, in `entries`: even columns, then odd ones."""
    return [
        f"sdot v{sums + 2 * k + h}.4s, v{e}.16b, v{small[k // 4]}.4b[{k % 4}]"
        for k in range(8)
        for h, e in enumerate(entries)
    ]


def sa_dot() -> Code:
    # A group is four blocks. The sixteen sums leave no room for both bytes, so the low bytes wait
    # in the free quarter of the group's part of the table for a second loop.
    blocks, term, key = (16, 17, 18, 19), 23, 25
    keys, at = round_keys({3: 26, 4: 27, 5: 28, 6: 29, 7: 30}, flip=True)

    def rounds(offset: int) -> Code:
        code = [f"ldp q16, q17, [x5, #{offset}]", f"ldp q18, q19, [x5, #{offset + 32}]"]
        code += [f"ldr q{key}, [sp, #{at[1]}]", *aes_round(blocks, term)]
        code += [*aes_round(blocks, key), f"ldr q{key}, [sp, #{at[2]}]"]
        code += [*aes_round(blocks, key), f"ldr q{key}, [sp, #{at[8]}]"]
        return code + chain(aes_round(blocks, k, last=k == 30) for k in range(26, 31))

    group = [eor(d, b, key) for d, b in zip((20, 21, 22, 24), blocks, strict=True)]
    group += rounds(128)
    group += transpose("16b", 20, 21, 31) + transpose("16b", 22, 24, 20)
    group += [*transpose("8h", 31, 20, 22), "stp q22, q20, [x5, #96]"]
    group += [*transpose("8h", 21, 24, 31), "ldp q20, q22, [x5, #64]"]
    group += [*dots((31, 24), (20, 22), 0), "add x5, x5, #128"]
    setup = keys + own_terms([term], column=True) + rounds(0) + zero(range(16))
    finish = [*(f"shl v{r}.4s, v{r}.4s, #8" for r in range(16)), "low:"]
    for q in (0, 1):
        finish.append(f"ldp q{16 + 4 * q}, q{17 + 4 * q}, [x5, #{128 * q + 64}]")
        finish.append(f"ldp q{18 + 4 * q}, q{19 + 4 * q}, [x5, #{128 * q + 96}]")
    finish += dots((18, 19), (16, 17), 0) + dots((22, 23), (20, 21), 0)
    finish += ["add x5, x5, #256", "cmp x5, x6", "b.ne low", "ldr q16, [x6, #240]"]
    for k in range(8):
        finish += [
            vec("trn1", "8h", 2 * k, 2 * k, 2 * k + 1),
            f"dup v17.8h, v16.h[{k}]",
        ]
        finish.append(vec("add", "8h", 2 * k, 2 * k, 17))
    finish += [f"stp q{2 * k}, q{2 * k + 2}, [x0, #{16 * k}]" for k in range(0, 8, 2)]
    return tile("sa_dot", setup, group, finish, 3)


def join(sums: int, correction: int) -> Code:
    """A row of A S^T in `sums`, from two registers of sums over low bytes and two over high bytes."""
    low, high = sums, sums + 2
    code = [vec("uzp1", "8h", r, r, r + 1) for r in (low, high)]
    code += [f"shl v{high}.8h, v{high}.8h, #8", vec("add", "8h", low, low, correction)]
    return [*code, vec("add", "8h", low, low, high)]


def as_dot() -> Code:
    # A group is the blocks of four rows at the same eight columns.
    blocks, split, term, small = (16, 17, 18, 19), (20, 21, 22, 23), 24, (30, 31)
    held = {1: 26, 2: 27, 3: 28, 4: 29}
    keys, at = round_keys(held, flip=True)

    def key(t: int) -> int:
        return term if t == 0 else held.get(t, 25 - t % 2)

    def rounds(offset: int) -> Code:
        code = [f"ldr q{term}, [x5, #{offset}]"]
        code += [f"ldr q{b}, [sp, #{ROWS + 16 * t}]" for t, b in enumerate(blocks)]
        return code + eight_rounds(blocks, key, at)

    group = [eor(b, b, key(8)) for b in blocks]
    for i in (0, 2):
        group.append(vec("uzp1", "16b", split[i], blocks[i], blocks[i + 1]))
        group.append(vec("uzp2", "16b", split[i + 1], blocks[i], blocks[i + 1]))
    group += [*rounds(256), "ldr q30, [x5, #64]", "ldr q31, [x5, #80]"]
    for s in range(4):
        for r, h in itertools.product(range(4), (0, 1)):
            entry = f"v{split[(r & 2) + h]}.4b[{2 * (r & 1) + s // 2}]"
            group.append(
                f"sdot v{4 * r + 2 * h + s % 2}.4s, v{small[s % 2]}.16b, {entry}"
            )
        if s < 2:
            group.append(f"ldr q{small[s]}, [x5, #{192 + 16 * s}]")
    group.append("add x5, x5, #256")
    setup = keys + own_terms(blocks, column=False) + rounds(0) + zero(range(16))
    finish = ["ldr q16, [x6, #240]", *chain(join(4 * r, 16) for r in range(4))]
    finish += ["stp q0, q4, [x0]", "stp q8, q12, [x0, #32]"]
    return tile("as_dot", setup, group, finish, 3)


FOUR_ROWS = ["add x5, x1, x2", "add x6, x5, x2", "add x7, x6, x2"]
ROW = ("x1", "x5", "x6", "x7")


def rows_as_mla() -> Code:
    code = [*FOUR_ROWS, *zero(range(24, 32)), "loop:"]
    code += [f"ldr q{r}, [{ROW[r]}], #16" for r in range(4)]
    code += [f"ldr q{16 + t}, [x3, #{32 * t + 16}]" for t in range(8)]
    for t, r in itertools.product(range(8), range(4)):
        code.append(f"mla v{24 + r + 4 * (t % 2)}.8h, v{16 + t}.8h, v{r}.h[{t}]")
    code += ["add x3, x3, #256", "subs x4, x4, #8", "b.ne loop"]
    code += [vec("add", "8h", 24 + r, 24 + r, 28 + r) for r in range(4)]
    return [*code, "stp q24, q25, [x0]", "stp q26, q27, [x0, #32]", "ret"]


def rows_as_dot() -> Code:
    enter, leave = frame(64, 0, general=False)
    code = [*enter, *FOUR_ROWS, *words_of_128(12), *zero(range(16, 32)), "loop:"]
    code += [f"ldp q{2 * q}, q{2 * q + 1}, [x3, #{128 * q + 64}]" for q in range(4)]
    for r in range(4):
        code += [f"ldp q8, q9, [{ROW[r]}], #32", vec("uzp1", "16b", 10, 8, 9)]
        code += [vec("add", "8h", 8, 8, 12), vec("add", "8h", 9, 9, 12)]
        code.append(vec("uzp2", "16b", 11, 8, 9))
        for q, h, k in itertools.product(range(4), (0, 1), (0, 1)):
            sums = 16 + 4 * r + 2 * h + k
            code.append(f"sdot v{sums}.4s, v{2 * q + k}.16b, v{10 + h}.4b[{q}]")
    code += ["add x3, x3, #512", "subs x4, x4, #16", "b.ne loop", *zero([0])]
    code += chain(join(16 + 4 * r, 0) for r in range(4))
    return [*code, "stp q16, q20, [x0]", "stp q24, q28, [x0, #32]", *leave]


# x6 goes down the rows, x10 along the table, and x11 counts the rows.
FIRST_ROW = ["mov x6, x1", "mov x10, x3", "mov x11, x5"]


def rows_sa_mla() -> Code:
    tiles = [f"q{16 + 2 * k}, q{17 + 2 * k}, [x0, #{32 * k}]" for k in range(8)]
    code = ["column:", *(f"ldp {t}" for t in tiles), *FIRST_ROW, "row:"]
    code += ["ldr q0, [x10, #16]", "ldr q1, [x10, #48]", "add x10, x10, #64"]
    for r in (0, 1):
        code += [f"ldp q{2 + 2 * r}, q{3 + 2 * r}, [x6]", "add x6, x6, x2"]
        for k, e in itertools.product(range(8), (0, 1)):
            code.append(f"mla v{16 + 8 * e + k}.8h, v{2 + 2 * r + e}.8h, v{r}.h[{k}]")
    code += ["subs x11, x11, #2", "b.ne row", *(f"stp {t}" for t in tiles)]
    code += ["add x0, x0, #256", "add x1, x1, #32", "subs x4, x4, #16"]
    return [*code, "b.ne column", "ret"]


def rows_sa_dot() -> Code:
    code = [*words_of_128(7), "column:", *zero(range(16, 32))]
    for byte, pick in (("high", "trn2"), ("low", "trn1")):
        code += [*FIRST_ROW, f"{byte}:", "ldp q0, q1, [x10, #64]", "add x10, x10, #128"]
        for r in range(2, 6):
            code += [f"ldr q{r}, [x6]", "add x6, x6, x2"]
            if byte == "high":
                code.append(vec("add", "8h", r, r, 7))
        code += [vec(pick, "16b", 2, 2, 3), vec(pick, "16b", 4, 4, 5)]
        code += [vec("trn1", "8h", 3, 2, 4), vec("trn2", "8h", 5, 2, 4)]
        code += [*dots((3, 5), (0, 1), 16), "subs x11, x11, #4", f"b.ne {byte}"]
        if byte == "high":
            code += [f"shl v{r}.4s, v{r}.4s, #8" for r in range(16, 32)]
    for k in range(0, 8, 2):
        code.append(f"ldp q0, q1, [x0, #{16 * k}]")
        for e in (0, 1):
            sums = 16 + 2 * (k + e)
            code += [
                vec("trn1", "8h", sums, sums, sums + 1),
                vec("add", "8h", e, e, sums),
            ]
        code.append(f"stp q0, q1, [x0, #{16 * k}]")
    code += ["add x0, x0, #128", "add x1, x1, #16", "subs x4, x4, #8"]
    return [*code, "b.ne column", "ret"]


# The five column parities, which a round finds here and leaves here for the next.
COLUMN = (25, 26, 27, 28, 29)
# Stands for the load of the round constant into a register.
CONSTANT = "constant v"
Lanes = dict[tuple[int, int], int]


def rotate(d: int, s: int, bits: int) -> Code:
    left = vec("add", "2d", d, s, s) if bits == 1 else f"shl v{d}.2d, v{s}.2d, #{bits}"
    return [left, f"sri v{d}.2d, v{s}.2d, #{64 - bits}"]


def vector_round(old: Lanes) -> tuple[Code, Lanes]:
    """A round on the lanes in the registers `old`, and the registers that then hold them. Row Y of
    the result takes the registers of the lanes that it is made from, so four rounds bring each lane
    back to its register."""
    code: Code = []
    term = {0: 30, 2: 31, 4: COLUMN[1], 1: COLUMN[3], 3: COLUMN[0]}
    for x, d in term.items():
        code += [*rotate(d, COLUMN[(x + 1) % 5], 1), eor(d, d, COLUMN[(x - 1) % 5])]
    # Theta of column 0 comes first, and frees its term.
    code += [eor(old[0, y], old[0, y], term[0]) for y in range(5)]
    free = [COLUMN[2], COLUMN[4], term[0]]
    new = {(x, y): old[x, (x + 2 * y) % 5] for x in range(5) for y in range(5)}
    for row in range(5):
        # Theta, rho and pi. The first lane goes to a spare, and in rows 1 to 4 each of the others
        # goes where the one before it came from.
        spare = free.pop(0)
        order = [3 * row * i % 5 for i in range(5)] if row else [1, 0, 2, 3, 4]
        for to in order:
            d = spare if to == order[0] else new[to, row]
            x, y = (to + 3 * row) % 5, to
            s = old[x, y]
            if x:
                code.append(eor(free[0] if d == s else s, s, term[x]))
                s = free[0] if d == s else s
            if x or y:
                code += rotate(d, s, RHO[x + 5 * y])
        if row == 4:
            free = [31, 30]
        # Chi, from the first lane on, whose own register is free for its result.
        out = [new[(order[0] + i) % 5, row] for i in range(5)]
        lane = [spare, *out[1:]]
        through = [out[0], free[0], free[1], free[1], spare]
        bic = [
            vec("bic", "16b", through[i], lane[(i + 2) % 5], lane[(i + 1) % 5])
            for i in range(5)
        ]
        add = [eor(out[i], out[i], through[i] if i else spare) for i in range(5)]
        code += [*bic[:3], add[0], add[2], bic[3], add[3], bic[4], add[4], add[1]]
        free.append(spare)
        if row == 0:
            code += [f"{CONSTANT}{free[0]}", eor(new[0, 0], new[0, 0], free[0])]
    for x, c in enumerate(COLUMN):
        code.append(eor(c, new[x, 0], new[x, 1]))
        code += [eor(c, c, new[x, y]) for y in (2, 3, 4)]
    return code, new


def short_round(old: Lanes) -> tuple[Code, Lanes]:
    """The same with a SHA-3 instruction wherever there is one: 66 operations."""
    term = {0: 30, 2: 31, 4: COLUMN[1], 1: COLUMN[3], 3: COLUMN[0]}
    code = [
        vec("rax1", "2d", d, COLUMN[(x - 1) % 5], COLUMN[(x + 1) % 5])
        for x, d in term.items()
    ]
    new = {(x, y): old[x, (x + 2 * y) % 5] for x in range(5) for y in range(5)}
    for row in range(5):
        # The first two lanes go to spares, the others each to a register that has been read.
        lane = [COLUMN[2], COLUMN[4], *(new[x, row] for x in (2, 3, 4))]
        for to in (0, 1, 4, 3, 2) if row % 2 else range(5):
            x, y = (to + 3 * row) % 5, to
            if bits := -RHO[x + 5 * y] % 64:
                code.append(f"{vec('xar', '2d', lane[to], old[x, y], term[x])}, #{bits}")
            else:
                code.append(eor(lane[to], old[x, y], term[x]))
        for x in range(5):
            first = vec("bcax", "16b", new[x, row], lane[x], lane[(x + 2) % 5])
            code.append(f"{first}, v{lane[(x + 1) % 5]}.16b")
        if row == 0:
            code += [f"{CONSTANT}{lane[0]}", eor(new[0, 0], new[0, 0], lane[0])]
    return code + short_sums(new), new


def short_sums(at: Lanes) -> Code:
    code = []
    for x, c in enumerate(COLUMN):
        code.append(f"{vec('eor3', '16b', c, at[x, 0], at[x, 1])}, v{at[x, 2]}.16b")
        code.append(f"{vec('eor3', '16b', c, c, at[x, 3])}, v{at[x, 4]}.16b")
    return code


HOME = {(x, y): x + 5 * y for x in range(5) for y in range(5)}


def four_of(one: Callable[[Lanes], tuple[Code, Lanes]]) -> list[Code]:
    found, at = [], HOME
    for _ in range(4):
        code, at = one(at)
        found.append(code)
    assert at == HOME
    return found


def sha3_rounds() -> list[Code]:
    """Four rounds with the SHA-3 instructions, from `SHA3_ROUNDS`."""
    _, *rounds = SHA3_ROUNDS.read_text("ascii").split("\n\n")
    return [text.splitlines() for text in rounds]


def load_pair(a: str, b: str) -> Code:
    """Lane k of the states at `a` and `b` in the halves of vk, and the column parities."""
    code = []
    for k in range(0, 24, 2):
        code += [f"ldr q30, [{a}, #{8 * k}]", f"ldr q31, [{b}, #{8 * k}]"]
        code += [vec("trn1", "2d", k, 30, 31), vec("trn2", "2d", k + 1, 30, 31)]
    code += [f"ldr x27, [{a}, #192]", f"ldr x28, [{b}, #192]"]
    code += ["dup v24.2d, x27", "ins v24.d[1], x28"]
    for x, c in enumerate(COLUMN):
        code += [eor(c, x, x + 5), *(eor(c, c, x + 5 * y) for y in (2, 3, 4))]
    return code


def store_pair(a: str, b: str) -> Code:
    """Stores the first 21 lanes of the two states."""
    code = []
    for k in range(0, 20, 2):
        code += [vec("trn1", "2d", 30, k, k + 1), vec("trn2", "2d", 31, k, k + 1)]
        code += [f"str q30, [{a}, #{8 * k}]", f"str q31, [{b}, #{8 * k}]"]
    code += ["umov x29, v20.d[0]", "umov x30, v20.d[1]"]
    return [*code, f"str x29, [{a}, #160]", f"str x30, [{b}, #160]"]


def step_constants(slot: int, size: int) -> Code:
    """Moves the address of constants at `slot` of the frame on."""
    at = f"%next{slot}"
    return [f"ldr {at}, [sp, #{slot}]", f"add {at}, {at}, #{size}", f"str {at}, [sp, #{slot}]"]


def four_rounds(
    scalar: int, vectors: Sequence[Code] = ([],) * 4, slot: int | None = None
) -> Code:
    """Four blocks of `scalar` rounds in general registers, each beside a round in vector registers,
    and the branch back. The vector rounds take the same constants, or those at the address at
    `slot` of the frame."""
    code: Code = []
    for r, vector in enumerate(vectors):
        code.append(f"round{r or ''}:")
        for t in range(scalar):
            load = ["ldr %at, [sp, #8]", f"ldr %k, [%at, #{8 * (scalar * r + t)}]"]
            code += scalar_round(str(t), load)
        for line in vector:
            if line.startswith(CONSTANT):
                if slot is not None:
                    code += [f"ldr %from, [sp, #{slot}]", f"ldr %k, [%from, #{8 * r}]"]
                held = "%k0" if slot is None else "%k"
                line = f"dup v{line.removeprefix(CONSTANT)}.2d, {held}"
            code.append(line)
    code += step_constants(0, 32) if slot == 0 else []
    code += [*step_constants(8, 32 * max(scalar, 1)), "ldr %end, [sp, #16]"]
    return [*code, "cmp %next8, %end", "b.ne round"]


def permute() -> Code:
    pairs = [f"x{r}, x{r + 1}, [sp, #{24 + 8 * (r - 18)}]" for r in range(19, 31, 2)]
    code = ["sub sp, sp, #128", *(f"stp {p}" for p in pairs), "add x2, x1, #192"]
    code += ["stp x0, x1, [sp]", "str x2, [sp, #16]", *load_state("x0")]
    code += [*four_rounds(1), "ldr x0, [sp]", *rotations(back=True), *lanes("st", "x0")]
    return [*code, *(f"ldp {p}" for p in pairs), "add sp, sp, #128", "ret"]


def permute_short() -> Code:
    enter, leave = frame(64, 0, general=False)
    pairs = [f"d{k}, d{k + 1}, [x0, #{8 * k}]" for k in range(0, 24, 2)]
    code = [*enter, *(f"ldp {p}" for p in pairs), "ldr x2, [x0, #192]"]
    code += ["dup v24.2d, x2", *short_sums(HOME), "add x2, x1, #192"]
    for r, vector in enumerate(four_of(short_round)):
        # The constant comes with a neighbour, into the other spare register.
        pair = f"d27, d29, [x1, #{8 * r}]" if r < 3 else "d29, d27, [x1, #16]"
        code.append(f"round{r or ''}:")
        code += [f"ldp {pair}" if line == f"{CONSTANT}27" else line for line in vector]
    code += ["add x1, x1, #32", "cmp x1, x2", "b.ne round"]
    code += [*(f"stp {p}" for p in pairs), "umov x2, v24.d[0]", "str x2, [x0, #192]"]
    return code + leave


def squeeze_entry(last: int | None) -> Code:
    """Fills the frame, loads states 0 and 1 into the vector registers and state `last`, if any,
    into the general ones."""
    code = ["stp x0, x1, [sp, #32]", "stp x3, x4, [sp, #48]", "add x4, x4, #192"]
    code += ["str x4, [sp, #16]", "add x3, x2, #200"]
    if last is None:
        return code + load_pair("x2", "x3")
    code.append(f"add x0, x2, #{200 * last}")
    return code + load_pair("x2", "x3") + load_state("x0")


NEXT_BLOCK = [
    *("add x0, x0, #168", "str x0, [sp, #32]", "ldr x27, [sp, #48]"),
    *("subs x27, x27, #1", "str x27, [sp, #48]", "b.ne block"),
]


def woven(a: Code, b: Code) -> Code:
    """The two pieces of code, each spread over the whole."""
    cuts = [i * len(a) // len(b) for i in range(len(b) + 1)]
    return chain([*a[cuts[i] : cuts[i + 1]], line] for i, line in enumerate(b))


def squeeze2() -> Code:
    enter, leave = frame(224, 64)
    code = [*enter, *squeeze_entry(None), "block:", "ldr x27, [sp, #56]"]
    code += ["str x27, [sp, #8]", *four_rounds(0, four_of(short_round), 8)]
    code += ["ldp x0, x28, [sp, #32]", "add x27, x0, x28", *store_pair("x0", "x27")]
    return code + NEXT_BLOCK + leave


def squeeze3() -> Code:
    enter, leave = frame(224, 64)
    code = [
        *enter,
        *squeeze_entry(2),
        "block:",
        "ldr x27, [sp, #56]",
        "str x27, [sp, #8]",
    ]
    code += four_rounds(1, sha3_rounds())
    code += ["ldp x0, x28, [sp, #32]", "add x27, x0, x28", "add x28, x27, x28"]
    pair = store_pair("x0", "x27")
    return code + woven(pair[:-4], store_block("x28")) + pair[-4:] + NEXT_BLOCK + leave


def squeeze4() -> Code:
    # States 2 and 3 take turns in the general registers, each beside twelve vector rounds.
    enter, leave = frame(624, 64)
    code = [*enter, *squeeze_entry(3), "add x27, sp, #224", *lanes("st", "x27")]
    code += ["sub x0, x0, #200", *load_state("x0"), "block:"]
    code += ["ldr x27, [sp, #56]", "str x27, [sp]", "ldp x0, x28, [sp, #32]"]
    code += ["add x0, x0, x28, lsl #1", "str x0, [sp, #424]"]
    code += ["half:", "ldr x27, [sp, #56]", "str x27, [sp, #8]"]
    code += four_rounds(2, four_of(vector_round), slot=0)
    code += ["ldr x28, [sp, #424]", "ldr x27, [sp, #40]", *store_block("x28")]
    code += ["add x28, x28, x27", "str x28, [sp, #424]", "add x0, sp, #224"]
    for i in range(0, 24, 2):
        a, b = LANE[i], LANE[i + 1]
        code += [f"ldp x27, x28, [x0, #{8 * i}]", f"stp x{a}, x{b}, [x0, #{8 * i}]"]
        code += [f"mov x{a}, x27", f"mov x{b}, x28"]
    code += ["ldr x27, [x0, #192]", f"str x{LANE[24]}, [x0, #192]", f"mov x{LANE[24]}, x27"]
    code += ["ldr x0, [sp]", "ldr x28, [sp, #16]", "cmp x0, x28", "b.ne half"]
    code += ["ldp x0, x28, [sp, #32]", "add x27, x0, x28", *store_pair("x0", "x27")]
    return code + NEXT_BLOCK + leave


MLA_TABLE = "The table has 32 bytes for each index i: the term of AES, then column i of S in words."
DOT_TABLE = (
    "The table has 128 bytes for each four indices: their terms of AES, their columns of S in "
    "bytes, four to a row, and 32 bytes of scratch. The 16 bytes at 32 n + 240 hold 128 times the "
    "sum of each row of S."
)
TILE_ARGUMENTS = "const u8 rk[176], u64 n, u64 first, u64 states[25 count], u64 count, const u64 rc[24]"
TILE_LAYOUT = (
    f"The frame has {TILE_FRAME} bytes. 0: the state. 8, 16: the next round constant and the end. "
    "32, 40: the next group of the table and the end. 48: the "
    f"states left. 56, 64, 72: rc, out, tab. {KEYS}: round keys. {ROWS}: terms of the rows, "
    f"for A S^T only. {SAVED}: d8 to d15 and x19 to x30."
)
SQUEEZE_LAYOUT = (
    "8, 16: the next round constant and the end. 32, 40, 48, 56: "
    "out, stride, the blocks left, rc. 64: d8 to d15 and x19 to x30."
)
NO_FRAME = "There is no frame."
RIDER = "Each of the count Keccak states is permuted."
SIZES = "n is 640, 976 or 1344."
STRIDE = "stride is from 2 n to 4096."


@dataclasses.dataclass(frozen=True)
class Kernel:
    code: Callable[[], Code]
    arguments: str
    # Paragraphs of the header: the result, and the layouts.
    about: tuple[str, ...]


def prep_kernel(table: str, *, dot: bool) -> Kernel:
    return Kernel(
        lambda: prep(dot=dot),
        "u8 tab[32 n + 256], const u16 s[8 n], const u8 rk[176], u64 n, u64 step",
        (
            "Lays out S and the terms of AES of the rows (step = 1) or of the columns (step = "
            f"65536). {SIZES}",
            table,
            NO_FRAME,
        ),
    )


def sa_kernel(code: Callable[[], Code], table: str, access: str) -> Kernel:
    return Kernel(
        code,
        f"u16 out[64], {access}u8 tab[32 n + 256], {TILE_ARGUMENTS}",
        (
            "out is columns first to first + 7 of S A, row by row, from a table of step 1. first "
            f"is a multiple of 8. {RIDER} count is at most 2. {SIZES}",
            table,
            TILE_LAYOUT,
        ),
    )


def as_kernel(code: Callable[[], Code], table: str, rows: int) -> Kernel:
    return Kernel(
        code,
        f"u16 out[{8 * rows}], const u8 tab[32 n + 256], {TILE_ARGUMENTS}",
        (
            f"out is rows first to first + {rows - 1} of A S^T, from a table of step 65536. "
            f"{RIDER} count is at most {rows // 4}. {SIZES}",
            table,
            TILE_LAYOUT,
        ),
    )


def rows_as_kernel(code: Callable[[], Code], table: str, stack: str) -> Kernel:
    return Kernel(
        code,
        "u16 out[32], const u8 rows[4 stride], u64 stride, const u8 tab[32 n + 256], u64 n",
        (
            f"out is the product of four rows of n words with S^T. {SIZES} {STRIDE}",
            table,
            stack,
        ),
    )


def rows_sa_kernel(code: Callable[[], Code], table: str) -> Kernel:
    return Kernel(
        code,
        "u16 out[8 n], const u8 rows[count stride], u64 stride, const u8 *part, u64 n, "
        "u64 count",
        (
            "Adds to out the product of count columns of S, whose part of the table is at part, "
            "with count rows of n words. out is in tiles of 8 rows of 8 columns, and count is a "
            f"multiple of 4 from 4 to 24. {SIZES} {STRIDE}",
            table,
            NO_FRAME,
        ),
    )


def squeeze_kernel(code: Callable[[], Code], count: int, stack: str) -> Kernel:
    return Kernel(
        code,
        f"u8 out[{count} stride], u64 stride, const u64 states[{25 * count}], u64 blocks, "
        "const u64 rc[24]",
        (
            "Writes blocks times 168 bytes of the output of state r at out + r stride, with a "
            "permutation before each block. blocks is not zero, 168 blocks is at most stride, and "
            "stride is at most 4096.",
            stack,
        ),
    )


PERMUTATION = "sha3_keccak_f1600_x1_scalar"
SHORT_PERMUTATION = "sha3_keccak_f1600_x1_sha3"
KERNELS = {
    "sample": Kernel(
        sample,
        "u16 x[len / 2], u64 len, const u16 cdf[12]",
        (
            "Replaces each word r of x by the number of entries of cdf below r / 2, negated if r "
            "is odd. len is a multiple of 128 above zero, and the entries are below 2^15.",
            NO_FRAME,
        ),
    ),
    "prep_mla": prep_kernel(MLA_TABLE, dot=False),
    "prep_dot": prep_kernel(DOT_TABLE, dot=True),
    "sa_mla": sa_kernel(lambda: tile_mla(sa=True), MLA_TABLE, "const "),
    "as_mla": as_kernel(lambda: tile_mla(sa=False), MLA_TABLE, 8),
    "sa_dot": sa_kernel(sa_dot, DOT_TABLE, ""),
    "as_dot": as_kernel(as_dot, DOT_TABLE, 4),
    "rows_as_mla": rows_as_kernel(rows_as_mla, MLA_TABLE, NO_FRAME),
    "rows_as_dot": rows_as_kernel(
        rows_as_dot, DOT_TABLE, "The frame has 64 bytes, for d8 to d15."
    ),
    "rows_sa_mla": rows_sa_kernel(rows_sa_mla, MLA_TABLE),
    "rows_sa_dot": rows_sa_kernel(rows_sa_dot, DOT_TABLE),
    "squeeze2": squeeze_kernel(
        squeeze2, 2, f"The frame has 224 bytes. {SQUEEZE_LAYOUT}"
    ),
    "squeeze3": squeeze_kernel(
        squeeze3, 3, f"The frame has 224 bytes. {SQUEEZE_LAYOUT}"
    ),
    "squeeze4": squeeze_kernel(
        squeeze4,
        4,
        "The frame has 624 bytes. 0: the next round constant of the vector rounds. "
        f"{SQUEEZE_LAYOUT} 224: the state that waits. 424: the output of the other. "
        "432 to 624 are not used.",
    ),
    PERMUTATION: Kernel(
        permute,
        "u64 a[25], const u64 rc[24]",
        (
            "Applies Keccak-f[1600] to a. rc holds the round constants.",
            "The frame has 128 bytes. 0: a. 8, 16: the next round constant and the end. 32: x19 to "
            "x30.",
        ),
    ),
    SHORT_PERMUTATION: Kernel(
        permute_short,
        "u64 a[25], const u64 rc[24]",
        (
            "Applies Keccak-f[1600] to a, with the SHA-3 instructions. rc holds the round constants.",
            "The frame has 64 bytes, for d8 to d15.",
        ),
    ),
}
# The mnemonics that take no data: constants, padding and control.
CONTROL = ("b.ne", "cbz", "movi", "nop", "ret")
# A mnemonic of each extension of the architecture.
EXTENSIONS = {"aes": "aese", "dotprod": "sdot", "sha3": "xar"}
BRANCH = re.compile(r"(b\.ne|cbz x\d+,) (\w+)")


def ends_block(line: str) -> bool:
    return line.endswith(":") or BRANCH.fullmatch(line) is not None


def scheduled(name: str) -> Code:
    """The code of a routine, with the block after each label in the order of the schedule."""
    code = KERNELS[name].code()
    orders = read_schedule()
    for start, line in enumerate(code, 1):
        if line.endswith(":"):
            end = start
            while end < len(code) and not ends_block(code[end]):
                end += 1
            if order := orders.get((name, line[:-1])):
                code[start:end] = reordered(code[start:end], order)
            code[start:end] = allocated(code[start:end])
    return code


def laid_out(name: str) -> Code:
    """The scheduled code with its padding, and a label, for the proofs, at each branch and at the
    return."""
    code: Code = []
    for line in scheduled(name):
        # NOPs put a label where in a line of 16 instructions its order was found.
        for place in read_schedule().get((name, f"{line[:-1]}@"), []):
            code += ["nop"] * ((place - sum(not c.endswith(":") for c in code)) % 16)
        if found := BRANCH.fullmatch(line):
            code.append(f"to_{found[2]}:")
        if line == "ret":
            code.append("return:")
        code.append(line)
    return code


def symbol_of(name: str) -> str:
    return f"fastfrodo_{name}" if name.startswith("sha3") else f"fastfrodo_frodo_{name}"


def header(name: str, used: set[str]) -> str:
    kernel = KERNELS[name]
    data = ", ".join(sorted(m.upper() for m in used if m not in CONTROL))
    control = ", ".join(m.upper() for m in CONTROL if m in used)
    timing = (
        f"The instructions on data and addresses are {data}. Arm marks each as taking a time that "
        f"does not depend on its data while PSTATE.DIT is set. The others are {control}."
    )
    if "sdot" in used:
        timing += (
            " SDOT is marked only in Arm's releases after 2024-03, so this routine is for Neoverse "
            "N1 alone. That core has no DIT, so none of its instructions has the promise."
        )
    paragraphs = [
        *kernel.about,
        timing,
        "Generated by frodo/asm/gen_frodo_aarch64.py, which says how the arithmetic goes. The theorems "
        "are stated in lean/Challenge.lean. lean/kernels.toml has the hash of the bytes, which a "
        "change here has to update.",
    ]
    signature = f"extern void {symbol_of(name)}({kernel.arguments});"
    lines = textwrap.wrap(
        signature, 97, initial_indent=" " * 4, subsequent_indent=" " * 8
    )
    for paragraph in paragraphs:
        lines += ["", *textwrap.wrap(paragraph, 97)]
    return "".join(f"// {line}".rstrip() + "\n" for line in lines)


def text(name: str) -> str:
    """The file of a routine."""
    symbol = symbol_of(name)
    code = laid_out(name)
    used = {line.split()[0] for line in code if not line.endswith(":")}
    head = (".balign 64", f".globl {symbol}", f".hidden {symbol}")
    lines = [*head, f".type {symbol}, %function", f"{symbol}:", ".cfi_startproc"]
    lines += [f".arch_extension {e}" for e, m in EXTENSIONS.items() if m in used]
    size, saving, restores = 0, False, {}
    for line in code:
        if line.endswith(":"):
            lines.append(f".L{symbol}_{line}")
            continue
        lines.append(BRANCH.sub(rf"\1 .L{symbol}_\2", line))
        saved = re.fullmatch(r"stp ([dx])(8|\d\d), .(\d+), \[sp, #(\d+)\]", line)
        if moved := re.fullmatch(r"(sub|add) sp, sp, #(\d+)", line):
            size, saving = int(moved[2]), moved[1] == "sub"
            lines.append(f".cfi_def_cfa_offset {size if saving else 0}")
        elif saving and saved:
            for i in (0, 1):
                at = int(saved[4]) + 8 * i - size
                lines.append(f".cfi_offset {saved[1]}{saved[2 + i]}, {at}")
            restores[line.replace("stp", "ldp")] = [
                f".cfi_restore {saved[1]}{saved[i]}" for i in (2, 3)
            ]
        else:
            saving = False
            lines += restores.get(line, [])
    lines += [".cfi_endproc", f".size {symbol}, .-{symbol}"]
    body = "".join(
        ("" if line.endswith(":") else " " * 8) + line + "\n" for line in lines
    )
    return header(name, used) + "\n" + body


def main(directory: pathlib.Path | None) -> None:
    for name in KERNELS:
        home = HERE.parents[1] / "keccak/asm" if name.startswith("sha3") else HERE
        path = (directory or home / "aarch64") / f"{name}.s"
        path.write_text(text(name), encoding="ascii")


if __name__ == "__main__":
    main(pathlib.Path(sys.argv[1]) if len(sys.argv) > 1 else None)
