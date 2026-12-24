#!/usr/bin/env python3
"""search.py [--seconds S] [--refine] [--with FOLDER [--second]] OUT [ROUTINE...]
search.py --check

Searches for the orders and plans that the generators read. OUT gets a copy of the crate's two asm
folders, and each result is written into it. README.md describes the method.
"""

import argparse
import ast
import collections
import ctypes
import fcntl
import importlib
import itertools
import json
import math
import mmap
import multiprocessing
import pathlib
import platform
import random
import re
import shutil
import statistics
import subprocess
import sys
import tempfile
import textwrap
import time

HERE = pathlib.Path(__file__).resolve().parent
CRATE = HERE.parents[1] / "code/src"
sys.path.insert(0, str(HERE.parents[1] / "lean/tools"))
from common import assemble  # noqa: E402

HOT, WARM = 0.004, 0.001
FOLDER = CRATE


def generators(folder):
    global FOLDER, arm, x86, keccak
    FOLDER = folder
    sys.path[:0] = [str(folder / "frodo/asm"), str(folder / "keccak/asm")]
    names = ("gen_frodo_aarch64", "gen_frodo_x86_64", "gen_sha3_keccak_x86_64")
    arm, x86, keccak = map(importlib.import_module, names)
    arm.schedule = arm.read_schedule()


def assembled(text, arch):
    with tempfile.NamedTemporaryFile("w", suffix=".s") as file:
        file.write(text + "\n")
        file.flush()
        return assemble(pathlib.Path(file.name), arch)


def source(folder, name, arch):
    return folder / ("keccak" if name.startswith("sha3") else "frodo") / "asm" / arch / f"{name}.s"


# ---- The calls that are timed. Arguments from AT on are places in MEMORY. ------------------------

AT = 1 << 40
OUT, TABLE, ROWS, STATES, KEYS, RC, COUNTS = (AT + (k << 16) for k in range(7))
MEMORY = ctypes.create_string_buffer(8 << 16)
BASE = (ctypes.addressof(MEMORY) + 4095) & ~4095
ROUNDS = ["round", "round1", "round2", "round3"]


def tile(n, states, calls):
    return [(OUT + 128 * j, TABLE, KEYS, n, 8 * j, STATES, states, RC) for j in range(calls)]


def tiles(rows, states, more=()):
    """The loop with Keccak, then the loop without it. rows is what a round of Keccak covers."""
    return [([["round"]], tile(24 * rows * states + 8, states, 3)), ([["group"], *more], tile(976, 0, 2))]


def rounds(calls):
    """One order for the four rounds, then one for each."""
    return [([ROUNDS], calls), ([[label] for label in ROUNDS], calls)]


SQUEEZE = [(ROWS + 8192 * j, 2016, STATES, 4, RC) for j in range(2)]
PERMUTE = [(STATES, RC, COUNTS)] * 8
ROWS_AS = [(OUT, ROWS, 2016, TABLE, 976)] * 4
ROWS_SA = [(OUT, ROWS, 2016, TABLE, 976, 16)]
# For each routine the stages: the blocks, in groups that share an order, and the calls.
STAGES = {
    "aarch64": {
        "sa_mla": tiles(8, 2),
        "as_mla": tiles(8, 2),
        "sa_dot": tiles(12, 2, [["low"]]),
        "as_dot": tiles(24, 1),
        "rows_as_mla": [([["loop"]], ROWS_AS)],
        "rows_as_dot": [([["loop"]], ROWS_AS)],
        "rows_sa_mla": [([["column"], ["row"]], ROWS_SA)],
        "rows_sa_dot": [([["column"], ["high"], ["low"]], ROWS_SA)],
        "squeeze2": rounds(SQUEEZE),
        "squeeze3": rounds(SQUEEZE),
        "squeeze4": rounds(SQUEEZE),
        "sha3_keccak_f1600_x1_scalar": rounds(PERMUTE),
        "sha3_keccak_f1600_x1_sha3": rounds(PERMUTE),
    },
    "x86_64": {
        "shake_rows8": [([["rows8_even", "rows8_odd"]], [(ROWS, KEYS, RC, 0, 4, 2112)] * 2)],
        "sponge2": [([["round"]], [(STATES, TABLE, ROWS, OUT, 6, 136 | 136 << 16)] * 2)],
        "sha3_keccak_f1600_x2_avx2": [([["x2_even", "x2_odd"]], PERMUTE[:4])],
        "sha3_keccak_f1600_x1_scalar": [([], PERMUTE)],
    },
}
NEEDS = dict.fromkeys(("shake_rows8", "sponge2"), "avx512vl")
NEEDS |= dict.fromkeys(("squeeze2", "squeeze3", "sha3_keccak_f1600_x1_sha3"), "sha3")


def labels(target):
    return [label for groups, _ in STAGES[target.arch][target.name] for group in groups for label in group]


# ---- aarch64 --------------------------------------------------------------------------------------


def named_round():
    """A round in vector registers that ends where it began, with names %V for its words. A step
    that has a SHA-3 instruction is there in both forms, marked with its number and the form."""
    code, count = [], itertools.count()

    def either(short, long):
        k = next(count)
        code.extend([f"{short} //{k},0", *(f"{line} //{k},1" for line in long)])

    def three(name, d, a, b, c):
        return f"{arm.vec(name, '16b', d, a, b)}, v{c}.16b"

    for x in range(5):
        d, a, b = f"%Vd{x}", arm.COLUMN[(x - 1) % 5], arm.COLUMN[(x + 1) % 5]
        either(arm.vec("rax1", "2d", d, a, b), [*arm.rotate(f"{d}r", b, 1), arm.eor(d, f"{d}r", a)])
    code += [arm.eor("%Vb00", 0, "%Vd0"), f"{arm.CONSTANT}%Vk", arm.eor("%Vi", "%Vb00", "%Vk")]
    for lane in range(1, 25):
        b, i = f"%Vb{lane % 5}{lane // 5}", arm.source(lane % 5, lane // 5)
        short = f"{arm.vec('xar', '2d', b, i, f'%Vd{i % 5}')}, #{64 - arm.RHO[i]}"
        either(short, [arm.eor(f"{b}t", i, f"%Vd{i % 5}"), *arm.rotate(b, f"{b}t", arm.RHO[i])])
    for lane in range(25):
        first, q, p = (f"%Vb{(lane + k) % 5}{lane // 5}" for k in range(3))
        first, n = first if lane else "%Vi", f"%Vn{lane}"
        either(three("bcax", lane, first, p, q), [arm.vec("bic", "16b", n, p, q), arm.eor(lane, first, n)])
    for x, c in enumerate(arm.COLUMN):
        for d, a, y in ((f"%Vc{x}", x, 1), (c, f"%Vc{x}", 3)):
            p, q, t = x + 5 * y, x + 5 * y + 5, f"%Vc{x}{y}"
            either(three("eor3", d, a, p, q), [arm.eor(t, a, p), arm.eor(d, t, q)])
    return code


class Arm:
    """The plan is the list of loans of the pointer into the table."""

    arch = "aarch64"
    encoded = {}

    def __init__(self, name, refine):
        self.name, self.known = name, arm.schedule
        self.named = name == "squeeze3" and not refine
        self.plan = self.known.get((name, "loans"))
        if self.plan and not refine:
            self.plan = [1] * (sum(self.plan) - 2) + [2]
        if self.named:
            arm.sha3_rounds = lambda: [named_round()] * 4
        self.homes = {f"x{r}": r for r in arm.LANE} | {f"v{r}": 32 + r for r in range(30 * self.named)}
        self.spare = sum(1 << r for r in arm.SPARE) | 3 << 62
        self.planned = "round" if self.plan else None

    def mutated(self, plan):
        """Joins two loans, splits one, or moves a use from one to the next."""
        cuts = set(itertools.accumulate(plan)) - {sum(plan)}
        cuts ^= {random.randrange(1, sum(plan) - 1)}
        if cuts and random.random() < 0.5:
            cut = random.choice(sorted(cuts))
            cuts = cuts - {cut} | {min(max(cut + random.choice((-1, 1)), 1), sum(plan) - 2)}
        return [b - a for a, b in itertools.pairwise([0, *sorted(cuts), sum(plan)])]

    def blocks(self, plan):
        """The label, the units and how many of them an order covers, for each straight piece."""
        arm.read_schedule = lambda: {(self.name, "loans"): plan}
        found = [(None, [])]
        for line in arm.KERNELS[self.name].code():
            if line.endswith(":"):
                found.append((line[:-1], []))
            elif arm.ends_block(line):
                found += [(None, [line]), (None, [])]
            else:
                found[-1][1].append(line)
        found = [(label, arm.units(lines)) for label, lines in found]
        self.encode({line for _, units in found for unit in units for line in unit})
        return [(label, units, len(units)) for label, units in found]

    def encode(self, lines):
        """The word of each line with zero for its names, and the fields that the names fill."""
        lines = sorted(lines - self.encoded.keys())
        text, names = [], [sorted(set(re.findall(r"%\w+", line))) for line in lines]
        for line, own in zip(lines, names):
            line = arm.BRANCH.sub(r"\1 .", line)
            for odd in (None, *own):
                number = {w: 2 * k + 2 + (w == odd) for k, w in enumerate(own)}
                text.append(re.sub(r"%\w+", lambda m: f"{'x' * (m[0][1] != 'V')}{number[m[0]]}", line))
        words = iter(memoryview(assembled("\n".join(text), self.arch)[0]).cast("I"))
        for line, own in zip(lines, names):
            word = next(words)
            fields = {w: word ^ next(words) for w in own}
            word -= sum((2 * k + 2) * fields[w] for k, w in enumerate(own))
            self.encoded[line] = (word.to_bytes(4, "little"), fields)

    def encoding(self, line, _):
        return self.encoded[line]

    def touched(self, line):
        return arm.touched(line)

    def kind(self, line):
        name = line.split()[0]
        return name[:2] if name in ("aese", "mla", "sdot", "ldr", "ldp") else bool(re.search(r" [vqd][\d%]|%table", line))

    def given(self):
        places = {label[:-1]: v[0] for (name, label), v in self.known.items() if name == self.name and "@" in label}
        return {label: v for (name, label), v in self.known.items() if name == self.name}, places

    def save(self, layout):
        found = {label: layout.units(b) for b, (label, _, _) in enumerate(layout.blocks) if label in layout.order}
        if self.named:
            words = iter([w for w in memoryview(layout.bytes()).cast("I") if w != 0xD503201F])
            texts = []
            for b, (label, _, _) in enumerate(layout.blocks):
                units = []
                for (line,), word in zip(layout.units(b), words):
                    number = {w: word // (f & -f) % 32 for w, f in self.encoded[line][1].items()}
                    units.append([re.sub(r"%V\w+", lambda m: str(number[m[0]]), line).split(" //")[0]])
                if label in ROUNDS:
                    found[label] = units
                    vector = (line for (line,) in units if self.kind(line) is True)
                    texts.append([re.sub(r"dup v(\d+).*", rf"{arm.CONSTANT}\1", line) for line in vector])
            head = arm.SHA3_ROUNDS.read_text().split("\n\n")[0]
            arm.SHA3_ROUNDS.write_text("\n\n".join([head, *map("\n".join, texts)]) + "\n")
            arm.sha3_rounds = lambda: texts
        plain = {label: units for label, units, _ in self.blocks(layout.plan)}
        own = {"loans": layout.plan} if layout.plan else {}
        for label, units in found.items():
            own[label] = sorted(range(len(units)), key=matched(plain[label], units).get)
        own |= {f"{label}@": [place] for label, place in layout.place.items() if place >= 0}
        pieces = re.split(r"\n(?=[a-z])", arm.SCHEDULE.read_text().rstrip("\n"))
        at = next(i for i, piece in enumerate(pieces) if piece.startswith(f"{self.name} "))
        pieces = [piece for piece in pieces if not piece.startswith(f"{self.name} ")]
        for label, numbers in reversed(own.items()):
            lines = textwrap.fill(" ".join(map(str, numbers)), 99, initial_indent=" ", subsequent_indent=" ")
            pieces.insert(at, f"{self.name} {label}\n{lines}")
        arm.SCHEDULE.write_text("\n".join(pieces) + "\n")
        return arm.__file__


# ---- x86-64 ---------------------------------------------------------------------------------------


class X86:
    """The plan is the values of some constants of the generator."""

    arch, homes, spare = "x86_64", {}, 0

    def __init__(self, name, refine):
        self.name = name
        self.module, self.constant, self.round, plain = {
            "shake_rows8": (x86, "ROWS_ORDER", lambda: x86.rows_round(0, ""), {}),
            "sponge2": (x86, "PAIR_ORDER", x86.pair_round, {"PAIR_CHI": (tuple((x, 0) for x in range(5)),) * 3}),
            "sha3_keccak_f1600_x2_avx2": (keccak, "PAIR_ORDER", lambda: keccak.pair_round(0), {}),
            "sha3_keccak_f1600_x1_scalar": (keccak, None, None, {
                "ROWS": tuple(range(5)), "KEPT": (), "FIRST_D": 0, "CHI": ((0, True),) * 5, "MIDDLE": keccak.FREE[:5],
            }),
        }[name]  # fmt: skip
        self.known = getattr(self.module, self.constant or "", None)
        self.plan = {key: getattr(self.module, key) for key in plain} if refine else plain
        self.planned = {"sponge2": "round", "sha3_keccak_f1600_x1_scalar": ""}.get(name)

    def mutated(self, plan):
        plan, pick = dict(plan), random.randrange(5)
        if "PAIR_CHI" in plan:
            rows = list(map(list, plan["PAIR_CHI"]))
            row = random.choice(rows)
            x, k = row.pop(pick)
            row.insert(*random.choice(((random.randrange(5), (x, k)), (pick, (x, random.randrange(3))))))
            # The round constant goes into the copy of the first operand.
            return {"PAIR_CHI": tuple(map(tuple, rows))} if (0, 0) in rows[0] else None
        rows, kept, chi = list(plan["ROWS"]), set(plan["KEPT"]), list(plan["CHI"])
        for key in random.choices(("ROWS", "KEPT", "KEPT", "FIRST_D", "CHI", "CHI", "MIDDLE"), k=random.choice((1, 1, 2))):
            if key == "ROWS":
                rows.insert(random.randrange(5), rows.pop(pick))
            elif key == "KEPT":
                kept ^= {random.randrange(25), *random.sample(sorted(kept), bool(kept) and random.random() < 0.5)}
            elif key == "FIRST_D":
                plan[key] = pick
            elif key == "CHI":
                chi[pick] = (random.randrange(5), random.random() < 0.5)
        kept = tuple(sorted(lane for lane in kept if lane // 5 != rows[4]))
        return middle(plan | {"ROWS": tuple(rows), "KEPT": kept, "CHI": tuple(chi)})

    def blocks(self, plan):
        vars(self.module).update(plan)
        if self.round:
            setattr(self.module, self.constant, [slice(None)])
            self.length = len(self.round()[0])
            setattr(self.module, self.constant, range(self.length))
        if self.module is x86:
            build = {"shake_rows8": lambda: x86.shake_rows_avx512(8), "sponge2": x86.sponge2}[self.name]
            x86.ROUTINES[self.name] = ("", build())
            text = x86.rendered(self.name)
        else:
            text = keccak.rendered(self.name, "", "", keccak.pair() if self.round else keccak.scalar())
        code, starts = assembled(text, self.arch)
        self.pieces = [code[a:b] for a, b in itertools.pairwise([*starts, len(code)])]
        found, searched = [(None, [])], labels(self)
        for line in map(str.strip, text.splitlines()):
            if mark := re.fullmatch(r"// part (\w+)|\.L\w+_([a-z]+):", line):
                found.append((mark[1] or mark[2], []))
            elif line and line[0] not in "/." and not line.endswith(":"):
                found[-1][1].append([line])
        return [(label, units, self.length if label in searched else 0) for label, units in found]

    def encoding(self, _, index):
        return self.pieces[index], {}

    def touched(self, line):
        """As in gen_frodo_aarch64.py, for vector instructions. r10 points into the frame."""
        name, _, rest = line.partition(" ")
        places = []
        for operand in re.split(r", (?![^(]*\))", rest):
            if found := re.fullmatch(r"(\d*)\((.*)\)", operand):
                width = 16 << "xyz".index(re.findall(r"%([xyz])mm", rest)[-1])
                start, size = int(found[1] or 0), {"vinserti128": 16, "vpbroadcastq": 8}.get(name, width)
                places.append(("sp" if found[2] == "%r10" else found[2], start, start + size))
            elif operand[0] == "%":
                places.append(operand[2:])
        return places[-1:], places if name == "vpternlogq" else places[:-1]

    def kind(self, _):
        return 0

    def given(self):
        return {label: list(self.known) for label in labels(self)}, {}

    def save(self, layout):
        values = dict(layout.plan)
        for order in layout.order.values():
            values[self.constant] = order
        path = pathlib.Path(self.module.__file__)
        lines = path.read_text().split("\n")
        for node in reversed(ast.parse("\n".join(lines)).body):
            if isinstance(node, ast.Assign) and (key := getattr(node.targets[0], "id", None)) in values:
                text = textwrap.fill(f"{key} = {values[key]!r}", 100, subsequent_indent="    ")
                lines[node.lineno - 1 : node.end_lineno] = [text]
        path.write_text("\n".join(lines))
        return path


def middle(plan):
    """The plan with registers between the rounds in which both rounds can end, if a draw finds some."""
    vars(keccak).update(plan)
    code, before, after = keccak.scalar_round(0)
    uses = [(value, i) for i, line in enumerate(code) for value in re.findall(r"<\d+>", line)]
    first, last = dict(reversed(uses)), dict(uses) | dict.fromkeys(after.values(), len(code))
    if len(before) >= len(keccak.FREE):
        return None
    home = dict(zip(before, keccak.FREE))
    for _ in range(300):
        given = {before[lane]: r for lane, r in home.items()}
        busy = dict.fromkeys(keccak.FREE, 0) | {r: last[value] for value, r in given.items()}
        for value in sorted(first.keys() - given.keys(), key=first.get):
            if not (free := [r for r in keccak.FREE if busy[r] <= first[value]]):
                return None
            given[value] = random.choice(free)
            busy[given[value]] = last[value]
        between = {lane: given[after[lane]] for lane in home}
        try:
            keccak.allocated(0, home, between), keccak.allocated(1, between, home)
            return plan | {"MIDDLE": list(between.values())}
        except (ValueError, AssertionError):
            pass
    return None


# ---- Orders ---------------------------------------------------------------------------------------


def matched(units, others):
    """For the units that have a like among the others, its index: the same text, or else the same but
    for the first or the last operand. The loads of the pointer into the table have no other like."""
    found = {}
    for key in (
        lambda text: text,
        lambda text: None if text.startswith("ldr %table") else re.sub(r"%table\d+", "%table", text),
        lambda text: text.rpartition(",")[0] if "mm" in text else None,
        lambda text: (text.split()[0], text.rpartition(",")[2]) if "mm" in text else None,
    ):
        left, taken = collections.defaultdict(list), set(found.values())
        for i, unit in enumerate(others):
            if i not in taken:
                left[key(unit[0])].append(i)
        for i, unit in enumerate(units):
            if i not in found and key(unit[0]) and left[key(unit[0])]:
                found[i] = left[key(unit[0])].pop(0)
    return found


def numbers(rows):
    flat = list(itertools.chain.from_iterable(rows))
    return (ctypes.c_int64 * len(flat))(*(v - (v >> 63 << 64) for v in flat))


class Layout:
    """A routine under a plan, with an order for each searched block, the forms chosen and the places."""

    def __init__(self, target, plan):
        self.target, self.plan, self.blocks = target, plan, target.blocks(plan)
        self.at = {label: b for b, (label, _, _) in enumerate(self.blocks)}
        self.order = {label: list(range(self.blocks[self.at[label]][2])) for label in labels(target)}
        lines = [line for _, units, _ in self.blocks for unit in units for line in unit]
        heads = {m[2] for line in lines if (m := arm.BRANCH.fullmatch(line))}
        self.place = {label: -1 for label in self.order if label in heads}
        self.form = collections.defaultdict(int)
        self.clashes, self.code = {}, loaded(b"")
        pool, rows = b"", []
        for _, units, _ in self.blocks:
            names = {}
            for line in itertools.chain.from_iterable(units):
                code, fields = target.encoding(line, len(rows))
                own = [names.setdefault(w, len(names) + (w[1] == "V") * 65536) for w in fields]
                writes, reads = target.touched(line) if target.homes else ([], [])
                masks = [sum({1 << target.homes[p] for p in part if p in target.homes}) for part in (reads, writes)]
                jump = arm.BRANCH.fullmatch(line)
                rows.append([len(pool), len(code), *(own + [-1] * 4)[:4], *[*fields.values(), 0, 0, 0, 0][:4], *masks])
                rows[-1] += [line.startswith("ld"), self.at[jump[2]] if jump else -1]
                pool += code
        self.pool, self.rows = ctypes.create_string_buffer(pool), numbers(rows)

    def choice(self, unit):
        found = re.search(r"//(\d+),(\d)", unit[0])
        return (int(found[1]), int(found[2])) if found else (None, 0)

    def units(self, b):
        label, units, _ = self.blocks[b]
        order = self.order.get(label, [])
        ordered = [units[i] for i in (*order, *range(len(order), len(units)))]
        return [u for u in ordered if (c := self.choice(u))[0] is None or self.form[label, c[0]] == c[1]]

    def clash(self, label):
        """The pairs of units that keep their order. The two forms of a step are never there together."""
        if label not in self.clashes:
            _, units, count = self.blocks[self.at[label]]
            parts = []
            for unit in units[:count]:
                writes, reads = (sum(part, []) for part in zip(*map(self.target.touched, unit)))
                words = [{p for p in part if isinstance(p, str)} for part in (writes, writes + reads)]
                parts.append((*words, *([p for p in part if isinstance(p, tuple)] for part in (writes, writes + reads))))
            self.clashes[label] = {
                (i, k)
                for (i, (w1, t1, s1, m1)), (k, (w2, t2, s2, m2)) in itertools.combinations(enumerate(parts), 2)
                if (w1 & t2 or w2 & t1 or any(arm.overlap(a, b) for x, y in ((s1, m2), (s2, m1)) for a in x for b in y))
                and (self.choice(units[i])[0], 1 - self.choice(units[i])[1]) != self.choice(units[k])
            }
        return self.clashes[label]

    def arrange(self, group, rank):
        """Orders the blocks of the group by rank, where no unit ranks after one that waits for it."""
        count = min(len(self.order[label]) for label in group)
        rank = [rank.get(i, math.inf) for i in range(count)]
        for i, k in sorted(set().union(*map(self.clash, group)), reverse=True):
            if k < count:
                rank[i] = min(rank[i], rank[k])
        for label in group:
            self.order[label] = sorted(range(count), key=lambda i: (rank[i], i)) + self.order[label][count:]

    def weave(self, group):
        """Spreads each kind of instruction evenly over the block. A load comes when it is needed."""
        kinds = [self.target.kind(unit[0]) for unit in self.blocks[self.at[group[0]]][1]]
        seen, total = collections.Counter(), collections.Counter(kinds)
        rank = {}
        for i in self.order[group[0]]:
            seen[kinds[i]] += 1
            if kinds[i] != "ld":
                rank[i] = seen[kinds[i]] / total[kinds[i]]
        self.arrange(group, rank)

    def follow(self, other):
        """Takes the orders and places of a layout under another plan."""
        self.place = dict(other.place)
        for label in self.order:
            self.arrange([label], matched(self.blocks[self.at[label]][1], other.units(other.at[label])))

    def call(self, function, groups, calls, *rest):
        """Calls anneal.c with the blocks of groups free to change, and takes the state back."""
        state, orders, choices, places, knobs, tables = [], {}, {}, {}, [], []
        for group in [*groups, *([label] for label in self.order if not any(label in g for g in groups))]:
            count = min(len(self.order[label]) for label in group)
            orders |= dict.fromkeys(group, (len(state), count))
            state += self.order[group[0]][:count]
            steps = sorted({self.choice(u)[0] for u in self.blocks[self.at[group[0]]][1]} - {None})
            choices |= {(label, k): len(state) + k for label in group for k in steps}
            state += [self.form[group[0], k] for k in steps]
            if group in groups:
                tables.append(ctypes.create_string_buffer(count * count))
                for i, k in set().union(*map(self.clash, group)):
                    if k < count:
                        tables[-1][i * count + k] = tables[-1][k * count + i] = 1
                first = len(knobs)
                knobs += [[0, *orders[group[0]], self.at[group[0]], ctypes.addressof(tables[-1])]] * count
                knobs += [[1, choices[group[0], k], 0, first, 0] for k in steps]
        for label, place in self.place.items():
            places[label] = len(state)
            knobs += [[2, len(state), 0, 0, 0]] * any(label in group for group in groups)
            state.append(place)
        units, blocks, at = [], [], 0
        for label, own, _ in self.blocks:
            blocks.append([len(units), len(own), *orders.get(label, (-1, 0)), places.get(label, -1)])
            for unit in own:
                k, form = self.choice(unit)
                units.append([at, len(unit), choices.get((label, k), -1), form])
                at += len(unit)
        parts = [self.pool, self.rows, *map(numbers, (units, blocks, knobs)), arguments(calls)]
        job = numbers([map(ctypes.addressof, parts), [len(blocks), len(knobs), len(calls), len(state), self.target.spare]])
        state = (ctypes.c_int * len(state))(*state)
        result = function(job, state, *rest)
        for label, (at, count) in orders.items():
            self.order[label][:count] = state[at : at + count]
        self.form.update({key: state[at] for key, at in choices.items()})
        self.place = {label: state[at] for label, at in places.items()}
        return result

    def fit(self, groups, limit):
        return self.call(LIBRARY.fit, groups, [], ctypes.c_double(limit)) == 0

    def anneal(self, groups, calls, limit, heat=WARM):
        return self.call(LIBRARY.anneal, groups, calls, ctypes.c_double(limit), ctypes.c_double(heat))

    def bytes(self):
        return ctypes.string_at(self.code, self.call(LIBRARY.lay, [], [], self.code, -1))


def arguments(calls):
    return numbers([BASE + v - AT if v >= AT else v for v in (*call, *[0] * 8)[:8]] for call in calls)


def timing(calls):
    """A job that holds only calls."""
    held = arguments(calls)
    job = numbers([[0] * 5 + [ctypes.addressof(held), 0, 0, len(calls), 0, 0]])
    job.held = held
    return job


def loaded(code):
    """Memory that can be run, with the code."""
    room = (ctypes.c_char * 65536).from_buffer(mmap.mmap(-1, 65536, mmap.MAP_PRIVATE, 7))
    ctypes.memmove(room, code, len(code))
    LIBRARY.flush(room, len(code))
    return room


def fill():
    """Fixed random contents, with counts of shifts below 64."""
    ctypes.memmove(MEMORY, random.Random(0).randbytes(len(MEMORY)), len(MEMORY))
    ctypes.memmove(BASE + COUNTS - AT, numbers([random.Random(0).choices(range(1, 64), k=80)]), 640)


def outcome(job, code):
    fill()
    LIBRARY.run(job, code, 1)
    return MEMORY.raw


def planned(layout, groups, calls, limit):
    """Anneals over plans. Where there is an order, both sides get a short search of it first."""
    target, job, start, tried = layout.target, timing(calls), time.time(), 0
    best, short = layout, min(limit / 40, 2) * bool(groups)
    while (left := 1 - (time.time() - start) / limit) > 0:
        if not (plan := target.mutated(layout.plan)):
            continue
        other = Layout(target, plan)
        other.follow(layout)
        if other.fit(groups, short):
            tried += 1
            for side in (other, layout):
                side.anneal(groups, calls, short / 2)
                side.bytes()
            LIBRARY.settle(job, best.code, tried == 1)
            if LIBRARY.long_duel(job, layout.code, other.code) < 1 + 2 * WARM * left * random.expovariate(1):
                layout = other
                if LIBRARY.long_duel(job, best.code, layout.code) < 1:
                    best = layout
    return best, tried


def together(layout, stage, limit, shared, side):
    """Takes turns with a run on another processor, through files in the folder shared, empty at first."""
    target, (groups, calls), most = layout.target, STAGES[ARCH][layout.target.name][stage], 4000
    held, behind, offers = (ctypes.c_int * 8192)(), ctypes.c_double(), (ctypes.c_double * (3 * most))()
    start, count, total = time.time(), -1, 0
    for step in itertools.count():
        path = shared / f"{target.name}.{stage}.{step}"
        if step % 2 == side:
            count = layout.call(LIBRARY.turn, groups, calls, held, ctypes.byref(behind), offers, count, most, ctypes.c_double(1.5))
            last, total = not side and time.time() > start + limit, total + count
            message = (repr(layout.plan), last, held[:], behind.value, offers[: 3 * count])
            path.with_suffix(".new").write_text(json.dumps(message))
            path.with_suffix(".new").rename(path)
        else:
            while not path.exists():
                time.sleep(0.05)
            plan, last, held[:], behind.value, given = json.loads(path.read_text())
            path.unlink()
            offers[: len(given)], count = given, len(given) // 3
            if not step:
                layout = Layout(target, ast.literal_eval(plan))
            if last:
                layout.call(lambda job, state: ctypes.memmove(state, held, ctypes.sizeof(state)), groups, calls)
        if last:
            return layout, total


def started(name, refine):
    target = (Arm if ARCH == "aarch64" else X86)(name, refine)
    layout = Layout(target, target.plan)
    if refine:
        orders, places = target.given()
        layout.order = {label: orders[label] for label in layout.order}
        layout.place |= places
    return layout


def alone(layout, stages, seconds, seen):
    moves = 0
    for groups, calls in stages:
        limit, own = seconds / len(stages), set(itertools.chain(*groups))
        plans = layout.target.planned in ("", *own)
        moves += layout.anneal(groups, calls, limit / (1 + plans), WARM if own <= seen else HOT)
        if plans:
            layout, tried = planned(layout, groups, calls, limit / 3 if groups else limit)
            moves += tried + layout.anneal(groups, calls, limit / 6)
        seen |= own
    return layout, moves


def search(name, seconds, refine, shared, side):
    LIBRARY.begin(random.getrandbits(63))
    fill()
    if not STAGES[ARCH][name][0][0]:
        shared = side = None
    layout, stages, moves, done = started(name, refine), STAGES[ARCH][name], 0, set()
    for group in (group for groups, _ in stages for group in groups):
        if not refine and group[0] not in done:
            done |= set(group)
            layout.weave(group)
            assert layout.fit([group], 600), f"{name}: no order of {group} fits the registers"
    first = loaded(layout.bytes())
    apart = [stage for stage in stages if ROUNDS not in stage[0]]
    share = 1 if not shared else 0 if refine else 1 / 3
    if seconds * share and not side:
        layout, moves = alone(layout, apart if refine else stages, seconds * share, set(layout.order) - done)
    for stage in apart if shared else []:
        layout, more = together(layout, stages.index(stage), seconds * (1 - share) / len(apart), shared, side)
        moves += more
    found = layout.bytes()
    with open(FOLDER / "lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        subprocess.run([sys.executable, layout.target.save(layout)], check=True)
        assert assemble(source(FOLDER, name, ARCH), ARCH)[0] == found, f"{name}: the generator writes other code"
    crate = loaded(assemble(source(CRATE, name, ARCH), ARCH)[0])
    for calls in {id(calls): calls for _, calls in stages}.values():
        job = timing(calls)
        assert outcome(job, crate) == outcome(job, layout.code) == outcome(job, first), f"{name}: another result"
        trials = []
        for trial in range(15):
            LIBRARY.settle(job, crate, trial == 0)
            ratios = [LIBRARY.long_duel(job, crate, code) for code in (first, layout.code)]
            trials.append((LIBRARY.cycles_of(job, crate) / len(calls), *ratios))
        cycles, *ratios = map(statistics.median, zip(*sorted(trials)[:5]))
        blocks = ",".join(dict.fromkeys(label for groups, c in stages if c is calls for g in groups for label in g))
        line = "{} {} crate {:.0f} start {:.3f} found {:.3f} moves {}"
        print(line.format(name, blocks or "plan", cycles, *ratios, moves), flush=True)


def check():
    """The crate's orders keep the dependences, and laid out here they give the crate's bytes."""
    global ARCH
    for ARCH, names in STAGES.items():
        for name in names:
            layout = started(name, True)
            assert layout.bytes() == assemble(source(CRATE, name, ARCH), ARCH)[0], name
            for label, order in layout.order.items():
                assert not any((i, k) in layout.clash(label) for k, i in itertools.combinations(order, 2)), name


def library():
    out = HERE / "out/anneal.so"
    if not out.exists() or out.stat().st_mtime < (HERE / "anneal.c").stat().st_mtime:
        out.parent.mkdir(exist_ok=True)
        subprocess.run(["cc", "-O2", "-fPIC", "-shared", HERE / "anneal.c", "-o", out, "-lm"], check=True)
    found = ctypes.CDLL(out)
    for name, kind in (("anneal", ctypes.c_int64), ("long_duel", ctypes.c_double), ("cycles_of", ctypes.c_double)):
        getattr(found, name).restype = kind
    found.begin.argtypes = [ctypes.c_uint64]
    return found


ARCH, LIBRARY = platform.machine(), library()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--refine", action="store_true")
    parser.add_argument("--with", dest="shared", type=pathlib.Path)
    parser.add_argument("--second", action="store_true")
    parser.add_argument("--seconds", type=float, default=600)
    parser.add_argument("out", nargs="?", type=pathlib.Path)
    parser.add_argument("routines", nargs="*")
    options = parser.parse_intermixed_args()
    if options.check:
        generators(CRATE)
        sys.exit(check())
    if not options.out:
        parser.error("OUT is missing")
    if unknown := set(options.routines) - set(STAGES[ARCH]):
        parser.error(f"no routine {min(unknown)} on {ARCH}")
    if options.second and not options.shared:
        parser.error("--second needs --with")
    for part in ("frodo/asm", "keccak/asm"):
        if not (options.out / part).exists():
            shutil.copytree(CRATE / part, options.out / part)
    generators(options.out.resolve())
    model = re.search(r"Model name: *(.*)", subprocess.check_output("lscpu", text=True))[1]
    print(f"# {model} seconds {options.seconds:.0f}", flush=True)
    workers = []
    features = pathlib.Path("/proc/cpuinfo").read_text().split()
    for name in options.routines or [n for n in STAGES[ARCH] if NEEDS.get(n, features[0]) in features]:
        given = (name, options.seconds, options.refine, options.shared, options.second)
        workers.append(multiprocessing.get_context("fork").Process(target=search, args=given))
        workers[-1].start()
    for worker in workers:
        worker.join()
    sys.exit(any(worker.exitcode for worker in workers))
