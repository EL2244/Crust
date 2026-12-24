#!/usr/bin/env python3
"""Write each x86-64 routine but sha3_keccak_f1600_x1_avx512 as a program of Proof/X86/WideProg.lean, or with --check compare.

The term of an instruction is read from the text of the .s file, not from its bytes, and Lean's kernel
checks that the decoder gives it for the bytes of Gen/. So an error here fails the build.
"""

import collections
import re
import sys

from common import LEAN, NOTE, Failure, assemble, paragraph, write

SCRIPT = "tools/programs.py"
SOURCES = {f"frodo_{path.stem}": path for path in sorted(NOTE.glob("code/src/frodo/asm/x86_64/*.s"))} | {
    path.stem: path for path in sorted(NOTE.glob("code/src/keccak/asm/x86_64/*.s")) if "avx512" not in path.stem
}
ROUTINES = LEAN / "Proof/X86/Routines"
NAMES = "ax cx dx bx sp bp si di".split()
GPR = {f"r{name}": i for i, name in enumerate(NAMES)} | {f"r{i}": i for i in range(8, 16)}
GPR32 = {f"e{name}": i for i, name in enumerate(NAMES)} | {f"r{i}d": i for i in range(8, 16)}
VECTOR = {"x": ("X", "M128"), "y": ("Y", "M256"), "z": ("Z", "M512")}
# The instructions whose memory operand does not have the size of their registers.
SIZES = {
    "vpbroadcastw": "M16", "vpbroadcastd": "M32", "vpbroadcastq": "M64",
    "vmovq": "M64", "vpinsrq": "M64",
    "vbroadcasti128": "M128", "vbroadcasti32x4": "M128", "vextracti32x4": "M128",
    "vextracti128": "M128", "vinserti128": "M128",
}  # fmt: skip
MEMORY = re.compile(r"(\d*)\(%(\w+)(?:,%(\w+)(?:,([1248]))?)?\)")
PUT = re.compile(r"mov %(?P<r>\w+), (?P<at>\d+)\(%rsp\)")
GET = re.compile(r"vpbroadcastq (?P<at>\d+)\(%rsp\), %xmm(?P<x>\d+) vmovq %xmm(?P=x), %(?P<r>\w+)")


def address(text: str) -> str:
    """The Lean term of an address."""
    match = MEMORY.fullmatch(text)
    if match is None:
        raise Failure(f"{text}: an address that the script does not read")
    disp, base, index, scale = match.groups()
    if index is None:
        return f"(A {GPR[base]} {disp or 0})"
    return f"(AX {GPR[base]} {GPR[index]} {int(scale or 1).bit_length() - 1} {disp or 0})"


def lean(text: str, length: int) -> str:
    """The Lean term of an instruction of `length` bytes."""
    name, _, rest = text.partition(" ")
    args = [part.strip() for part in re.split(r",(?![^()]*\))", rest)][::-1] if rest else []
    widths = [VECTOR[arg[1]][1] for arg in args if arg[2:4] == "mm"]
    size = SIZES.get(name, (*widths, "M64")[0])
    short = name[0] == "v" or name == "rorx" or length <= 4
    bits = 64 if name == "movabs" else 8 if short and name != "mov" else 32

    def place(arg: str) -> str:
        if arg[0] == "$":
            return f"(Imm{bits} {arg[1:]})"
        if arg[2:4] == "mm":
            return f"({VECTOR[arg[1]][0]} {arg[4:]})"
        if arg[0] == "%":
            return f"(R {GPR[arg[1:]]})" if arg[1:] in GPR else f"(E {GPR32[arg[1:]]})"
        return address(arg) if name == "lea" else f"(InMem {size} {address(arg)})"

    return " ".join([name.removesuffix("abs").upper(), *map(place, args)])


def nested(items: list[str]) -> str:
    """The programs in turn."""
    text = items[-1]
    for item in reversed(items[:-1]):
        text = f".seq ({item}) <|\n{text}"
    return text


def program(name: str) -> tuple[bytes, str, dict[str, list[str]]]:
    """The bytes of a routine, the term of its program, and its lists of instructions."""
    path = SOURCES[name]
    whole, starts = assemble(path, "x86_64")
    code = [whole[a:b] for a, b in zip(starts, [*starts[1:], len(whole)], strict=True)]
    lines = [" ".join(line.split()) for line in path.read_text(encoding="utf-8").split("\n")]
    lines = lines[lines.index("endbr64") + 1 : lines.index("ret")]
    lines = [line for line in lines if not line.startswith(".cfi")]
    # Without a line "// slots N", every word from the stack pointer is a slot.
    slots = next((int(line.split()[2]) for line in lines if line.startswith("// slots ")), 512)
    sizes = iter(map(len, code[1:]))
    lists: dict[str, list[str]] = {}
    # Each open block: what closes it, where it starts, and its programs.
    stack: list[tuple[str, int, list[str]]] = [("", 0, [])]
    offset, named, run = 0, None, []

    def close(closer: str, shape: str) -> None:
        opened, start, items = stack.pop()
        if opened != closer:
            raise Failure(f"{name}: {closer} closes {opened}")
        body = "\n".join(f"  {line}" for line in nested(items).split("\n"))
        stack[-1][2].append(f"{shape.format(start, offset)}\n{body}".lstrip())

    for at, line in enumerate([*lines, "// end"]):
        slot = PUT.fullmatch(line) or GET.fullmatch(" ".join(lines[at : at + 2]))
        if at > 0 and GET.fullmatch(" ".join(lines[at - 1 : at + 1])):
            offset += next(sizes)
            continue
        slot = slot if slot and int(slot["at"]) < 8 * slots else None
        if not (slot or line[0] in "/.j"):
            size = next(sizes)
            run.append(lean(line, size))
            offset += size
            continue
        if run or named:
            listed = f"frodo_{named}" if named else f"{name}_{len(lists)}"
            if lists.setdefault(listed, run) != run:
                raise Failure(f"{name}: two texts of {listed}")
            stack[-1][2].append(f".run {listed}")
        named, run = line.removeprefix("// part ") if line.startswith("// part ") else None, []
        if slot or line[0] == "j":
            offset += next(sizes)
        if slot:
            r, k = GPR[slot["r"]], int(slot["at"]) // 8
            stack[-1][2].append(f".put {k} {r}" if slot.re is PUT else f".get {r} {k} {slot['x']}")
        elif line == "// {":
            stack.append(("// }", offset, []))
        elif line == "// }":
            close(line, "")
        elif line[0] == "j" and f"{line.split()[1]}:" in lines[:at]:
            close(line, ".loop {} {} <|")
        elif line[0] == "j":
            stack.append((line, offset, []))
        elif line[0] == "." and f"jne {line[:-1]}" in lines[at:]:
            stack.append((f"jne {line[:-1]}", offset, []))
        elif line[0] == ".":
            jump = stack[-1][0].split()[0]
            close(f"{jump} {line[:-1]}", f".skip {str(jump == 'jne').lower()} {{}} {{}} <|")
    return b"".join(code), nested(stack[0][2]), lists


def listed(name: str, run: list[str]) -> str:
    """The definition of a list of instructions."""
    rows = [""]
    for term in run:
        if len(rows[-1]) + len(term) > 96:
            rows.append("")
        rows[-1] += f" {term},"
    body = "\n ".join(rows)[:-1]
    return f"/-- A list of instructions, of length {len(run)}. -/\ndef {name} : List instruction := [\n {body}]\n"


def module(imports: list[str], title: str, about: str, body: str) -> str:
    """A file."""
    head = "".join(f"import {name}\n" for name in imports)
    said = paragraph(f"{about} Written by `{SCRIPT}`.")
    return f"{head}\n/-!\n# {title}\n\n{said}\n-/\n\nnamespace FrodoAsm.X86\n\n{body}\nend FrodoAsm.X86\n"


def generated() -> dict:
    """Each file that the script writes, with its text."""
    programs = {name: program(name) for name in SOURCES}
    uses = collections.Counter(name for _, _, lists in programs.values() for name in lists)
    shared: dict[str, list[str]] = {}
    found = {}
    for routine, (code, term, lists) in programs.items():
        camel = routine.title().replace("_", "")
        arguments = SOURCES[routine].read_text(encoding="utf-8").split("\n")[0].count(",") + 1
        own = []
        for part, run in lists.items():
            if uses[part] == 1:
                own.append(listed(part, run))
            elif shared.setdefault(part, run) != run:
                raise Failure(f"{routine}: two texts of {part}")
        indented = "\n".join(f"  {line}" for line in term.split("\n"))
        found[ROUTINES / f"{camel}Laid.lean"] = module(
            [f"Gen.X86.{camel}", "Proof.X86.Step", "Proof.X86.Routines.FrodoParts"], f"The program of `{routine}`",
            "The program of this routine, and its lists of instructions that are not in "
            "`FrodoParts.lean`.",
            "\n".join(["open Wide\n", *own, "/-- The code between the landing pad and the return. -/\n"])
            + f"def {routine}_prog : prog :=\n{indented}\n\n"
            "/-- The code is the program, and the stack pointer and the arguments decide its addresses and\n"
            "its jumps. -/\n"
            f"theorem {routine}_ok :\n    routine_ok {routine}_tmc {routine}_prog {len(code) - 5} "
            f"{arguments} = true := by\n  decide +kernel\n",
        )  # fmt: skip
    found[ROUTINES / "FrodoParts.lean"] = module(
        ["Proof.X86.WideProg"], "Lists of instructions of FrodoKEM's routines",
        "The lists that several routines have.",
        "\n".join(["open Wide\n", *(listed(part, run) for part, run in sorted(shared.items()))]),
    )  # fmt: skip
    print(f"programs.py: {len(SOURCES)} routines as programs")
    return found


if __name__ == "__main__":
    sys.exit(write(generated()))
