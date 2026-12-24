#!/usr/bin/env python3
"""Lists the places that Memcheck reported, by kind and by the innermost line of the workspace.

Use: report.py ROOT PROGRAM REPORT.xml OUTPUT    PROGRAM is linked at fixed addresses.
It prints one line for each place: kind, file:line, function, and the call from outside the file.
Kinds: branch, index, division, float (an operation in floating point or a place in libm, whoever calls it), output
(a secret reached a system call), outside (inside a crate from crates.io or note 000002's fastp, for a reader to judge),
and overflow (a test for overflow that never fired; counted alone).
freed names a heap block that held secret bytes when a library (a file under src/, but the harness) freed it. Such
blocks that the program freed are listed by the line that made them: handed if a library made the block, held if the
program made it for values of a named type, which it dropped there or moved out, and own otherwise or if it is the
old block of a vector that the program made and then grew or shrank. stack counts the secret bytes that steps of
parties and of the coordinator left in dead frames (rounded up to whole words of 8), with their greatest depth.
registers counts those in the general registers with the flags and in the vector registers when a step returns.
A last line lists the calls that opened a secret. It exits 1 if one of the first five kinds occurs, or if nothing
showed but blocks that the program freed.
"""
import os
import re
import subprocess
import sys
import xml.etree.ElementTree as tree

root, program, report, output = sys.argv[1:5]
root = root.rstrip("/") + "/"


def objdump(*options):
    return subprocess.run(["objdump", *options, program], capture_output=True, text=True, check=True).stdout


code, order, names = {}, [], {}
for line in objdump("-d", "--no-show-raw-insn", "-C").splitlines():
    if found := re.match(r" *([0-9a-f]+):\s+(.*)", line):
        code[int(found[1], 16)] = (len(order), found[2])
        order.append(found[2])
    elif found := re.match(r"([0-9a-f]+) <(.*)>:", line):
        names[int(found[1], 16)] = found[2]

# Libraries call through a table of addresses, which the linker has filled.
table = {}
for line in objdump("-s", "-j", ".got").splitlines():
    if found := re.match(r" ([0-9a-f]+) ((?:[0-9a-f]{8} ){1,4})", line):
        table.update(enumerate(bytes.fromhex(found[2]), int(found[1], 16)))


def reaches_overflow_panic(start, jumps=2):
    """Whether the code from this instruction on calls a panic for overflow before any other jump or call."""
    for text in order[start : start + 200]:
        if jumps and (found := re.match(r"(?:jmp|b)\s+([0-9a-f]+) ", text)):
            return reaches_overflow_panic(code.get(int(found[1], 16), (len(order),))[0], jumps - 1)
        if found := re.match(r"call +\*.*# ([0-9a-f]+)", text):
            entry = bytes(table.get(int(found[1], 16) + i, 0) for i in range(8))
            text = "call " + names.get(int.from_bytes(entry, "little"), "")
        if re.match(r"j|ret|call|ud2|(brk|b|bl|blr|br|b\.\w+|[ct]bn?z)\s", text):
            return "panic" in text and "overflow" in text
    return False


def kind_of(error, frames, ours):
    kind = error.findtext("kind")
    top = frames[0]
    place, text = len(order), ""
    if top.findtext("obj", "").endswith(program.split("/")[-1]):
        place, text = code.get(int(top.findtext("ip"), 16), (place, text))
    if kind == "ClientCheck":
        return "freed" if any("dealloc" in f.findtext("fn", "") for f in frames[:4]) else "opened"
    if kind == "SyscallParam":
        return "output"
    # Code for floats that is written in integers shows by its branches.
    inner = frames[: frames.index(ours[0])] if ours else frames
    places = " ".join(f.findtext("obj", "") + " " + path(f) for f in inner)
    if error.findtext("what", "").endswith("size 754") or re.search(r"/libm[-./]", places):
        return "float"
    if re.match(r"[isu]?div", text):
        return "division"
    if kind == "UninitCondition":
        jump = re.match(r"(?:j[a-z]+\s+|b\.\w+\s+|[ct]bn?z\s.*, )([0-9a-f]+)", text)
        ways = [code.get(int(jump[1], 16), (len(order),))[0], place + 1] if jump else []
        return "overflow" if any(reaches_overflow_panic(way) for way in ways) else "branch"
    return "index" if kind == "UninitValue" else kind


def path(frame):
    return (frame.findtext("dir", "") + "/" + frame.findtext("file", "")).replace(root, "")


def own_lines(stack):
    frames = [f for f in stack.findall("frame") if (f.findtext("dir", "") + "/").startswith(root)]
    return [f for f in frames if not path(f).startswith("code/common/ct/src/") and "/registry/src/" not in path(f)]


def outside(frame):
    """The assembly of fastp has no lines, and shows by its names."""
    return re.search(r"/registry/src/|/000002-[^/]*/code/small/", path(frame)) or re.match(r"rust(_\d+){3}_fastp_", frame.findtext("fn", ""))


def in_library(frame):
    return "/src/" in path(frame) and not path(frame).startswith("code/common/harness/")


def line_of(frames):
    return f"{os.path.normpath(path(frames[0]))}:{frames[0].findtext('line')}" if frames else "(no line of the workspace)"


def dropped_by_program(error, inner):
    """The kind, the line that made the block and the type that held it, for a block that no library freed."""
    birth = error.findall("stack")[1] if "alloc'd" in error.findtext("auxwhat", "") else tree.Element("stack")
    made = own_lines(birth)
    calls = [f.findtext("fn", "") for f in inner]
    # The code that drops a value bears the name of its type, from the block outwards.
    forms = r"drop(?:_glue|_in_place)?(?:::)?<(.*)>$|^<(.*) as core::ops::drop::Drop>::drop$|^<(.*)>::drop_slow$"
    types = [next(filter(None, found.groups())) for call in calls if (found := re.search(forms, call))]
    # A drop that ends in a jump leaves no frame, so the first call that names a type where the block was made counts too.
    forms = r"\w+<(.*)>$|<alloc::[\w:]+<(.*?)> as |<alloc::[\w:]+<(.*)>>::\w+$"
    making = birth.findall("frame")[: birth.findall("frame").index(made[0]) if made else None]
    making = [next(filter(None, found.groups())) for f in making if (found := re.match(forms, f.findtext("fn", "")))]
    making = [t for t in making if not re.fullmatch(r"\w+::\w+::(Global|System|Freed)", t)]
    element = re.sub(r", core::iter::.*", "", making[0]) if making else ""
    standard = {"alloc", "core", "std", "hashbrown"}
    named = [t for t in (types[:1] or [element]) + types[1:] if set(re.findall(r"(?<![\w:])(\w+)::", t)) - standard]
    name = re.sub(r", &?alloc::alloc::Global|\b(?:alloc|core|std|hashbrown)::(?:\w+::)*", "", (named + types + [element])[0])
    if made and in_library(made[0]):
        return "handed", line_of(made), name
    moved = any("realloc" in call for call in calls)
    return "held" if named[:1] == (types[:1] or [element]) and not moved else "own", line_of(made), name


def errors():
    """The report can pass 100 MB, so each error is dropped once it is read."""
    for _, element in tree.iterparse(report):
        if element.tag == "error":
            yield element
            element.clear()


places, dropped = set(), {}
lines = open(output, errors="replace").read().splitlines()
# A stock Memcheck marks fresh stack as undefined, so that padding in a freed block looks like a secret.
exact = "stacks are kept" in lines
for error in errors():
    if error.findtext("kind").startswith("Leak_"):
        continue
    frames = error.find("stack").findall("frame")
    ours = own_lines(error.find("stack"))
    kind = kind_of(error, frames, ours)
    loader = not ours or "/ld-linux" in frames[0].findtext("obj", "")  # stale words may pass for callers of the loader
    if loader and (error.findtext("kind").startswith("Invalid") or "unaddressable" in error.findtext("what", "")):
        continue  # the loader uses the stack before the program marks it as written
    if kind == "freed" and not exact:
        continue
    if kind == "freed" and not (ours and in_library(ours[0])):
        block = dropped_by_program(error, frames[: frames.index(ours[0])] if ours else frames)
        dropped.setdefault(block, set()).add(line_of(ours))
        continue
    if not ours:
        # Assembly with no records of its frames hides its callers.
        kind = "outside" if kind in ("branch", "index", "division") and outside(frames[0]) else kind
        places.add((kind, "(no line of the workspace)", frames[0].findtext("fn", "?"), ""))
        continue
    origin = " ".join(text.text or "" for text in error.findall("auxwhat"))
    first = ours[0]
    inner = frames[: frames.index(first)]
    if kind not in ("overflow", "output", "opened", "freed", "float") and any(map(outside, inner)):
        kind = "outside"
    callers = [f for f in ours if path(f) != path(first) and not path(f).startswith("code/common/harness/")]
    caller = f"from {path(callers[0])}:{callers[0].findtext('line')}" if callers else ""
    # The last stack, if Memcheck tracked origins, shows where one of the secrets behind the value was marked.
    marked = "client request" in origin
    for stack in error.findall("stack")[-1:] if marked else []:
        marks = [f for f in stack.findall("frame") if (f.findtext("dir", "") + "/").startswith(root)]
        marks = [f for f in marks if not path(f).startswith(("code/common/harness/", "code/common/ct/src/"))]
        caller += f"  secret of {path(marks[0])}:{marks[0].findtext('line')}" if marks else ""
    places.add((kind, f"{path(first)}:{first.findtext('line')}", first.findtext("fn", "?")[:80], caller))

opened = sorted({f"{place[1]}({re.sub(r'<.*>', '', place[2]).split('::')[-1]})" for place in places if place[0] == "opened"})
for place in sorted(place for place in places if place[0] not in ("overflow", "opened")):
    print("    " + "  ".join(place).rstrip())
for (kind, made, name), lines_that_free in sorted(dropped.items()):
    print(f"    {kind}  {made}  {name[:80] or '?'}  freed at " + " ".join(sorted(lines_that_free)))
count = sum(place[0] == "overflow" for place in places)
if count:
    print(f"    overflow  {count} places")
for kind, form in ("stack", "bytes/depth"), ("registers", "general/vector"):
    left = {}
    for found in filter(None, (re.fullmatch(kind + r" (\d+) (\d+) (\d+) (\d+)", line) for line in lines)):
        phase, step, one, two = map(int, found.groups())
        left[phase, step] = tuple(map(max, left.get((phase, step), (0, 0)), (one, two)))
    for phase in sorted({phase for phase, _ in left}):
        # The meter counts the coordinator's phases from 1000.
        name = ("keygen", "offline", "online", "reshare")[phase % 1000] if phase % 1000 < 4 else f"phase {phase}"
        name = f"coordinator:{name}" if phase >= 1000 else name
        steps = [f"{step}:{one}/{two}" for (other, step), (one, two) in sorted(left.items()) if other == phase]
        print(f"    {kind}  {name}, step:{form}  " + " ".join(steps))
if opened:
    print("    opened  " + " ".join(opened))
elif not places:
    print("    nothing  no secret was opened, so the run shows nothing")
sys.exit(not places or any(place[0] not in ("overflow", "outside", "opened", "freed") for place in places))
