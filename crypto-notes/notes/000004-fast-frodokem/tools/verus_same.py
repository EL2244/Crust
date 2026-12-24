"""Compares the assembly of two builds of the crate: the one that Verus reads, with its ghost code
erased, and the one that plain rustc compiles. Fails unless every function and every constant of
the plain build is in the other with the same instructions or bytes.

Names are compared demangled, local labels by their order in a function, and anonymous
constants by their contents.

Usage: verus_same.py VERUS.s PLAIN.s
"""

import hashlib
import re
import subprocess
import sys

SYMBOL = re.compile(r"(?<![A-Za-z0-9])_R[A-Z][0-9A-Za-z_]+")
LOCAL = re.compile(r"\.L[\w.$]+|GCC_except_table\d+")
LABEL = re.compile(r"^([\w.$]+):")
SKIPPED = re.compile(r"\s*\.(cfi_|file|ident|globl|hidden|weak|type|size|section|text|prefalign|addrsig)")


def items(path: str) -> dict[str, list[str]]:
    """The lines under each section directive, by the first label there."""
    found: dict[str, list[str]] = {}
    name = None
    for line in open(path):
        line = line.rstrip()
        if re.match(r"\s*\.(section|text|pushsection|popsection)\b", line):
            name = None
        label = LABEL.match(line)
        if label and (name is None or label[1].startswith((".Lanon", ".LCPI"))):
            name = label[1]
            found[name] = []
        elif name is not None and line and not SKIPPED.match(line):
            found[name].append(line)
    return found


def normal(path: str) -> dict[str, list[str]]:
    raw = items(path)
    symbols = sorted(set(SYMBOL.findall(open(path).read())))
    shown = subprocess.run(["c++filt"], input="\n".join(symbols), capture_output=True, text=True, check=True)
    names = {s: re.sub(r"\[[0-9a-f]+\]", "", d) for s, d in zip(symbols, shown.stdout.split("\n"))}
    if any(d.startswith("_R") for d in names.values()):
        sys.exit("c++filt does not demangle the names")
    done: dict[str, list[str]] = {}

    def text(name: str) -> list[str]:
        if name not in done:
            done[name] = ["(cycle)"]
            order: dict[str, str] = {}

            def local(found: re.Match[str]) -> str:
                if found[0] in raw:
                    return "#" + hashlib.sha256("\n".join(text(found[0])).encode()).hexdigest()[:16]
                return order.setdefault(found[0], f".L{len(order)}")

            done[name] = [SYMBOL.sub(lambda s: names[s[0]], LOCAL.sub(local, line)) for line in raw[name]]
        return done[name]

    named = [(SYMBOL.sub(lambda s: names[s[0]], n), text(n)) for n in raw if not LOCAL.match(n)]
    if len(dict(named)) != len(named):
        sys.exit(f"{path} has two items of one name")
    return dict(named)


def main(verus: str, plain: str) -> int:
    read, built = normal(verus), normal(plain)
    differ = [name for name in built if read.get(name) != built[name]]
    for name in differ:
        print("differs:" if name in read else "absent:", name)
    print(f"{len(built) - len(differ)} of {len(built)} items are the same, {sum(map(len, built.values()))} lines")
    return 1 if differ or not built else 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
