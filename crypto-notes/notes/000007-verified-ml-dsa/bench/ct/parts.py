#!/usr/bin/env python3
"""parts.py SET OUT: writes what calls the procedures of classes.py alone.  A call takes a frame, as in the binaries: the callbacks, then a word
for each argument.  OUT/parts.h lists the operations, and parts-x64.s, parts-plain.s, parts-a64.s, parts-mac.s and parts.c are the code with these calls added."""
import os, re, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../../../tools/ct")
import classes

set, out = sys.argv[1:]
code = f"{HERE}/../../code/{set}"
source = open(code + "/c/mldsa.c").read()
table, x64, a64, c = [], [], [], []
for op, (name, args, script) in classes.procedures(set).items():
    result, params = re.search(rf"^static (?:MLDSA_APART )?(\w+) p_{name}\((.*)\) {{$", source, re.M).groups()
    params = params.split(", ")
    io = params[0].endswith("*io")
    params = [p for p in params[io:] if not p.endswith("_len")]
    rows, names, in_c = [], [], ["(void *)f[0]"] * io
    for arg, param in zip(args, params, strict=True):
        bits, pointer, fixed = re.fullmatch(r"(?:const )?uint(\d+)_t (\*)?(?:restrict )?\w+(?:\[(?:restrict )?(\d+)\])?", param).groups()
        word, _, count = arg.partition("*")
        at, size = len(rows) + 1, int(fixed or count or 0) * int(bits) // 8
        kind = "VALUE" if word.isdigit() else "WORD" if not size else {"-": "OUT", "matrix": "MATRIX", "ramp": "RAMP", "public": "PUBLIC"}.get(word, "IN")
        rows.append(f"{{{kind}, {word if kind == 'VALUE' else size or 8}}}")
        names += [f"{word.capitalize()}{at}:{size or 8}"] * (kind in ("IN", "WORD"))
        in_c.append(word if kind == "VALUE" else f"f[{at}]" if kind == "WORD" else f"(void *)f[{at}]")
        if pointer:
            rows.append(f"{{VALUE, {count}}}"), in_c.append(count)
    table.append(f'PART({op}, "{",".join(names)}", "{script}", {result != "void":d}, {", ".join(rows)})')
    x64.append(f".globl call_{op}\ncall_{op}: lea m_{name}(%rip), %rsi; jmp enter")
    a64.append(f".globl call_{op}\ncall_{op}: adr x1, m_{name}\n\tb enter")
    call = f"p_{name}({', '.join(in_c)})"
    c.append(f"uint64_t call_{op}(uint64_t *f) {{ " + (f"{call}; return 0; }}" if result == "void" else f"return {call}; }}"))

write = lambda f, *text: open(f"{out}/{f}", "w").write("\n".join(text) + "\n")
write("parts.h", *table)
write("parts-x64.s", f'.include "{code}/x64/image.s"', ".text", *x64, f'.include "{HERE}/enter-x64.s"')


def plain(m):
    """A control: each reload through xmm15 (movq xmm15, m; movq r, xmm15) becomes mov r, m and a nop of the same length."""
    direct = lambda x: bytes([0x48 | x[3][0] % 2 * 4 | x[1][0] % 2, 0x8B, x[2][0] & 0xC7 | x[4][0] % 8 * 8]) + x[2][1:] + bytes([15, 31, 128, 0, 0, 0, 0])
    pair = rb"(?s)\xF3([\x44\x45])\x0F\x7E([\x38-\x3B\x3E\x3F]|[\x78-\x7B\x7D-\x7F].|[\xB8-\xBB\xBD-\xBF]....)\x66([\x4C\x4D])\x0F\x7E([\xF8-\xFF])"
    return "\t.byte " + ",".join(map(str, re.sub(pair, direct, bytes(map(int, re.findall(r"\d+", m[0])))))) + "\n"


write("plain.s", re.sub(r"(\t\.byte .*\n)+", plain, open(code + "/x64/image.s").read()))
write("parts-plain.s", f'.include "{out}/plain.s"', ".text", *x64, f'.include "{HERE}/enter-x64.s"')
write("parts-a64.s", f'.include "{code}/a64/image.s"', ".text", *a64, f'.include "{HERE}/enter-a64.s"')
macho = re.sub(r"(?ms)^\t\.type[^\n]*\n|^\t\.section.*", "", open(code + "/a64/image.s").read()) + "\n".join(a64)
write("parts-mac.s", re.sub(r"\b(mldsa|call)_", r"_\1_", macho), open(HERE + "/enter-a64.s").read())
write("parts.c", f'#include "{code}/c/mldsa.c"', *c)
