#!/usr/bin/env python3
"""wide.py BINARY: all-paths check of the AVX-512 code (cpu::on_avx512), which memcheck cannot run.

A function passes if no value can move from memory or a vector register into a general register, the flags
or a mask register. Then every address and branch depends on rdi (the address of the state), rsp and constants only.
No other function has AVX-512 instructions, but the one that erases registers. All allowed vector instructions are on Intel's list of instructions with data-independent timing.
"""
import re
import subprocess
import sys

VECTOR = re.compile(r"vmovdq[ua](64)?|vpternlog[dq]|vpro[lr]q|vpxorq?|vpandn?q?|vporq?")
GPR = r"[re][abcd]x|[re][sd]i|[re][sb]p|r(?:8|9|1[0-5])d?"
IMM = r"0x[0-9a-f]+"


def full(r):
    return "r" + r[1:] if r[0] == "e" else r.rstrip("d")


def faults(code):
    """code: (address, instruction) pairs of one function."""
    public, bad, prev = {"rdi", "rsp", "rip"}, [], ""
    for at, ins in code:
        op, _, args = ins.partition(" ")
        args = args.strip()
        if "nop" in ins.split() or ins in ("int3", "ret", "vzeroupper", "xchg ax,ax"):
            ok = True
        elif VECTOR.fullmatch(op):
            # General registers appear in addresses only; no masks, no 512-bit registers.
            inside = " ".join(re.findall(r"\[(.*?)\]", args))
            rest = re.sub(r"(?:[XYQ]M*WORD (?:PTR|BCST) )\[.*?\]", "m", args).split(",")
            ok = all(re.fullmatch(rf"[xy]mm\d+|m|{IMM}", a) for a in rest)
            ok &= set(re.findall(r"[a-z]\w*", re.sub(IMM, "", inside))) <= public
        elif m := re.fullmatch(rf"mov ({GPR}),{IMM}|lea ({GPR}),\[rip\+{IMM}\]|xor ({GPR}),\3", f"{op} {args}"):
            public.add(full(m[1] or m[2] or m[3]))
            ok = True
        elif m := re.fullmatch(rf"(?:add|sub|cmp) ({GPR}),{IMM}", f"{op} {args}"):
            ok = full(m[1]) in public
        elif m := re.fullmatch(r"j(?:b|ne|ae|e|a|be) ([0-9a-f]+)", f"{op} {args}"):
            # Backwards only, so that a register is set on every path to its use; the flags are those just computed.
            ok = code[0][0] <= int(m[1], 16) <= at and prev in ("add", "sub", "cmp")
        else:
            ok = False
        if not ok:
            bad.append(f"{at:x}: {ins}")
        prev = op
    return bad


PLANTED = [
    "mov rax,QWORD PTR [rdi]", "vmovq rax,xmm0", "vpextrq rax,xmm0,0x1", "vptest ymm0,ymm0", "vpcmpeqq k1,ymm0,ymm1",
    "vmovdqu64 ymm0{k1},ymm1", "vmovdqu ymm0,YMMWORD PTR [rsi]", "vmovdqu ymm0,YMMWORD PTR [rdi+rdx*8]",
    "vpgatherqq ymm0,QWORD PTR [rdi+ymm1*8],ymm2", "vmovdqu ymm0,YMMWORD PTR [rdi+ymm1*8]", "cmp rsi,0x1", "add rax,rdx",
    "cmp QWORD PTR [rdi],0x0", "vpbroadcastq ymm0,rsi", "vpmullq ymm0,ymm1,ymm2", "vpxorq zmm0,zmm1,zmm2", "call 10",
    "jb 0", "jmp rax", "pop rcx", "lea rcx,[rsi+0x8]", "xor eax,edx",
]

asm = subprocess.run(["objdump", "-d", "-C", "--no-show-raw-insn", "-M", "intel", sys.argv[1]],
                     capture_output=True, text=True, check=True).stdout
found, rc = 0, 0
for name, body in re.findall(r"^[0-9a-f]+ <([^\n]*on_avx512[^\n]*)>:\n(.*?)\n\n", asm + "\n\n", re.M | re.S):
    lines = re.findall(r"^\s*([0-9a-f]+):\t(.*)$", body, re.M)
    code = [(int(a, 16), " ".join(re.sub(r"\s+(#|<).*", "", i).split())) for a, i in lines]
    found += 1
    bad = faults(code)
    mid, end = len(code) // 2, code[-1][0]
    missed = [p for p in PLANTED + [f"jb {code[mid][0]:x}"] if not faults(code[:mid] + [(code[mid][0], p)] + code[mid:])]
    missed += [p for p in [f"jne {end:x}"] if not faults([(code[0][0], "cmp rdi,0x0"), (code[0][0], p)] + code)]
    print("FAIL " if bad or missed else "ok   ", "wide", name, f"({len(code)} instructions)")
    for b in bad + ["planted fault accepted: " + p for p in missed]:
        print("       ", b)
    rc |= bool(bad or missed)
raw = subprocess.run(["objdump", "-d", "-C", sys.argv[1]], capture_output=True, text=True, check=True).stdout
for name, body in re.findall(r"^[0-9a-f]+ <([^\n]*)>:\n(.*?)\n\n", raw + "\n\n", re.M | re.S):
    # 62 is the prefix of AVX-512; its mask instructions have the prefix of AVX.
    if re.search(r":\t62 [^\t\n]*\t|%k\d", body) and not re.search(r"on_avx512|^sylvanite_ct::guard::arch::registers$", name):
        print("FAIL  wide: AVX-512 in", name)
        rc = 1
sys.exit(rc if found else "FAIL  wide: no AVX-512 function found")
