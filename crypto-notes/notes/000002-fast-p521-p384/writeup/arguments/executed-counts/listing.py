"""The instructions of a linked program, each with its kind.

An operation is an instruction that keeps a vector port busy: any instruction on vector registers other than a load, a store, a copy of a whole
register or the clearing of one by xor. An instruction with a memory operand counts once."""
import re, subprocess
import numpy as np

run = lambda *a: subprocess.run(a, check=True, capture_output=True, text=True).stdout
VECTOR = re.compile(r"%[xyz]mm\d")
WHOLE = re.compile(r"v?mov(dq[au]\d*|[au]p[sd]|ntdq)$")
LOAD = re.compile(r"v?mov[dq]$|v?movs[sd]$|vp?broadcast(d|q|ss|sd|[if]\d+(x\d)?)$|v?mov(ddup|s[hl]dup)$")


def kind(op, args):
    """0: not an operation (-1: a move of a register to itself); 1: an operation; 2: a multiplication or multiply-add; 3: a shift; 4: a floating-point addition"""
    if not VECTOR.search(args): return 0
    if WHOLE.match(op) and re.fullmatch(r"(%\w+),\1\s*", args): return -1
    masked = "{%k" in args
    if re.match(r"v?p?xor(d|q|p[sd])?$", op) and not masked and len(set(args.split(",")[:2])) == 1: return 0
    if WHOLE.match(op) and not masked: return 0
    if "(" in args and (args.split("#")[0].rstrip().endswith(")") and op.startswith(("vmov", "mov")) or LOAD.match(op) and not masked): return 0
    if re.match(r"vpmadd52|vpmulu?dq|vf(n?m(add|sub))|vmulpd", op): return 2
    return 3 if re.match(r"vps(ll|rl|ra)v?[wdq]$|vpsh[lr]d|vpro[lr]", op) else 4 if re.match(r"v(add|sub)pd", op) else 1


def listing(program):
    """addresses, sizes, kinds and mnemonics of the instructions, whether they write under a mask, and the addresses of the symbols"""
    rows = [re.match(r"\s*([0-9a-f]+):\t((?:[0-9a-f]{2} )+)\s*\t(?:\{\w+\} )?(\S+)\s*(.*)", l) for l in run("objdump", "-d", "-w", "--insn-width=15", program).splitlines()]
    at, size, what, name, masked = zip(*((int(m[1], 16), len(m[2]) // 3, kind(m[3], m[4]), m[3], "{%k" in m[4]) for m in rows if m))
    symbol = {l.split()[2]: int(l.split()[0], 16) for l in run("nm", program).splitlines() if len(l.split()) == 3}
    return *map(np.array, (at, size, what, name, masked)), symbol
