#!/usr/bin/env python3
"""count.py TRACE > operations.csv: the operations that one call of each piece executes (replay -t), by class, and their port bound on Ice Lake.
count.py excess operations.csv routines.csv: measured cycles against that bound.

An operation is an instruction that takes a vector port. Loads, stores, broadcasts from memory, copies between registers and clearing take none.
Ports at 128 and 256 bits, and at 512, the same as in ../vector/emit.py; with a 512-bit instruction in the piece, port 1 takes no vector work."""
import collections, csv, itertools, re, subprocess, sys

PORTS = dict(multiply=((0, 1), (0, 5)), float_add=((0, 1), (0, 5)), shift=((0, 1), (0,)), add=((0, 1, 5), (0, 5)), shuffle=((1, 5), (5,)), permute=((5,), (5,)))
KINDS = [("multiply", r"vpmadd52|vpmulu?dq|vfn?m(add|sub)|vmulp"), ("float_add", r"v(add|sub)p|vreducep|vrndscale|vroundp"), ("shift", r"vps[lr][lar]v?[wdq]$|vpsh[lr]dv?q|vpro[lr]|vpmovq2m|vpmovmsk|vmovmsk|vpsign"),
         ("add", r"vp(add|sub)|vp(and|or|xor|ternlog|blend[dmv])|v(and|or|xor|blend)|vpcmpeq|vpcmpgt[bwd]|vpabs|vpm(in|ax)"), ("shuffle", r"vpshuf[bd]|vpunpck|vunpck|vshufp|vmovs[hl]dup|vmovddup|vps[lr]ldq|vpblendw"),
         ("permute", r"vperm|vp?align|vshuf[if]|vextract|vinsert|vpmultishift|vp?broadcast|vpexpand|vpcompress|vpmov[sz]x|vpmovq|vpinsr|vpextr|vpcmp|vptest")]


def kind(op, args):
    memory = ["(" in a for a in args]
    if op == "mulx" or op in ("mul", "mulq", "imul", "imulq") and len(args) == 1:
        return "word"
    if not op.startswith("v") or op == "vzeroupper":
        return None
    merges = "{%k" in args[-1] and not memory[-1] and not (memory[0] and "{z}" in args[-1])
    if re.match(r"vmov(dq[au]|[au]p[sd])", op):
        return "add" if merges else None
    if re.match(r"vmov[hl]p[sd]", op):
        return None if memory[-1] else "permute"
    if re.match(r"vmov(d|q|sd)$", op):
        return None if any(memory) else "permute" if args[0].startswith(("%r", "%e")) else "shift"
    if re.match(r"vp?broadcast|vmovs[hl]dup|vmovddup", op) and memory[0]:
        return "add" if merges else None
    if re.match(r"vextract|vpextr", op) and memory[-1]:
        return None
    if re.match(r"vinsert", op) and memory[1]:
        return "add"
    if re.match(r"vp?xor", op) and args[0] == args[1]:
        return None
    return next((k for k, pattern in KINDS if re.match(pattern, op)), None) or sys.exit("no class for " + op)


def bound(c, wide):
    ports = sorted({p for k in PORTS for p in PORTS[k][wide]})
    return max(sum(c[k] for k in PORTS if set(PORTS[k][wide]) <= set(s)) / r for r in (1, 2, 3) for s in itertools.combinations(ports, r))


def text(lib, known={}):
    if lib not in known:
        lines = subprocess.run(["objdump", "-d", "--no-show-raw-insn", lib], capture_output=True, text=True, check=True).stdout.splitlines()
        known[lib] = {int(m[1], 16): m[2] for l in lines for m in [re.match(r" *([0-9a-f]+):\t(?:\{\w+\} )?([^#]*)", l)] if m}
    return known[lib]


out = csv.writer(sys.stdout, lineterminator="\n")
if sys.argv[1] == "excess":
    timed = {r["routine"]: r for r in csv.DictReader(open(sys.argv[3]))}
    out.writerow("curve backend op form routine operations bound cycles excess".split())
    for r in csv.DictReader(open(sys.argv[2])):
        t = timed.get(r["routine"])
        if t and r["word_multiplications"] == "0":
            each = float(r["bound"]) / int(r["items"])
            out.writerow([r["curve"], r["backend"], t["op"], t["form"], r["routine"], f"{int(r['operations']) / int(r['items']):.1f}", f"{each:.2f}", t["cycles"], f"{float(t['cycles']) / each - 1:.3f}"])
    sys.exit()
out.writerow(["curve", "backend", "routine", "items", "bits", "instructions", "word_multiplications", *PORTS, "operations", "bound"])
for part in open(sys.argv[1]).read().split("routine ")[1:]:
    head, *steps = part.splitlines()
    spec, backend, curve, routine, items = head.split()[:5]
    code, c, bits = text(spec.split(":")[0]), collections.Counter(), 0
    for offset, times in map(str.split, steps):
        op, _, rest = code[int(offset, 16)].strip().partition(" ")
        k = kind(op, re.split(r",(?![^()]*\))", rest.strip()))
        c[k] += int(times)
        if k in PORTS:
            bits = max(bits, 512 if "zmm" in rest else 256 if "ymm" in rest else 128)
    out.writerow([curve, backend, routine, items, bits, sum(c.values()), c["word"], *(c[k] for k in PORTS), sum(c[k] for k in PORTS), f"{bound(c, bits == 512):.1f}"])
