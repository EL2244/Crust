#!/usr/bin/env python3
"""ports.py CORE > ../results/tuning/ports.csv: what one scalar field multiplication asks of an Ice Lake core, by count of ports and issue slots.

Rows: the multiplications and squarings of the shared assembly that run on mulx, and the test kernel of ../ablations/scalar that multiplies on P-521
in general registers alone.  That kernel is searched five times on processor number CORE (six minutes); its row has the run of median time."""
import collections, csv, os, re, statistics, subprocess, sys, tempfile
here = os.path.dirname(os.path.abspath(__file__))
KINDS = [  # name, mnemonics, ports
    ("mulx", r"mulx", "p1 p5"), ("carry", r"adc|sbb|adox|cmov", "p06"), ("double_shift", r"sh[lr]d", "p1"), ("shift", r"sh[lr]|sar|ro[lr]", "p06"),
    ("branch", r"j|call|ret", "p06"), ("mask", r"andn|bzhi", "p15"), ("other", r"add|sub|and|or|xor|not|neg|lea|inc|dec|test|cmp|mov", "p0156"),
    ("vector_shift", r"vps[lr]l", "p01"), ("vector_permute", r"vperm", "p5"), ("vector_other", r"vp(add|sub|and|or|xor)", "p015")]


def path(lines, label):
    """The instructions from a label to the return or to a conditional jump back, through calls and jumps; forward conditional jumps are not taken."""
    at = lines.index(label + ":")
    while True:
        at += 1
        text = re.sub(r"^\{\w+\} ", "", lines[at])
        if not re.match(r"[a-z]\w* ?", text) or text.endswith(":") or text.startswith("gap "):
            continue
        op, _, rest = text.partition(" ")
        yield op, re.split(r",\s*(?![^()]*\))", rest)
        if op == "call":
            yield from path(lines, rest)
        elif op == "jmp":
            at = lines.index(rest + ":")
        elif op.startswith("ret") or op[0] == "j" and rest == label:
            return


def count(file, label):
    lines = [l.strip() for l in re.sub(r"/\*.*?\*/", "", open(file).read(), flags=re.S).split("\n")]
    c, last = collections.Counter(), ""
    for op, a in path(lines, label):
        c["instructions"] += 1
        c["slots"] += 1 + op.startswith("mulx") + (op == "call")
        memory, move = ["(" in x for x in a], re.match("v?mov", op)
        if op[0] == "j" and re.match("test|cmp", last):      # fused with the comparison
            c["slots"] -= 1; c["other"] -= 1; c["p0156"] -= 1
        last = op
        if move and any(memory):
            c["load" if memory[0] else "store"] += 1
        elif not re.match("nop|clc", op) and not (re.match("xor|xchg", op) and a[0] == a[1]):      # these take a slot and no port
            kind, _, ports = next(k for k in KINDS if re.match(k[1], op))
            c[kind] += 1
            c.update(ports.split())
            c["slots"] += memory[-1] and op[:3] != "lea"      # reads, changes and writes memory
    return c


def kernel(core, spec, seeds=5):
    work, scalar = tempfile.mkdtemp(), here + "/../ablations/scalar"
    sh = lambda c: subprocess.run(c, shell=True, cwd=work, check=True, text=True, capture_output=True).stdout
    sh(f"cc -O2 -o anneal {scalar}/anneal.c -lm && python3 {scalar}/gen.py {spec} k.txt")
    runs = []
    for seed in range(1, seeds + 1):
        sh(f"taskset -c {core} ./anneal -z 2 -S {seed} -f 4 -t 60 -s genes -o k{seed}.s k.txt")
        readings = (re.search(r"(?m)^READING.*", sh(f"taskset -c {core} ./anneal -l genes -z 2 -r 41 k.txt"))[0] for _ in range(6))
        runs.append((statistics.median(float(r.split()[3]) for r in readings if "busy" not in r), f"{work}/k{seed}.s"))
    cycles, file = sorted(runs)[seeds // 2]
    return count(file, re.search(r"(?m)^(L\w+_1):", open(file).read())[1]), cycles


names = ["instructions", "slots", "load", "store"] + [k[0] for k in KINDS]
out = csv.writer(sys.stdout, lineterminator="\n")
out.writerow(["routine"] + names + "multiplier_port carry_ports four_ports issue cycles".split())


def row(name, c, items=1, cycles=None):
    busy = [c["p1"], c["p06"] / 2, sum(n for k, n in c.items() if re.fullmatch(r"p\d+", k)) / 4, c["slots"] / 5]
    out.writerow([name] + [f"{x / items:g}" for x in [c[k] for k in names] + busy] + [f"{cycles / items:.1f}" if cycles else ""])


for label in "full384mul full384sqr product384x square384x product521x square521x".split():
    row(label, count(here + "/../../code/small/asm/machine_x86_64.S", "L" + label))
c, cycles = kernel(sys.argv[1], "p521-product/t54/inl")
row("p521-product/t54/inl", c, 2, cycles)      # two independent multiplications a turn
