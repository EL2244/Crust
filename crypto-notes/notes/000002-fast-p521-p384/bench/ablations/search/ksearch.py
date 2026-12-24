#!/usr/bin/env python3
"""ksearch.py KERNEL.s [options]: schedules the vector blocks of a kernel afresh.  See README.md."""
import argparse, os, random, re, subprocess, sys, tempfile
import check, cores, forms, job, program, ssa
MOVES = dict(order=60, chain=8, use=10, lane=3, carry=2, nop=3, encoding=3, register=2, form=2, pad=1, swap=15, two=6)


def rewrite(text, blocks, found):
    """the kernel text with the new lines of its blocks"""
    lines = text.split("\n")
    insert, drop = {}, set()
    for b, (body, pro, epi, pad, _) in zip(blocks, found):
        numbers = [n for u in b.units for n in u[0]]
        drop.update(numbers)
        insert.setdefault(numbers[0], []).extend(body)
        for n in b.entered or (): insert.setdefault(n, [])[:0] = pro
        if b.loop: insert.setdefault(b.left, [])[:0] = epi
        if pad and b.pad: insert.setdefault(b.pad, []).extend("  " + job.NOPS[min(10, pad - k)] for k in range(0, pad, 10))
    out = [x for n, l in enumerate(lines) for x in insert.get(n, []) + [l] * (n not in drop)]
    text = "\n".join(out)
    if "{lanes}" in text:
        name = blocks[0].stem + "_lanes"
        if name + ":" not in text: text = text.rstrip("\n") + "\n#@ data" * ("#@ data" not in text) + f"\n  .p2align 6\n{name}:\n  .quad 0, 1, 2, 3\n  .quad 4, 5, 6, 7\n"
        text = text.replace("{lanes}", name)
    return text


def observed(a, text, t):
    """the program, the symbols and bytes of its library (None for text on virtual registers), and its calls"""
    P = program.Program(os.path.realpath(a.kernel), text, a.blocks)
    scratch = [(b, int(x), int(y)) for b, x, y in re.findall(r"^#@ scratch (\w+) (-?\d+) (-?\d+)", text, re.M)]
    nm = None if program.virtual(text) else P.link(t, "lib.so", job.marked(P))
    calls = P.calls(a.count)
    P.observe(t, calls, scratch)
    return P, nm, nm and program.image(t + "/lib.so"), calls


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("kernel")
    p.add_argument("--core", choices=list(cores.CORES), help="the model (default: this processor)")
    p.add_argument("--blocks", nargs="+", help="labels (or FILE:LINE) of the blocks to work on; default: all")
    p.add_argument("--list", type=float, default=0, help="seconds of breeding list schedules, in place of the order of the text")
    p.add_argument("--model", type=float, default=0, help="seconds of annealing against the model")
    p.add_argument("--seconds", type=float, default=0, help="seconds of annealing against time")
    p.add_argument("--regs", type=int, choices=[16, 32], help="vector registers (default: those that the file writes)")
    p.add_argument("--without", nargs="*", default=[], choices=list(MOVES) + ["sums"], help="freedoms to leave out")
    p.add_argument("--hot", type=float, default=5e-4, help="temperature at the start, as a share of the time"); p.add_argument("--cold", type=float, default=5e-5, help="at the end")
    p.add_argument("--price", type=float, default=0.1, help="per cent of time that one per cent of the instructions is worth")
    p.add_argument("--heat", help="icx, spr or gnr, with :SHARE of the threshold (1): charge for a weighted count of operations a cycle above it (cores.py)")
    p.add_argument("--sure", type=float, default=2, help="standard errors by which the evidence asked of a gain grows to the end")
    p.add_argument("--runs", type=int, default=16, help="calls in a first reading"); p.add_argument("--count", type=int, default=12, help="second argument of the timed calls")
    p.add_argument("--out", help="directory for the new file (default: KERNEL.s.new)"); p.add_argument("--seed", type=int, default=random.getrandbits(30))
    a = p.parse_args()
    core = a.core or cores.here(); random.seed(a.seed)
    if a.out: os.makedirs(a.out, exist_ok=True)
    sys.setrecursionlimit(100000)
    with tempfile.TemporaryDirectory() as t:
        subprocess.run(["cc", "-O3", "-w", forms.HERE + "/climb.c", "-o", t + "/climb", "-ldl", "-lm"], check=True)
        text, left_out = open(a.kernel).read(), set()
        while True:
            P, nm, image, calls = observed(a, text, t)
            virtual = nm is None                                     # a first pass only gives such text its registers
            if virtual and (more := P.assign(a.regs or 32)): text = more; continue
            P.blocks = [b for b in P.blocks if (b.runs or virtual) and b.name not in left_out]
            evex = a.regs != 16 and (a.regs == 32 or bool(re.search(r"%zmm|%k\d|mm(1[6-9]|[2-9]\d)|\{evex|vpternlog|valign|vp(and|or|xor)[dq]\b", text)))
            lifted = []
            for b in P.blocks:
                regs = sum(1 << n for n in range(a.regs or 32) if a.regs or virtual or f"v{n}" in b.used)
                L = ssa.Lifted(b, evex, "lane" not in a.without and not virtual, "carry" not in a.without and not virtual, "sums" not in a.without)
                print(f"{b.name}: {'loop, ' * b.loop}{b.runs} runs a call; {L.report()}", flush=True)
                lifted.append((L, regs))
            timed = not virtual and (a.seconds or not a.core)
            lay, names = job.layout(P, t + "/lib.so", nm, image, calls) if timed else (None, None)
            options = [a.seconds * (not virtual), a.model * (not virtual), a.hot, a.cold, a.price, a.sure, a.list * (not virtual), a.runs, a.seed] + [w * (k not in a.without) for k, w in MOVES.items()] + cores.heat(a.heat)
            job.write(t + "/job", core, options, lifted, nm and (nm, image), lay)
            status = subprocess.run([t + "/climb", t + "/job", t + "/found"]).returncode
            if status >= 100 and not virtual:
                left_out.add(P.blocks[status - 100].name); print("left out:", P.blocks[status - 100].name); continue
            if status: sys.exit(f"climb failed ({status})")
            found, labels = job.read(t + "/found", [x[0] for x in lifted], text.split("\n"))
            text = rewrite(text, P.blocks, found)
            for (L, _), back in zip(lifted, check.read_back(P.text, text, P.blocks, found)): check.same(L, *back)      # as the blocks stand in the new file
            for (L, _), x in zip(lifted, found) if os.environ.get("KS_FAULTS") else ():
                print(L.b.name, "faults seeded, and those that passed:", *check.control(L, *x[:3], int(os.environ["KS_FAULTS"])))
            if not virtual: break
        check.bytes_(found)
        check.places(P, text, t, dict(zip(names, labels)) if timed else {}, calls)
        name = os.path.join(a.out, os.path.basename(a.kernel)) if a.out else a.kernel + ".new"
        open(name, "w").write(text); print("written:", name)


if __name__ == "__main__":
    main()
