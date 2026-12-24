#!/usr/bin/env python3
"""Forms of the divstep, alone and inside the IFMA inversion of code/small/asm/machine_x86_64.S.

    forms.py search ORDERS.json DIR               searches orders of six steps for each form: 1 to 3 on the steps alone, 4 to 6 on the whole batch
    forms.py climb ORDERS.json DIR CORES          adds the orders 7 and 8, of all instructions of the loop, by code/small/tools/order
    forms.py steps ORDERS.json DIR                tests and times six steps in a loop, in the orders 1 to 3
    forms.py inversion ORDERS.json FORM N OUT.S   the assembly with the steps of invert52 replaced, in order N or, for 0, as written;
                                                  FORM-bare has no vector instructions in the loop
PLAIN_TEXT names the assembly in the generator's order (PLAIN=1 go run ./gen), in which the steps are replaced.

half  half-delta, ten instructions        flag  half-delta without bzhi, thirteen instructions
word  period three, both signs of the counter in one word        byte  period three, counter in a byte (as written it is the generator's loop)
code  the loop in asm/, that is byte in the order of gen/orders.txt
Registers are those of invert52: r8 is A, r9 and r11 are B and H by turns, r10 is the counter, rbp holds 1.
"""
import json, os, random, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SMALL = HERE + "/../../../code/small"
parts = lambda path: re.fullmatch(r"(?s)(.*\nLinvert52:\n)(.*\nLinvert52_pass:\n)(.*?)(\tsubq \$768, %rsi.*)", open(path).read()).groups()
PARTS = parts(os.environ["PLAIN_TEXT"])
SEEDS, ROUNDS, WIDTH = 3, int(os.environ.get("ROUNDS", 60)), 40
START = dict(half=["xorl %r10d, %r10d", "movl $63, %ebx"], word=["movabsq $0x8000000080000000, %r10", "movabsq $0xffffffff00000001, %rbx"],
             byte=["movl $128, %r10d", "movq $-1, %rbx"])
START["flag"] = START["half"]


def step(form, j, B, H):
    """Step j as units that stay together since they share flags: (text, registers read, registers written)."""
    T, halve = (f"bzhiq %{B}, %r8, %r12", [B, "A"], ["T"]), (f"sarxq %rbp, %{B}, %{H}", [B], [H])
    sign, plus, minus = ("sarxq %rbx, %r10, %r13", ["c"], ["z"]), ("leaq 1(%r10), %{}", ["c"], ["i"]), ("negq %r10", ["c"], ["c"])
    last = (f"{'addq' if form in ('word', 'byte') and j % 3 == 2 else 'subq'} %r12, %{H}", ["T", H], [H])
    if form == "half":
        return [T, sign, halve, (plus[0].format("rax"), *plus[1:]), minus,
                (f"cmpq %r12, %r13; cmovc %{H}, %r8; cmovnc %rax, %r10", ["T", "z", H, "A", "i", "c"], ["A", "c"]), ("xorq %r13, %r12", ["T", "z"], ["T"]), last]
    if form == "flag":
        return [(f"rorxq $8, %{B}, %rdi", [B], ["t"]), halve, sign, ("movq %r8, %r12", ["A"], ["T"]), ("xorq %r13, %r12", ["T", "z"], ["T"]),
                (f"testb %{B}b, %{B}b; cmovns %rax, %r12", [B, "T"], ["T"]), (plus[0].format("rdx"), *plus[1:]), minus,
                (f"andnq %rdi, %r13, %rdi; cmovs %{H}, %r8; cmovns %rdx, %r10", ["t", "z", H, "A", "i", "c"], ["t", "A", "c"]), last]
    negate = (dict(word="rorxq $32, %r10, %r13", byte="andnq %rbx, %r10, %r13")[form], ["c"], ["m"])
    if form == "word":
        test, rise, cc = f"bzhil %{B}d, %r10d, %eax", "leaq (%r10,%rbx), %r10; " * (j % 3 != 0), "s"
    else:
        test, rise, cc = f"cmpb %r10b, %{B}b" if j % 3 == 0 else f"cmpb %{B}b, %r10b", "leaq -1(%r10), %r10; " * (j % 3 != 2), "c" if j % 3 else "nc"
    return [T, halve] + [negate] * (j % 3 != 1) + [(f"{test}; {rise}cmov{cc} %{H}, %r8; cmov{cc} %r13, %r10", [B, H, "A", "m", "c"], ["A", "c"]), last]


def six(form):
    return {(j, k): u for j in range(6) for k, u in enumerate(step(form, j, *(("r9", "r11") if j % 2 == 0 else ("r11", "r9"))))}


def moved(order, units, rng):
    """One unit goes to another place that keeps every dependency."""
    apart = lambda u, v: not (set(u[2]) & set(v[1] + v[2]) or set(u[1]) & set(v[2]))
    while True:
        lo = hi = i = rng.randrange(len(order))
        while lo and apart(units[order[i]], units[order[lo - 1]]): lo -= 1
        while hi + 1 < len(order) and apart(units[order[i]], units[order[hi + 1]]): hi += 1
        if lo < hi: break
    rest = order[:i] + order[i + 1:]
    rest.insert(rng.choice([k for k in range(lo, hi + 1) if k != i]), order[i])
    return rest


def timed(candidates, out, batch=False):
    """Cycles for a step of each (form, order), which steps.c first tests against its rule; or, untested, for a batch in the loop of invert52."""
    saved, text = "rbx rbp r12 r13 r14".split(), [re.search(r"(?s)\nLconstants:.*?(?=\t\.p2align)", PARTS[3])[0], ".text"]
    names = [f"{'batch_' * batch}{form}_{n}" for n, (form, _) in enumerate(candidates)]
    body = lambda form, order: woven(form, order) + ["subq $768, %rsi"] if batch else [six(form)[x][0] for x in order]
    for name, (form, order) in zip(names, candidates):
        text += [".p2align 6", f".globl {name}", name + ":"] + [f"pushq %{r}" for r in saved] + ["movq %rdi, %rcx", "movq (%rsi), %r8", "movq 8(%rsi), %r9", "movq %rsi, %r14",
                 "movq %rsp, %rsi", "movl $1, %ebp", "xorl %eax, %eax", *START[form], ".p2align 6", "1:", *body(form, order), "decq %rcx", "jne 1b",
                 "movq %r8, (%r14)", "movq %r9, 8(%r14)", "movq %r10, 16(%r14)", "vzeroupper"] + [f"popq %{r}" for r in saved[::-1]] + ["ret"]
    open(out + "/steps.S", "w").write("\n".join(text + ['.section .note.GNU-stack,"",@progbits', ""]))
    open(out + "/steps.h", "w").write("".join(f"X({n})\n" for n in names))
    subprocess.run(["cc", "-O2", "-I" + out, "-o", out + "/steps", HERE + "/steps.c", out + "/steps.S"], check=True)
    return [float(x) for x in subprocess.run([out + "/steps"], check=True, stdout=subprocess.PIPE, text=True).stdout.split()]


def search(seed, out, batch):
    """A local search from the order as written, of equal length for all forms, on the steps alone or on the whole batch."""
    rng, best = random.Random(seed), {form: list(six(form)) for form in START}
    for _ in range(ROUNDS):
        candidates = []
        for form in START:
            candidates.append((form, best[form]))
            for n in range(WIDTH - 1):
                order = best[form]
                for _ in range(1 + n % 4): order = moved(order, six(form), rng)
                candidates.append((form, order))
        t = timed(candidates, out, batch)
        for i, form in enumerate(START):
            k = min(range(i * WIDTH, (i + 1) * WIDTH), key=t.__getitem__)
            if t[k] < 0.998 * t[i * WIDTH]: best[form] = candidates[k][1]
    return best


def once(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def woven(form, order):
    """The loop of invert52 with other steps; the order of six steps repeats."""
    lines, out = [l for l in PARTS[2].split("\n") if re.match(r"\t[a-z]", l)], []
    number = lambda l: int(m[1]) if (m := re.search(r"/\* step (\d+)", l)) else None
    ends = [i for i, l in enumerate(lines) if "handOver" in l and "handOver" not in lines[i - 1] and number(lines[i - 1]) is not None]
    begins = [0, next(i for i, l in enumerate(lines) if number(l) == 26)]
    if form == "byte": ends[1] = next(i for i, l in enumerate(lines) if number(l) == 50)        # the code's own step 50 cuts the counter
    units = six(form)
    for group, (begin, end) in enumerate(zip(begins, ends)):
        steps, side = {number(l) for l in lines[begin:end]} - {None}, [l for l in lines[begin:end] if number(l) is None]
        chain = [units[j, k][0] for at in range(0, 54, 6) for j, k in order or units if at + j in steps
                 and not (at + j == min(steps) and units[j, k][0].startswith("sarxq %rbp"))]        # the hand-over has halved
        span = len(chain) - 4        # the other instructions keep their order and are spread evenly, as in the code
        for k, u in enumerate(chain): out += ["\t" + u] + (side[-(-len(side) * k // span):-(-len(side) * (k + 1) // span)] if k < span else [])
        out += lines[end:begins[1]] if group == 0 else lines[end:]
    return lines if form == "byte" and not order else out


def single(lines): return ["\t" + x.strip() for l in lines for x in re.sub(r"/\*.*", "", l).split(";")]


def needs(lines):
    """For each instruction those that have to stay before it, by registers, words of memory and flags."""
    wrote, read, out, setter, loose = {}, {}, [], None, []
    name = lambda r: "v" + r[3:] if "mm" in r else re.sub(r"^(r\d+)[bd]$", r"\1", re.sub(r"^e", "r", r))
    takes = lambda l: re.match(r"\t(cmov|sbb)", l)
    for i, l in enumerate(lines):
        code, *rest = l.split(None, 1)
        operands, size = re.split(r",\s*(?![^(]*\))", rest[0]), 4 if code.startswith("v") and "ymm" in l and "broadcast" not in code and "1to4" not in l else 1
        place = lambda x: [int(m[1]) // 8 + k for m in re.finditer(r"(\d+)\(%r14\)", x) for k in range(size)]
        reads = [name(r) for r in re.findall(r"%(\w+)", l)] + place(l)
        writes = [] if re.match("cmp|test|prefetch", code) else place(operands[-1]) or [name(re.search(r"%(\w+)", operands[-1])[1])]
        mine = {wrote[x] for x in reads if x in wrote} | {k for x in writes for k in read.get(x, [])}
        for x in reads: read.setdefault(x, []).append(i)
        for x in writes: wrote[x], read[x] = i, []
        if takes(l): mine.add(setter); read.setdefault("flags", []).append(i)
        if re.match(r"(add|sub|sbb|cmp|test|xor|neg|sar|imul|bzhi|andn)[bql]$", code):        # it waits for the readers of the flags before it
            mine |= set(read.get("flags", []))
            later = next((x for x in lines[i + 1:] if takes(x) or re.match(r"\t(add|sub|cmp|test|xor|neg|sar|imul|bzhi|andn)[bql] ", x)), "")
            if takes(later): mine |= set(loose); setter, loose, read["flags"] = i, [], []        # its flags are read, so it follows the other writers
            else: loose.append(i)
        out.append(sorted(mine - {i}))
    return out


def climb(orders, out, cores):
    """From the best order of a batch so far, the search that ordered the code moves any instruction of the loop."""
    pairs, found, jobs = [(form, n) for form in START for n in (0, 4, 5, 6)], [{}, {}], []
    t = timed([(form, n and orders[n][form]) for form, n in pairs], out, True)
    for form in START:
        first, d = min((x, n) for x, (f, n) in zip(t, pairs) if f == form)[1], f"{os.path.abspath(out)}/{form}"
        os.makedirs(d + "/pieces", exist_ok=True)
        lines = inversion(form, first and orders[first][form], d + "/machine_x86_64.S", marks=True)
        open(d + "/pieces/invert52", "w").write("0\n\n\n" + "".join(f"{l.strip()};0 0;;{' '.join(map(str, n))}\n" for l, n in zip(lines, needs(lines))))
        subprocess.run([sys.executable, "tools/order/prepare.py", d], cwd=SMALL, env=dict(os.environ, GEN="true"), check=True)
        jobs += [(form, first, d, k) for k in (0, 1)]
    for at in range(0, len(jobs), len(cores)):
        running = [(job, subprocess.Popen(["taskset", "-c", core, job[2] + "/search", job[2], "invert52", "0", os.environ.get("SECONDS_EACH", "240"), f"{job[2]}/found{job[3]}"]))
                   for job, core in zip(jobs[at:], cores)]
        for (form, first, d, k), process in running:
            assert process.wait() == 0
            found[k][form] = dict(first=first, moved=" ".join(open(f"{d}/found{k}").read().split()[1:]))
    return found


def inversion(name, order, path, moved=None, marks=False):
    form, (head, start, loop, tail) = name[:4], PARTS
    if form == "code": head, start, loop, tail = parts(SMALL + "/asm/machine_x86_64.S")
    lines = single(l for l in loop.split("\n") if re.match(r"\t[a-z]", l)) if form == "code" else single(woven(form, order))
    if moved: lines = [lines[int(k)] for k in moved.split()]
    out = ["Linvert52_begin:"] * marks + [l for l in lines if not (name.endswith("-bare") and l[1] == "v")] + ["Linvert52_end:"] * marks
    if form == "code": form = "byte"
    start = once(once(start, "movl $128, %r10d", START[form][0]), "movq $-1, %rbx", START[form][1])
    if form in ("half", "flag"):        # (6n + 5)/5 turns for n = 15 and 20: 18 and 24 batches, and one for the last update
        start = once(once(start, "leal 4(,%rcx,4), %ecx", "leal (%rcx,%rcx,2), %ecx; leal 5(%rcx,%rcx), %ecx"), "$43691", "$26215")
    if form == "flag":
        start = once(start, "movq %rsp, %rsi", "movq %rsp, %rsi; pushq %rdi; pushq %rdx")
        tail = once(tail, "Linvert52_done:\n", "Linvert52_done:\n\tpopq %rdx; popq %rdi\n")
    open(path, "w").write(head + start + "\n".join(out) + "\n" + tail)
    return lines


if __name__ == "__main__":
    what, *a = sys.argv[1:]
    if what == "search": json.dump([search(seed, a[1], batch) for batch in (False, True) for seed in range(SEEDS)], open(a[0], "w"))
    stored = json.load(open(a[0]))
    orders = [None] + [{form: [tuple(x) for x in order] for form, order in o.items()} for o in stored[:2 * SEEDS]]
    if what == "climb": stored[2 * SEEDS:] = climb(orders, a[1], a[2].split()); json.dump(stored, open(a[0], "w"))
    if what == "steps":
        pairs = [(form, n) for form in START for n in range(1, SEEDS + 1)]
        for (form, n), t in zip(pairs, timed([(form, orders[n][form]) for form, n in pairs], a[1])): print(form, n, t)
    if what == "inversion":
        form, n = a[1][:4], int(a[2])
        moved = stored[n - 1][form] if n > 2 * SEEDS else dict(first=n, moved=None)
        inversion(a[1], moved["first"] and orders[moved["first"]][form], a[3], moved["moved"])
