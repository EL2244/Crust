#!/usr/bin/env python3
"""loaded.py PROGRAM FUNCTION [-v]: counts the places in x86-64 machine code where a word loaded into a general register can reach an address
or a conditional jump with no lfence between, on any path from FUNCTION. Static; direct calls are followed. A word that comes through a vector
load counts as not loaded, a stack protector's canary as loaded. Return addresses, and registers restored for the caller of FUNCTION, are left out."""
import collections, re, subprocess, sys
program, function = sys.argv[1:3]
run = lambda *a: subprocess.run(a, capture_output=True, text=True, check=True).stdout
NAMES = {n: r for r, ns in dict(rax="rax eax ax al ah", rbx="rbx ebx bx bl bh", rcx="rcx ecx cx cl ch", rdx="rdx edx dx dl dh", rsi="rsi esi si sil",
                                rdi="rdi edi di dil", rbp="rbp ebp bp bpl", rsp="rsp esp").items() for n in ns.split()}
NAMES |= {f"r{i}{s}": f"r{i}" for i in range(8, 16) for s in ("", "d", "w", "b")}
NAMES |= {f"{v}mm{i}": f"v{i}" for i in range(32) for v in "xyz"} | {f"k{i}": f"k{i}" for i in range(8)}
NAMES |= {n: r + "." for n, r in NAMES.items() if re.fullmatch(r"[a-d]l|[sd]il|bpl|r\d+b", n)}          # low bytes are kept apart
ALL = sorted(set(NAMES.values())) + ["flags", "carry"]
CARRY = re.compile("(j|set|cmov)(n?[abc]e?)[lqw]?$")
code, start, owner, order = {}, {}, {}, []
for line in run("objdump", "-d", "--no-show-raw-insn", program).splitlines():
    if m := re.match(r"([0-9a-f]+) <(.*)>:$", line):
        name = int(m[1], 16); start[name] = m[2]
    elif m := re.match(r" +([0-9a-f]+):\t(.*)", line):
        at, text = int(m[1], 16), re.sub(r"^((rep\w*|notrack|bnd|lock|data16|cs|ds) +)+(?=\S)", "", m[2].split("#")[0].strip())
        op, _, rest = text.partition(" ")
        code[at] = (op, [a.strip() for a in re.split(r",(?![^(]*\))", rest.strip()) if a.strip()], m[2].strip()); owner[at] = name; order.append(at)
after = dict(zip(order, order[1:]))
regs = lambda t: [NAMES[r] for r in re.findall(r"%(\w+)", t) if r in NAMES]
ONLY_WRITE = re.compile(r"mov|lea|pop|mulx|rorx|shlx|shrx|sarx|andn|bzhi|pdep|pext|v|pextr|kmov|set|pshuf[dlh]|cvt|bs[fr]|tzcnt|lzcnt|blsr|blsi")
NO_FLAGS = re.compile(r"mov|lea|pop|push|mulx|rorx|shlx|shrx|sarx|pdep|pext|not|xchg|bswap|nop|set|cmov|v(?!ptest|u?comis)|p(?!test|opcnt)|j|call|ret|leave|endbr|lfence|cltq|cqto|cwtl|k|shuf|unpck|and[np]*[sd]$|xorp|orp")


def facts(at):
    """The registers that an instruction takes as addresses or conditions, whether it loads a word, and the registers that it reads and writes."""
    op, a, _ = code[at]
    memory = [x for x in a if "(" in x or re.match("%[fg]s:", x)]
    if op.startswith("nop") or op == "endbr64": return [], False, [], []
    inside = [r for x in memory for r in regs(x)]
    plain = [regs(x) for x in a if x not in memory]
    last = regs(a[-1]) if a and a[-1] not in memory else []
    address = [] if op.startswith("lea") else list(inside)
    written = [] if re.match("cmp|test|push|bt[lq]?$|j|call|ret|v?ptest|v?u?comis", op) else list(last)
    read = sum(plain[:-1] if last else plain, []) + (last if not ONLY_WRITE.match(op) or re.match("cmov|movhp|movlp|movhl|movlh", op) else []) + (inside if op.startswith("lea") else [])
    if re.match("vpinsr|vpternlog|vfm", op) or last and re.fullmatch(r"%([a-d][hx]|[sd]i|bp|r\d+w)", a[-1]): read += last      # the rest of the register stays
    if op.startswith("mulx"): written, read = sum(plain[-2:], []), sum(plain[:-2], []) + ["rdx"]
    elif re.match("i?mul[lq]?$|i?div[lq]?$", op) and len(a) == 1: written, read = ["rax", "rdx"], sum(plain, []) + ["rax", "rdx"]
    elif op.startswith("xchg"): written = read = sum(plain, [])
    elif re.match("cqto|cltd", op): written, read = ["rdx"], ["rax"]
    elif re.match("cltq|cwtl", op): written = read = ["rax"]
    elif re.match("stos|movs[bwlq]?$", op): address, written, read = ["rdi", "rcx"] + ["rsi"] * op.startswith("movs"), [], []
    elif op.startswith("vzero"): written, read = ([f"v{i}" for i in range(16)] if op == "vzeroall" else []), []
    if re.match("v?p?xor|sub[lq]?$|sbb[lq]?$|v?pcmpeq", op) and len(a) >= 2 and a[0] == a[1]: read = []
    condition = ["carry"] * bool(CARRY.match(op) or re.match("adc|sbb|rc[lr]", op)) + ["flags"] * bool(re.match("set|cmov|adox|j(?!mp)", op) and not re.match("(j|set|cmov)(n?[bc]|ae|nae)[lqw]?$", op))
    if op[0] != "j": read = read + condition
    if re.match("kortest|ktest", op): written, read = ["flags", "carry"], sum(plain, [])
    if re.match("push|pop|call|ret", op): address.append("rsp")
    stores_only = memory and a[-1] in memory and re.match("v?mov|set|v?pextr|vextr", op)
    loads = (op.startswith("pop") or bool(memory) and not op.startswith("lea") and not stores_only) and not any(r[0] == "v" for r in written)
    if not NO_FLAGS.match(op): written = written + ["flags"] * (not re.match("adcx|bt", op)) + ["carry"] * (not re.match("inc|dec|adox", op))
    if op[0] == "j": address += condition
    return address, loads, read, written


memo, found = {}, collections.defaultdict(set)


def summary(entry):
    """The registers at entry that reach an address, and for each register at return where its value can come from: registers at entry, or loads."""
    if entry in memo: return memo[entry]
    if re.search(r"^__stack_chk_fail(@plt|_local)?$", start.get(entry, "")): return set(), None
    if entry not in start or start[entry].endswith("@plt"): sys.exit("cannot follow " + start.get(entry, hex(entry)))
    memo[entry] = set(), None
    needs, out, seen, todo = set(), None, {}, [(entry, {r: frozenset([r]) for r in ALL})]
    while todo:
        at, s = todo.pop()
        while True:
            if at in seen:
                new = {r: s[r] | seen[at][r] for r in ALL}
                if new == seen[at]: break
                s = new
            seen[at] = s
            op, a, text = code[at]
            address, loads, read, written = facts(at)
            target = int(a[0].split()[0], 16) if re.match("j|call", op) and a[0][0] != "*" else None
            far = op.startswith("call") or target is not None and (target in start and target != entry or owner.get(target) != owner[at])
            if target is None and re.match("jmp|call", op): sys.exit("cannot follow " + text)
            if far:
                must, result = summary(target)
                address = address + list(must)
            for x in set().union(*(s[r] for r in address)):
                if isinstance(x, tuple): found[x[1]].add(at)
                else: needs.add(x)
            if op == "lfence": s = {r: frozenset() for r in ALL}
            elif far:
                if result is None: break          # does not return (or not yet, in a recursion)
                s = {**s, **{r: frozenset().union(*(s[x] if isinstance(x, str) else {x} for x in o)) for r, o in result.items()}}
            elif op == "leave": s = {**s, "rsp": s["rbp"], "rbp": frozenset([("load", at)]), "rbp.": frozenset([("load", at)])}
            else:
                new = frozenset().union(*(s[r] for r in read)) | (frozenset([("load", at)]) if loads else frozenset())
                if any(r[0] == "v" for r in written) and any("(" in x for x in a) and re.match("v?mov(?![hl]p)", op): new = frozenset()
                s = {**s, **{r: new | (s[r] if r == "flags" and re.match("adox|ro[lr]", op) else frozenset()) for r in written},
                     **{r + ".": s.get(read[0] + ".", new) if op == "mov" and read and not loads else new for r in written if r + "." in s}, **{r[:-1]: new | s[r[:-1]] for r in written if r[-1] == "."}}
            if op.startswith("ret") or far and not op.startswith("call"):
                out = s if out is None else {r: out[r] | s[r] for r in ALL}
                if re.match("ret|jmp", op): break
            elif re.match("ud2|hlt|int3", op): break
            elif target is not None and not far:
                if op.startswith("jmp"): at = target; continue
                todo.append((target, s))
            at = after[at]
            if at in start: break
    if out is None: sys.exit("no return found in " + start[entry])
    memo[entry] = needs, out
    return memo[entry]


summary(next(at for at, name in start.items() if name == function))
print(len(found))
for at in sorted(found) * ("-v" in sys.argv):
    print(f"    {start[owner[at]]}+{at - owner[at]:#x} {code[at][2]}  ->  {code[min(found[at])][2]}")
