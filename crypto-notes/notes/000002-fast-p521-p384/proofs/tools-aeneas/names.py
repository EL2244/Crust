#!/usr/bin/env python3
"""names.py DIR: refuses names in the generated Lean that translate.sh does not accept."""
import os, re, sys
read = lambda f: re.sub(r"/-.*?-/", "\0", open(f).read(), flags=re.S)
text, head = "".join(read(f"{sys.argv[1]}/{f}.lean") for f in ("Types", "Funs")), r"^(?:@\[.*\] )?(?:impl_)?(?:def|structure|inductive|opaque)\s+(\S+)"
items = {m[1]: x for x in text.split("\0") if (m := re.search(head, x, re.M))}
assert len(items) == len(re.findall(r"(?<![\w.])(?:impl_)?(?:def|structure|inductive|opaque|axiom|abbrev)\s", text)), "an item was not read"
known = set(items) | set(re.findall(head, read(os.path.dirname(__file__) + "/../Fastp/FunsExternal.lean"), re.M))
modules, bad = {n.split(".")[0] for n in known}, set()
LIBRARY = set("core alloc Std Array Slice UScalar IScalar Result ControlFlow ok fail lift cont done massert loop panic toStr read_discriminant some none true false".split())
for n, x in items.items():
    bound = re.findall(r"let ([\w«»(),\s]+?)\s(?:←|:=)|[({](\S+) :|fun ([\w«»(),\s]+?) =>|\| \S+ ([\w«»(), ]+?) =>", x)
    bad |= {f"{n}: {y}" for b in bound for y in re.findall(r"\w+", " ".join(b)) if y in LIBRARY}
    bad |= {n} if set(n.split(".")) & LIBRARY and not re.match(r"core\.num\.\w+\.(wrapping_neg|div_ceil)$|Array\.Insts\.\w+$", n) else set()
    body = re.sub(r"(?<![\w.])(\w+) (:|←|:=) \1\.[\w.]+", r"\1", x.split(n, 1)[1])
    local, opened = set(), [".".join(n.split(".")[:i]) for i in range(1, n.count(".") + 2)]
    for y in re.findall(r"(?<![\w.])[\w.]+", body):
        if y in known and y.split(".")[0] in local or any(f"{p}.{y}" in known for p in opened) and (y in known or "." in y):
            bad.add(f"{n}: {y}")
        local |= {y} & modules
sys.exit("\n".join(sorted(bad)) or None)
