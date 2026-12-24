#!/usr/bin/env python3
"""native.py OUT ROOT..: compiles the C that Lean wrote for ROOT and what it imports, outside the toolchain, into OUT/deps.a."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
out, *todo = sys.argv[1:]
os.makedirs(out, exist_ok=True)
files, seen = {}, set()
for d in (os.path.normpath(p + "/../../ir") for p in os.environ["LEAN_PATH"].split(":") if "/packages/" in p):
    for r, _, names in os.walk(d):
        files.update({os.path.relpath(r + "/" + f[:-2], d).replace("/", "_"): r + "/" + f for f in names if f.endswith(".c")})
while todo:
    m = todo.pop()
    if m not in seen:
        seen.add(m)
        for s in re.findall(r"^lean_object\* (?:runtime_|meta_)?initialize_([a-zA-Z0-9]+_(\w+))\(", open(files[m]).read(), re.M):
            todo += [x for x in (y.replace("__", "_") for y in s) if x in files and not s[0].startswith(("Init_", "Std_", "Lean_", "Lake_"))][:1]

def compile(m):
    if not os.path.exists(f"{out}/{m}.o"):
        subprocess.run(["leanc", "-c", "-O1", "-w", files[m], "-o", f"{out}/{m}.tmp"], check=True)
        os.rename(f"{out}/{m}.tmp", f"{out}/{m}.o")
    return m + ".o"

with ThreadPoolExecutor(int(os.environ.get("JOBS", os.cpu_count()))) as pool:
    open(out + "/list", "w").write("\n".join(pool.map(compile, sorted(seen))))
subprocess.run("rm -f deps.a; ar rcs deps.a @list", shell=True, cwd=out, check=True)
