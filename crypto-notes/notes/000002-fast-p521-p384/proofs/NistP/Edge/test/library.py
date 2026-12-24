#!/usr/bin/env python3
"""library.py: writes ../Known.lean, the names of library functions whose meaning gcc, clang or LLVM's passes know."""
import os, re, subprocess
run = lambda *a, **k: subprocess.run(a, capture_output=True, text=True, errors="ignore", check=True, **k).stdout
names = set(re.findall(r"'([a-z]\w*)'", run("llvm-tli-checker-18", "--dump-tli", "--triple=x86_64-linux-gnu")))
maybe = sorted(set(re.findall(r"(?m)^__builtin_([a-z][a-z0-9_]*)$", run("strings", run("gcc", "-print-prog-name=cc1").strip()))) - {"defined", "linux", "unix"})
for cc in ("gcc", "clang-18"):
    names |= set(run(cc, "-E", "-P", "-xc", "-", input="".join(f"#if __has_builtin({x})\n{x}\n#endif\n" for x in maybe)).split())
lines = re.findall(r".{1,150}(?: |$)", " ".join(sorted(names)))
open(os.path.dirname(os.path.abspath(__file__)) + "/../Known.lean", "w").write("/-! # Names of library functions whose meaning compilers know (written by test/library.py) -/\nnamespace NistP.Edge.C\n\n"
    "def library : List String := ([\n" + ",\n".join(f'  "{l.strip()}"' for l in lines) + '] : List String).flatMap (·.splitOn " ")\n\nend NistP.Edge.C\n')
