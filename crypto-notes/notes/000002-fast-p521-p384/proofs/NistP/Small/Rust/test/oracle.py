"""What a case of the corpus has to give: by LLVM's interpreter (ubi.cpp), checked against compiled code on x86-64; or by construction, where the interpreter doesn't check a promise."""
import os, re, subprocess, tempfile
UBI, BIN = os.environ.get("UBI", "ubi"), os.environ.get("LLVM", "")      # LLVM: the bin/ of LLVM 23, with a slash
LAYOUT = 'target datalayout = "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128"\ntarget triple = "x86_64-unknown-linux-gnu"\n'
CARRY = "".join(f"""define internal {{ i8, i64 }} @t_{n}(i8 %c, i64 %a, i64 %b) {{
  %d = icmp ne i8 %c, 0
  %e = zext i1 %d to i128
  %x = zext i64 %a to i128
  %y = zext i64 %b to i128
  %s = {o} i128 %x, %y
  %t = {o} i128 %s, %e
  %l = trunc i128 %t to i64
  %h = lshr i128 %t, 64
  %i = trunc i128 %h to i1
  %j = zext i1 %i to i8
  %u = insertvalue {{ i8, i64 }} poison, i8 %j, 0
  %v = insertvalue {{ i8, i64 }} %u, i64 %l, 1
  ret {{ i8, i64 }} %v
}}
""" for n, o in (("addcarry", "add"), ("subborrow", "sub")))
EMPTY = r'"(/\* \$\{0(:q)?\} \*/)?"'
def born(text): return re.sub(r"call ptr @t_born\(i64 (\d+)\)", r"alloca [\1 x i8], align 64", text)      # an object whose address the driver has chosen
def plain(text):
    """The text without what the interpreter doesn't know: carries are written out, empty assembly gives its operand, prefetches go."""
    text = born(text)
    text = re.sub(r"(?m)^declare .*@llvm\.x86\.(addcarry|subborrow)\.64.*\n", "", text)
    text = re.sub(r"@llvm\.x86\.(addcarry|subborrow)\.64", r"@t_\1", text)
    text = re.sub(r'(?m)^(  %\S+ = )(?:tail )?call (?:\w+ )*?(i64|ptr) asm (?:sideeffect )?(?:inteldialect )?' + EMPTY + r', "=&?r,0(?:,~\{\w+\})*"\((?:i64|ptr) (?:\w+ )*?([^ ,]+)\).*$', r"\1freeze \2 \5", text)
    text = re.sub(r'(?m)^  (tail )?call void (asm sideeffect (inteldialect )?(' + EMPTY + r'|"prefetcht0 \[\$\{0:q\}\]"|"prfm pldl1keep, \[\$\{0\}\]"), "(r,)?(~\{\w+\},?)*"|@llvm\.prefetch\.p0)\(.*\n', "", text)
    return text + (CARRY if "@t_addcarry" in text or "@t_subborrow" in text else "")

def compiled(text, calls, t):
    """The values of the calls by compiled code, without and with optimisation."""
    fs = sorted({(f, len(a)) for f, a in calls})
    open(t + "/m.c", "w").write("#include <stdio.h>\n#include <unistd.h>\n#include <sys/wait.h>\ntypedef unsigned long w;\n" + "".join(f"w {f}({', '.join(['w'] * n) or 'void'});\n" for f, n in fs) +
        "#define C(x) { fflush(stdout); int s; if (!fork()) { alarm(60); printf(\"%lu\\n\", x); fflush(stdout); _exit(0); } wait(&s); if (s) puts(\"crash\"); }\nint main(void) {\n" +
        "".join(f"C({f}({', '.join(f'{x}ul' for x in a)}))\n" for f, a in calls) + "}\n")
    open(t + "/c.ll", "w").write(born(text).replace("@main(", "@t_main(").replace(" available_externally", ""))      # nothing else is linked that would define these
    out = []
    for o in "02":
        r = subprocess.run(f"{BIN}opt -O{o} c.ll -o c.bc && {BIN}llc -O{o} -relocation-model=pic -filetype=obj c.bc -o c.o && gcc -w -no-pie m.c c.o -Wl,--unresolved-symbols=ignore-all -o m && ulimit -s 1000000 && ./m", shell=True, cwd=t, capture_output=True, text=True)
        v = r.stdout.split(); out.append(v if len(v) == len(calls) else ["-"] * len(calls))
    return out

def expect(text, calls, made={}, hardware=True, once=False, steps=20000000):
    """For each call (function, numbers): what is expected, its source, and a note.  made: outcomes by construction, by the number of the call."""
    with tempfile.TemporaryDirectory() as t:
        open(t + "/a.ll", "w").write(plain(text))
        r = subprocess.run([UBI, t + "/a.ll"], input="".join(f"{f} {' '.join(map(str, a))}\n" for f, a in calls), capture_output=True, text=True, env=dict(os.environ, STEPS=str(steps), **({"ONCE": "1"} if once else {}))).stdout.splitlines()
        assert len(r) == len(calls), (len(r), len(calls))
        out = []
        for i, l in enumerate(r):
            a, b, why = (l.split(" ", 2) + [""])[:3]
            if "unknown" in (a, b) and re.search(r"panic|_fail|llvm\.trap|handle_alloc_error", why): a = b = "trap"
            bad = next((x for x in ("invalid", "unknown", "ub", "trap", "poison") if x in (a, b)), None)
            why = re.sub(r"0x[0-9a-fA-F]+|\b\d+\b|ptr \S+ \[[^]]*\]|[%@]\S+", "_", why)[:48].strip()
            want = bad or (a if a == b else "open:" + a)
            out.append((made[i] if made[i] != "open" else "open:" + a if a.isdigit() else "ub", "made", "") if i in made and (want.isdigit() or bad in ("invalid", "unknown") or made[i] == "ub" and not bad) else (want, "llubi", why))
        sure = [i for i, x in enumerate(out) if x[0].isdigit() or x[0] == "unknown" and "Exceeded" not in x[2]]
        if hardware and sure and "x86_64" in text:
            for i, x, y in zip(sure, *compiled(text, [calls[i] for i in sure], t)):
                w = out[i]
                if w[0] == "unknown": out[i] = (x, "compiled", w[2]) if x == y and x.isdigit() else w
                elif {x, y} == {w[0]}: out[i] = (w[0], w[1] + "+compiled", w[2])
                elif {x, y} - {"-"} - {w[0]}: out[i] = (w[0], w[1], f"COMPILED {x} {y}")
        return out
