#!/usr/bin/env python3
"""build.py MATHLIB OUT [--skip-proofs] [--unit FOLDER] DRIVER.lean ..

Compiles the Lean modules that each driver imports, and links it into OUT/bin. MATHLIB is a Lake project with Mathlib built.
Modules are looked up beside the driver, and then in the folders that lean/builds.txt gives for the unit. What is up to date
is not compiled again. With --skip-proofs, the tactic proofs of this note are not checked; the code is the same. Builds into one OUT take turns.
"""
import fcntl
import glob
import hashlib
import os
import re
import shutil
import subprocess as sp
import sys
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN_DIR = os.environ.get("NOTE_LEAN", os.path.join(HERE, "../../../lean"))
JOBS = int(os.environ.get("JOBS", os.cpu_count()))


def roots(unit):
    for line in open(os.path.join(LEAN_DIR, "builds.txt")):
        w = line.replace("|", " ").split()
        if w and w[0] == unit:
            return [os.path.join(LEAN_DIR, x) for x in w]
    sys.exit("no unit " + unit)


class Build:
    def __init__(self, mathlib, out, skip, dirs):
        self.mathlib, self.out, self.skip, self.dirs = mathlib, out, skip, dirs
        prefix = sp.run(["lean", "--print-prefix"], cwd=mathlib, capture_output=True, text=True, check=True).stdout.strip()
        self.lean, self.leanc = prefix + "/bin/lean", prefix + "/bin/leanc"
        self.env = dict(os.environ, LEAN_PATH=":".join([out + "/out"] + glob.glob(mathlib + "/.lake/packages/*/.lake/build/lib/lean")))
        self.path, self.deps, self.key = {}, {}, {}

    def scan(self, m):
        """Finds module m and the modules of the note that it imports; False for a library module."""
        if m not in self.path:
            p = next((p for p in (f"{d}/{m}.lean" for d in self.dirs) if os.path.exists(p)), None)
            if not p:
                return False
            text = open(p, encoding="utf8").read()
            self.path[m] = p
            self.deps[m] = [i for i in (x.replace(".", "/") for x in re.findall(r"^import ([\w.]+)", text, re.M)) if self.scan(i)]
            self.key[m] = hashlib.sha256((text + "".join(self.key[i] for i in self.deps[m])).encode()).hexdigest()
        return True

    def closure(self, m, seen):
        if m not in seen:
            seen.add(m)
            for i in self.deps[m]:
                self.closure(i, seen)
        return seen

    def fresh(self, m, ext):
        p = f"{self.out}/out/{m}.{ext}"
        return os.path.exists(p) and open(p).read() in (self.key[m], self.key[m] + "s" * self.skip)

    def elaborate(self, m):
        o = f"{self.out}/out/{m}"
        if self.fresh(m, "key"):
            return True
        for d in "src", "out":
            os.makedirs(os.path.dirname(f"{self.out}/{d}/{m}"), exist_ok=True)
        shutil.copy(self.path[m], f"{self.out}/src/{m}.lean")
        for skip in ([True, False] if self.skip and "000014-standards" not in self.path[m] else [False]):
            cmd = (f"ulimit -s 1000000; {self.lean} --tstack=400000 -DmaxHeartbeats=800000 -Dlinter.all=false "
                   f"{'-Ddebug.byAsSorry=true' * skip} -R . -o {o}.olean -c {o}.c {m}.lean > {o}.log 2>&1")
            if sp.run(cmd, shell=True, executable="/bin/bash", cwd=self.out + "/src", env=self.env).returncode == 0:
                open(o + ".key", "w").write(self.key[m] + "s" * skip)
                return True
        print(open(o + ".log").read())
        return False

    def compile(self, m):
        o = f"{self.out}/out/{m}"
        if not (os.path.exists(o + ".okey") and open(o + ".okey").read() == self.key[m]):
            sp.run([self.leanc, "-O3", "-DNDEBUG", "-c", o + ".c", "-o", o + ".o"], check=True)
            open(o + ".okey", "w").write(self.key[m])
        return True

    def modules(self):
        """Elaborates in the order of imports, the longest chains first, and compiles the C files beside."""
        height = {}
        for m in self.path:  # importers come before the modules that they import
            for i in self.deps[m]:
                height[i] = max(height.get(i, 0), height.get(m, 0) + 1)
        todo, done, running, objects = set(self.path), set(), {}, []
        with ThreadPoolExecutor(JOBS) as pool:
            while True:
                ready = sorted((m for m in todo if done.issuperset(self.deps[m])), key=lambda m: height.get(m, 0))
                while len(running) < JOBS and (ready or objects):
                    m, job = (ready.pop(), self.elaborate) if ready else (objects.pop(), self.compile)
                    todo.discard(m)
                    running[pool.submit(job, m)] = (m, job)
                if not running:
                    break
                for f in wait(running, return_when=FIRST_COMPLETED)[0]:
                    m, job = running.pop(f)
                    if f.result() and job == self.elaborate:
                        done.add(m)
                        objects.append(m)
        if len(done) < len(self.path):
            sys.exit("failed")

    def library(self):
        """The C code of Mathlib and its packages, as one archive."""
        lib, obj = self.out + "/libmathlib.a", self.out + "/mathlib"
        if os.path.exists(lib):
            return lib
        os.makedirs(obj, exist_ok=True)
        files = sp.run(f"find {self.mathlib}/.lake/packages/ -path '*/build/ir/*.c' | xargs -r grep -L '^int main('",
                       shell=True, capture_output=True, text=True).stdout.split()
        if not files:
            sys.exit(f"no C code of Mathlib under {self.mathlib}/.lake: run lake exe cache get there")
        names = [f"{obj}/{i}.o" for i in range(len(files))]
        with ThreadPoolExecutor(JOBS) as pool:
            list(pool.map(lambda c, o: sp.run([self.leanc, "-O1", "-w", "-DNDEBUG", "-c", c, "-o", o], check=True), files, names))
        open(obj + "/list", "w").write("\n".join(names))
        sp.run(["ar", "rcs", lib + ".new", "@" + obj + "/list"], check=True)
        os.replace(lib + ".new", lib)
        return lib

    def link(self, m):
        os.makedirs(self.out + "/bin", exist_ok=True)
        exe = f"{self.out}/bin/{os.path.basename(m).lower()}"
        objects = [f"{self.out}/out/{i}.o" for i in sorted(self.closure(m, set()))]
        if sp.run([self.leanc, "-o", exe + ".new", *objects, self.library(), *os.environ.get("LINK", "").split()]).returncode:
            sys.exit("link failed")
        os.replace(exe + ".new", exe)  # another run may be using the old one
        print(exe)


def main(args):
    sys.setrecursionlimit(100000)
    skip = "--skip-proofs" in args
    args = [a for a in args if a != "--skip-proofs"]
    unit = "systems/proof-tower-machine-checks"
    if "--unit" in args:
        i = args.index("--unit")
        unit = args[i + 1]
        del args[i:i + 2]
    mathlib, out, drivers = os.path.abspath(args[0]), os.path.abspath(args[1]), [os.path.abspath(a) for a in args[2:]]
    os.makedirs(out, exist_ok=True)
    lock = open(out + "/lock", "w")
    fcntl.flock(lock, fcntl.LOCK_EX)
    b = Build(mathlib, out, skip, [os.path.dirname(d) for d in drivers] + [HERE] + [r for u in unit.split(",") for r in roots(u)] + [os.path.join(LEAN_DIR, x) for x in ("systems/proof-tower-machine-checks", "shared/standards", "../../000014-standards/lean")])
    names = [os.path.basename(d)[:-5] for d in drivers]
    for m in names:
        b.scan(m)
    b.modules()
    for m in names:
        if re.search(r"def main\b", open(b.path[m], encoding="utf8").read()):
            b.link(m)


if __name__ == "__main__":
    main(sys.argv[1:])
