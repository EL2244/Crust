#!/usr/bin/env python3
"""Runs the scripts of calc/ again and compares each output with NAME.out.

Use: python3 run.py [--write] [FAMILY or FAMILY/NAME.py ...]   JOBS scripts run at a time (8).
With --share K/N each N-th script runs, from the K-th on. CALC_KEEP names a folder that notes what a script read when it passed; it is not run again until one of these files changes.
Exit 0: all outputs are equal. Exit 1: an output differs, a script fails or it prints that a check failed. Exit 3: a script could not run here for want of a tool.
The stored outputs are those of x86-64. FAMILY/_x86-64.txt names the scripts whose digits, samples or searches come out otherwise on another
processor. There such a script must end well and pass its checks, and its output is not compared. With the word only after its name it is not run, and the exit code does not count it.
Some controls print the word FAIL on purpose. So inside a line it counts as a failed check only if the line names no control and such lines of NAME.out hold it less often.
Only the words of FAILED and WORD are read. A verdict such as False, no or fails is also what many controls print, so it shows only as a changed line, and --write stores it.
"""
import ast
import difflib
import functools
import hashlib
import importlib.util
import json
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 7200  # seconds for one script
CACHE = tempfile.TemporaryDirectory()
FAILED = re.compile(  # some forms of a failed check; most lines with an indented or trailing FAIL, which controls print too, are not matched, or that a control did not
    r"^(FAIL|A [A-Z ]*FAIL|CONTROL FAILED|CLAIM FAILS|a check .*failed$|(a )?control failed$)|DID NOT FAIL|FAILED"
    r"|\b(WRONG|UNEXPECTED|MISSE[DS]|MISMATCH|DIFFER|DIFFERENT|OVER)\b|NOT (SEEN|seen|caught|AS WANTED)|not seen$"
    r"|control.*\bPASSE[DS]\b|HOLDS, so|so the control failed|which is wrong|unexpected results"
)
WORD = re.compile(r"\bFAILS?\b")
IMPORTED_AS = {"pycryptodomex": "Cryptodome"}
PINNED = {IMPORTED_AS.get(name, name) for name in (line.split("==")[0] for line in (HERE / "requirements.txt").read_text().split())}


NOTE, KEEP = HERE.parents[1], os.environ.get("CALC_KEEP")
# Python reads this file at its start. It notes each file and folder that a script opens, and a star for another program.
Path(CACHE.name, "sitecustomize.py").write_text('''import os, sys
if sys.version_info < (3, 13):
    os.cpu_count = lambda: int(os.environ["PYTHON_CPU_COUNT"])
log = os.open(os.environ["CALC_READS"], os.O_WRONLY | os.O_APPEND | os.O_CREAT)
def note(event, args):
    if event == "os.listdir" and "importlib" in sys._getframe(1).f_code.co_filename:
        return
    if event in ("open", "os.listdir", "os.scandir") and isinstance(args[0] or ".", (str, bytes, os.PathLike)):
        os.write(log, os.fsencode(os.path.realpath(args[0] or ".")) + b"\\n")
    elif event in ("subprocess.Popen", "os.system", "os.exec", "os.posix_spawn") and "python" not in os.path.basename(str(args[0])):
        os.write(log, b"*\\n")
sys.addaudithook(note)
''')


@functools.cache
def digest(name):
    """Of a file, of the names in a folder, or for a star of all sources that another program may build or read."""
    if name == "*":
        found = [x for top in ("code", "commonware", "specs") for x in (NOTE / top).rglob("*") if x.is_file() and not {"target", "runs", "__pycache__"} & set(x.parts) and x.parent != HERE / "methods"]
        return digest_of("".join(digest(str(x.relative_to(NOTE))) for x in sorted(found) if x.suffix not in ((".py", ".out", ".md") if HERE in x.parents else (".md", ".tsv"))).encode())
    path = NOTE / name
    return digest_of(path.read_bytes() if path.is_file() else repr(sorted(os.listdir(path))).encode()) if path.exists() else ""


def digest_of(data):
    return hashlib.sha256(data).hexdigest()


def one_path():
    """Settings under which NumPy, its BLAS and Numba take the code for AVX2 on each processor that has it, since wider vectors round sums in another order."""
    try:
        from numpy._core._multiarray_umath import __cpu_dispatch__ as built, __cpu_features__ as has
    except ImportError:
        return {}
    if not (has.get("AVX2") and has.get("FMA3")):
        return {}
    wider = " ".join(name for name in built if name.startswith("AVX512"))
    return dict(NPY_DISABLE_CPU_FEATURES=wider, OPENBLAS_CORETYPE="Haswell", NUMBA_CPU_NAME="haswell", NUMBA_CPU_FEATURES="")


def packages(script):
    """The outside packages that a Python script and its shared modules import."""
    found, todo, seen = set(), [script], set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        named = re.findall(r'"([\w-]+)" / "reference"', path.read_text())
        beside = re.findall(r'sys\.path\.insert\(0, .*"([\w-]+)"\)\)', path.read_text())  # the shared modules of another family
        for node in ast.walk(ast.parse(path.read_text())):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else []
            names += [node.module] if isinstance(node, ast.ImportFrom) and node.module else []
            for top in (n.split(".")[0] for n in names):
                places = (path.parent, HERE, *(HERE / x for x in beside), *(HERE.parent / x / "reference" for x in (script.parent.name, *named)))  # a script may run a reference program
                local = [p for p in (place / f"{top}.py" for place in places) if p.exists()]
                todo += local
                if not local and top not in sys.stdlib_module_names:
                    found.add(top)
    return found


def marks(folder):
    """The names in the list of a folder, each with the word after it."""
    listed = folder / "_x86-64.txt"
    lines = listed.read_text().splitlines() if listed.exists() else []
    return {line.split()[0]: line.split()[1:2] for line in lines if line.strip() and not line.startswith("#")}


def judge(script, write=False, x86=platform.machine() == "x86_64", reads=os.devnull):
    """Gives pass, FAIL, ran, left out or not run, with a reason."""
    mark = None if x86 else marks(script.parent).get(script.name)
    if mark == ["only"]:
        return "left out", "not run: it needs x86-64"
    expected = script.with_suffix(".out")
    tool = sys.executable if script.suffix == ".py" else shutil.which("sage")
    if script.name not in "".join(script.read_text().splitlines(True)[:15]):
        return "FAIL", "its first lines do not name its command"
    if tool is None:
        return "not run", "it needs SageMath"
    if script.suffix == ".py":
        used = packages(script)
        if used - PINNED:
            return "FAIL", "requirements.txt lacks " + ", ".join(sorted(used - PINNED))
        missing = [p for p in used if importlib.util.find_spec(p) is None]
        if missing:
            return "not run", "install " + ", ".join(missing)
    env = dict(os.environ, PYTHONPATH=f"{CACHE.name}:{HERE}", CALC_READS=reads, PYTHONPYCACHEPREFIX=CACHE.name, PYTHONDONTWRITEBYTECODE="1", PYTHONHASHSEED="0", OMP_NUM_THREADS="1")
    env["PYTHONUNBUFFERED"] = "1"  # A worker that is forked late would print the buffer of its parent again.
    env.update(one_path())
    env["NUMBA_CACHE_DIR"] = CACHE.name  # Compiled functions stay out of the tree.
    env["PYTHON_CPU_COUNT"] = "4"  # Eight scripts run at once, so a pool of workers stays small.
    try:
        done = subprocess.run([tool, script.name], cwd=script.parent, env=env, capture_output=True, text=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return "FAIL", f"stopped after {LIMIT} s"
    new, old = ([word for line in text.splitlines() if "control" not in line for word in WORD.findall(line)] for text in (done.stdout, expected.read_text() if expected.exists() else ""))
    failed = [line for line in done.stdout.splitlines() if FAILED.search(line) or len(new) > len(old) and "control" not in line and WORD.search(line)]
    if done.returncode != 0 or not done.stdout.strip():
        return "FAIL", "\n".join([f"exit {done.returncode}, {len(done.stdout)} bytes of output", *failed[:20], done.stderr[-600:]])
    if failed:
        return "FAIL", "a check of the script failed\n" + "\n".join(failed[:20])
    if mark is not None:
        return "ran", "its checks hold; the stored output is that of x86-64 and is not compared"
    if write:
        expected.write_text(done.stdout)
    if not expected.exists():
        return "FAIL", f"{expected.name} is missing"
    if done.stdout != expected.read_text():
        diff = difflib.unified_diff(expected.read_text().splitlines(), done.stdout.splitlines(), "expected", "printed", lineterm="", n=0)
        return "FAIL", "\n".join(list(diff)[:20])
    return "pass", ""


def control():
    """The comparison must pass a true output, and refuse a changed digit, a stored line that tells of a failed check and the write of such lines.
    A mark for x86-64 must lift the comparison alone, and only on another processor."""
    with tempfile.TemporaryDirectory() as folder:
        script = Path(folder) / "a.py"
        script.write_text("# python3 a.py\nprint(2**13)\n")
        script.with_suffix(".out").write_text("8192\n")
        true = judge(script)[0]
        script.with_suffix(".out").write_text("8193\n")
        changed = judge(script)[0]
        (Path(folder) / "_x86-64.txt").write_text("a.py\n")
        marked = [judge(script, x86=x)[0] for x in (True, False)]
        (Path(folder) / "_x86-64.txt").write_text("a.py only\n")
        marked += [judge(script, x86=x)[0] for x in (True, False)]
        (Path(folder) / "_x86-64.txt").write_text("a.py\n")
        told = []
        for line in ("FAIL one check", "A CONTROL FAILED"):
            script.write_text(f"# python3 a.py\nprint('{line}')\n")
            script.with_suffix(".out").write_text(line + "\n")
            told.append(judge(script, x86=False)[0])
        for line in ("one check: FAIL", "control, a planted fault: NOT SEEN", "the printed figures are MISSED"):
            script.write_text(f"# python3 a.py\nprint('{line}')\n")
            script.with_suffix(".out").write_text("one check: pass\n")
            told.append(judge(script, True, True)[0])
        return true == "pass" and changed == "FAIL" and marked == ["FAIL", "ran", "FAIL", "left out"] and told == ["FAIL"] * 5


def timed(script, write):
    start = time.time()
    if not KEEP or write or script.suffix != ".py":
        return *judge(script, write), time.time() - start
    mark, reads = Path(KEEP, f"{script.parent.name}-{script.stem}.json"), Path(CACHE.name, f"{script.parent.name}-{script.stem}.reads")
    if mark.exists() and all(digest(name) == was for name, was in json.loads(mark.read_text()).items()):
        return "pass", "", 0
    verdict, reason = judge(script, reads=str(reads))
    if verdict == "pass":
        read = {*reads.read_text(errors="replace").split("\n"), *map(str, (script, script.with_suffix(".out"), HERE / "run.py", HERE / "requirements.txt"))}
        names = [x if x == "*" else os.path.relpath(x, NOTE) for x in read if x == "*" or x.startswith(f"{NOTE.parent}/") and "/venv/" not in x and "__pycache__" not in x]
        mark.parent.mkdir(parents=True, exist_ok=True)
        mark.write_text(json.dumps({name: digest(name) for name in names}))
    return verdict, reason, time.time() - start


def main():
    write = "--write" in sys.argv
    names = [a for a in sys.argv[1:] if a != "--write"]
    share, shares = map(int, names.pop(names.index("--share") + 1).split("/")) if "--share" in names else (1, 1)
    names = [a for a in names if a != "--share"]
    if not control():
        print("the control failed, so nothing was compared")
        return 2
    for listed in HERE.glob("*/_x86-64.txt"):
        if gone := [name for name in marks(listed.parent) if not (listed.parent / name).exists()]:
            print(f"{listed.relative_to(HERE)} names {gone[0]}, which does not exist")
            return 2
    scripts = []
    for place in [HERE / n for n in names] or sorted(p for p in HERE.iterdir() if p.is_dir()):
        if not place.exists():
            print(f"{place.relative_to(HERE)} does not exist")
            return 2
        found = [place] if place.is_file() else sorted(place.glob("*.py")) + sorted(place.glob("*.sage"))
        scripts += [s for s in found if not s.name.startswith("_") and not s.name.endswith(".sage.py")]
    scripts = scripts[share - 1::shares]
    with ThreadPoolExecutor(int(os.environ.get("JOBS") or min(8, os.cpu_count() or 1))) as pool:
        verdicts = []
        for script, (verdict, why, took) in zip(scripts, pool.map(lambda s: timed(s, write), scripts)):
            verdicts.append(verdict)
            print(f"{str(script.relative_to(HERE)):40} {verdict:8} {took:5.0f} s", flush=True)
            if why:
                print("    " + why.replace("\n", "\n    "), flush=True)
    print(f"{verdicts.count('pass')} passed, {verdicts.count('ran')} ran without comparison, {verdicts.count('FAIL')} failed, {verdicts.count('left out')} left out as x86-64 only, {verdicts.count('not run')} not run")
    return 1 if "FAIL" in verdicts else 3 if "not run" in verdicts or not verdicts else 0


sys.exit(main())
