#!/usr/bin/env python3
"""lines.py [--check] [--jobs N] [--cover CRATE...]  renews the counts of lines in the table of crates in code/README.md.

The column Lines counts the lines of src that hold code, without comments, tests and programs. It is always renewed.
With --cover the column Lines under a theorem is renewed for the named packages. This needs Charon and Aeneas as for translate.sh,
and a build of the crate's ties (lean/check.sh --ties). A line counts if it belongs to a translated item that the statement of a
theorem reaches, among the theorems that the files TOPS.txt of the ties list outside Witness. The ties of a crate are the folders of
Refine that bear the names of its translations, or else those whose theorems reach it. A loop counts with its function, and a line
that a cfg attribute leaves out of the translated build does not count. Where a script edits the crate before its translation, only
the lines that it leaves in their file count.
With --check no file changes, and the exit code is 1 if a count differs. A fault names a row or a crate and leaves the other rows renewed.
"""
import argparse
import difflib
import functools
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
CODE = HERE.parent
TIES = CODE.parent / "lean" / "ties"
# Files and items that a statement reaches only because covered code calls them. No claim speaks of them, so they do not count.
UNCLAIMED = {"seed-engine": {"lab.rs", "ext.rs", "run.Run.fits"}, "frazil": {"batch.Batch.masks", "batch.Batch.give_masks"}}
TARGET = {"lean", "unix", 'target_arch="x86_64"', 'target_os="linux"', 'target_pointer_width="64"', 'target_endian="little"',
          'target_feature="sse2"'}
ROW = re.compile(r"(?m)^\| \[([^\]]+)\]\([^)]*\) \| .* \| ([^|]*) \| ([^|]*) \|$")
read = lambda path: path.read_text(encoding="utf-8")
plain = lambda name: name.replace("«", "").replace("»", "")


class Stop(Exception):
    pass


class Crate:
    def __init__(self, manifest):
        self.cargo, self.folder = tomllib.loads(read(manifest)), manifest.parent
        self.name, self.path = self.cargo["package"]["name"], str(self.folder.relative_to(CODE))
        # A crate may take the lib.rs of another one.
        self.home = (self.folder / self.cargo.get("lib", {}).get("path", "src/lib.rs")).resolve().parent.parent


def sources(*folders):
    return {p for folder in folders for p in (folder / "src").rglob("*.rs")
            if p.name not in ("tests.rs", "main.rs") and not {"tests", "bin"} & set(p.relative_to(folder).parts)}


def with_code(path):
    """The numbers of the lines that hold code, without items for tests."""
    found = {n for n, line in enumerate(read(path).split("\n"), 1) if line.strip() and not line.strip().startswith("//")}
    return found - left_out(path, None)


def for_tests(files):
    """The files of modules that are declared under cfg(test)."""
    found = set()
    for p in files:
        near = p.parent if p.name in ("lib.rs", "mod.rs") else p.with_suffix("")
        form = r"#\[cfg\((?:all\()?test\b[^\]]*\]\s*((?:#\[[^\]]*\]\s*)*)(?:pub(?:\(\w+\))? )?mod (\w+);"
        for between, name in re.findall(form, read(p)):
            path = re.search(r'path = "([^"]+)"', between)
            found |= {(p.parent / path[1]).resolve()} if path else {near / f"{name}.rs", *(near / name).rglob("*.rs")}
    return found


def count(crate):
    return sum(len(with_code(p)) for p in sources(crate.home) - for_tests((crate.home / "src").rglob("*.rs")))


def switches(crate, unit):
    """The cfg names that hold in the build that Charon reads."""
    on, todo = set(), list(unit.get("features", []))
    while todo:
        if (feature := todo.pop().split("/")[0]) not in on:
            on.add(feature)
            todo += crate.cargo.get("features", {}).get(feature, [])
    script = crate.folder / "build.rs"
    built = re.findall(r'(?m)^    println!\("cargo::rustc-cfg=(.*)"\);', read(script).replace("\\", "")) if script.exists() else []
    return frozenset({f'feature="{feature}"' for feature in on} | set(built) | TARGET)


def holds(condition, on):
    words = re.findall(r'\w+\s*=\s*"[^"]*"|\w+|[()]', condition)[::-1]

    def one():
        word = words.pop()
        if word not in ("all", "any", "not") or words[-1:] != ["("]:
            return word.replace(" ", "") in on
        words.pop()
        parts = []
        while words[-1] != ")":
            parts.append(one())
        words.pop()
        return any(parts) if word == "any" else all(parts) == (word == "all")
    return one()


@functools.cache
def left_out(path, on):
    """The lines from each cfg attribute that fails to the end of what it marks, in formatted source.
    With None in place of the names that hold, the attributes that ask for test fail, and no other."""
    text, out, n = read(path).split("\n"), set(), 0
    fails = lambda condition: re.match(r"test$|all\(test\b", condition) if on is None else not holds(condition, on)

    def in_where(n):
        """Whether a comma at the end of line n parts the bounds of a clause where."""
        while n > 0 and text[n - 1].rstrip().endswith(","):
            n -= 1
        return n and "where" in text[n - 1]

    while n < len(text):
        m = re.fullmatch(r"\s*#\[cfg\((.*)\)\]", text[n])
        if not m or "$" in m[1] or not fails(m[1]):
            n += 1
            continue
        depth = 0
        while n < len(text):
            line = re.sub(r'''"(?:\\.|[^"\\])*"|'\\?.'|//.*''', "", text[n]).rstrip()
            depth += sum(map(line.count, "([{")) - sum(map(line.count, ")]}"))
            if depth < 0:
                break
            n += 1
            out.add(n)
            goes_on = re.match(r"\s*(where\b|[.{])", text[n] if n < len(text) else "") or line.endswith(",") and in_where(n)
            if depth == 0 and line.endswith((";", ",", "}")) and not goes_on:
                break
    return out


def kept(copy, path):
    """For each line of the translated copy of a file that the tree has too, its number there."""
    theirs, ours = read(copy).split("\n") if copy.exists() else [], read(path).split("\n")
    same = difflib.SequenceMatcher(None, theirs, ours, autojunk=False).get_matching_blocks() if theirs != ours else [(0, 0, len(ours))]
    return {i + k + 1: j + k + 1 for i, j, size in same for k in range(size)}


def translated(crate, units):
    """The lines of each translated item, by its name in Lean."""
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
    cache.mkdir(parents=True, exist_ok=True)
    code = {p: with_code(p) for p in sources(crate.home, crate.folder)}
    skip, items = UNCLAIMED.get(crate.name, set()), {}
    with tempfile.TemporaryDirectory(dir=cache) as work:
        for folder, space, unit in units:
            done = subprocess.run(["bash", "translate.sh", "--check", f"{crate.name}:{unit['module']}"], cwd=CODE,
                                  env=dict(os.environ, TRANSLATE_WORK=work), capture_output=True, text=True)
            if done.returncode:
                raise Stop("translate.sh --check fails: " + " ".join((done.stdout + done.stderr).split())[-300:])
            on, source = switches(crate, unit), {p: kept(Path(work, "code", p.relative_to(CODE)), p) for p in code}
            for file in ("Types.lean", "Funs.lean"):
                for block in re.split(r"\n\n(?=/--)", read(Path(work, folder, "lean", file))):
                    place = re.search(r"Source: '([^']+)', lines (\d+):\d+-(\d+):", block)
                    name = re.search(r"(?m)^(?:@\[[^\]]*\]\s*)?(?:structure|inductive|def|impl_def)\s+(\S+)",
                                     re.sub(r"(?s)^/--.*?-/\n", "", block))
                    if not place or not name or "reserved_name_" in name[1] or re.match(r"/-- .*: loop (body )?\d+:", block):
                        continue
                    path, inside = Path(os.path.normpath(CODE / place[1])), place[1].partition("src/")[2]
                    if path in code and not {inside, name[1]} & skip and not (crate.home / "translate/stubs" / inside).exists():
                        span = {source[path].get(n) for n in range(int(place[2]), int(place[3]) + 1)} - left_out(path, on)
                        items[plain(f"{space}.{name[1]}")] = {(path, n) for n in span & code[path]}
    return items


@functools.cache
def lake():
    ask = lambda name: subprocess.run(["lake", "env", "printenv", name], cwd=TIES, stdout=subprocess.PIPE, text=True,
                                      check=True).stdout.strip().split("\n")[-1]
    root = ask("LEAN_SYSROOT")
    return root + "/bin/lean", dict(os.environ, LEAN_SYSROOT=root, LEAN_PATH=ask("LEAN_PATH"))


@functools.cache
def listed(folder):
    """The theorems of a tie outside Witness, by their module."""
    tops = {}
    for file in (TIES / "Refine" / folder).rglob("TOPS.txt"):
        for theorem, module, *_ in (row.split() for row in read(file).split("\n") if row.strip() and not row.startswith("#")):
            if "Witness" not in module:
                tops.setdefault(module, []).append(theorem)
    return tops


@functools.cache
def reached(folder, jobs):
    lean, env = lake()

    def walk(module):
        done = subprocess.run([lean, "--run", HERE / "Reached.lean", module, *listed(folder)[module]], env=env, capture_output=True,
                              text=True)
        out = done.stdout.split()
        if out[-1:] != ["DONE"]:
            raise Stop(f"{module}: Lean says: " + (done.stdout + done.stderr).strip().split("\n")[-1][:200])
        return out[:-1]
    with ThreadPoolExecutor(jobs) as pool:
        return {plain(name) for names in pool.map(walk, listed(folder)) for name in names}


@functools.cache
def imported(module):
    """The translations that a module of the ties imports, through any chain."""
    seen, todo = set(), [module]
    while todo:
        if (next_ := todo.pop()) not in seen and (path := TIES / (next_.replace(".", "/") + ".lean")).exists():
            seen.add(next_)
            todo += re.findall(r"(?m)^import (\S+)", read(path))
    return {m.split(".")[1] for m in seen if m.startswith("Rust.")}


def covered(crate, jobs):
    """The lines under a theorem, and the ties that hold these theorems."""
    if not (crate.folder / "translate.toml").exists():
        return 0, []
    first = tomllib.loads(read(crate.folder / "translate.toml"))
    units = [(crate.name, crate.name.replace("-", "_"), first)] + [(m["module"], m["namespace"], first | m) for m in first.get("more", [])]
    if lacking := [unit["module"] for _, _, unit in units if not (TIES / "Rust" / unit["module"]).is_dir()]:
        raise Stop("lean/ties/Rust lacks " + ", ".join(lacking))
    modules, spaces = [unit["module"] for _, _, unit in units], tuple(space + "." for _, space, _ in units)
    ties = [m for m in modules if listed(m)] or [
        folder for folder in sorted(p.name for p in (TIES / "Refine").iterdir())
        if any(imported(module) & set(modules) for module in listed(folder))
        and any(name.startswith(spaces) for name in reached(folder, jobs))]
    if not ties:
        return 0, []
    names, items = set().union(*(reached(folder, jobs) for folder in ties)), translated(crate, units)
    return len(set().union(*(items[name] for name in names & items.keys()))), ties


def main():
    parser = argparse.ArgumentParser(usage=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--cover", nargs="+", default=[])
    args = parser.parse_args()
    manifests = (p for p in sorted(CODE.rglob("Cargo.toml")) if "target" not in p.relative_to(CODE).parts and "[package]" in read(p))
    crates = {crate.path: crate for crate in map(Crate, manifests)}
    head, start, rest = read(CODE / "README.md").partition("<!-- crates -->")
    old, end, tail = rest.partition("<!-- end of crates -->")
    rows = {m[1] for m in ROW.finditer(old)}
    faults = [f"{path}: the table lacks this crate" for path, crate in crates.items()
              if path not in rows and (crate.folder / "README.md").exists()]
    faults += [f"{path}: the table names it, and the folder is gone" for path in sorted(rows) if not (CODE / path).is_dir()]
    faults += [f"{name}: no row of the table has this package" for name in args.cover
               if name not in {crates[path].name for path in rows & crates.keys()}]

    def renew(m):
        crate, lines, under = crates.get(m[1]), m[2], m[3]
        if crate and re.fullmatch(r"[\d,]*", lines):
            lines = f"{count(crate):,}"
        if crate and crate.name in args.cover:
            try:
                n, ties = covered(crate, args.jobs)
                link = re.search(r"\]\(.*\)", under)
                under = f"[{n:,}{link[0] if link else f'](../lean/ties/Refine/{ties[0]})'}" if n else "none"
                print(f"{crate.name}: {n:,} lines under the theorems of {', '.join(ties) or 'no tie'}")
            except Stop as stop:
                faults.append(f"{crate.name}: {stop}")
        if (lines, under) != (m[2], m[3]):
            print(f"{m[1]}: {m[2]} | {m[3]} becomes {lines} | {under}")
        return m[0][:m.start(2) - m.start()] + f"{lines} | {under} |"

    new = ROW.sub(renew, old)
    if new != old and not args.check:
        (CODE / "README.md").write_text(head + start + new + end + tail, encoding="utf-8")
    for fault in faults:
        print("fault:", fault)
    return bool(faults) or args.check and new != old


if __name__ == "__main__":
    sys.exit(main())
