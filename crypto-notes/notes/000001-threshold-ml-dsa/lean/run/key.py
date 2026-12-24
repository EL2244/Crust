#!/usr/bin/env python3
"""key.py SCRIPT...: for each script of run/ or ties/test/, a hash of what it reads. These are the files, folders and modules that it
names, and that these name or import in turn, the crates with their vectors, the pins of the tools, and the programs that run it. It reads text by patterns."""
import functools, hashlib, os, re, sys
from pathlib import Path

lean = Path(__file__).resolve().parents[1]
note, tools = lean.parent, lean.parents[2] / "tools"
sys.path.insert(0, str(tools / "check"))
from record import files

under = lambda *paths: {Path(note, x) for x in files(list(paths), note)}
roots = [lean / "ties", lean, (note / "../000014-standards/lean").resolve()]
beside = under("lean/run", "lean/ties/test", "!lean/run/index/*", "!lean/run/mutants/*", "!*.md")
top = lambda file: lean / ("run" if file.is_relative_to(lean / "run") else "ties/test")
pins = {x for root in roots for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain") if (x := root / name).is_file()}
pins |= {Path(__file__).resolve(), lean / "check.sh", lean / "check/check.py", lean / "check/lint.py"}
passed = repr([os.environ.get(x) for x in ("AENEAS", "PACKAGES", "RELEASE")]).encode()
crates = under("code", "commonware", "!*.md", "!code/calc/*", "!code/fuzz/*")
reports = {x for x in crates if re.fullmatch(r"laws.*\.txt|(mutants.*|faults)\.tsv", x.name) or x.is_relative_to(note / "code/tools")}
crates = {x for x in crates - reports if "runs" not in x.parts and x.suffix != ".sh"} | {x for x in reports if "laws" in x.parts}
tool = lambda name: {x for x in (tools / name).rglob("*") if x.is_file() and x.suffix != ".md" and not {"library", ".lake", "__pycache__", "mutate.py", "mutate-test"} & set(x.parts)}
hashed = functools.cache(lambda file: hashlib.sha256(str(file.relative_to(tools.parent)).encode() + b"\0" + file.read_bytes()).digest())


@functools.cache
def module(name, home):
    """The files that may hold a module."""
    path = name.replace(".", "/") + ".lean"
    return {x for root in roots if (x := root / path).is_file()} | {x for x in beside if top(x) == home and str(x).endswith("/" + path)}


@functools.cache
def read(file):
    """The words of a file, and the files that they name."""
    text, home = file.read_text(errors="replace"), top(file) if file in beside else None
    if file.suffix not in (".sh", ".py"):
        return set(), {x for name in re.findall(r"(?m)\bimport (?:all )?([\w.]+)$", text) for x in module(name, home)}
    words = set(re.findall(r"[\w./-]+", re.sub(r'(?ms)^\s*#.*?$|^""".*?"""', "", text)))
    out = {x for x in beside if file.parent != home and x.is_relative_to(file.parent)}  # a program in a folder brings the folder
    for word in words:
        last = word.rstrip("/").rpartition("/")[2]
        out |= {x for x in beside if last == x.name or "/" in word and last in x.relative_to(top(x)).parts[:-1]}
        out |= {lean / "run/Vectors.lean"} if word == "fips204-vectors" else set()
        for name in re.findall(r"(?<![\w.])[A-Z]\w*(?:[./][A-Z]\w*)*", word):
            parts = re.split("[./]", name)
            out |= {x for n in range(len(parts)) for x in module(".".join(parts[:n + 1]), home)}
            if name != word or len(parts) > 1:  # a folder, or a name that the script completes
                out |= {x for root in roots for x in root.joinpath(*parts).rglob("*.lean")}
    return words, out


for script in (Path(x).resolve() for x in sys.argv[1:]):
    todo, seen = [script], {script.with_suffix(".last")}
    while todo:
        if (file := todo.pop()) not in seen:
            seen.add(file)
            todo += read(file)[1]
    seen.remove(script.with_suffix(".last"))
    says = lambda x: any(x in word for file in seen & beside for word in read(file)[0])
    seen |= pins | crates | (reports if says("/runs/") else set()) | (tool("lean") if says("tools/lean") else set())
    seen |= tool("aeneas") if script.is_relative_to(lean / "ties") else set()
    print(f"{script.name}-{hashlib.sha256(b''.join(map(hashed, sorted(seen))) + passed).hexdigest()[:24]}")
