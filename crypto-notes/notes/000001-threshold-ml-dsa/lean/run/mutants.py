#!/usr/bin/env python3
"""Changes the definitions under the claims, one edit at a time, and looks whether a theorem named in advance fails.

    python3 run/mutants.py [--jobs N] [--only PATTERN] [--stale] LIST...   runs the lists run/mutants/LIST.tsv and writes the reports LIST.last
    python3 run/mutants.py --check                                         runs no Lean: tests the lists and the reports against this tree

A row of a list has a name, a file, a text that stands once in the file, the changed text (\n is a new line), a theorem that
TOPS.txt lists, and the verdict. Further groups of file, text and changed text carry the edit into proofs that write the definition
out, so that the steps after them are reached. The line "# lead THEOREM" names the claim whose statement the rows below it change.
The changed modules are compiled again, and then each module with a constant under the named theorem that rests on a changed
constant. A proof that fails is replaced by sorry, so the build goes on up to the named theorem (Mutants.lean). The verdicts are

    claim     the proof of the named theorem's claim fails in its own text
    lemma     a lemma fails that lies under the named theorem and not under the lead
    restated  the steps that fail compare by unfolding (rfl, show, change) or were carried, or TOPS.txt says that the theorem restates
    shared    the proofs that fail also lie under the lead, so a repair of the lead's proof could repair the named theorem too
    derived   the edit is in the text of the lead's own claim, and proofs fail since they use the lead
    stopped   each proof that fails has a step that ran out of time, depth or memory
    void      a definition no longer compiles, or the named theorem can no longer be stated
    survived  the named theorem is still proved

A failed proof does not show that the statement is false under the edit: this is read when the theorem is named. As a control, each
module in which a proof fails is also compiled on the unchanged tree, where it must pass. The folders must be built, by check.sh or lake build.
A report has one line for each row: name, verdict, up to three proofs that fail (with ! if a step is left with the goal False), the number of
modules compiled, and a digest of the row, of this program, of the toolchain, of the modules from the changed one to the theorem
and of the standards that these import. The digest leaves out the modules of this note below and beside these. --check passes if each row has a current report with the listed verdict, whatever this is.
The list plants is run/plants.tsv, which vectors.sh runs. Its verdict is vector if a test case fails, and its digest covers the toolchain, the cases
and the modules that the program runs."""
import argparse
import functools
import hashlib
import os
import re
import resource
import subprocess
import sys
import tempfile
import threading
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

LEAN = Path(__file__).resolve().parent.parent
LISTS, BUILD = LEAN / "run/mutants", LEAN / ".lake/build/lib/lean"
sys.dont_write_bytecode = True
sys.path.insert(0, str(LEAN / "check"))
import lint  # noqa: E402

sys.setrecursionlimit(100000)
path = lambda m, end=".lean": m.replace(".", "/") + end
source = functools.cache(lambda m: lint.source(LEAN / path(m)))
imports = functools.cache(lambda m: [x for x in lint.imports(source(m)) if (LEAN / path(x)).exists()])
code = functools.cache(lambda m: re.sub(r"\s*\n", "\n", lint.lex(source(m))[0]))
digest = lambda parts: hashlib.sha256("\0".join(parts).encode()).hexdigest()[:16]
rests = functools.cache(lambda m, on: m == on or any(rests(x, on) for x in imports(m)))
TOOLS = [Path(__file__).read_text().split('"""', 2)[2], code("run.Mutants"), (LEAN / "lean-toolchain").read_text(), (LEAN / "lake-manifest.json").read_text()]
CLAIMS = dict(l.split("\t")[:2] for l in (LEAN / "run/index/claims.tsv").read_text().splitlines())
TOPS = [l.split(None, 2) for f in sorted(LEAN.rglob("TOPS.txt")) if "ties" not in f.parts for l in f.read_text().splitlines() if l.strip() and l[0] != "#"]
UNFOLDING = r"mismatch\W+(The argument\s+)?(Iff\.|Eq\.)?(rfl|refl)\b|.(show|change|rfl). tactic failed|[Tt]actic .(show|change|rfl). failed|ot (a )?definitional"


def between(top, changed):
    seen, todo = set(), [top]
    while todo:
        m = todo.pop()
        if m not in seen and rests(m, changed):
            seen.add(m)
            todo += imports(m)
    return sorted(seen)


@functools.cache
def read(*modules):
    """The text without comments of the modules, and of those of the note on standards that they import."""
    root, found = next(LEAN.parents[1].glob("*-standards")) / "lean", {}
    todo = [x for m in modules for x in lint.imports(source(m))]
    while todo:
        if (m := todo.pop()) not in found and (root / path(m)).exists():
            found[m] = lint.source(root / path(m))
            todo += lint.imports(found[m])
    return [*map(code, modules)] + [re.sub(r"\s*\n", "\n", lint.lex(found[m])[0]) for m in sorted(found)]


def rows(name):
    """The rows of a list, each with its lead, its modules and its digest."""
    lead = None
    for line in (LEAN / "run/plants.tsv" if name == "plants" else LISTS / f"{name}.tsv").read_text().splitlines():
        if line.startswith("# lead "): lead = line.split()[2]
        if line.startswith("#"): continue
        id, *cells = line.replace("\\n", "\n").split("\t")
        texts, carried = {}, []
        for file, old, new in zip(*[iter(cells[:3] + cells[5:])] * 3):
            m = file[:-5].replace("/", ".")
            text = texts.get(m, source(m))
            assert text.count(old) == 1 and old != new, f"{name} {id}: the text does not stand once in {file}"
            texts[m] = text.replace(old, new)
            carried += [(m, new)]
        changed = next(iter(texts))
        if name == "plants":
            vectors = [(LEAN / f).read_text() for f in ("run/vectors.sh", "run/Vectors.lean", "run/keccak-more.txt", "run/edges.txt", "../code/common/mldsa/vectors/cases.txt")]
            yield dict(id=id, digest=digest([line, *read("Common.Seal", *between("Fips204.Run.Stream", "Common.Basic")), *TOOLS[2:], *vectors]))
            continue
        theorem, verdict = cells[3:5]
        home = lambda t: next((m for n, m, _ in TOPS if n == t and rests(m, changed)), None)
        assert home(theorem) and home(lead), f"{name} {id}: no listed theorem {theorem} or {lead} rests on {changed}"
        lines = {(m, texts[m][:texts[m].find(new)].count("\n") + 1 + k) for m, new in carried[1:] for k in range(new.count("\n") + 1)}
        yield dict(id=id, changed=changed, texts=texts, carried=lines, restates=any(n == theorem and "restates" in s for n, _, s in TOPS),
                   theorem=theorem, top=home(theorem), lead=(home(lead), lead),
                   verdict=verdict, digest=digest([id, *cells[:4], *cells[5:], lead, *TOOLS, *read(*between(home(theorem), changed))]))


def lean(folder, *args):
    with slots:
        p = subprocess.run(["lean", "--run", "run/Mutants.lean", *map(str, args)], cwd=LEAN, capture_output=True, text=True,
                           env=dict(os.environ, LEAN_PATH=f"{folder}:{LIBRARIES}", LEAN_NUM_THREADS="2"))
    return p.stdout.splitlines() + [f"error 0 stopped with code {p.returncode}: {p.stderr[-300:]!r}"] * bool(p.returncode)


under = functools.cache(lambda lead: set(lean(BUILD, "walk", *lead)))
locks = defaultdict(threading.Lock)


@functools.cache
def control(m):
    with tempfile.TemporaryDirectory() as tmp: return lean(BUILD, "build", path(m), m, Path(tmp) / "control.olean")


def once(f, x):
    with locks[x]: return f(x)


def own(work, file):
    """Makes the place of a compiled file writable. The folder work starts as links to the build, and the folders on the way are opened up."""
    for d in reversed(file.relative_to(work).parents):
        if (work / d).is_symlink() or d == Path("."):
            if d != Path("."): (work / d).unlink(); (work / d).mkdir()
            for x in (BUILD / d).iterdir():
                if not (work / d / x.name).exists(): (work / d / x.name).symlink_to(x)
    file.unlink(missing_ok=True)
    return file


def declared(text, error):
    """The kind and the last part of the name of the declaration in whose text an error lies."""
    heads = re.findall(r"^(?:@\[.*?\] |[a-z]+ )*?(theorem|lemma|def|abbrev|instance|structure|inductive|class) (\S+)",
                       "\n".join(lint.lex(text)[0].split("\n")[:int(error.split()[1])]), re.M)
    return [("lemma" if k in ("theorem", "lemma") else "definition", n.split(".")[-1]) for k, n in heads[-1:]]


def run(row):
    changed, errors = row["changed"], {}
    refused = [x for m, text in row["texts"].items() for x in lint.lint(m, text)[1]]
    assert not refused, f"{row['id']}: the lint refuses the changed text: {refused}"
    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(8) as pool:
        work = Path(tmp) / "lib"
        work.mkdir()
        for m, text in row["texts"].items(): (Path(tmp) / m).write_text(text)

        def build(m, after):
            for f in after: f.result()
            errors[m] = lean(work, "build", Path(tmp) / m if m in row["texts"] else path(m), m, work / path(m, ".olean"))

        todo = list(row["texts"])
        while todo:  # a module waits for those that it rests on, and is compiled again if one of these is
            todo = [m for m in between(row["top"], changed) if m in todo or m in errors and any(rests(m, x) for x in todo)]
            todo = sorted(todo, key=lambda m: sum(rests(m, x) for x in todo))
            jobs = {}
            for m in todo: own(work, work / path(m, ".olean"))
            for m in todo: jobs[m] = pool.submit(build, m, [f for x, f in jobs.items() if rests(m, x)])
            for f in jobs.values(): f.result()
            said = lean(work, "walk", row["top"], row["theorem"], *[BUILD / path(m, ".olean") for m in row["texts"]])
            clash = re.findall(r"import (\S+) failed, environment already contains .*? from ([\w.]+)", str([said, errors]))
            todo = ({l.split()[1] for l in said if l.startswith("stale ")} | set(sum(clash, ()))) & set(between(row["top"], changed)) - set(errors)
    failed, shared = {}, once(under, row["lead"])
    assert row["lead"][1] in shared and set(row["texts"]) <= set(errors), f"{row['id']}: the lead or a carried module is not loaded"
    for name, m, kind, a, b in [l.split()[1:] for l in said if l.startswith("failed ")]:
        assert not once(control, m), f"{m} fails with no change: {control(m)}"
        why = [e for e in errors.get(m, []) if int(a) <= int(e.split()[1]) <= int(b)]
        lost = re.search("Unknown (?:identifier|constant) .([^`]+)", " ".join(why))
        if lost or b == "0":  # Lean dropped a failed declaration or kept it with no place, and the errors in its text say why
            other = lost[1] if lost else name
            there = [(k, e) for x in errors for e in errors[x] for k, n in declared(row["texts"].get(x) or source(x), e) if n == other.split(".")[-1]]
            if there: name, kind, why = other, there[0][0], [e for _, e in there]
        if any(re.search("timeout|recursion|memory|steps exceeded|got stuck", e) for e in why): kind = "stopped"
        elif kind == "definition" or not why: kind = "definition"
        elif f"changed {CLAIMS.get(row['lead'][1])}" in said: kind = "derived"
        elif any(f".{x}".endswith(f".{name}") for x in shared): kind = "shared"
        elif kind == "claim" and row["restates"] or all(re.search(UNFOLDING, e) for e in why): kind = "restated"
        elif any((m, int(e.split()[1])) in row["carried"] for e in why): kind = "restated"
        failed.setdefault(kind, []).append(name + "!" * any("⊢ False" in e for e in why))
        if args.errors: print(f"  {row['id']}: {name} in {m}: {kind}", *[e[:args.errors] for e in why[:3]], sep="\n    ")
    if said[-1] == "missing" or said[-1].startswith("error") or "definition" in failed:
        if args.errors: print(f"  {row['id']}: {said[-1]}", *[f"{m} {e[0][:args.errors]}" for m, e in errors.items() if e][:3], sep="\n    ")
        failed = {"definition": failed.get("definition", [])}
    if any(e.startswith("error 0") for e in sum(errors.values(), said)): failed = {"stopped": []}
    kind = next((k for k in ("definition", "claim", "lemma", "restated", "shared", "derived", "stopped") if k in failed), "survived")
    line = [row["id"], kind.replace("definition", "void"), " ".join(failed.get(kind, [])[:3]) or "-", str(len(errors)), row["digest"]]
    print(*line[:4], "" if line[1] == row["verdict"] else f"(listed as {row['verdict']})", flush=True)
    return line


def plants(table):
    said = subprocess.run(["bash", "run/vectors.sh"], cwd=LEAN, capture_output=True, text=True,
                          env=dict(os.environ, JOBS=str(args.jobs), ONLY="|".join(r["id"] for r in table))).stdout
    print(said)
    assert not re.search(r"^(?!plant|control).* (fail|bound|unread)$", said, re.M) and len(re.findall("^control .*: not seen", said, re.M)) == 2, "the unchanged text fails"
    seen = dict(re.findall(r"^plant (\S+): (.*)$", said, re.M))
    return [[r["id"], "vector" if re.search(" (fail|bound)$", seen[r["id"]]) else "survived", seen[r["id"]], "-", r["digest"]] for r in table]


def report(name):
    file = LISTS / f"{name}.last"
    return {l.split("\t")[0]: l.split("\t") for l in file.read_text().splitlines()} if file.exists() else {}


ap = argparse.ArgumentParser()
ap.add_argument("lists", nargs="*")
ap.add_argument("--check", action="store_true")
ap.add_argument("--jobs", type=int, default=4)
ap.add_argument("--only", default="")
ap.add_argument("--stale", action="store_true", help="run only the rows with no current report")
ap.add_argument("--errors", type=int, default=0, help="print up to three errors of each failed proof, cut to this length")
args = ap.parse_args()
names = args.lists or ["plants"] + sorted(f.stem for f in LISTS.glob("*.tsv"))
if not args.check:
    slots = threading.Semaphore(args.jobs)
    resource.setrlimit(resource.RLIMIT_STACK, (resource.getrlimit(resource.RLIMIT_STACK)[1],) * 2)
    LIBRARIES = os.environ.get("LEAN_PATH") or subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=LEAN, text=True).strip()
    for name in names:
        table, done = list(rows(name)), report(name)
        chosen = [r for r in table if re.search(args.only, r["id"]) and not (args.stale and done.get(r["id"], [0])[-1] == r["digest"])]
        if not chosen: continue
        with ThreadPoolExecutor(args.jobs) as pool:
            done.update((l[0], l) for l in (plants(chosen) if name == "plants" else pool.map(run, chosen)))
        (LISTS / f"{name}.last").write_text("".join("\t".join(done[r["id"]]) + "\n" for r in table if r["id"] in done))
bad, total = len({f.stem for f in LISTS.glob("*.last")} - {f.stem for f in LISTS.glob("*.tsv")} - {"plants"}), Counter()
for name in names:
    table, done = list(rows(name)), report(name)
    wrong = [r["id"] for r in table if done.get(r["id"], [0] * 5)[1::3] != [r.get("verdict", "vector"), r["digest"]]]
    wrong += set(done) - {r["id"] for r in table}
    counts = Counter(l[1] for l in done.values())
    total += counts
    bad += len(wrong)
    print(f"{name}: {len(table)} rows,", ", ".join(f"{n} {v}" for v, n in counts.most_common()), *["\n  no current report or another verdict:", *wrong] * bool(wrong))
print("all:", ", ".join(f"{n} {v}" for v, n in total.most_common()))
print("fail" if bad else "pass")
sys.exit(bool(bad))
