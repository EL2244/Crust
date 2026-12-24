#!/usr/bin/env python3
"""variants.py EXPERIMENT [--only PATTERN] [--write] [--keep FOLDER]  plays attacks on our crates as they are built and with one rule dropped.

EXPERIMENT is a folder under code/. Each file EXPERIMENT/variants/NAME.toml holds
    rule      the rule that the change drops, in words
    package, test             the package and its file of tests that plays the attack (with no test, those of the library)
    filter, features, release, workspace    optional: a filter on test names, features (the default ones are then off),
                              the release profile, and "commonware" for the second workspace
    [[edit]] file, old, new   the change: a path from the folder of the workspace, a text that occurs once in it, and its replacement
    [[lay]] from, to          optional: a file of EXPERIMENT that both runs find at the path "to" of the workspace
    [[both]] file, old, new   optional: a change that both runs take, such as a private item made public or a hash cut short
    shared                    what the changes for both runs do, in words, for the head of NAME.out
    parts                     optional: names of files in EXPERIMENT/variants/parts, whose lay, both and shared come first
    suites                    optional: packages whose own tests also run with the change, as NAME and then :all, :release or :FEATURES
                              beside the default ones. The output names the tests that fail with the change and pass without it.
                              Ignored tests do not run, and seeds are fixed.
The script copies the source, runs the test, applies the change, runs the same test again, and compares the printed lines
that hold "play: " with NAME.out. A file with no rule and no edit gives the first run alone. Both runs set PLAY_REPORT, under which a play prints its outcome and expects none.
--write stores NAME.out, unless both runs print the same. --keep names a folder that keeps the copy and its build for the next call.
It must be new, empty or kept by an earlier call, since other files under its folders code and specs are deleted.
The exit code is 1 if an output differs or a run fails, and 2 if no file is chosen, a file is malformed, a change does not apply or the folder is refused.
TEST_SECONDS bounds each run of cargo (1800 unless set)."""
import argparse
import difflib
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

given = argparse.ArgumentParser()
given.add_argument("experiment")
given.add_argument("--only", default="")
given.add_argument("--write", action="store_true")
given.add_argument("--keep")
args = given.parse_args()
note = Path(__file__).resolve().parents[2]
home = (note / "code" / args.experiment).resolve()
chosen = [p for p in sorted((home / "variants").glob("*.toml")) if re.search(args.only, p.stem)]
if not chosen:
    print("no variant to run", file=sys.stderr)
    sys.exit(2)
OF_PARTS = {"lay", "both", "shared"}
KEYS = OF_PARTS | {"rule", "package", "test", "filter", "features", "release", "workspace", "edit", "parts", "suites"}
TABLES = {"lay": {"from", "to"}, "both": {"file", "old", "new"}, "edit": {"file", "old", "new"}}


def place(v, path):
    """A path from the folder of the workspace, as a path from the note."""
    return Path(os.path.normpath(Path(v["workspace"], path)))


def read(path):
    """A variant with its parts joined in. A malformed file raises an error."""
    v = tomllib.loads(path.read_text())
    parts = [tomllib.loads((home / "variants" / "parts" / (p + ".toml")).read_text()) for p in v.get("parts", [])]
    if set(v) - KEYS or any(set(p) - OF_PARTS for p in parts) or "package" not in v:
        raise ValueError("a key is unknown, or the package is missing")
    for kind in ("lay", "both"):
        v[kind] = [x for part in (*parts, v) for x in part.get(kind, [])]
    v["shared"] = [part["shared"] for part in (*parts, v) if "shared" in part]
    v.setdefault("edit", [])
    v.setdefault("workspace", "code")
    if any(set(x) != keys for kind, keys in TABLES.items() for x in v[kind]):
        raise ValueError("a table has other keys than its own")
    if ("rule" in v) != bool(v["edit"]) or bool(v["both"]) > bool(v["shared"]) or ("suites" in v) > ("rule" in v):
        raise ValueError("rule and edit go together, both needs shared, and suites needs an edit")
    places = [place(v, x.get("to") or x["file"]) for kind in TABLES for x in v[kind]]
    if any(p.parts[0] not in ("code", "specs", v["workspace"]) for p in places) or not all((home / f["from"]).is_file() for f in v["lay"]):
        raise ValueError("a path leaves the copy, or a file to lay is missing")
    return v


variants = {}
for path in chosen:
    try:
        variants[path.stem] = read(path)
    except (OSError, ValueError) as e:
        print(path.stem + ":", e, file=sys.stderr)
        sys.exit(2)
# The files that some variant changes or lays. Each run sets all of them.
moved = {place(v, e["file"]) for v in variants.values() for e in v["both"] + v["edit"]}
moved |= {place(v, f["to"]) for v in variants.values() for f in v["lay"]}
LIMIT = int(os.environ.get("TEST_SECONDS", "1800"))
if args.keep:
    work = Path(args.keep).resolve()
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()) and not (work / ".variants").exists():
        print(work, "holds files that this script did not write", file=sys.stderr)
        sys.exit(2)
    (work / ".variants").touch()
else:
    # Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
    cache.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="variants-", dir=cache))


def put(path, data):
    """Writes a file unless it holds these bytes, so that cargo builds again only what has changed."""
    if not path.is_file() or path.read_bytes() != data:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)


def copy(part):
    """Makes work/part equal to the source, apart from the moved files."""
    def files(top):
        for folder, below, names in os.walk(top):
            below[:] = [b for b in below if b not in ("target", ".git", "__pycache__")]
            yield from (Path(folder, name).relative_to(top) for name in names)
    apart = {path.relative_to(part) for path in moved if path.is_relative_to(part)}
    wanted = set(files(note / part)) - apart
    for path in set(files(work / part)) - wanted - apart:
        (work / part / path).unlink()
    for folder, _, _ in os.walk(work / part, topdown=False):      # Cargo takes an empty folder for a crate with no manifest.
        if not os.listdir(folder):
            os.rmdir(folder)
    for path in wanted:
        data = (note / part / path).read_bytes()
        if str(path) == "Cargo.toml":      # A crate of another note stays in its place.
            data = data.replace(b'"../../000002-', b'"%s/000002-' % bytes(note.parent))
        put(work / part / path, data)
        shutil.copymode(note / part / path, work / part / path)


def cargo(space, line, **more):
    """The exit code and the output of cargo test."""
    env = dict(os.environ, CARGO_TARGET_DIR=str(work / ("target-" + space)), CARGO_BUILD_BUILD_DIR=str(work / ("target-" + space)), **more)
    # A session of its own, so that the time limit ends a looping test program with cargo.
    with subprocess.Popen(["cargo", "test", "--locked", *line], cwd=work / space, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, start_new_session=True) as run:
        try:
            text = run.communicate(timeout=LIMIT)[0]
        except subprocess.TimeoutExpired:
            os.killpg(run.pid, signal.SIGKILL)
            return None, "stopped after %d s" % LIMIT
    return run.returncode, text


def play(v):
    """The lines of the plays, or None and the end of the output if the run fails."""
    line = ["-p", v["package"], *(["--test", v["test"]] if "test" in v else ["--lib"])]
    line += ["--release"] * v.get("release", False)
    line += ["--no-default-features", "--features", v["features"]] if "features" in v else []
    code, text = cargo(v["workspace"], line + ["--", "--nocapture", "--test-threads=1", *v.get("filter", "").split()], PLAY_REPORT="1")
    lines = re.findall(r"play: (.*)", text)
    return (lines, "") if code == 0 and lines else (None, text[-3000:])


def suite(v, name, only=()):
    """The tests of a package that fail, or None and the end of the output if the run breaks off. A program that aborts counts as one test."""
    package, *more = name.split(":")
    line = ["-p", package, "--no-fail-fast", *({"all": "--all-features", "release": "--release"}.get(x, "--features=" + x) for x in more)]
    # A filter finds neither programs nor tests in comments, whose names hold a space.
    code, text = cargo(v["workspace"], line + ["--", "--exact", *only] * bool(only and " " not in "".join(only)), HARNESS_SEED="variants")
    programs = re.split(r"^ +(?:Running|Doc-tests) ", text, flags=re.M)[1:]
    failed = {re.sub(r" \(line \d+\).*", "", x.strip()) for block in re.findall(r"^failures:\n((?:    \S.*\n)+)", text, re.M) for x in block.splitlines()}
    failed |= {"the program " + p.split(" (")[0] for p in programs if not re.search(r"^test result: ", p, re.M)}
    return (failed, "") if code is not None and programs and bool(code) == bool(failed) else (None, text[-3000:])


def state(held):
    """Gives each moved file its bytes in held, or those of the source."""
    for path in moved:
        if path in held or (note / path).is_file():
            put(work / path, held[path] if path in held else (note / path).read_bytes())
        else:
            (work / path).unlink(missing_ok=True)


def changed(held, v, edits):
    """The files after the edits, or the reason why one does not apply."""
    held = dict(held)
    for e in edits:
        path = place(v, e["file"])
        if path not in held and not (note / path).is_file():
            return "no file " + e["file"]
        text = (held[path] if path in held else (note / path).read_bytes()).decode()
        if text.count(e["old"]) != 1:
            return "the change does not apply to %s: %s" % (e["file"], e["old"].strip().split("\n")[0])
        held[path] = text.replace(e["old"], e["new"]).encode()
    return held


def one(name, v):
    """Gives the exit code and a reason."""
    laid = {place(v, f["to"]): (home / f["from"]).read_bytes() for f in v["lay"]}
    if taken := [str(path) for path in laid if (note / path).exists()]:
        return 2, "a laid file would replace " + " ".join(taken)
    before = changed(laid, v, v["both"])
    after = before if isinstance(before, str) else changed(before, v, v["edit"])
    if isinstance(after, str):
        return 2, after
    state(before)
    built, why = play(v)
    if built is None:
        return 1, "the run as built fails\n" + why
    printed = ["as built", *("  " + x for x in built)]
    if v["edit"]:
        state(after)
        other, why = play(v)
        if other is None:
            return 1, "the run with the change fails\n" + why
        if built == other:
            return 1, "both runs print the same\n" + "\n".join(built)
        printed = ["dropped: " + v["rule"], *printed, "with the change", *("  " + x for x in other)]
        runs = [(package, *suite(v, package)) for package in v.get("suites", [])]
        state(before)
        for package, failed, why in runs:
            again, why = suite(v, package, sorted(failed)) if failed else (failed, why)
            if again is None:
                return 1, "the tests of %s break off\n%s" % (package, why)
            printed.append("tests of %s that fail with the change alone: %s" % (package, ", ".join(sorted(failed - again)) or "none"))
    printed = "\n".join([*("in each run: " + x for x in v["shared"]), *printed, ""])
    stored = home / "variants" / (name + ".out")
    if args.write:
        stored.write_text(printed)
    old = stored.read_text() if stored.is_file() else ""
    return (0, "") if old == printed else (1, "\n".join(difflib.unified_diff(old.splitlines(), printed.splitlines(), "expected", "printed", lineterm="", n=0)))


for part in {"code", "specs", *(v["workspace"] for v in variants.values())}:
    copy(part)
worst = 0
for name, v in variants.items():
    code, why = one(name, v)
    print("%-44s %s" % (name, "FAIL" if code else "pass"), flush=True)
    if why:
        print("    " + why.replace("\n", "\n    "), flush=True)
    worst = max(worst, code)
if not args.keep:
    shutil.rmtree(work)
sys.exit(worst)
