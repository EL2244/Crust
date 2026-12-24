#!/usr/bin/env python3
"""test-mutants.py CRATE [--jobs J] [--features F] [--only PATTERN] [--package P] [--skip TESTS] [--test FILES] [--list LIST] [--comments] [--ignored] [--report OUT [--named] [--where | --every] [--apart] [--missing] [--part K/N] [--keep NAME] [--check]]  tests the tests of a crate by changing its source.

CRATE is a folder under code/, or ../commonware/NAME. Each row of CRATE/tests/mutants.tsv holds an id, a path from src/, a text that occurs
once in it, and its replacement (\\n stands for a new line). A fifth column names a feature that the row needs (none stands for the build with no default feature), and rows with one id
apply together. The script runs the crate's tests with no change, then applies one row at a time to a copy of the workspace, and names each
row under which they still pass or do not end. P names another build of the same source, and LIST a file of tests/ in place of mutants.tsv.
TESTS are tests to leave out, and FILES the only files of tests/ to run, each parted by commas (lib stands for the tests under src/, and
PACKAGE:FILE for a file of another package). The word none in a sixth column marks a row under which all tests must pass, and --comments
runs the rows that stand as comments, each with this mark. --ignored adds the tests that are marked as ignored. TEST_SECONDS bounds each run of cargo (1800 unless set). The exit code is 0 if
each row has the verdict that is due, 1 if a row survives, times out or is caught against its sixth column, and 2 in all other cases.

With --report the script writes OUT, a path from CRATE, with one line for each id: its verdict, a digest of the row and of the source on
which it ran (of the files of tests, the one that caught it), and the program and name of a test that ran alone, passed with no change and failed under the row. A test that OUT already
names for a row runs first. If it does not fail, each test is timed with no change, once for each digest, and the tests run until one fails:
those whose names hold a word of the sixth column (parted by commas), those that caught rows near this one, and then all others, the
short ones first. Tests that take ten times their own time and a minute are stopped, and run again at the end. Rows that --only leaves out keep their lines while their digests
hold, or with --apart have none. --missing leaves out the rows whose lines hold, --part takes the K-th of N
stretches of rows (the reports of several parts join by cat, and the next call writes one line for each id), and --keep leaves the builds in place for the next call with this name. --check only counts the lines, with the exit
code 1 if a digest does not hold. With --named a row counts as caught only by a test whose name holds a word
of its sixth column. With --where a line also gives the place and the words of the first panic. With --every all tests run, with no change
and then to their end under each chosen row, and OUT lists each test that failed."""
import argparse
import collections
import concurrent.futures
import filecmp
import functools
import hashlib
import json
import os
import queue
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from pathlib import Path

given = argparse.ArgumentParser()
given.add_argument("crate")
given.add_argument("--jobs", type=int, default=2)
given.add_argument("--features", default="")
given.add_argument("--only", default="")
given.add_argument("--package")
given.add_argument("--skip", default="")
given.add_argument("--test", default="")
given.add_argument("--list", default="mutants.tsv")
given.add_argument("--comments", action="store_true")
given.add_argument("--ignored", action="store_true")
given.add_argument("--report")
given.add_argument("--named", action="store_true")
given.add_argument("--where", action="store_true")
given.add_argument("--every", action="store_true")
given.add_argument("--check", action="store_true")
given.add_argument("--apart", action="store_true")
given.add_argument("--missing", action="store_true")
given.add_argument("--part", default="1/1")
given.add_argument("--keep")
args = given.parse_args()
if (args.named or args.where or args.every or args.check or args.apart or args.missing) and not args.report or args.where and args.every:
    given.error("--named, --where, --every, --apart, --missing and --check need --report, and --where does not go with --every")
note = Path(__file__).resolve().parents[2]
crate = (note / "code" / args.crate).resolve().relative_to(note)
name = args.package or tomllib.loads((note / crate / "Cargo.toml").read_text())["package"]["name"]
if not (note / crate / "tests" / args.list).is_file():
    print("no file", crate / "tests" / args.list, file=sys.stderr)
    sys.exit(2)
parts = [line.split("\t") for line in (note / crate / "tests" / args.list).read_text().splitlines()]
if args.comments:
    parts = [[r[0][1:].strip(), *r[1:4], "".join(r[4:5]), "none"] for r in parts if r[0].startswith("#") and len(r) > 3 and (note / crate / "src" / r[1]).is_file()]
parts = [r for r in parts if r[0] and not r[0].startswith("#")]
if short := [r[0] for r in parts if len(r) < 4]:
    print("fewer than four fields:", *short, file=sys.stderr)
    sys.exit(2)
listed = list({r[0]: r for r in reversed(parts)}.values())[::-1]
rows = [r for r in listed if re.search(args.only, r[0])]
if not rows:
    print("no row to run", file=sys.stderr)
    sys.exit(2)
LIMIT = int(os.environ.get("TEST_SECONDS", "1800"))
RERUN = r"to rerun pass .(?:-p \S+ )?(--\w+(?: [\w-]+)?)"
SKIP = [y for x in args.skip.split(",") if x for y in ("--skip", x)]
# A program is cargo's options for one file of tests, and the empty one stands for all files of the crate.
PROGRAMS = ["-p %s " % p * bool(p) + ("--lib" if f == "lib" else "--test " + f) for p, _, f in (x.rpartition(":") for x in args.test.split(",") if x)] or [""]


IGNORED = ["--include-ignored"] * args.ignored
FAILED = r"test (\S+)(?: - should panic)? \.\.\. FAILED"
SHARE = str(max(2, os.cpu_count() // args.jobs))


def cargo(copy, features, program, *more, limit=LIMIT, stop=False):
    """The exit code and the output of cargo test. With stop the run ends at the first test that fails."""
    env = dict({"RUST_TEST_THREADS": SHARE, "CARGO_BUILD_JOBS": SHARE} if copy != same else {}, **os.environ)
    env.update(CARGO_TARGET_DIR=str(copy / "target"), CARGO_BUILD_BUILD_DIR=str(copy / "target"), CARGO_TERM_COLOR="never")
    own = [] if program.startswith("-p ") else ["-p", name, *["--no-default-features"] * (features == "none"), "--features", features * (features != "none")]
    line = ["cargo", "test", "--locked", "-q", *own, *program.split(), *more, *IGNORED * ("--" in more)]
    # A session of its own, so that the time limit ends a looping test program with cargo. An interrupt from the terminal does not reach it, so a run can outlive this script.
    with tempfile.TemporaryFile(dir=work) as out, subprocess.Popen(line, cwd=copy / crate.parts[0], env=env, stdout=out, stderr=out, start_new_session=True) as run:
        code, end = None, time.monotonic() + limit
        while code is None:
            try:
                code = run.wait(timeout=0.5 if stop else limit)
            except subprocess.TimeoutExpired:
                if stop and re.search(FAILED.encode(), os.pread(out.fileno(), 1 << 24, 0)):
                    code = 101
                elif time.monotonic() >= end:
                    code = 124
                if code:
                    os.killpg(run.pid, signal.SIGKILL)
        out.seek(0)
        return code, out.read().decode(errors="replace")


def passed(outs):
    """The verdict where no test fails."""
    return ("survives" if any(re.search(r"^running [1-9]", x, re.M) for x in outs) else "runs no test",)


def plain(copy, features):
    """The verdict with no report."""
    outs = []
    for more, failed in ((["--no-run"], "does not compile"), (["--", *SKIP], "caught")):
        for program in PROGRAMS:
            code, out = cargo(copy, features, program, *more)
            if code:
                return ("times out" if code == 124 else failed,)
            outs.append(out)
    return passed(outs)


def names(out):
    """The tests in the last list of failures."""
    return [re.sub(r" \(line \d+\).*", "", x) for x in re.findall(r"^    (\S.*)$", out[out.rfind("\nfailures:\n"):].split("\n\n")[0], re.M)]


def every(copy, features):
    """A verdict, and the program and name of each test that fails."""
    found, outs = [], []
    for program in PROGRAMS:
        code, out = cargo(copy, features, program, "--no-fail-fast", "--", *SKIP)
        cut = re.split(RERUN, out)
        if code == 124 or "SIGKILL" in out:
            return ("times out",)
        if code and len(cut) == 1:
            return ("does not compile",)
        outs.append(out)
        found += [x for text, failed in zip(cut[::2], cut[1::2]) for test in names(text) or ["(ends before its summary)"] for x in (program or failed, test)]
    return ("caught", *found) if found else passed(outs)


def alone(copy, features, program, test, limit=LIMIT):
    """What one test does. A test in a comment goes by its item, since a change can move its line."""
    code, out = cargo(copy, features, program, "--", *(test.split()[2:3] if program == "--doc" else ["--exact", test]), limit=limit)
    panic = re.search(r"panicked at (?:/\S*/(?=library/)|/\S*/registry/src/[^/]*/)?(\S+:\d+):\d+:\n(.*)", out.replace(str(copy) + "/", "")) or re.search(r"(signal: \d+), (\w+)", out)
    places[copy] = " ".join(" ".join(panic.groups()).split())[:160] if panic else "no panic"
    if code == 124 or "SIGKILL" in out:
        return "times out"
    if "error: could not compile" in out:
        return "does not compile"
    if not re.search(r"^running [1-9]", out, re.M):
        return "is not found"
    return "fails" if code else "passes" if re.search(r"^test result: ok\. [1-9]", out, re.M) else "is not found"


def caught(copy, program, test):
    return ("caught", program, test, *[places[copy]] * args.where)


def timed(features, program, path, test):
    """The seconds of a test that passes alone with no change, or nothing."""
    pinned = tomllib.loads((note / crate.parts[0] / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
    start = time.monotonic()
    home = same / crate if not program.startswith("-p ") else None
    try:
        ran = home and subprocess.run([path, "--exact", test, *IGNORED], cwd=home, env=dict(os.environ, CARGO_MANIFEST_DIR=str(home), RUSTUP_TOOLCHAIN=pinned), capture_output=True, timeout=LIMIT)
    except subprocess.TimeoutExpired:
        return print("too long with no change:", program, test, file=sys.stderr)
    if ran and not ran.returncode:
        return time.monotonic() - start if re.search(rb"test result: ok\. [1-9]", ran.stdout) else None
    start = time.monotonic()
    if (end := alone(same, features, program, test)) == "passes":
        return time.monotonic() - start
    if end != "is not found":
        print("fails with no change:", program, test, file=sys.stderr)


def table(features):
    """The seconds of each test by program, and whether the comments hold tests."""
    with timing:
        if features not in tables:
            kept = CACHE / ("times-%s.json" % hashlib.sha256((with_tests().hexdigest() + features).encode()).hexdigest()[:16])
            if not kept.is_file():
                tests, comments = [], "--doc" in PROGRAMS
                for chosen in PROGRAMS:
                    code, out = cargo(same, features, chosen, "--no-run", "--message-format=json")
                    if code:
                        sys.exit("the tests do not build with no change")
                    for x in [json.loads(x) for x in out.splitlines() if x.startswith('{"reason":"compiler-artifact"')]:
                        if x["executable"] and x["profile"]["test"]:
                            kind = x["target"]["kind"][0]
                            program = chosen or ("--%s %s" % (kind, x["target"]["name"]) if kind in ("test", "bin", "example", "bench") else "--lib")
                            found = subprocess.run([x["executable"], "--list", *SKIP], capture_output=True, text=True).stdout
                            tests += [(program, x["executable"], y) for y in re.findall(r"^(\S+): test$", found, re.M)]
                    if not chosen:
                        code, out = cargo(same, features, "--doc", "--", *SKIP)
                        comments = not code and passed([out]) == ("survives",)
                with concurrent.futures.ThreadPoolExecutor(max(args.jobs, os.cpu_count() // 2)) as pool:
                    seconds = list(pool.map(lambda x: timed(features, *x), tests))
                found = collections.defaultdict(dict)
                for (program, _, test), x in zip(tests, seconds):
                    if x is not None:
                        found[program][test] = round(x, 2)
                kept.write_text(json.dumps([found, comments]))
            tables[features] = json.loads(kept.read_text())
            controls.update({(features, x, y): True for x, tests in tables[features][0].items() for y in tests})
    return tables[features]


def batch(copy, features, program, tests, short):
    """Runs some tests of one program until one fails. Gives a verdict, or nothing if all pass."""
    code, out = cargo(copy, features, program, "--no-run")
    if code:
        return ("times out" if code == 124 else "does not compile",)
    limit = lambda *x: min(LIMIT, 60 + 10 * max(x) + 5 * sum(x) / int(SHARE)) if short else LIMIT
    code, out = cargo(copy, features, program, "--", "--format", "pretty", "--exact", *tests, limit=limit(*tests.values()), stop=True)
    if code in (0, 124):
        return ("times out",) if code else None
    # A program that ends with no word on a test has each of its tests run alone.
    ends = {}
    for x in [x for x in re.findall(FAILED, out) if x in tests] or sorted(tests, key=tests.get):
        ends[x] = alone(copy, features, program, x, limit(tests[x]))
        if ends[x] == "fails":
            return caught(copy, program, x)
    return ("times out",) if "times out" in ends.values() else ("fails in company only",)


def in_comments(copy, features):
    code, out = cargo(copy, features, "--doc", "--", *SKIP)
    if code in (0, 124):
        return ("times out",) if code else None
    return next((caught(copy, "--doc", x) for x in names(out) if alone(copy, features, "--doc", x) == "fails"), ("does not compile",))


def order(row, times):
    """The tests in groups, each of one program, in the order in which they run."""
    head, words, at, near = re.match(r"[A-Za-z]*", row[0])[0], words_of(row), listed.index(row), collections.Counter()
    for k, other in enumerate(listed):
        if (known := tuple(lines[other[0]][1:3])) and known[1] in times.get(known[0], ()):
            near[known] += 0.01 + (other[1] == row[1]) + 2 * (re.match(r"[A-Za-z]*", other[0])[0] == head) + 8 / (1 + abs(k - at))
    worth = collections.Counter()
    for (program, _), x in near.items():
        worth[program] += x
    left = {(x, y): z for x, tests in times.items() for y, z in tests.items()}
    best = sorted(near, key=lambda x: -near[x] / (20 + left[x]))[:6]
    steps = [[x for x in left if any(w in x[1] for w in words)], [x for x in left if x[0].split()[-1] in words], best[:2], best]
    for named in (True, False):
        for most in (8, 120, LIMIT):
            steps.append([x for x in left if left[x] <= most and (not named or len(head) > 3 and head in x[0].split()[-1])])
    for step in steps:
        groups = collections.defaultdict(dict)
        for x in [x for x in step if x in left]:
            groups[x[0]][x[1]] = left.pop(x)
        yield from sorted(groups.items(), key=lambda x: (-worth[x[0]], (20 + sum(x[1].values())) / len(x[1])))


def witness(copy, row):
    """A verdict, and the test behind it."""
    features, words, known = features_of(row), words_of(row), lines[row[0]][1:3]
    if known and words != ["none"] and control(features, *known) and (not args.named or any(x in known[1] for x in words)):
        if (end := alone(copy, features, *known)) in ("fails", "does not compile"):
            return caught(copy, *known) if end == "fails" else (end,)
    (times, comments), doubt = table(features), None
    groups = [(x, y, True) for x, y in [*order(row, times), *[("--doc", None)] * comments]]
    for program, tests, short in groups:
        found = batch(copy, features, program, tests, short) if tests else in_comments(copy, features)
        if found == ("times out",) and tests and short:
            groups.append((program, tests, False))
            continue
        if found and found[0] == "caught" and args.named and not any(x in found[2] for x in words):
            return ("caught by another test", *found[1:])
        if found and found[0] in ("caught", "does not compile"):
            return found
        doubt = doubt or found
    return doubt or ("survives" if times or comments else "runs no test",)


def control(*test):
    """Whether a test passes with no change."""
    if test not in controls:
        controls[test] = alone(same, *test) == "passes"
    return controls[test]


def words_of(row):
    return [x for x in "".join(row[5:6]).split(",") if x]


def features_of(row):
    return ",".join(dict.fromkeys(x for x in (args.features, *row[4:5]) if x))


def changed(copy, row):
    """The files that a row changes, each with its old and its new text, or nothing if the row does not apply."""
    texts = {}
    for part in (r for r in parts if r[0] == row[0]):
        path, (old, new) = Path(os.path.normpath(copy / crate / "src" / part[1])), (x.replace("\\n", "\n") for x in part[2:4])
        if not path.is_file():
            return {}
        first, last = texts.get(path) or (path.read_text(),) * 2
        if last.count(old) != 1:
            return {}
        texts[path] = first, last.replace(old, new)
    return texts


def one(row):
    copy, features = copies.get(), features_of(row)
    try:
        texts, found = changed(copy, row), ("does not apply",)
        if texts:
            try:
                for path, (_, last) in texts.items():
                    path.write_text(last)
                found = every(copy, features) if args.every else witness(copy, row) if args.report else plain(copy, features)
            finally:
                for path, (first, _) in texts.items():
                    path.write_text(first)
        if found[1:] and not args.every and not control(features, *found[1:3]):
            found = ("fails with no change", *found[1:])
    finally:
        copies.put(copy)
    if args.report:
        with writing:
            lines[row[0]] = found
            save()
    return found[0]


def gather(start, home, files):
    """Adds a file, or the files of a folder but for reports, texts, scripts and lists of changes, and all that these take by path."""
    for path in [start] if start.is_file() else [x for x in start.rglob("*") if x.is_file() and not re.search(r"/runs/|\.md$|\.py$|mutants[^/]*\.tsv$", os.path.relpath(x, note)) and x.name != args.list and x not in roots.values()]:
        if path not in files:
            files.add(path)
            text = path.read_text() if path.suffix == ".rs" else ""
            for module, read, kept in re.findall(r'#\[path = "(.*?)"|include\w*!\(\s*"(.*?)"|MANIFEST_DIR"\),\s*"/(.*?)"', text):
                named = Path(os.path.normpath(home / kept if kept else path.parent / (module or read)))
                for x in {named, named.parent} if module and named.is_file() else {named}:
                    gather(x, home, files)


def source():
    """A digest of the choice of tests and of what they build and read: the tested packages, those below them, the profiles and the compiler."""
    top = note / crate.parts[0]
    meta = json.loads(subprocess.run(["cargo", "metadata", "--locked", "--all-features", "--format-version=1"], cwd=top, capture_output=True, check=True).stdout)
    nodes, packages = {x["id"]: x for x in meta["resolve"]["nodes"]}, {x["id"]: x for x in meta["packages"]}
    tested = [k for k, x in packages.items() if not x["source"] and x["name"] in {name, *(p.split()[1] for p in PROGRAMS if p.startswith("-p "))}]
    seen, todo, files = set(), list(tested), {top / "rust-toolchain.toml", *top.glob(".cargo/config.toml")}
    while todo:
        if (k := todo.pop()) not in seen:
            seen.add(k)
            todo += [d["pkg"] for d in nodes[k]["deps"] if k in tested or any(x["kind"] != "dev" for x in d["dep_kinds"])]
    for k in tested:
        home, own = Path(packages[k]["manifest_path"]).parent, packages[k]["name"]
        tests = [x for x in packages[k]["targets"] if x["kind"] == ["test"] and Path(x["src_path"]).name != "main.rs"]
        roots.update({("-p %s " % own * (own != name) + "--test " + x["name"], home): Path(os.path.normpath(x["src_path"])) for x in tests})
    for k in [k for k in seen if not packages[k]["source"]]:
        home = Path(packages[k]["manifest_path"]).parent
        for target in packages[k]["targets"]:
            kind, path = target["kind"][0], Path(os.path.normpath(target["src_path"]))
            if kind not in ("bench", "example") and (kind != "test" or k in tested):
                gather(path if kind == "custom-build" else path.parent, home, files)
        lower.update([home / "Cargo.toml"] * (k not in tested))
        for x in ("Cargo.toml", "vectors"):
            gather(home / x, home, files)
        if packages[k]["name"] == "fastp":  # its assembly, that for AArch64 in the parts from which it is joined
            files |= {*home.glob("asm/*.inc"), home / "asm/machine_x86_64.S", *home.parent.glob("parts/*")}
    chosen = [name, args.features, args.skip, args.test, args.named, args.every, os.environ.get("FULL"), os.environ.get("HOSTILE_SECONDS")]
    chosen += filter(None, [os.environ.get("RUSTFLAGS"), args.ignored])
    below = sorted(packages[k]["name"] + packages[k]["version"] for k in seen)
    profiles = tomllib.loads((top / "Cargo.toml").read_text()).get("profile")
    for x in {"fastp"} - {packages[k]["name"] for k in seen}:  # its settings count where it is built
        for profile in profiles.values():
            profile.get("package", {}).pop(x, None)
    out = hashlib.sha256(json.dumps([chosen, below, profiles]).encode())
    add(out, files - unbuilt(files, {Path(os.path.normpath(x["src_path"])).parent for k in tested for x in packages[k]["targets"]}))
    for (program, home), path in roots.items():
        more = set(files)
        gather(path, home, more)
        apart[program] = add(hashlib.sha256(), more - files).digest()
    return out


def unbuilt(files, homes):
    """The files that a package below the tested ones takes only under cfg(test)."""
    out = set()
    for path in [x for x in files if x.suffix == ".rs" and not any(x.is_relative_to(home) for home in homes)]:
        for by, module in re.findall(r'(?m)^#\[cfg\(test\)\]\n(?:#\[path = "(.*?)"\]\n)?(?:pub(?:\(\w+\))? )?mod (\w+);', path.read_text()):
            folder = path.parent if by or path.stem in ("lib", "mod", "main") else path.with_suffix("")
            named = Path(os.path.normpath(folder / (by or module + ".rs")))
            out |= {x for x in files if x == named or not by and x.is_relative_to(folder / module)}
    return out


@functools.cache
def read(path):
    """The bytes of a file that count. Lines of Rust that are comments do not, unless they hold tests, nor does a module that only ct.sh builds,
    nor what the manifest of a package below the tested ones says of its own tests."""
    text = path.read_bytes()
    if path in lower:
        kept = tomllib.loads(text.decode())
        for table in (kept, *kept.get("target", {}).values()):
            for x in ("dev-dependencies", "test", "bench", "example"):
                table.pop(x, None)
        kept["target"] = {x: y for x, y in kept.get("target", {}).items() if y}
        return json.dumps(kept, sort_keys=True).encode()
    if path.suffix == ".rs":
        text = re.sub(rb"(?ms)^#\[cfg\(valgrind\)\]\n(#\[[^\n]*\n)*mod \w+ \{\n.*?^\}\n", b"", text)
        text = re.sub(rb"(?ms)^([ \t]*//[/!] *(```|~~~).*?^[ \t]*//[/!] *\2[^\n]*\n)|^[ \t]*//(?![/!] {5})[^\n]*\n", rb"\1", text)
    return text


def add(out, files):
    for path in sorted(files):
        out.update(read(path))
    return out


def with_tests(line=()):
    """The digest of the source with the file of tests that a line names, or with all that run."""
    out = whole.copy()
    one = line[:1] == ("caught",) and not args.every
    for program in sorted(apart):
        if program == line[1] if one else not args.test or program in PROGRAMS:
            out.update(apart[program])
    return out


def digest(row, line):
    out = with_tests(line)
    for part in (r for r in parts if r[0] == row[0]):
        path = Path(os.path.normpath(note / crate / "src" / part[1]))
        out.update("\t".join(part[1:6]).encode())
        if path.is_file():
            # A comment can change how often the text occurs, and the line that --where names.
            out.update(entire(path) if args.where else read(path) + b"%d" % entire(path).count(part[2].replace("\\n", "\n").encode()))
    return out.hexdigest()[:8]


def save():
    left = {"--jobs", "--part", "--keep", *["--only"] * (not (args.every or args.apart))}
    line = shlex.join(x for k, x in enumerate(sys.argv[1:]) if not {x.split("=")[0], sys.argv[k]} & left and x != "--missing")
    env = "".join("%s=%s " % (x, shlex.quote(os.environ[x])) for x in ("FULL", "HOSTILE_SECONDS", "TEST_SECONDS", "RUSTFLAGS") if x in os.environ)
    head = "# id\tverdict\tdigest\tprogram\ttest" + "\tfirst panic" * args.where + "\tand so on for each test that fails" * args.every
    body = ["\t".join((r[0], lines[r[0]][0], digest(r, lines[r[0]]) if lines[r[0]][0] != "not run" else "-", *lines[r[0]][1:])) for r in shown]
    report.parent.mkdir(exist_ok=True)
    report.write_text("\n".join(["# %spython3 tools/test-mutants.py %s" % (env, line), head, *body, "# " + counted()]) + "\n")


def counted():
    return "%d rows: " % len(shown) + ", ".join("%d %s" % (n, x) for x, n in collections.Counter(lines[r[0]][0] for r in shown).most_common())


def renew(to):
    """Makes or mends a copy of the workspace. A file that is mended gets the time of now, so that cargo builds it again."""
    new = not to.exists()
    for part in {"code", "specs", crate.parts[0]}:
        put = lambda x, y: shutil.copy2(x, y) if new else os.path.isfile(y) and filecmp.cmp(x, y, shallow=False) or shutil.copy(x, y)
        shutil.copytree(note / part, to / part, ignore=shutil.ignore_patterns("target", ".git"), copy_function=put, dirs_exist_ok=True)
        for path in sorted((x for x in (to / part).rglob("*") if not (note / x.relative_to(to)).exists()), reverse=True):
            path.rmdir() if path.is_dir() else path.unlink()


controls, places, lines, tables = {}, {}, collections.defaultdict(lambda: ("not run",)), {}
roots, apart, lower, entire = {}, {}, set(), functools.cache(Path.read_bytes)
writing, timing = threading.Lock(), threading.Lock()
wanted = lambda r: "survives" if words_of(r) == ["none"] else "caught"
if args.report:
    report, shown, whole = note / crate / args.report, rows if args.every or args.apart else listed, source()
    named = {r[0]: r for r in shown}
    for x in [line.split("\t") for line in report.read_text().splitlines()] if report.is_file() else []:
        if len(x) > 2 and x[0] in named:
            found = (x[1], *x[3:]) if x[2] == digest(named[x[0]], (x[1], *x[3:])) else ("not run", *x[3:5] * (len(x) > 4))
            lines[x[0]] = max(found, lines[x[0]], key=lambda y: (y[0] == "caught", y[0] != "not run", len(y) > 1))
    if args.check:
        print(counted())
        sys.exit(any(lines[r[0]][0] == "not run" for r in shown))
k, n = map(int, args.part.split("/"))
rows = [r for r in rows[(k - 1) * len(rows) // n : k * len(rows) // n] if not (args.missing and lines[r[0]][0] != "not run")]
for r in rows if args.report else []:
    known = () if args.every else lines[r[0]][1:3]
    if known and (any(x in known[1] for x in SKIP[1::2]) or args.test and known[0] not in PROGRAMS):
        known = ()
    lines[r[0]] = ("not run", *known)
if not rows:
    save()
    sys.exit(0)
# Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
CACHE = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
CACHE.mkdir(parents=True, exist_ok=True)
work, copies = CACHE / ("kept-" + args.keep) if args.keep else Path(tempfile.mkdtemp(prefix="test-mutants-", dir=CACHE)), queue.Queue()
# One copy stays as it is. The others take its builds, so that the crates below are built once.
same = work / "same"
mark, what = work / "built", json.dumps([args.crate, name, args.list, args.test, os.environ.get("RUSTFLAGS")])
if fresh := not mark.is_file() or mark.read_text() != what:
    mark.unlink(missing_ok=True)
    for path in [x for x in same.glob("target/debug/*/*") if x.is_file() and not x.suffix]:
        path.unlink()
renew(same)
(curve := work / "000002-fast-p521-p384").unlink(missing_ok=True)  # commonware takes a crate from there
curve.symlink_to(note.parent / curve.name)
for features in sorted(set(map(features_of, rows))):
    whole_run = args.every or not args.report
    if any(cargo(same, features, program, *(["--", *SKIP] if whole_run else ["--no-run"]))[0] for program in PROGRAMS):
        shutil.rmtree(work)
        print("the tests fail with no change", file=sys.stderr)
        sys.exit(2)
shutil.rmtree(same / "target/debug/incremental", ignore_errors=True)
for j in range(min(args.jobs, len(rows))):
    if fresh or not (work / str(j)).exists():
        shutil.rmtree(work / str(j), ignore_errors=True)
        subprocess.run(["cp", "-a", same, work / str(j)], check=True)
        # Cargo names a source outside the folder of its package by its full path, so such a build is made again.
        for path in [x for x in (work / str(j)).glob("target/debug/.fingerprint/*/dep-*") if bytes(same) in x.read_bytes()]:
            path.unlink()
    renew(work / str(j))
    copies.put(work / str(j))
mark.write_text(what)
with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    results = list(pool.map(one, rows))
if not args.keep:
    shutil.rmtree(work)
due = list(map(wanted, rows))
for row, result, right in zip(rows, results, due):
    if {result, right} != {"caught"}:
        print(row[0], row[1], result)
print("%d rows, %d caught" % (len(rows), results.count("caught")) + ", %d marked none" % due.count("survives") * ("survives" in due))
sys.exit(0 if results == due else 1 if set(results) <= {"caught", "survives", "times out", "caught by another test"} else 2)
