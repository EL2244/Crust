#!/usr/bin/env python3
"""Completes, stores and renders benchmark rows. code/bench.sh calls it.

    rows.py crates WORKSPACE...   lists the crates that have a benchmark
    rows.py source CRATE FEATURES prints the digests of the files that the benchmark is built from and reads
    rows.py complete CRATE [F [WORD...]]   adds digests, compiler, flags, machine, those features F that the usual
                                  build lacks, and the words of the call to the rows on standard input; it refuses
                                  them if BENCH_SOURCE is set and differs from what source prints
    rows.py store FILE [call]     merges the rows on standard input into FILE or rows/, prints those that it leaves
                                  out and names those that it drops; the word says that no row of a call is missing
    rows.py render                writes the tables of README.md and designs/ from rows/ and designs.toml
    rows.py stale                 names the crates whose files do not give the digests in runs.json
    rows.py mark                  notes this in runs.json, so that the pages say it
    rows.py commands              checks that each row stands on its page under the run whose command made it
"""
import hashlib
import json
import os
import platform
import re
import shlex
import subprocess
import sys
import tomllib
from collections import Counter
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
STORE, RUNS = HERE / "rows", HERE / "runs.json"
FIELDS = ["design", "setting", "what", "value", "unit", "stat", "runs", "low", "high"]
# What all rows of a run share.
SHARED = ["how", "call", "env", "source", "inputs", "rustc", "flags", "features", "machine", "changed"]
# The flags of .cargo/config.toml for AArch64, which RUSTFLAGS would otherwise replace.
ARM = "-Cllvm-args=-disable-cgp -Cllvm-args=-aarch64-select-opt=false"


def packages(folder, known={}):
    """The crates of the workspace that holds a folder. Each workspace is read once."""
    folder = Path(folder).resolve()
    if folder not in known:
        command = ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"]
        found = json.loads(subprocess.run(command, cwd=folder, check=True, capture_output=True).stdout)["packages"]
        crates = {p["name"]: p for p in found}
        known |= dict.fromkeys([folder] + [Path(p["manifest_path"]).parent.resolve() for p in found], crates)
    return known[folder]


def benched(workspaces):
    for workspace in workspaces:
        if (Path(workspace) / "Cargo.toml").exists():
            for name, package in sorted(packages(workspace).items()):
                targets = {(t["kind"][0], t["name"]) for t in package["targets"]}
                if ("bench", "rows") in targets:
                    level = ((package["metadata"] or {}).get("bench") or {}).get("target-cpu", "x86-64-v3")
                    # The BLS library selects its fast multiplication by the feature adx.
                    # The last flag keeps masked selections from becoming branches.
                    flags = f"-Ctarget-cpu={level} -Ctarget-feature=+adx -Cllvm-args=-x86-cmov-converter=false"
                    if platform.machine() != "x86_64":
                        flags = ARM if platform.machine() == "aarch64" else ""
                    units = any(t["test"] for t in package["targets"] if t["kind"][0] == "lib")
                    tests = ["file"] * (("test", "vectors") in targets) + ["units"] * units
                    yield workspace, name, "+".join(tests) or "none", flags


# Space and line comments, and then one token of Rust: a string, a character, a word, a run of operators or one other sign.
TOKEN = re.compile(r"""(?>\s*(?://[^\n]*\s*)*)(/\*|[bc]?r(#*)".*?"\2|[bc]?"(?:[^"\\]|\\.)*"|b?'(?:[^'\\\n]|\\[^\n][^'\n]*)'|\w+"""
                   r"""|(?:[-&|<>=!+*%^.:]|/(?![/*]))+|.|\Z)""", re.S)
PLAIN = re.compile(r'"[^"\\]*"')


def tokens(text):
    """The tokens of a Rust file, without space and comments."""
    found, at = [], 0
    while at < len(text):
        for match in TOKEN.finditer(text, at):
            at = match.end()
            if match[1] == "/*":
                break
            found.append(match[1])
        depth = int(match[1] == "/*")
        while depth:
            mark = re.compile(r"/\*|\*/").search(text, at)
            depth, at = depth + (1 if mark[0] == "/*" else -1), mark.end()
    return [token for token in found if token]


def past(words, at, ends):
    """The place after the first of these ends outside brackets, or that of the bracket that closes around it."""
    depth = 0
    for at in range(at, len(words)):
        depth += (words[at] in ("(", "[", "{")) - (words[at] in (")", "]", "}"))
        if depth < 0:
            return at
        if depth == 0 and words[at] in ends:
            return at + 1
    return len(words)


def holds(words, build):
    """Whether a condition of cfg holds, or None if that depends on the target. A crate can enter a build twice, so a
    build names the conditions that hold both times and the features that are on once."""
    always, may = build
    if words[1:2] == ["("]:
        parts, at = [], 2
        while at < len(words) - 1:
            end = past(words, at, ",")
            parts.append(holds(words[at:end - (words[end - 1] == ",")], build))
            at = end
        if words[0] == "not":
            return None if parts[0] is None else not parts[0]
        settles = words[0] == "any"
        return settles if settles in parts else None if None in parts else not settles
    if words[0] == "feature":
        return True if words[2] in always else None if words[2] in may else False
    return words[0] in always if words[0] in ("test", "doctest", "lean", "valgrind") else None


@cache
def compiled(file, build):
    """The tokens of a file without documentation, and without the items that the build leaves out."""
    words, kept, at = tokens(file.read_text()), [], 0
    for mark in [place for place, word in enumerate(words) if word == "#"]:
        start = mark + 1 + (words[mark + 1] == "!")
        if mark < at or words[start] != "[":
            continue
        end = past(words, start, "]")
        if words[start + 1] == "cfg" and holds(words[start + 3:end - 2], build) is False:
            if start > mark + 1:
                return []
            while words[end] == "#":
                end = past(words, end + 1, "]")
            first = [word for word in words[end:end + 8] if word not in ("pub", "(", "crate", "super", ")")]
            plain = first[0] in ("use", "let", "static", "type") or first[0] == "const" and first[1] != "fn"
            block = first[0] in ("mod", "fn", "impl", "struct", "enum", "trait", "const", "async", "unsafe")
            end = past(words, end, ";" if plain else ";}" if block else ";},")
        elif words[start + 1] != "doc":
            continue
        kept, at = kept + words[at:mark], end
    return kept + words[at:]


@cache
def modules(file, build, below):
    """The modules of a file, which lie in the folder below, and the files that it includes. Each comes with the folder
    of its own modules, or with None if it holds no Rust."""
    words, found, inside, depth, paths = compiled(file, build), [], [], 0, []
    for at, word in enumerate(words):
        if word in ("path", "mod", "include", "include_str", "include_bytes"):
            after = words[at + 1:at + 4] + ["", "", ""]
            # A path starts from the folder here.
            here, folder = (inside[-1][0],) * 2 if inside else (file.parent, below)
            if word == "path" and after[0] == "=" and PLAIN.fullmatch(after[1]):
                paths.append(after[1][1:-1])
            elif word == "mod" and after[1] == "{":
                inside.append((here / paths[-1] if paths else folder / after[0], depth))
            elif word == "mod" and after[1] == ";":
                places = [here / path for path in paths] + [folder / after[0] / "mod.rs"]
                found += [(place.resolve(), place.resolve().parent) for place in places]
                found.append(((folder / f"{after[0]}.rs").resolve(), (folder / after[0]).resolve()))
            elif after[:2] == ["!", "("] and PLAIN.fullmatch(after[2]):
                found.append(((file.parent / after[2][1:-1]).resolve(), below if word == "include" else None))
        elif word in ("{", "}", ";"):
            paths, depth = [], depth + (word == "{") - (word == "}")
            if inside and depth == inside[-1][1]:
                inside.pop()
    # Only tests read prose and manifests.
    return [one for one in found if one[0].is_file() and one[0].suffix not in (".md", ".toml")]


def reached(file, build, below, found):
    """Adds a file and all files that it takes in."""
    if (file, below) not in found:
        found.add((file, below))
        for one in modules(file, build, below) if below else []:
            reached(one[0], build, one[1], found)
    return found


@cache
def sealed(file, build, below):
    """A digest of a file and of all files that it takes in, which stand in the place of their paths."""
    if not below:
        return hashlib.sha256(file.read_bytes()).hexdigest()
    text = re.sub(r'(\npath\n=|\ninclude\w*\n!\n\()\n"[^"\\]*"', r"\1", "\n".join(compiled(file, build)))
    parts = [text] + [sealed(one, build, under) for one, under in modules(file, build, below)]
    return hashlib.sha256(json.dumps(parts).encode()).hexdigest()


@cache
def tree(workspace, crate, named):
    """The crates and features of a build for x86-64, so that the list is the same on each machine."""
    command = ["cargo", "tree", "--locked", "-p", crate, "--features", named, "--target", "x86_64-unknown-linux-gnu",
               "--prefix", "none", "--format", "{p}|{f}"]
    lines = subprocess.run(command, cwd=workspace, check=True, capture_output=True, text=True).stdout.splitlines()
    return sorted({line.removesuffix(" (*)") for line in lines if line})


def roots(workspace, crate, named):
    """The first files of what the benchmarks of a crate are built from under the named features, each with its
    edition. Cargo sets cfg(test) for benchmarks alone."""
    found = {}
    for line in tree(workspace, crate, named):
        if ours := re.fullmatch(r"(\S+) .* \((/[^)]*)\)\|(.*)", line):
            found.setdefault((ours[1], ours[2]), []).append(frozenset(f'"{name}"' for name in ours[3].split(",") if name))
    for (name, folder), on in sorted(found.items()):
        package, always, may = packages(folder)[name], frozenset.intersection(*on), frozenset.union(*on)
        for target in sorted(package["targets"], key=lambda target: (target["kind"], target["name"])):
            kind, file = target["kind"][0], Path(target["src_path"]).resolve()
            if kind in ("lib", "proc-macro", "custom-build"):
                yield package["edition"], (file, (always, may), file.parent)
            elif kind == "bench" and name == crate:
                yield package["edition"], (file, (always | {"test"}, may), file.parent)
        if name == "fastp":  # its assembly, that for AArch64 in the parts from which it is joined
            for file in sorted(x for at in ("small/asm/*.inc", "small/asm/*x86_64.S", "parts/*") for x in Path(folder).parent.glob(at)):
                yield package["edition"], (file, (always, may), None)


def source(workspace, crate, named=""):
    """A digest of what the benchmarks of a crate are built from: the tokens of our code, the files that it includes,
    profiles, editions, features and the versions of other crates. Comments, paths and code that the build leaves out
    do not enter."""
    profiles = tomllib.loads((Path(workspace) / "Cargo.toml").read_text()).get("profile", {})
    if not any(line.startswith("fastp ") for line in tree(workspace, crate, named)):  # its settings count where it is built
        profiles.get("release", {}).get("package", {}).pop("fastp", None)
    facts = [profiles.get("release"), profiles.get("bench"),
             [re.sub(r" \(/[^)]*\)", "", line) for line in tree(workspace, crate, named)],
             [[edition, sealed(*root)] for edition, root in roots(workspace, crate, named)]]
    return hashlib.sha256(json.dumps(facts, sort_keys=True).encode()).hexdigest()[:12]


def inputs(workspace, crate, named=""):
    """A digest of the stored files that a benchmark may read while it runs, if designs.toml names any. It takes their
    contents in the order of their paths."""
    readers = tomllib.loads((HERE / "designs.toml").read_text())["inputs"]
    built = {file for _, root in roots(workspace, crate, named) for file, _ in reached(*root, set())}
    patterns = {pattern for reader, patterns in readers.items() if HERE.parent / reader in built for pattern in patterns}
    files = {file for pattern in patterns for file in HERE.parent.glob(pattern) if file.is_file()}
    parts = [hashlib.sha256(file.read_bytes()).digest() for file in sorted(files)]
    return hashlib.sha256(b"".join(parts)).hexdigest()[:12] if parts else ""


def machine():
    lines = Path("/proc/cpuinfo").read_text().splitlines()
    # On AArch64 the kernel gives no name, and lscpu finds it from the part number.
    if not any(line.startswith("model name") for line in lines):
        lines = subprocess.run("LC_ALL=C lscpu", shell=True, capture_output=True, text=True).stdout.splitlines()
    names = [line.split(":", 1)[1].strip() for line in lines if line.lower().startswith("model name")]
    processor = names[0] if names and names[0] != "-" else platform.machine()
    memory = int(Path("/proc/meminfo").read_text().split()[1]) * 1024
    limit = Path("/sys/fs/cgroup/memory.max")
    if limit.exists() and limit.read_text().strip().isdigit():
        memory = min(memory, int(limit.read_text()))
    return {"processor": processor, "cores": len(os.sched_getaffinity(0)), "memory_gib": round(memory / 2**30)}


def further(crate, named):
    """The named features that a build with no name lacks."""
    command = ["cargo", "tree", "--locked", "-p", crate, "--depth", "0", "--format", "{f}"]
    usual = subprocess.run(command, check=True, capture_output=True, text=True).stdout.split("\n")[0].split(",")
    return ",".join(sorted(set(re.findall(r"[^ ,]+", named)) - set(usual)))


def variables(cores):
    """The variables that change a run. Counts of threads stay out where the cores give both."""
    threads = ["METER_THREADS", "RAYON_NUM_THREADS"]
    usual = all(os.environ.get(name, str(cores)) == str(cores) for name in threads)
    names = threads * (not usual) + ["BENCH_FLAGS", "GRAUPEL_KERNEL", "GRAUPEL_SEEDED_BUILD", "ONE_BY_ONE"]
    return " ".join(f"{name}={shlex.quote(os.environ[name])}" for name in names if name in os.environ)


def command(row):
    """The command that made a row, from the folder of the note."""
    last = row["machine"]["cores"] - 1
    parts = [row.get("env"), f"taskset -c {'0-' * (last > 0)}{last} bash code/bench.sh", row["crate"], row["call"]]
    return " ".join(filter(None, parts))


def complete(crate, named="", *words):
    rustc = subprocess.run(["rustc", "-V"], check=True, capture_output=True, text=True).stdout.strip()
    added = {"how": "measured", "crate": crate, "call": shlex.join(words), "source": source(Path.cwd(), crate, named), "rustc": rustc,
             "flags": os.environ.get("RUSTFLAGS", ""), "features": further(crate, named), "machine": machine()}
    if env := variables(added["machine"]["cores"]):
        added["env"] = env
    if read := inputs(Path.cwd(), crate, named):
        added["inputs"] = read
    lines = [line for line in sys.stdin if line.startswith("{")]
    if os.environ.get("BENCH_SOURCE") not in (None, added["source"] + read):
        sys.exit("".join(lines) + f"\nthe files of {crate} changed during the run, so these rows are refused")
    rows = [json.loads(line) for line in lines]
    if not rows or any(list(row) != FIELDS for row in rows):
        sys.exit(f"{crate} printed no row, or a row with other fields than {FIELDS}")
    if len({key(row) for row in rows}) != len(rows):
        sys.exit(f"{crate} printed two rows with one design, setting and cost")
    for row in rows:
        print(json.dumps({"id": f"{row['design']}#{anchor(row)}"} | row | added, separators=(",", ":")))


def key(row):
    return row["design"], json.dumps(row["setting"], sort_keys=True), row["what"]


def slug(setting):
    words = "-".join(f"{k}{v}" if isinstance(v, int) else f"{k}-{v}" for k, v in setting.items())
    return re.sub(r"[^a-z0-9]+", "-", words.lower())


def anchor(row):
    """The name of a row within its design, such as bytes-later-t3-n5-f2."""
    return "-".join(part for part in (row["what"], slug(row["setting"])) if part)


def features(design, setting):
    """The features that designs.toml names for a setting."""
    named = design.get("features", {}).items()
    return next((name for name, parts in named if any(part.items() <= setting.items() for part in parts)), "")


def load(path=STORE):
    """The rows of a file or of the store, with what runs.json says of their runs."""
    files = sorted(path.glob("*.jsonl")) if path.is_dir() else [path] * path.exists()
    rows = [json.loads(line) for file in files for line in file.read_text().splitlines()]
    runs = json.loads(RUNS.read_text()) if any("run" in row for row in rows) else {}
    return [row | runs.get(row.pop("run", None), {}) for row in rows]


def plain(rows, new=()):
    """Stops at a row whose names cannot name a file, or whose words hold tags, bars, code marks, brackets, quotes or
    line breaks. It then prints the new rows."""
    for row in rows:
        names = all(re.fullmatch(r"[a-z0-9-]+", str(row.get(field))) for field in ("design", "what", "crate"))
        if not names or re.search(r"[<>|`\[\]\\]", json.dumps(row, ensure_ascii=False)):
            print("".join(json.dumps(one, separators=(",", ":")) + "\n" for one in new), end="")
            sys.exit(f"a name has other signs than a-z, 0-9 and -, or a word holds markup: {json.dumps(row)}")


def store(path, word=""):
    """New rows replace the stored rows with their design, setting and cost, and the other rows of their commands: all,
    or with no word those of their settings."""
    if path.is_dir() and path.resolve() != STORE.resolve():
        sys.exit(f"{path} is neither a file nor the folder rows")
    new = [json.loads(line) for line in sys.stdin]
    if not new:
        sys.exit("no row to store")
    designs = {design["id"]: design for design in tomllib.loads((HERE / "designs.toml").read_text())["design"]}
    named = lambda row: features(designs.get(row["design"], {}), row["setting"])
    # A row that was built with other features than designs.toml names is printed, and the stored rows of its setting stay.
    # So is a row of a form that designs.toml does not list.
    fits = lambda row: row["design"] in designs and row["features"] == named(row)
    left, new = [row for row in new if not fits(row)], [row for row in new if fits(row)]
    stay = {key(row)[:2]: row for row in left}
    for (design, setting), row in stay.items():
        print(f"not stored: {design} {setting} was built with the features '{row['features']}', "
              f"and designs.toml names '{named(row)}'" if design in designs else f"not stored: designs.toml lacks {design}", file=sys.stderr)
    for row in left:
        print(json.dumps(row, separators=(",", ":")))
    if not new:
        sys.exit(1)
    call = lambda row: (command(row), not word and key(row)[:2])
    keys, calls = {key(row) for row in new}, {call(row) for row in new}
    mine = lambda row: "call" in row and call(row) in calls and key(row)[:2] not in stay
    others = [row for row in load(path) if key(row) not in keys]
    if path.is_dir():
        plain(new + others, new)
    for (design, setting), count in Counter(key(row)[:2] for row in others if mine(row)).items():
        print(f"dropped: {design} {setting}, {count} rows", file=sys.stderr)
    rows = [row for row in others if not mine(row)] + new
    rows = [row | {"id": f"{row['design']}#{anchor(row)}"} for row in rows]
    rows.sort(key=lambda r: (r["design"], r["setting"].get("n", 0), r["setting"].get("t", 0), key(r)))
    files = {path: rows}
    if path.is_dir():
        # What all rows of a run share is stored once.
        runs = {}
        for row in rows:
            if any(part.items() <= row["setting"].items() for part in designs.get(row["design"], {}).get("computed", [])):
                row["how"] = "computed"
            shared = {field: row.pop(field) for field in SHARED if field in row}
            name = hashlib.sha256(json.dumps(shared, sort_keys=True).encode()).hexdigest()[:8]
            row["run"] = f"{row['crate']}-{name}"
            runs[row["run"]] = shared
        RUNS.write_text(json.dumps(runs, indent=1, sort_keys=True) + "\n")
        files = {file: [] for file in path.glob("*.jsonl")}
        for row in rows:
            files.setdefault(path / f"{row['design']}.jsonl", []).append(row)
    for file, part in files.items():
        if part:
            file.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in part))
        else:
            file.unlink()


def present():
    """The crates with a benchmark, and a test whether the digests of a run differ from those of the present files."""
    places = {crate: workspace for workspace, crate, _, _ in benched([HERE.parent / "code", HERE.parent / "commonware"])}
    now = cache(lambda crate, named: (source(places[crate], crate, named), inputs(places[crate], crate, named)))
    return places, lambda crate, run: crate not in places or (run["source"], run.get("inputs", "")) != now(crate, run["features"])


def stale():
    (now, changed), rows = present(), load()
    late = sorted({row["crate"] for row in rows if changed(row["crate"], row)} | now.keys() - {row["crate"] for row in rows})
    print("\n".join(late))
    sys.exit(1 if late else 0)


def mark():
    changed, runs = present()[1], json.loads(RUNS.read_text())
    for name, run in runs.items():
        run.pop("changed", None)
        if changed(name.rsplit("-", 1)[0], run):
            run["changed"] = True
    RUNS.write_text(json.dumps(runs, indent=1, sort_keys=True) + "\n")


def commands():
    rows, shown, faults = load(), {}, {}
    designs = {row["design"] for row in rows}
    for page in sorted((HERE / "designs").glob("*.md")):
        # The further parts of a long page bear a number.
        design, above = page.stem if page.stem in designs else page.stem.rsplit("-", 1)[0], None
        text = page.read_text()
        runs = dict(re.findall(r'^\| <a id="run-(\d+)"></a>\d+ \| `([^`]+)`', text, re.M))
        for line in text.splitlines():
            if line.startswith(("## ", "[Run ")):
                above = runs.get(re.findall(r"\d+", line)[0]) if line[0] == "[" else None
            elif line.startswith('| <a id="run-'):
                continue
            elif cost := re.match(r'\| <a id="([^"]+)">', line):
                shown.setdefault(f"{design}#{cost[1]}", []).append(above)
    known = packages(HERE.parent / "code") | packages(HERE.parent / "commonware")
    for row in rows:
        above, fault = shown.pop(row["id"], []), None
        if "call" not in row:
            fault = "no record of the call"
        elif above != [command(row)]:
            fault = f"not under its command alone, {command(row)}"
        else:
            # As in bench.sh, the last word of a name counts.
            words = dict(word.split("=", 1) for word in shlex.split(row["call"]) if "=" in word)
            package = known.get(row["crate"], {"targets": [], "features": {}})
            if words.get("bench", "rows") not in [t["name"] for t in package["targets"] if t["kind"] == ["bench"]]:
                fault = f"no such benchmark, {command(row)}"
            elif set(re.findall(r"[^ ,]+", words.get("features", ""))) - package["features"].keys():
                fault = f"no such feature, {command(row)}"
        if fault:
            faults.setdefault((row["design"], fault), []).append(row["id"])
    for name in shown:
        faults.setdefault((name.split("#")[0], "on the page and not stored"), []).append(name)
    for (design, fault), names in faults.items():
        print(f"{design}: {len(names)} rows, {fault} (first {names[0]})")
    print(f"{len(rows)} rows, {sum(map(len, faults.values()))} faults")
    sys.exit(1 if faults else 0)


if __name__ == "__main__":
    match sys.argv[1:]:
        case ["crates", *workspaces]:
            for workspace, name, vectors, flags in benched(workspaces):
                print(workspace, name, vectors, flags)
        case ["source", crate, more]:
            print(source(Path.cwd(), crate, more) + inputs(Path.cwd(), crate, more))
        case ["complete", crate, *words]:
            complete(crate, *words)
        case ["store", path, *word] if word in ([], ["call"]):
            store(Path(path), *word)
        case ["render"]:
            sys.dont_write_bytecode = True
            import tables

            tables.render()
        case ["stale"]:
            stale()
        case ["mark"]:
            mark()
        case ["commands"]:
            commands()
        case _:
            sys.exit(__doc__)
