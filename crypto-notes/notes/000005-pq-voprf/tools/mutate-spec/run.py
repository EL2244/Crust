#!/usr/bin/env python3
"""run.py [--shard I/N] [--out DIR] [PATTERN] | run.py table [DIR]: mutation test of the definitions under the claims.

Each mutant of tools/mutate-spec/*.mut changes definitions to which a claim of lean/Challenge or a witness unfolds; others are refused.
The files whose terms depend on a changed definition are compiled again, in the order of imports, until a proof fails on which a claim
or a witness rests. The result lists these proofs and claims. It is reused while the mutant and the files that it affects are unchanged but for comments;
otherwise the control, or one proof that failed in it, is tried first. PATTERN is matched against FILE.mut:NAME:READING.
"table" writes results/mutate-spec.tsv. It refuses older results, a failure under the mutants of control.mut, a mutant marked fails that
survives and one marked weaker that names no control.
MUT_DRY=1 prints for each mutant without a "$" line the number of files to compile again, or why it does not apply. Needs a built tree (tools/lk build).

A mutant is a line "## NAME | fails, none or weaker | NOTE" ("fails": a proof must fail; "none": expected to be harmless, though proofs may break
on it; "weaker": the claims say less, so their proofs can be repaired, and "? THEOREM" names the control in Witness/ whose own proof must
fail), then for each edit "@ FILE" (under lean/Sylvanite; "@* FILE" changes every occurrence, "@*" alone in every file), "- old" and "+ new",
with \\n for a line break. "! TEXT" records a reading: needed (a claim becomes false or weaker), proof-only (a proof uses the clause; no
attack is known), redundant, stronger or unstated (the claims do not need it; proofs that break on these are repaired only as far as "~" goes).
"~ FILE" starts an edit that carries the change through a proof or a helper, to see how far it goes.
"$ SUITE a.b=EXPR" sets a value of params/suites.json to EXPR of its old value x and runs the generators again; since the Rust keeps
its constants, only proofs that do not rest on translated code count.
"""
import difflib
import functools
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import threading
import time
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
LEAN, WORK = ROOT / "lean", ROOT / "target/mutate-spec"
BUILD = LEAN / ".lake/build/lib/lean"
JOBS = threading.Semaphore(int(os.environ.get("MUT_JOBS", 7)))
LIMIT = int(os.environ.get("MUT_TIMEOUT", 1500))
path = lambda m: LEAN / (m.replace(".", "/") + ".lean")
prop = lambda n: n.split(".")[-1] if n.startswith("Sylvanite.Claim.") else "witness"


def mutants():
    out = []
    for f in sorted(HERE.glob("*.mut")):
        for line in f.read_text().splitlines():
            if line.startswith("## "):
                name, expect, note = (x.strip() for x in line[3:].split("|", 2))
                out.append(dict(file=f.name, name=name, expect=expect, note=note, edits=[], review="", control=""))
            elif line.startswith("$ "):
                out[-1]["edits"].append(("$", *line[2:].split(" ", 1), False))
            elif line.startswith(("@", "~")):
                every, file = line[1] == "*", "Sylvanite." + line[2:].strip()[:-5].replace("/", ".")
            elif line.startswith("- "):
                old = line[2:].replace("\\n", "\n")
            elif line.startswith("+"):
                out[-1]["edits"].append((file, old, line[2:].replace("\\n", "\n"), every))
            elif line.startswith("? "):
                out[-1]["control"] = line[2:].strip()
            elif line.startswith("! "):
                out[-1]["review"] = line[2:]
    return out


def bare(text):
    """The hash of Lean source without its comments."""
    out, i = [], 0
    while m := re.compile(r'/-|--|"(?:\\.|[^"\\])*"', re.S).search(text, i):
        out.append(text[i:m.start()] + m[0] * (m[0][0] == '"'))
        i, depth = m.end(), m[0] == "/-"
        if m[0] == "--":
            i = text.find("\n", i) % (len(text) + 1)
        while depth and (n := re.compile("/-|-/").search(text, i)):
            depth, i = depth + (1 if n[0] == "/-" else -1), n.end()
    return hashlib.sha256(" ".join(("".join(out) + text[i:]).split()).encode()).hexdigest()


def key_of(tree, mu, mods):
    return hashlib.sha256(repr((mu["edits"] + [mu["control"]] * bool(mu["control"]), sorted((m, tree.bare[m]) for m in mods))).encode()).hexdigest()[:16]


def lean_path(lib):
    if not hasattr(lean_path, "base"):
        lean_path.base = subprocess.run([ROOT / "tools/lk", "env", "printenv", "LEAN_PATH"], capture_output=True, text=True,
                                        check=True).stdout.strip().split(":")
    return ":".join(str(lib) if Path(p).resolve() == BUILD.resolve() else p for p in lean_path.base)


@functools.cache
def lean():
    return subprocess.run([ROOT / "tools/lk", "env", "which", "lean"], capture_output=True, text=True, check=True).stdout.strip()


class Tree:
    """The built tree: imports, constants and who mentions whom."""

    def __init__(self):
        mods = [".".join(p.relative_to(LEAN).with_suffix("").parts) for p in (LEAN / "Sylvanite").rglob("*.lean")]
        read = functools.cache(lambda m: [y for x in re.findall(r"^import ((?:Sylvanite|Meta)\S*)", path(m).read_text(), re.M)
                                          for y in (read(x) if x.startswith("Meta") else [x])])
        self.imports = {m: read(m) for m in mods}
        self.code = code = functools.cache(lambda m: m.startswith("Sylvanite.Gen") or any(map(code, self.imports.get(m, []))))

        shown = re.compile(r"\.Witness\.|(Witness|Toy)\w*$|Wit$").search
        tops = [m for m in mods if ".Solution." in m or shown(m) or re.search(r"theorem \S+_witness\b", path(m).read_text())]
        if not os.environ.get("MUT_BUILT"):
            subprocess.run([ROOT / "tools/lk", "build", *tops], capture_output=True, check=True)
        self.mods = sorted(self.closure(tops))
        self.hash = {m: hashlib.sha256(path(m).read_bytes()).hexdigest() for m in self.closure(tops)}
        self.bare = {m: bare(path(m).read_text()) for m in self.hash}
        cache = WORK / ("graph-" + hashlib.sha256(repr(sorted(self.hash.items())).encode()).hexdigest()[:16])
        if not cache.exists():
            WORK.mkdir(parents=True, exist_ok=True)
            cache.write_bytes(subprocess.run([lean(), "--tstack=1000000", "--run", HERE / "Elab.lean", "graph", *self.mods], check=True,
                                             capture_output=True, cwd=LEAN, env=dict(os.environ, LEAN_PATH=lean_path(BUILD))).stdout)
        if not (found := cache.with_suffix(".foreign")).exists():
            found.write_bytes(subprocess.run([lean(), "--run", HERE / "Elab.lean", "foreign", *tops], check=True, capture_output=True,
                                             cwd=LEAN, env=dict(os.environ, LEAN_PATH=lean_path(BUILD))).stdout)
        self.foreign = [x.split(" ", 1) for x in found.read_text().splitlines()]
        self.rows, self.made = defaultdict(list), defaultdict(list)
        for line in cache.read_text().splitlines():
            r = json.loads(line)
            self.rows[r[1]].append(r)
            self.made[r[0]].append(r)
        row = {r[0]: r for rs in self.rows.values() for r in rs}
        self.heads = tuple(n for n, r in row.items() if r[2] and r[3] and not n.startswith("_private")
                           and (n.startswith("Sylvanite.Claim.") and ".Solution." in r[1] or shown(r[1]) or n.endswith("_witness")))
        self.row, self.home, self.uses = row, {n: r[1] for n, r in row.items()}, {}
        # meaning: who changes meaning with a constant; mention: whose term names it.
        self.meaning, self.mention, self.aux, self.used_by = defaultdict(set), defaultdict(set), defaultdict(set), defaultdict(list)
        for rs in self.rows.values():
            for n, m, thm, _, _, ty, val in rs:
                for d in ty if thm else ty + val:
                    self.meaning[d].add(n)
                for d in ty + val:
                    self.mention[d].add(m)
                    self.used_by[d].append(n)
                if (k := re.match(r"(?:_private\.[\w.]*?\.0\.)?(.*?)\.(_|match_|proof_|eq_|splitter)", n)):
                    self.aux[k[1]].add(n)

    def followed(self, mu):
        """The theorems to follow and the files that they use."""
        heads = mu.get("hint") or self.heads
        if heads not in self.uses:
            seen, todo = set(), list(heads)
            while todo:
                if (n := todo.pop()) not in seen:
                    seen.add(n)
                    todo += self.row[n][5] + self.row[n][6]
            self.uses[heads] = {self.row[n][1] for n in seen}
        return heads, self.uses[heads]

    def on(self, n):
        """The claims and witnesses that rest on n."""
        seen, todo = set(), [n]
        while todo:
            if (n := todo.pop()) not in seen:
                seen.add(n)
                todo += self.used_by[n]
        return seen & set(self.heads)

    def closure(self, tops):
        seen, todo = set(), list(tops)
        while todo:
            if (m := todo.pop()) not in seen:
                seen.add(m)
                todo += self.imports.get(m, [])
        return seen

    def regenerate(self, mu):
        """The files that the generators write from changed parameters, and the constants whose text differs."""
        sets = [e[1:3] for e in mu["edits"] if e[0] == "$"]
        if not sets:
            return {}, []
        w = WORK / ("gen-" + mu["name"])
        shutil.rmtree(w, ignore_errors=True)
        for d in ("tools", "params", "lean/Sylvanite", "code/reduce/src"):
            shutil.copytree(ROOT / d, w / d, ignore=shutil.ignore_patterns(".lake", "target"))
        data = json.loads((w / "params/suites.json").read_text())
        for suite, assign in sets:
            keys, expr = assign.split("=", 1)
            *up, last = [int(k) if k.isdigit() else k for k in keys.split(".")]
            at = next(s for s in data["suites"] if s["name"] == suite)
            for k in up:
                at = at[k]
            old = at[last]
            at[last] = type(old)(eval(expr, {"x": int(old) if isinstance(old, str) else old}))
        (w / "params/suites.json").write_text(json.dumps(data))
        # Some generators read what others write.
        for g in 3 * sorted(g for g in (w / "tools").rglob("*.py") if "from put import" in g.read_text()):
            subprocess.run([sys.executable, g], cwd=w, capture_output=True)  # safe: a generator may refuse the changed value
        text, todo = {}, []
        for m in self.mods:
            a, b = path(m).read_text(), (w / path(m).relative_to(ROOT)).read_text()
            if a != b:
                text[m] = b
                for op, i, j, _, _ in difflib.SequenceMatcher(None, a.split("\n"), b.split("\n"), autojunk=False).get_opcodes():
                    todo += [r[0] for r in self.rows[m] if op != "equal" and r[3] and r[3] <= max(j, i + 1) and i + 1 <= r[4]]
        shutil.rmtree(w)
        return text, todo

    def affected(self, mu):
        """The new texts, and the modules to compile again."""
        text, todo = self.regenerate(mu)
        edits = []
        for m, old, new, every in mu["edits"]:
            if m == "$":
                continue
            where = [x for x in self.mods if old in path(x).read_text()] if m == "Sylvanite." else [m]
            if not where:
                raise ValueError(f"no file has {old!r}")
            edits += [(x, old, new, every) for x in where]
        for m, old, new, every in edits:
            base, t = path(m).read_text(), text.get(m) or path(m).read_text()
            if t.count(old) != 1 and not (every and old in t):
                raise ValueError(f"{m}: {t.count(old)} occurrences of {old!r}")
            text[m] = t.replace(old, new)
            for k in re.finditer(re.escape(old), base):
                a, b = base.count("\n", 0, k.start()) + 1, base.count("\n", 0, k.end()) + 1
                todo += [r[0] for r in self.rows[m] if r[3] and r[3] <= b and a <= r[4]]
        changed = set()
        while todo:
            if (n := todo.pop()) not in changed:
                changed.add(n)
                todo += self.meaning[n] | self.aux[n]
        stale = {m for n in changed for m in self.mention[n]}
        if mu["control"]:
            named = [h for h in changed & set(self.heads) if ("." + h).endswith("." + mu["control"]) and prop(h) == "witness"]
            if len(named) != 1:
                raise ValueError(f"the control names {len(named)} witnesses under the change")
            mu["control"] = named[0]
        mu["changed"] = changed
        mu["heads"], needed = self.followed(mu)
        mu["under"] = sorted({prop(h) for h in changed & set(self.heads)})
        if not mu["under"]:
            raise ValueError("under no claim or witness")
        mods = (set(text) | stale) & needed
        if any(e[0] == "$" for e in mu["edits"]):
            mods, stale = ({m for m in x if not self.code(m)} for x in (mods, stale))
        return text, mods, (set(text) | stale) - mods


def room(lock=threading.Lock()):
    """Waits, for at most five minutes, until 12 GB of memory are free."""
    with lock:
        for _ in range(150):
            if int(re.search(r"MemAvailable:\s+(\d+)", open("/proc/meminfo").read())[1]) > 12e6:
                break
            time.sleep(2)
        time.sleep(0.3)


def give_up(src, log, rows):
    """Lean drops a theorem whose proof runs out of heartbeats. Replaces such a proof by sorry and returns its message."""
    lines, spans = src.read_text().split("\n"), [r[3:5] for r in map(json.loads, rows.splitlines()) if r[3]]
    for x in log.splitlines():
        if not (x.startswith("{") and (e := json.loads(x))["severity"] == "error"):
            continue
        at = e["pos"]["line"] - 1
        if any(a <= at + 1 <= b for a, b in spans):
            continue
        a = next((i for i in range(at, -1, -1) if re.match(r"\S", lines[i])), 0)
        b = next((i for i in range(at + 1, len(lines)) if re.match(r"\S", lines[i])), len(lines))
        decl, depth = "\n".join(lines[a:b]), 0
        if not re.match(r"(@\[.*?\] )?(private |protected )?(theorem|lemma) ", decl) or decl.rstrip().endswith(":= sorry"):
            continue
        for i, c in enumerate(decl):
            depth += (c in "([{⟨") - (c in ")]}⟩")
            if depth == 0 and re.match(r":=| where\n|\n  \| ", decl[i:]):
                src.write_text("\n".join(lines[:a] + [decl[:i] + " := sorry" + "\n" * decl.count("\n", i)] + lines[b:]))
                e["pos"]["line"] = a + 1
                return json.dumps(e) + "\n"
    return ""


def hinted(tree, mu, old, dest, key):
    """Compiles only up to one proof: the control, or else the failure of an earlier run with the fewest imports, under a claim if there is one.
    If it fails, so do the theorems that rest on it."""
    heads, on = mu["heads"], tree.on
    roots = sorted((r for r in old["errors"] if r in tree.row and on(r)), key=lambda r: ({*map(prop, on(r))} == {"witness"}, len(tree.closure([tree.home[r]]))))
    if not (pick := [mu["control"]] if mu["control"] else roots[:1]):
        return False
    mu["hint"] = tuple(sorted(pick))
    try:
        text, mods, stale = tree.affected(mu)
        start, tmp = time.time(), dest.with_suffix(".hint")
        while more := attempt(tree, mu, text, mods, stale, tmp, key, start):
            mods, stale = mods | more, stale - more
        r = json.loads(tmp.read_text())
        tmp.unlink()
    except ValueError:
        return False
    finally:
        del mu["hint"]
        mu["heads"] = heads
    killed = defaultdict(list)
    for root in r["killed"]:
        for h in on(root):
            killed[h] += r["killed"][root]
    if r["lost"] or not killed or mu["control"] and mu["control"] not in r["errors"]:
        return False
    dest.write_text(json.dumps(r | dict(killed=killed, followed=len(heads)), indent=1, ensure_ascii=False))
    return True


def run(tree, mu, out):
    try:
        text, mods, stale = tree.affected(mu)
    except ValueError as e:
        print(f"{mu['name']}: does not apply: {e}", flush=True)
        return 1
    key = key_of(tree, mu, mods)
    dest = out / (mu["name"] + ".json")
    if dest.exists() and (old := json.loads(dest.read_text()))["key"] == key and not old["lost"]:
        return
    if (dest.exists() or mu["control"]) and hinted(tree, mu, old if dest.exists() else dict(errors={}), dest, key):
        return
    start = time.time()
    while more := attempt(tree, mu, text, mods, stale, dest, key, start):
        mods, stale = mods | more, stale - more


def attempt(tree, mu, text, mods, stale, dest, key, start):
    """Returns the modules that turn out to be needed too, or writes the result."""
    w = WORK / mu["name"]
    shutil.rmtree(w, ignore_errors=True)
    w.mkdir(parents=True)
    subprocess.run(["cp", "-al", BUILD, w / "lib"], check=True)
    env = dict(os.environ, LEAN_PATH=lean_path(w / "lib"), LEAN_NUM_THREADS="3")
    rows, errors, lost, keys = dict(tree.rows), {}, set(), {}
    (WORK / "cache").mkdir(exist_ok=True)
    # An old file may hold the old form of a lemma such as f.eq_1, which would clash with the new one on import.
    clash, reach = defaultdict(list), tree.closure(mods)
    for m, n in tree.foreign:
        if m not in mods and m in reach and n.rpartition(".")[0] in mu["changed"]:
            clash[m].append(n)
    for m, ns in clash.items():
        olean = w / "lib" / (m.replace(".", "/") + ".olean")
        subprocess.run([lean(), "--run", HERE / "Elab.lean", "drop", m, olean, w / "dropped", *ns], check=True, env=env, cwd=LEAN)
        os.replace(w / "dropped", olean)
    done, stop = {m: threading.Event() for m in mods}, threading.Event()

    def build(m):
        try:
            for d in tree.closure([m]) & mods - {m}:
                done[d].wait()
            if stop.is_set():
                return
            src, olean = w / (m + ".lean"), w / "lib" / (m.replace(".", "/") + ".olean")
            src.write_text(text.get(m) or path(m).read_text())
            # Compiled files are kept by their inputs, so that a mutant with one more edit reuses the rest.
            below = sorted((d, keys.get(d) or tree.hash[d]) for d in tree.closure([m]) - {m})
            keys[m] = hashlib.sha256(repr((2, m, src.read_text(), below)).encode()).hexdigest()[:24]
            kept = WORK / "cache" / keys[m]
            if not kept.with_suffix(".out").exists():
                log = ""
                for turn in range(6):
                    with JOBS:
                        room()
                        try:
                            r = subprocess.run([lean(), "--run", HERE / "Elab.lean", "compile", src, m, w / keys[m]],
                                               capture_output=True, text=True, env=env, cwd=LEAN, timeout=LIMIT)
                            ok = r.returncode == 0
                        except subprocess.TimeoutExpired:
                            ok, r = False, None
                    if not ok and r and r.returncode < 0 and turn < 3:
                        time.sleep(60)  # killed for memory
                        continue
                    if not ok:
                        # Out of time or memory: every proof of the file counts as failed, and the old file stays, so the files above are kept under its old hash.
                        lost.add(m)
                        del keys[m]
                        return
                    if not (again := give_up(src, r.stdout, (w / (keys[m] + ".json")).read_text())):
                        break
                    log += again
                (w / "out").with_suffix("." + keys[m]).write_text(log + r.stdout)
                for a, b in ((keys[m], ""), (keys[m] + ".json", ".json"), ("out." + keys[m], ".out")):
                    os.replace(w / a, kept.with_suffix(b))
            olean.unlink()
            os.link(kept, olean)
            rows[m] = [json.loads(x) for x in kept.with_suffix(".json").read_text().splitlines()]
            for x in kept.with_suffix(".out").read_text().splitlines():
                if x.startswith("{") and (e := json.loads(x))["severity"] == "error":
                    line = e["pos"]["line"]
                    at = [k for k in rows[m] if k[3] and k[3] <= line <= k[4]]
                    errors.setdefault(min(at, key=lambda k: k[4] - k[3])[0] if at else f"{m}:{line}", []).append(f"{line}: {e['data'][:1500]}")
            if mu["control"] in errors if mu["control"] and "hint" in mu else any(n in tree.row and tree.on(n) for n in list(errors)):
                stop.set()
        finally:
            done[m].set()

    with ThreadPoolExecutor(len(mods)) as pool:
        list(pool.map(build, mods))
    new = defaultdict(list)
    for m in (again := {m for m in rows if rows[m] is not tree.rows.get(m)}):
        for r in rows[m]:
            new[r[0]].append(r)
    now = functools.cache(lambda n: [r for r in tree.made.get(n, ()) if r[1] not in again] + new.get(n, []))
    deps = lambda n: {d for r in now(n) for d in r[5] + r[6]}
    below, killed = {}, {}

    def broken(n):
        if not now(n):  # a declaration that Lean refused altogether
            return [n + " (missing)"] * (n != "sorryAx" and any(n in deps(u) for u in [*tree.used_by.get(n, ()), *new]))
        if "sorryAx" in deps(n) or n in errors:
            return [n]
        return [r[1] + " (not compiled)" for r in now(n) if r[1] in lost and r[2]]

    def roots_of(n):
        if n not in below:
            below[n] = frozenset()
            below[n] = frozenset(broken(n)).union(*map(roots_of, deps(n)))
        return below[n]

    for h in mu["heads"]:
        roots_of(h)
    # Old files that the new proofs use, or that name an auxiliary constant which is gone.
    more = {tree.home.get(n) for n in below} & stale
    more |= {tree.home[n] for n in below if tree.home.get(n) not in mods | {None} and not all(map(now, deps(n)))}
    if more and not stop.is_set():
        return more
    for h in mu["heads"]:
        roots = set(below[h]) | ({h + " (statement)"} if not now(h) else set())
        if roots:
            killed[h] = sorted(roots)
    dest.write_text(json.dumps(dict(name=mu["name"], key=key, under=mu["under"], modules=len(mods), followed=len(mu["heads"]), seconds=int(time.time() - start), killed=killed,
                                    errors=errors, lost=sorted(lost)), indent=1, ensure_ascii=False))
    shutil.rmtree(w)
    print(f"{mu['name']}: {len(mods)} modules, {int(time.time() - start)} s, fails: {" ".join(sorted({x for xs in killed.values() for x in xs})[:3])}", flush=True)


def table(out):
    lines = ["mutant\tchange\texpected\tverdict\tunder\tfails\tfailed proofs\treview\tcontrol"]
    tree, mus = Tree(), mutants()
    with ThreadPoolExecutor(16) as pool:
        keys = list(pool.map(lambda mu: key_of(tree, mu, tree.affected(mu)[1]), mus))
    for mu, key in zip(mus, keys):
        r = json.loads((out / (mu["name"] + ".json")).read_text())
        if r["key"] != key or r["lost"]:
            sys.exit(f"{mu['name']}: the result is not of this tree")
        props = sorted({prop(h) for h in r["killed"]})
        if props and mu["file"] == "control.mut":
            sys.exit(f"{mu['name']}: a proof fails without a change of meaning")
        if not props and mu["expect"] == "fails":
            sys.exit(f"{mu['name']}: marked fails, and survives")
        if mu["expect"] == "weaker" and not mu["control"]:
            sys.exit(f"{mu['name']}: marked weaker, and names no control")
        on = sorted({x.removeprefix("Sylvanite.") for xs in r["killed"].values() for x in xs})
        lines.append("\t".join([mu["name"], mu["note"], mu["expect"], "killed" if props else "survives", " ".join(r["under"]), " ".join(props), " ".join(on[:6]), mu["review"],
                                mu["control"].removeprefix("Sylvanite.") * (mu["control"] in r["errors"])]))
    (ROOT / "results/mutate-spec.tsv").write_text("\n".join(lines) + "\n")
    subprocess.run([sys.executable, ROOT / "../../tools/check/record.py", "write", "mutants", "results/mutants-definitions.txt", "PASS", "lean", "!lean/*.txt", "!lean/*.lock",
                    *(ROOT / "tools/standards.list").read_text().split(), "tools/mutate-spec"], input=f"{len(mus)} mutants, {sum(l.split(chr(9))[3] == 'survives' for l in lines)} survive", text=True, cwd=ROOT, check=True)


def main():
    sys.setrecursionlimit(10**6)
    threading.stack_size(2**28)
    a = sys.argv[1:]
    take = lambda k, d: (a.pop(a.index(k) + 1), a.remove(k))[0] if k in a else d
    if a[:1] == ["table"]:
        return table(Path(a[1]) if a[1:] else WORK / "results")
    i, n = map(int, take("--shard", "0/1").split("/"))
    out = Path(take("--out", WORK / "results"))
    out.mkdir(parents=True, exist_ok=True)
    tree = Tree()
    todo = [m for m in mutants() if re.search(a[0] if a else "", f"{m['file']}:{m['name']}:{m['review']}")]
    todo = sorted(todo[i::n], key=lambda m: (a + [""])[0].find(m["name"] + "|") % 10**9)  # in the order that the pattern names them
    if os.environ.get("MUT_DRY"):
        for mu in (m for m in todo if all(e[0] != "$" for e in m["edits"])):
            try:
                print(mu["name"], len(tree.affected(mu)[1]))
            except ValueError as e:
                print(mu["name"], "DOES NOT APPLY", e)
        return
    with ThreadPoolExecutor(int(os.environ.get("MUT_PARALLEL", 3))) as pool:
        if any(list(pool.map(lambda m: run(tree, m, out), todo))):
            sys.exit("some mutants do not apply")


threading.stack_size(2**28)  # main needs a deep stack, so it runs in a thread; result() raises here what it raised
ThreadPoolExecutor(1).submit(main).result()
