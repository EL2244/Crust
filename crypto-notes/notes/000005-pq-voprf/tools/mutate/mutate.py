#!/usr/bin/env python3
"""mutate.py STEP [I/N]: mutation testing of the verified crates of the library. Shard I of N takes a share of the functions and constants.

  list     writes the mutants that compile, and their translations
  proofs   checks each against the theorems under the pinned ones that mention the function or its callers
  refused  applies to the source the mutants whose translation was refused
  tests    runs the Rust tests on each
  renew    after a change of proofs: drops the verdicts that rest on changed files; then proofs again
  again    after a change of Lean or its libraries: drops every verdict that Lean reached; then proofs again
  report   merges the verdicts into results/mutate and lists the survivors that the files equivalent and missed do not explain
  all      these steps in order
  merge DIR...   collects the work of several shards, for report

Work is kept in $MUT_WORK (default ~/.cache/sylvanite/mutate) and resumes there. Verdicts in results are reused
for an item whose text, translation and proof files are unchanged. Mutants that no test caught are tested again
unless MUT_KEEP is set; MUT_RETEST tests all again. If MUT_FROM names an earlier work folder, list takes from it the
translations and verdicts of the mutants that it holds for unchanged items.
"""

import hashlib
import json
import os
import re
import select
import shutil
import subprocess
import sys
import threading
import time
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
WORK = Path(os.environ.get("MUT_WORK", Path.home() / ".cache/sylvanite/mutate"))
JOBS = int(os.environ.get("MUT_JOBS", os.cpu_count()))
sys.path.insert(0, str(ROOT / "tools"))
T = {"__file__": str(ROOT / "tools/translate.py"), "__name__": "translate"}
exec(re.sub(r"\n(if __name__.*\n\s*)?main\(\)\s*$", "", (ROOT / "tools/translate.py").read_text()), T)
run = lambda *a, **k: subprocess.run(*a, capture_output=True, text=True, **k)
sha = lambda *a: hashlib.sha256(repr(a).encode()).hexdigest()[:12]


def crates():
    out = []
    for n in (ROOT / "tools/verified-crates").read_text().split("\n"):
        if (n := n.split("#")[0].strip()) and n not in (ROOT / "tools/proof-crates").read_text().split():
            out.append(T["Crate"](ROOT / "code" / n, list(out)))
    return out


def items(crate):
    """Functions and constants with their mutants: those of gen and of the file hand, and the replaced function bodies of cargo-mutants."""
    gen = WORK / "gen/release/mutgen"
    subprocess.run(["cargo", "build", "-q", "--release", "--locked", "--target-dir", WORK / "gen"], cwd=HERE / "gen", check=True)
    rel = [str(p.relative_to(ROOT)) for p in crate.files]
    out = [json.loads(l) for l in run([gen, *rel, "--", *[p for d in crate.deps for p in d.files]], cwd=ROOT, check=True).stdout.splitlines()]
    listed = json.loads(run([run([ROOT / "tools/pkg", "cargo-mutants"]).stdout.strip() + "/bin/cargo-mutants", "mutants", "--list", "--json", "-p", "sylvanite-" + crate.name], cwd=ROOT, check=True).stdout)
    for it in out:
        src = (ROOT / it["file"]).read_bytes()
        line = lambda at: src.count(b"\n", 0, at) + 1
        a, b = it["span"]
        it |= {"crate": crate.name, "text": src[a:b].decode(), "lines": [line(a), line(b)],
               "key": it["file"][len("code/"):].replace("/src/", "::")[:-3] + "::" + (it["impl"]["ty"] + "::" if it["impl"] else "") + it["name"]}
        for m in listed:
            if (m["genre"] == "FnValue" and it["kind"] == "fn" and m["file"] == it["file"]
                    and it["lines"][0] <= m["span"]["start"]["line"] <= it["lines"][1]):
                new = m["replacement"].replace("vec!", "alloc::vec!").replace("Box::", "alloc::boxed::Box::")
                it["mutants"].append({"start": it["body"][0] + 1, "end": it["body"][1] - 1, "new": f" {new} ", "op": "body"})
        for key, old, new in table(HERE / "hand"):
            if key == it["key"]:
                if src[a:b].count(old.encode()) != 1:
                    sys.exit(f"tools/mutate/hand: {old} does not occur once in {key}")
                at = src.index(old.encode(), a)
                it["mutants"].append({"start": at, "end": at + len(old.encode()), "new": new, "op": "hand"})
        seen, keep = set(), []
        for m in it["mutants"]:
            at = (m["start"], m["end"], m["new"] if it["kind"] == "fn" or len(it["mutants"]) < 20 else "")
            if at not in seen:
                seen.add(at)
                old = " ".join(src[m["start"]:m["end"]].decode().split())
                col = m["start"] - src.rfind(b"\n", 0, m["start"])
                m["id"] = f"{line(m['start']) - it['lines'][0]}:{col} {old[:40]} -> {' '.join(m['new'].split())[:40]}"
                m["id"] += "'" * sum(x["id"].rstrip("'") == m["id"] for x in keep)
                keep.append(m)
        it["mutants"] = keep
    return out


def edit(it, m, name):
    """The text of the item, under another name, with the mutation."""
    edits = [(*it["ident"], name)] + [(m["start"], m["end"], m["new"])] * bool(m)
    edits += [(a, b, name) for a, b in it["own"] if not m or b <= m["start"] or a >= m["end"]]
    text = it["text"].encode()
    for a, b, new in sorted(edits, reverse=True):
        text = text[:a - it["span"][0]] + new.encode() + text[b - it["span"][0]:]
    return text.decode()


def with_copies(crate, todo, at, attrs=lambda t: t):
    """A copy of the crate in which each (item, mutant) has a renamed copy. Returns {file: {line: mutant}}."""
    shutil.rmtree(at, ignore_errors=True)
    shutil.copytree(crate.path / "src", at / "src")
    where = defaultdict(dict)
    text = {}
    for it, m in todo:
        f = it["file"].split("/", 2)[2]
        text.setdefault(f, [(at / f).read_text()])
        n = where[f].setdefault(0, text[f][0].count("\n") + 1)
        c = attrs(edit(it, m, f"{it['name']}__m{m['k']}"))
        c = f"{it['impl']['header']} {{\n{c}\n}}\n" if it["impl"] else c + "\n"
        text[f].append(c)
        for i in range(c.count("\n")):
            where[f][n + i] = m
        where[f][0] = n + c.count("\n")
    for f, t in text.items():
        (at / f).write_text("".join(t))
    return where


def compiles(crate, todo, at, lib):
    while True:
        where = with_copies(crate, todo, at)
        r = run([T["BIN"] / "charon-rustc", "--crate-type=lib", "--emit=metadata,mir", "--error-format=json", "--out-dir", at / "out", *crate.rustc_args(str(lib))], cwd=at)
        if r.returncode == 0:
            return todo
        bad = set()
        for l in r.stderr.splitlines():
            e = json.loads(l)
            for s in e.get("spans", []) if e.get("level") == "error" else []:
                while s:
                    if (m := where[s["file_name"]].get(s["line_start"])) and s["line_start"]:
                        bad.add(m["k"])
                    s = (s["expansion"] or {}).get("span")
        if not bad:
            sys.exit(r.stderr[-3000:])
        todo = [(it, m) for it, m in todo if m["k"] not in bad]


def gen_text(crate):
    return {p: p.read_text() for p in (ROOT / "lean").joinpath(*crate.root.split(".")).rglob("*.lean")}


def translate(crate, todo, at, lib):
    """Sets m["lean"] for the mutants and it["lean"], it["names"] for their items."""
    with_copies(crate, todo, at)
    flags = lambda k: [a for a in T[k] if "error" not in a]
    r = run([T["BIN"] / "charon", *flags("CHARON"), "--start-from", "::".join(["crate"] + crate.rust_path(ROOT / todo[0][0]["file"])), "--dest-file", at / "crate.llbc", "--", "--crate-type=lib", *crate.rustc_args(str(lib))], cwd=at)
    if (at / "crate.llbc").exists():
        r = run([T["BIN"] / "aeneas", "crate.llbc", "-sequential", *flags("AENEAS")], cwd=at)
    if not (at / "Funs.lean").exists():
        if len(todo) == 1:
            todo[0][1]["proof"] = "R the translation fails"
            return
        for half in (todo[::2], todo[1::2]):
            translate(crate, half, at, lib)
        return
    outside = "".join(p.read_text() for p in at.glob("FunsExternal_Template.lean"))
    known = "".join(p.read_text() for p in (ROOT / "lean/Sylvanite").rglob("*.lean") if {"Gen", "Model"} & set(p.parts))
    missing, pure = [], []
    for c in T["chunks"](outside):
        n = T["DECL"].search(c)[2]
        home = re.search(rf"def ({re.escape(n)}|{re.escape(n.split('.', 1)[1])})\b(\s*:\s*Result)?", known)
        missing += [crate.short(n)] * (not home)
        pure += [re.escape(n)] * bool(home and "@[rust_const" in c and not home[2])
    own, copies = defaultdict(list), defaultdict(list)
    for c in T["chunks"](re.sub(rf"\nend {crate.ns}\s*$", "", (at / "Funs.lean").read_text())):
        names = [n for _, n in T["DECL"].findall(c)]
        src, line = re.search(r"Source: '([^']*)', lines (\d+)", c).groups()
        if pure:
            c = re.sub(rf"(?<![\w.])({'|'.join(pure)})(?![\w.])", r"(ok \1)", c)
        c = re.sub(r'\btoStr\s+("(?:\\.|[^"\\])*")', r"toStr \1 (by rw [U32.max_eq]; decide +kernel)", c)
        try:
            c = T["abstract"](crate, c, src)
        except SystemExit:
            c += " sorry"
        c = re.sub(r"/-- .*?-/\n", "", c, flags=re.S)
        if k := re.search(r"__m(\d+)", names[0]):
            copies[int(k[1])].append((names, c))
        elif ".Insts." not in names[0] or not re.search(r":= \{\n", c):
            own[src].append((int(line), names, c))
    for it, m in todo:
        mine = [x for x in own[it["file"].split("/", 2)[2]] if it["lines"][0] <= x[0] <= it["lines"][1]]
        it["names"] = [crate.ns + "." + crate.short(n) for _, ns, _ in mine for n in ns]
        it["lean"] = "\n\n".join(c for _, _, c in mine)
        got = copies[m["k"]]
        if not got or not mine:
            m["proof"] = "R not translated"
            continue
        main = lambda l: crate.short(min(l, key=len))
        new, old = main([n for ns, _ in got for n in ns]), main(it["names"])
        text = "\n\n".join(c for _, c in got).replace(new, old)
        m["lean"] = text
        if re.search(r"\bsorry\b|^axiom |^opaque |^partial |^ {60}|" + T["UNSOUND"], text, re.M) or any(n in text for n in missing):
            m["proof"] = "R refused by translate.py"
        elif text.split() == it["lean"].split():
            m["proof"] = "= same translation"


def shard(its, i, n):
    return [it for it in its if int(sha(it["key"], 1), 16) % n == i]


@cache
def proof_text(module):
    p = (ROOT / "lean").joinpath(*module.split(".")).with_suffix(".lean")
    return sha(re.sub(r"/-[\s\S]*?-/|--.*", "", p.read_text()).split()) if p.exists() else ""


def stamp(it):
    """Names the item, its translation and, without comments, the proof files that it is checked against."""
    return sha(it["text"], [m["id"] for m in it["mutants"]], it["lean"], [proof_text(j[0]) for j in it["jobs"]])


def stale(its):
    """The mutants whose verdict rests on a proof file that changed since it was reached."""
    was, home = json.loads((WORK / "texts").read_text()), Index().home
    def files(it, m):
        at = re.sub(r"\.lean.*", "", m["proof"].split()[1]).replace("/", ".")
        return [home.get(at, at)] if m["proof"][0] == "K" and home.get(at, at) in was else [j[0] for j in it["jobs"]] * (m["proof"][0] not in "R=")
    return [m for it in its for m in it["mutants"] if "proof" in m and any(was[f] != proof_text(f) for f in files(it, m))]


def rejob(idx, it):
    """Sets the jobs of the item. If they are other than before, only the refusals by a file that is still under a claim are kept."""
    shape = lambda jobs: [(module, len(lines), letter) for module, lines, letter in jobs]
    old, it["jobs"] = it.get("jobs"), idx.jobs(it)
    for m in it["mutants"] if old and shape(old) != shape(it["jobs"]) else []:
        at = re.sub(r"\.lean.*", "", m.get("proof", "R -").split()[1]).replace("/", ".").split(":")[0]
        if m.get("proof", "R")[0] in "SULk" or m.get("proof", "R")[0] == "K" and (idx.home.get(at, at), "K") not in {(j[0], j[2]) for j in it["jobs"]}:
            m["was"] = m.pop("proof")


def texts(its):
    (WORK / "texts").write_text(json.dumps({j[0]: proof_text(j[0]) for it in its for j in it["jobs"]}))


def step_renew(every=False):
    its = load()
    by_lean = lambda v: v[0] not in "R=" or v.startswith("R Lean") or v.endswith("build failed")
    for m in [m for it in its for m in it["mutants"] if by_lean(m["proof"])] if every else stale(its):
        m["was"] = m.pop("proof")
    for p in [*WORK.glob("log*"), WORK / "index.jsonl"]:
        p.unlink()
    idx = Index()
    for it in its:
        rejob(idx, it)
    save(its)
    texts(its)


def table(p):
    return [l.split("\t") for l in p.read_text().splitlines() if l and l[0] != "#"] if p.exists() else []


def reuse(it):
    """Takes the recorded verdicts of an unchanged item. Mutants that no pinned theorem killed are checked again."""
    by = {(r[0], r[1]): r[3] for r in table(ROOT / "results/mutate/open.tsv")}
    for key, h, codes in table(ROOT / "results/mutate/items.tsv"):
        for m, c in zip(it["mutants"], codes.split()) if (key, h) == (it["key"], it["hash"]) else []:
            if "test" not in m and (c[1] not in "0-" or "MUT_KEEP" in os.environ) and "MUT_RETEST" not in os.environ:
                m["test"] = c[1] + " recorded"
            if "proof" not in m and c[0] in "KR=":
                m["proof"] = c[0] + " " + by.get((key, m["id"]), "recorded")


def place(it, m):
    """Names a mutant by the text of its item before, in and after the change and by the new text, without comments."""
    text, a, b = it["text"].encode(), m["start"] - it["span"][0], m["end"] - it["span"][0]
    bare = lambda t: re.sub(rb"""('(?:\\.|[^'\\])'|"(?:\\.|[^"\\])*")|//.*|\s""", lambda x: x[1] or b"", t)
    return it["key"], *map(bare, (text[:a], text[a:b], text[b:], m["new"].encode()))


def earlier():
    """{place: (item, mutant)} from $MUT_FROM, without the verdicts that rest on changed proof files."""
    global WORK
    if "MUT_FROM" not in os.environ:
        return {}
    here, WORK = WORK, Path(os.environ["MUT_FROM"])
    its = load()
    for m in stale(its):
        del m["proof"]
    WORK = here
    return {place(it, m): (it, m) for it in its for m in it["mutants"]}


def step_list(i, n):
    idx, keep, k, listed, was = Index(), [], 0, [], earlier()
    for crate in crates():
        lib = WORK / f"lib-{crate.name}"
        T["build"]([T["BIN"] / "charon-rustc"], crate.deps, str(lib))
        its = shard(items(crate), i, n)
        if only := os.environ.get("MUT_ONLY"):
            its = [it for it in its if re.search(only, it["key"])]
        listed += [it["key"] for it in its]
        for it in its:
            for m in it["mutants"]:
                k += 1
                m["k"] = k
        todo = [(it, m) for it in its for m in it["mutants"]]
        todo = compiles(crate, todo, WORK / "check", lib)
        ok = {m["k"] for _, m in todo}
        if bad := [f"{it['key']} {m['id']}" for it in its for m in it["mutants"] if m["op"] == "hand" and m["k"] not in ok]:
            sys.exit(f"tools/mutate/hand: these do not compile: {bad}")
        print(f"{crate.name}: {len(ok)} of {sum(len(it['mutants']) for it in its)} mutants compile", flush=True)
        gen = gen_text(crate)
        for it, m in todo:
            old, o = was.get(place(it, m), (None, None))
            if old and any(old["lean"].split("\n\n")[-1] in t for t in gen.values()):
                it |= {f: old[f] for f in ("lean", "names", "jobs")}
                m |= {f: o[f] for f in ("lean", "proof", "test") if f in o}
        todo = [(it, m) for it, m in todo if "lean" not in m and "proof" not in m]
        files = [[x for x in todo if x[0]["file"] == f] for f in sorted({it["file"] for it in its})]
        parts = [l[j:j + 80] for l in files for j in range(0, len(l), 80)]
        with ThreadPoolExecutor(JOBS) as ex:
            list(ex.map(lambda j: translate(crate, parts[j], WORK / f"tr{j}", lib) or shutil.rmtree(WORK / f"tr{j}"), range(len(parts))))
        for it in its:
            it["mutants"] = [m for m in it["mutants"] if m["k"] in ok]
            if not it["mutants"]:
                continue
            p = next((p for p, t in gen.items() if "lean" in it and it["lean"].split("\n\n")[-1] in t), None)
            if not p:
                print(f"{it['key']} is left out: Gen is out of date, or this tool does not translate as translate.py does", flush=True)
                listed.remove(it["key"])
                continue
            it["module"] = ".".join(p.relative_to(ROOT / "lean").with_suffix("").parts)
            it["header"] = re.search(r"^open .*?^namespace .*?(?=^/--|^mutual)", gen[p], re.S | re.M)[0]
            rejob(idx, it)
            it["hash"] = stamp(it)
            reuse(it)
            keep.append(it)
    save(keep)
    texts(keep)
    (WORK / "listed").write_text("\n".join(listed))


def save(its):
    (WORK / "items.json").write_text(json.dumps(its))


def load():
    """The items, with the verdicts logged so far."""
    its = json.loads((WORK / "items.json").read_text())
    by = {m["k"]: m for it in its for m in it["mutants"]}
    for p in sorted(WORK.glob("log*")):
        for l in p.read_text().splitlines():
            k, field, v = l.split("\t", 2)
            by[int(k)][field] = v
    *js, n = map(int, re.split("[+/]", os.environ.get("MUT_PART", "0/1")))  # to share one list between machines: 0+1/3 and 2/3
    for it in its:
        at = int(sha(it["key"]), 16)
        it["mutants"] = [m for m in it["mutants"] if (at + m["k"] * (len(it["mutants"]) > 60)) % n in js]
    shipped = {c.name for c in crates()}
    return [it for it in its if it["mutants"] and it["crate"] in shipped]


LOCK, SLOTS = threading.Lock(), threading.Semaphore(JOBS)


def log(m, field, v):
    m[field] = v = " ".join(v.split())
    with LOCK, open(WORK / "log", "a") as f:
        f.write(f"{m['k']}\t{field}\t{v}\n")


def index():
    """What the claims, and those that tools/coverage cites, depend on."""
    sys.path.insert(0, str(ROOT / "tools"))
    import claims
    names, mods = claims.covering()
    names += [c["name"] for c in claims.stated()]
    mods += [claims.module(p) for d in ("Solution", "Proof/Impl") for p in sorted((ROOT / "lean/Sylvanite" / d).rglob("*.lean"))]
    # Modules that do not build are left out.
    bad = set(re.findall(r"^- (\S+)$", run([ROOT / "tools/lk", "build", *set(mods)]).stdout, re.M))
    imports = {claims.module(p): re.findall(r"^import (\S+)", p.read_text(), re.M) for p in (ROOT / "lean/Sylvanite").rglob("*.lean")}
    (WORK / "roots").write_text("\n".join(names))
    while True:
        while new := {m for m, i in imports.items() if m not in bad and bad & set(i)}:
            bad |= new
        r = run(["lean", "--tstack=1000000", "--run", HERE / "Index.lean", WORK / "roots", *sorted(set(mods) - bad)], env=lean_env(), cwd=ROOT / "lean")
        if r.returncode == 0:
            print("modules left out:", sorted(bad & set(mods)), r.stderr, flush=True)
            return r.stdout
        bad.add(re.search(r"import (\S+) failed", r.stderr)[1])


def lean_env():
    return dict(os.environ, LEAN_PATH=run([ROOT / "tools/lk", "env", "printenv", "LEAN_PATH"], check=True).stdout.strip())


class Index:
    """The declarations under the roots, grouped by the source lines that make them."""

    def __init__(self):
        f = WORK / "index.jsonl"
        if not f.exists():
            f.write_text(index())
        rows = [json.loads(l) for l in f.read_text().splitlines()]
        self.order = {m: i for i, m in enumerate(rows[0]["modules"])}
        self.rows = rows[1:]
        self.home = {r["name"]: r["module"] for r in self.rows}
        self.gen = {r["name"] for r in self.rows if r["gen"]}
        self.loops = defaultdict(list)
        for n in self.gen:
            for x in re.finditer("_loop", n):
                self.loops[n[:x.start()]].append(n)
        self.users, self.of = defaultdict(list), defaultdict(list)
        for r in self.rows:
            self.of[r["module"]].append(r)
            for part in ("type", "value"):
                for n in r[part]:
                    self.users[n].append((part, r))
        self.derived = defaultdict(list)
        for r in self.rows:
            parts = re.sub(r"^_private\..*?\.0\.", "", r["name"]).split(".")
            for i in range(2, len(parts) + 1):
                if (p := ".".join(parts[:i])) in self.gen:
                    self.derived[p].append(r)

    def jobs(self, it):
        """[module, lines, letter] in the order to check them: by letter (K, L, k), then theorems about the item, those that use it, those about its users."""
        group = {r["name"]: r for n in it["names"] for r in self.derived[n]}
        it["strip"] = sorted({r["module"] for n in it["names"] for r in self.derived[n]})
        it["used"] = any(r["used"] for r in group.values())
        tier, front, seen = {}, set(group), set(group)
        for depth in range(3):
            up = set()
            for n in front:
                for part, r in self.users[n]:
                    if r["name"] in seen:
                        continue
                    if r["thm"] and not r["gen"] and r["lines"]:
                        at = ("k" if not r["used"] else "L" if ".Leak." in r["module"] else "K", r["module"], r["lines"][0])
                        tier[at] = min(tier.get(at, 9), 2 * depth + (part == "value"))
                    else:
                        up.add(r["name"])
            # A loop and its body are one step with their function.
            up |= {r["name"] for n in up if n in self.gen for r in self.derived[re.sub(r"_loop.*", "", n)]}
            up |= {n for u in up for n in self.loops[u]}
            front, seen = up - seen, seen | up
        out = defaultdict(list)
        for (c, m, l), t in tier.items():
            if c == "K" or t < (2 if it["used"] else 4):
                out[c, t if t < 2 else t // 2 + 1, self.order[m], m].append(l)
        return [[m, sorted(ls), c] for (c, _, _, m), ls in sorted(out.items())]


    def at(self, module, line):
        names = [r for r in self.of[module] if r["lines"] and r["lines"][0] <= line + 3 and line <= r["lines"][1]]
        return min(names or [{"name": f"{module}:{line}"}], key=lambda r: (not r.get("used"), len(r["name"])))["name"]


def checker():
    """Check.lean, compiled, so that the processes share the pages of the imported files."""
    d = WORK / "exe"
    d.mkdir(exist_ok=True)
    shutil.copy(HERE / "Check.lean", d)
    shutil.copy(ROOT / "lean/lean-toolchain", d)
    (d / "lakefile.toml").write_text('name = "check"\n[[lean_exe]]\nname = "check"\nroot = "Check"\nsupportInterpreter = true\n')
    run(["lake", "build", "check"], cwd=d, check=True)
    return dict(lean_env(), LEAN_SYSROOT=run(["lean", "--print-prefix"], cwd=d, check=True).stdout.strip(), LEAN_NUM_THREADS="1")


def check(it, ms, module, lines, env, scale=1, most=1e9):
    """{k: verdict} for one module, as far as it gets in most seconds; None if the unchanged item does not pass."""
    lib = WORK / "ov" / sha(it["key"]) / "lib"
    d = lib.parent / sha(module, lines, [m["k"] for m in ms])
    d.mkdir(parents=True, exist_ok=True)
    ns = it["names"][0].split(".")[0]
    write = lambda k, t: (d / f"{k}.lean").write_text(f"section\n{it['header']}\n{t}\n\nend {ns}\nend\n")
    write(0, it["lean"])
    for m in ms:
        write(m["k"], m["lean"])
    source = d / f"source{ms[-1]['k'] if ms else 0}.lean"
    source.write_text(re.sub(r"maxHeartbeats (\d+)", lambda m: f"maxHeartbeats {int(m[1]) * scale}",
                             (ROOT / "lean").joinpath(*module.split(".")).with_suffix(".lean").read_text()))
    todo, out, limit, again = [0] + [m["k"] for m in ms], {}, 1800, set()
    late = lambda: len(out) > 1 and time.time() > end
    while todo:
        job = d / f"job{todo[-1]}.json"
        SLOTS.acquire()
        while int(re.search(r"MemAvailable:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) < 8e6:
            time.sleep(5)
        job.write_text(json.dumps({"module": module, "source": str(source), "beats": 200000 * scale,
                                   "lines": lines, "build": str(ROOT / "lean/.lake/build/lib/lean"), "overlay": str(lib),
                                   "strip": it["strip"], "names": it["names"], "mutants": [str(d / f"{k}.lean") for k in todo]}))
        p = subprocess.Popen(f"ulimit -s 1000000; exec {WORK}/exe/.lake/build/bin/check {job}", shell=True, env=env, cwd=ROOT / "lean",
                             stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, bufsize=0)
        wait, buf, end = limit + 120, b"", end if out else time.time() + most
        while todo and not late():
            while b"\n" not in buf and select.select([p.stdout], [], [], wait)[0] and (more := os.read(p.stdout.fileno(), 9999)):
                buf += more
            k = todo.pop(0)
            if b"\n" not in buf:
                time.sleep(1)
            if b"\n" not in buf:
                # A process that ends gets a second run.
                if p.poll() is not None and k not in again:
                    again.add(k)
                    todo.insert(0, k)
                else:
                    out[k] = "broken 0 " + ("no end within the time limit" if p.poll() is None else "Lean ends")
                break
            line, buf = buf.split(b"\n", 1)
            _, ms_, out[k] = line.decode().split("\t", 2)
            if k and "(kernel) unknown constant" in out[k]:  # a generated helper is missing from the overlay; counts as a pass
                out[k] = "pass"
            if k == 0:
                limit = 60 + 2 * int(ms_) / 1000
                end = max(end, time.time() + 2 * limit - 120)
                if out[0] != "pass":
                    break
            wait = limit
        p.kill()
        p.wait()
        SLOTS.release()
        if "heartbeats" in out.get(0, "") and scale == 1:
            return check(it, ms, module, lines, env, 4, most)
        if out.get(0, "pass") != "pass":
            with LOCK, open(WORK / "unchecked", "a") as f:
                f.write(f"{it['key']}\t{module}\t{out[0]}\n")
            return None
        if late():
            break
    return out


LIMITS = re.compile("timeout|recursion|time limit|Lean ends|excessive memory")


def step_proofs():
    its, idx, env, locks = load(), Index(), checker(), defaultdict(threading.Lock)

    def spread(it, ms, module, lines):
        """check; what a slow module leaves after some minutes is shared out."""
        out = check(it, ms, module, lines, env, most=200)
        rest, n = [m for m in ms if out and m["k"] not in out], len(out or "") - 1
        for more in extra.map(lambda j: check(it, rest[j:j + n], module, lines, env), range(0, len(rest), max(n, 1))):
            out = more and out and out | more
        return out

    def work(it, ms):
        with locks[it["key"]]:
            if not (WORK / "ov" / sha(it["key"]) / "lib").exists() and it["jobs"]:
                check(it, [], it["jobs"][0][0], [0], env)
        # First the theorem under a claim that refused the mutant before: alone, where no limit is met, then among those of its job.
        for alone in (True, False):
            by = defaultdict(list)
            for m in ms:
                was = m.get("was", "- -")
                r = rows.get(was.split()[1]) if was[0] == "K" and "proof" not in m and not (alone and LIMITS.search(was)) else None
                for module, lines, letter in it["jobs"] if r and r["lines"] else []:
                    if (letter, module) == ("K", r["module"]) and r["lines"][0] in lines:
                        by[module, (r["lines"][0],) if alone else tuple(lines)].append(m)
            for (module, lines), some in by.items():
                out = spread(it, some, module, list(lines)) or {}
                for m in some:
                    kind, *rest = out.get(m["k"], "-").split(" ", 2)
                    if kind == "broken" and not (alone and LIMITS.search(rest[1])):
                        log(m, "proof", f"K {idx.at(module, int(rest[0])) if rest[0] != '0' else module} {rest[1]}")
        ms = [m for m in ms if "proof" not in m]
        # These modules compare whole constants with the parameters; the digest is slow.
        whole = lambda m: 0 if re.search(r"ProtoAgrees|Nizk\w+Suites|NumbersShape", m) else 1 if ".Numbers" in m else 2
        jobs = sorted(it["jobs"], key=lambda j: (j[2], it["kind"] == "fn" or whole(j[0])))
        later, start = None, 0 if all(m.get("was", "K")[0] in "SULk" for m in ms) else 8
        for j, (module, lines, letter) in enumerate(jobs):
            if not ms:
                break
            if j == start:  # what is left by now mostly passes everywhere: check the other modules side by side
                later = [side.submit(spread, it, ms, a, b) for a, b, _ in jobs[j:]]
            out = later[j - start].result() if later else spread(it, ms, module, lines)
            for m in ms if out else []:
                kind, *rest = out[m["k"]].split(" ", 2)
                if kind == "gen":
                    log(m, "proof", "R Lean refuses the translation: " + rest[1])
                elif kind == "broken":
                    log(m, "proof", f"{letter} {idx.at(module, int(rest[0])) if rest[0] != '0' else module} {rest[1]}")
            ms = [m for m in ms if "proof" not in m]
        for f in later or []:
            f.cancel()
        for m in ms:
            log(m, "proof", "S passes" if it["used"] else "U no root depends on the item")

    tasks, rows = [], {r["name"]: r for r in idx.rows}
    for it in sorted(its, key=lambda it: it["kind"] != "fn"):
        by = defaultdict(list)  # the mutants that passed before go first; the others by the theorem that refused them
        for m in (m for m in it["mutants"] if "proof" not in m):
            was = m.get("was", "")
            by[was.split()[1] if was[:1] == "K" and not LIMITS.search(was) else was[:1] == "K"].append(m)
        tasks += [(it, ms[j:j + n]) for at, ms in by.items() for n in [40 if isinstance(at, str) else 12] for j in range(0, len(ms), n)]
    tasks.sort(key=lambda t: (t[1][0].get("was", "K")[0] not in "SULk") + (not LIMITS.search(t[1][0].get("was", ""))))
    with ThreadPoolExecutor(JOBS) as extra, ThreadPoolExecutor(JOBS) as side, ThreadPoolExecutor(JOBS) as ex:
        list(ex.map(lambda t: work(*t), tasks))
    shutil.rmtree(WORK / "ov", ignore_errors=True)


SWITCH = """
pub static mut MUTANT: u32 = 0;
static mut HIT: [u8; 100000] = [0; 100000];
unsafe extern "C" {
    fn getenv(s: *const u8) -> *const u8;
    fn atoi(s: *const u8) -> i32;
    fn atexit(f: extern "C" fn()) -> i32;
    fn write(fd: i32, p: *const u8, n: usize) -> isize;
}
extern "C" fn report() { unsafe { write(9, &raw const HIT as *const u8, 100000); } }
extern "C" fn start() { unsafe { MUTANT = atoi(getenv(c"MUTANT".as_ptr() as *const u8)) as u32; if MUTANT == 0 { atexit(report); } } }
#[used]
#[unsafe(link_section = ".init_array")]
static START: extern "C" fn() = start;
/// The mutant that runs. Without one, records that the item ran.
#[inline(always)]
pub fn mutant(item: usize) -> u32 { unsafe { if MUTANT == 0 { HIT[item] = 1 } MUTANT } }
"""
SLOW = 300  # seconds; the limit for known answers and cosim cases


# Builds the cases of tools/cosim and writes their inputs.
COSIM = """import re, rust
exec(re.sub(r"\\nmain\\(\\)\\s*$", "", open("run.py").read()).replace("__file__", "'run.py'"))
exec(re.sub(r"flags = .*", "flags = ''", open("rust.py").read()))
cases, _ = shadow.build(proofs=False)
build(cases, False)
(W / "in").mkdir(exist_ok=True)
for k, x in choose(cases, "^(?!.*consts)"):
    open(W / "in" / "-".join(cases[k][:3]).replace("::", "-"), "a").write(" ".join(map(str, [k, *x])) + "\\n")
"""

CONSTANTS = ["--lib", "--test", "parameters", "--test", "limits", "--test", "kat"]  # for constants and const fns of the core
APPS = tuple("sylvanite/" + x for x in ("tokens", "passwords", "partition", "fault_apps"))


def workspace(at):
    """A copy of the Rust sources."""
    shutil.rmtree(at, ignore_errors=True)
    for f in run(["git", "ls-files"], cwd=ROOT, check=True).stdout.splitlines():
        if not f.startswith(("lean/", "report/", "writeup/")) or "/Model/" in f:
            if not (ROOT / f).exists():
                continue
            (at / f).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(ROOT / f, at / f)
    top = (at / "Cargo.toml").read_text()
    (at / "Cargo.toml").write_text(re.sub(r"(\[profile.test\]\n)opt-level = 3", r"\1opt-level = 2\ndebug = false", top))


def binaries(at, only=None):
    """{name: (path, directory, at an entry point)} of the test programs."""
    verified = ["sylvanite-" + c.name for c in crates()]
    r = run(["cargo", "test", "--no-run", "--message-format=json", *[a for p in verified + ["sylvanite"] for a in ("-p", p)], *(only or ["--lib", "--tests"])],
            cwd=at, env=dict(os.environ, RUSTFLAGS="-Awarnings", CARGO_TARGET_DIR=str(at / "target")))
    if r.returncode:
        return r.stdout
    out = {}
    for l in r.stdout.splitlines():
        e = json.loads(l)
        if e.get("executable") and e["profile"]["test"] and e["target"]["name"] != "residue":
            d = Path(e["manifest_path"]).parent
            out[f"{d.name}/{e['target']['name']}"] = (e["executable"], d, d.name == "sylvanite" and not re.match("primitives|parameters|core_", e["target"]["name"]))
    return out


def one_test(b, name, k, limit, cover=None):
    t = time.time()
    try:
        how = f"exec {b[0]} --exact {name} --test-threads=1 9>{cover or '/dev/null'}"
        if b[2] is None:
            how = f"{b[0]} <{name} 9>{cover or '/dev/null'} " + (f">{name}.out" if cover else f"| cmp -s - {name}.out")
        r = subprocess.run(["timeout", "-s9", str(limit), "bash", "-c", f"ulimit -v 8000000 -s 1000000; {how}"], cwd=b[1],
                           env=dict(os.environ, MUTANT=str(k)), stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        return r.returncode == 0, time.time() - t
    except subprocess.TimeoutExpired:
        return False, limit


def step_tests():
    """Functions: one build holds every mutant, chosen at run time. Constants, const fns and erase, whose barrier matters only once inlined: one build each."""
    its = load()
    fns = [it for it in its if it["kind"] == "fn" and not it["const"] and not it["key"].startswith("core::erase::")]
    ws = WORK / "ws"
    workspace(ws)
    with open(ws / "code/ct/src/lib.rs", "a") as f:
        f.write(SWITCH)
    for crate in crates():
        mine = [(n, it) for n, it in enumerate(fns) if it["crate"] == crate.name]
        apart = lambda t: "#[inline(never)]\n" + re.sub(r"#\[inline(\(\w+\))?\]", "", t)
        with_copies(crate, [(it, m) for _, it in mine for m in it["mutants"]], WORK / "copy", apart)
        shutil.copytree(WORK / "copy/src", ws / "code" / crate.name / "src", dirs_exist_ok=True)
        cargo = ws / "code" / crate.name / "Cargo.toml"
        if "sylvanite-ct" not in cargo.read_text():
            t = cargo.read_text() + "\n[dependencies]\n" * ("[dependencies]" not in cargo.read_text())
            cargo.write_text(t.replace("[dependencies]\n", "[dependencies]\nsylvanite-ct.workspace = true\n", 1))
        for n, it in sorted(mine, key=lambda x: -x[1]["span"][0]):
            p = ws / it["file"]
            src = p.read_bytes()
            call = lambda s: f"{'Self::' * bool(it['impl'])}{it['name']}__{s}" + (f"::<{', '.join(it['generics'])}>" * bool(it["generics"])) + f"({', '.join(it['args'])})"
            lo, hi = it["mutants"][0]["k"], it["mutants"][-1]["k"]
            sig = src[it["sig"][0]:it["ident"][0]].replace(b"const ", b"") + f"{it['name']}__sw".encode() + src[it["ident"][1]:it["sig"][1]]
            arms = " ".join(f"{m['k']} => {call('m' + str(m['k']))}," for m in it["mutants"])
            sw = f"#[inline(never)] #[cold] {sig.decode()} {{ match sylvanite_ct::mutant({n}) {{ {arms} _ => unreachable!() }} }}\n"
            sw = f"{it['impl']['header']} {{ {sw} }}\n" if it["impl"] else sw
            hook = f" if sylvanite_ct::mutant({n}).wrapping_sub({lo}) <= {hi - lo} {{ return {call('sw')}; }} "
            a, b = it["sig"][0], it["body"][0] + 1
            p.write_bytes(src[:a] + re.sub(rb"^const ", b"", src[a:b]) + hook.encode() + src[b:] + sw.encode())
        # tools/cosim drops what follows the tests.
        for f in {it["file"] for _, it in mine}:
            tests = "".join((ROOT / f).read_text().partition(T["TESTS"])[1:])
            (ws / f).write_text((ws / f).read_text().replace(tests or "\n", "\n") + tests)
    bins = binaries(ws)
    if isinstance(bins, str):
        sys.exit("".join(json.loads(l).get("message", {}).get("rendered") or "" for l in bins.splitlines())[-5000:])
    # The tests under copy:: repeat the unit tests of the core.
    tests = [(b, l[:-6]) for b in bins for l in run([bins[b][0], "--list"], env=dict(os.environ, MUTANT="1000000")).stdout.splitlines() if l.endswith(": test") and not l.startswith("copy::")]

    subprocess.run([sys.executable, "-c", COSIM], cwd=ws / "tools/cosim", check=True)
    for p in sorted((ws / "target/cosim/in").iterdir()):
        bins["cosim/" + p.name] = (ws / "target/cosim/out/debug/runner", ws, None)
        tests.append(("cosim/" + p.name, p))

    named = {x for r in table(HERE / "equivalent") if r[2].startswith("tested") for x in re.findall(r"(\w+)\.rs", r[2])}

    stored = {n.replace("::", "-"): h for h, n in map(str.split, (ROOT / "vectors/cases.txt").read_text().splitlines())}

    def base(j):
        b, name = tests[j]
        kept = b.split("/")[1] in named  # the file equivalent relies on these
        ok, t = one_test(bins[b], name, 0, SLOW if b.endswith("/kat") or b.startswith("cosim/") else 90 if b.startswith(APPS) or kept else 30, WORK / f"cover{j}")
        # The fast_* cases of tools/cosim run whole protocols. Then tests under 6 s, known answers, and the slower tests of the applications and the translated crates.
        kind = ("E" if "-fast_" in b else "C") if b.startswith("cosim/") else "E" if bins[b][2] else "T"
        rank = "EC".index(kind) if b.startswith("cosim/") else 3 if b.endswith("/kat") else 2
        rank += 2 * (rank == 2 and t >= 6 and (b.startswith(APPS) or not b.startswith("sylvanite/")))
        ok = ok and (rank != 2 or t < 6 or kept)
        if b.startswith("cosim/") and stored[name.name] != hashlib.sha256(repr(Path(f"{name}.out").read_text().splitlines()).encode()).hexdigest()[:32]:
            sys.exit(f"{name.name}: other results than in vectors/cases.txt")
        return ok and t < SLOW and (rank, t, b, name, kind, (WORK / f"cover{j}").read_bytes())

    with ThreadPoolExecutor(JOBS) as ex:
        timed = list(ex.map(base, range(len(tests))))
    print("tests left out:", [t for t, x in zip(tests, timed) if not x], flush=True)
    timed = sorted(x for x in timed if x)
    print("seconds by rank:", [round(sum(x[1] for x in timed if x[0] == r)) for r in range(5)], flush=True)

    def judge(it, m, bins, k, reach, last=lambda: True):
        mine = [x for x in timed if reach(x[5]) and x[2] in bins and (it["crate"] != "core" or not x[2].startswith(APPS))]
        if m.get("proof", " ")[0] == "R":
            return log(m, "test", "n not tested")
        if m.get("proof", " ")[0] in "SULk":  # what no claim's proof refuses counts as tested only by tests that say what the code must do
            mine = [x for x in mine if not x[2].startswith("cosim/")] + [(*x[:4], "C", x[5]) for x in mine if x[2].startswith("cosim/")]
        suite = re.search(r"[PVB]192T?|$", it["name"])[0].lower()
        mine = [x for x in mine if not (x[0] > 1 and m.get("proof", " ")[0] == "=" or x[0] == 3 and x[3].split("::")[-1] not in ([suite] if suite else ["p192t", "v192"]))]
        for _, t, b, name, kind, _ in mine:
            # A failure counts if it happens again with more time.
            if not one_test(bins[b], name, k, 10 + 3 * t)[0] and not one_test(bins[b], name, k, 40 + 10 * t)[0]:
                return log(m, "test", f"{kind} {b} {name if bins[b][2] is not None else ''}")
        log(m, "test", "C cosim/known" if not last() else "- passes" if mine else "0 not run")

    with ThreadPoolExecutor(JOBS) as ex:
        list(ex.map(lambda x: judge(fns[x[0]], x[1], bins, x[1]["k"], lambda h: h[x[0]:x[0] + 1] == b"\1"),
                    [(n, m) for n, it in enumerate(fns) for m in it["mutants"] if "test" not in m]))
    todo = [(it, m) for it in its if it not in fns for m in it["mutants"] if "test" not in m]
    if todo:
        workspace(WORK / "c0")
        binaries(WORK / "c0")

    def constants(j):
        at = WORK / f"c{j}"
        for it, m in todo[j::n]:
            if m.get("proof", " ")[0] == "R":
                log(m, "test", "n not tested")
                continue
            src = (ROOT / it["file"]).read_bytes()
            (at / it["file"]).write_bytes(src[:m["start"]] + m["new"].encode() + src[m["end"]:])
            few = binaries(at, CONSTANTS if it["crate"] == "core" else None)
            if isinstance(few, str):
                log(m, "test", "X does not compile in place")
            else:
                judge(it, m, few, 1, lambda h: True, lambda: m["proof"][0] != "K" or "other results" not in run(["timeout", "600", at / "tools/cosim/run.py", "known"]).stderr)
            (at / it["file"]).write_bytes(src)

    n = max(1, JOBS // 2)
    for j in range(1, n if todo else 0):
        shutil.rmtree(WORK / f"c{j}", ignore_errors=True)
        workspace(WORK / f"c{j}")
    with ThreadPoolExecutor(n) as ex:
        list(ex.map(constants, range(n if todo else 0)))


def step_merge(dirs):
    global WORK
    here, out, k = WORK, [], 0
    for WORK in map(Path, dirs):
        out += load()
    WORK = here
    (WORK / "listed").write_text("\n".join((Path(d) / "listed").read_text() for d in dirs))
    for it in out:
        for m in it["mutants"]:
            k = m["k"] = k + 1
    for p in WORK.glob("log*"):
        p.unlink()
    save(out)
    texts(out)


def step_refused():
    """A refusal may come from this tool. Such mutants are applied to the source, translated, and their theorems rebuilt.
    So is one in 400 of the mutants marked K, as a test of the step "proofs"."""
    at = WORK / "tree"
    subprocess.run(["rsync", "-a", "--exclude=/target", f"{ROOT}/", at], check=True)
    here = dict(os.environ, LK_OFFLINE="1")
    for it in load():
        for m in (m for m in it["mutants"] if "proof" in m):
            sample = m["proof"][0] == "K" and int(sha(it["key"], m["id"]), 16) % 400 == 0
            if m["proof"][0] != "R" and not sample or "Vec::leak" in m["new"] or "in place" in m["proof"]:
                continue
            jobs = [j[0] for j in it["jobs"] if j[2] == "K"]
            src = (ROOT / it["file"]).read_bytes()
            (at / it["file"]).write_bytes(src[:m["start"]] + m["new"].encode() + src[m["end"]:])
            build = lambda mods: run(f"set -o pipefail; {at}/tools/lk build {' '.join(mods)} | sed -u '/^error: /q1'", shell=True, executable="bash", env=here)  # ends at the first error
            if (r := run([at / "tools/translate.sh"], env=here)).returncode or (r := build([it["module"]])).returncode:
                log(m, "proof", "R in place: " + (r.stdout + r.stderr)[-200:])
            elif (r := build(jobs[:1])).returncode or (r := build(jobs)).returncode:
                log(m, "proof", "K " + (re.findall(r"^error: (\S+)", r.stdout, re.M) + jobs)[0] + " in place")
            else:
                log(m, "proof", "S passes")
            print(it["key"], m["id"], "sample" * sample, m["proof"][:60], flush=True)
            (at / it["file"]).write_bytes(src)


def step_report():
    out = ROOT / "results/mutate"
    out.mkdir(exist_ok=True)
    read = table
    its = [it for it in load() if all("proof" in m and "test" in m for m in it["mutants"])]
    now, gen = {it["key"]: it["text"] for c in crates() for it in items(c)}, "".join(t for c in crates() for t in gen_text(c).values())
    if other := [it["key"] for it in its if it["text"] != now.get(it["key"]) or it["lean"].split("\n\n")[-1] not in gen] + [m["id"] for m in stale(its)]:
        sys.exit(f"run on another version: {other}")
    bare = set((WORK / "listed").read_text().splitlines()) - {it["key"] for it in load()}  # no mutant compiles
    new, live = {it["key"] for it in its} | bare, set(now)
    if lost := {r[0] for r in read(HERE / "hand")} - live:
        sys.exit(f"tools/mutate/hand: no such items: {lost}")
    old = lambda f: [r for r in read(out / f) if r[0] in live - new]
    line = lambda it, m: it["text"].split("\n")[int(m["id"].split(":")[0])].strip()[:160]
    rows = old("items.tsv") + [[it["key"], stamp(it), " ".join(m["proof"][0] + m["test"][0] for m in it["mutants"])] for it in its]
    listed = old("open.tsv") + [[it["key"], m["id"], m["proof"][0] + m["test"][0], *m["proof"].split()[1:2] * (m["proof"][0] == "K"), line(it, m)]
                                for it in its for m in it["mutants"] if m["proof"][0] in "SLUk" and m["test"][0] != "X" or m["test"][0] in "-0n" and m["proof"][0] in "K"]
    (out / "items.tsv").write_text("".join("\t".join(r) + "\n" for r in sorted(rows)))
    (out / "open.tsv").write_text("".join("\t".join(r) + "\n" for r in sorted(listed)))
    count = defaultdict(lambda: defaultdict(int))
    for key, _, codes in rows:
        for c in codes.split():
            if c[1] != "X":
                count[key.split("::")[0]][c[0]] += 1
                count[key.split("::")[0]][c[0] + ("E" if c[1] == "E" else "C" if c[1] in "CT" else "-")] += 1
    cols = ["K", "KE", "KC", "K-", "L", "k", "U", "R", "=", "S"]
    text = "| crate | " + " | ".join(cols) + " |\n|" + "---|" * (len(cols) + 1) + "\n" + "".join(
        f"| {c} | " + " | ".join(str(n[x]) for x in cols) + " |\n" for c, n in sorted(count.items()))
    text += f"\nItems without a mutant: {len(live - {r[0] for r in rows})}\n"
    missed = read(HERE / "missed")
    why = [(r, next((k for k in missed if re.fullmatch(k[0], r[0]) and re.fullmatch(k[1], f"{r[1]} @ {r[-1]}")), None)) for r in listed if r[2][0] == "K"]
    text += "K- by reason: " + ", ".join(f"{c} {n}" for c, n in sorted(Counter(k[2].split(":")[0] for _, k in why if k).items())) + "\n"
    print(text)
    known = read(HERE / "equivalent")
    bad = [r for r in listed if r[2][0] in "SULk" and not any(
        re.fullmatch(k[0], r[0]) and re.fullmatch(k[1], f"{r[1]} @ {r[3]}") and (r[2][1] in "ET" if k[2].startswith("tested") else r[2][1] not in "ECT" or k[2].startswith("outside")) for k in known)]
    bad += [[key, "same translation, other behaviour"] for key, _, codes in rows if {"=E", "=C", "=T"} & set(codes.split())]
    bad += [r for r, k in why if not k] + [[*k, "explains nothing"] for k in missed if k not in [x for _, x in why]]
    bad += [[*k, "has no class"] for k in missed if not re.match("(equivalent|unreachable|redundant|performance|display|elsewhere|untested): ", k[2])]
    for r in bad:
        print("\t".join(r))
    verdict = "FAIL" if bad else "INCOMPLETE" if live - new or "untested" in text else "PASS"  # PASS if all items ran on these files
    subprocess.run([sys.executable, ROOT / "../../tools/check/record.py", "write", "mutants", "results/mutants-code.txt", verdict, "code", "lean", "!lean/*.txt", "!lean/*.lock",
                    *(ROOT / "tools/standards.list").read_text().split(), "tools/mutate", "tools/cosim", "vectors"], input=text, text=True, cwd=ROOT, check=True)
    return bool(bad)


if __name__ == "__main__":
    step = sys.argv[1]
    WORK.mkdir(parents=True, exist_ok=True)
    if step == "merge":
        sys.exit(step_merge(sys.argv[2:]))
    i, n = map(int, (sys.argv[2:] or ["0/1"])[0].split("/"))
    if step == "list" or step == "all" and not (WORK / "items.json").exists():
        step_list(i, n)
    if step in ("renew", "again"):
        step_renew(step == "again")
    if step in ("proofs", "all"):
        step_proofs()
    if step in ("refused", "all"):
        step_refused()
    if step in ("tests", "all"):
        step_tests()
    if step in ("report", "all"):
        sys.exit(step_report())
