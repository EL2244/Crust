#!/usr/bin/env python3
"""run.py [--check]: classifies every function of code/* and writes results/coverage.md.

Fails on a function, file or dependency that has no class. --check also fails if an entry is
out of date. The classes are in tools/coverage/*.list; README.md there gives the format.
"""

import fnmatch
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from extract import only_code

HERE, GEN = ROOT / "tools/coverage", ROOT / "lean/Sylvanite/Gen"
CT = ROOT / "lean/Sylvanite/TCB/Ct"  # code/ct, translated by tools/ct_models
KINDS = {"logic", "randomness", "ffi", "dispatch", "erasure", "accessor", "io", "barrier", "format", "external"}
errors = []


def read_lists():
    cfg = defaultdict(list)
    for path in sorted(HERE.glob("*.list"), reverse=True):
        for n, line in enumerate(path.read_text().split("\n"), 1):
            words, _, note = line.partition("#")
            if words := words.split():
                cfg[words[0]].append((words[1:], note.strip(), f"{path.name}:{n}"))
    for k in cfg.keys() - {"build", "import", "skip", "proved", "shim", "test", "file", "crate", "unbuilt", "foreign"}:
        errors.append(f"{cfg[k][0][2]}: unknown class {k}")
    errors.extend(f"{at}: a file is trusted or test" for w, _, at in cfg["file"] if w[0] not in ("trusted", "test"))
    return cfg


def braces(s):
    m = re.search(r"\{([^}]*)\}", s)
    return [s[:m.start()] + x + s[m.end():] for x in m[1].split(",")] if m else [s]


def no_generics(s):
    out, depth = "", 0
    for i, c in enumerate(s):
        depth += c == "<"
        if depth == 0:
            out += c
        depth -= c == ">" and s[i - 1] not in "-=" and depth > 0
    return out


def last(ty):
    """The name of a type or trait, without path, references and arguments."""
    ty = re.sub(r"&|'\w+|\b(mut|dyn)\b|[$\s]", "", no_generics(ty.replace("$ ", "$")))
    return ty.split("::")[-1]


def impl_name(header):
    """'impl<T> a::Trait<T> for b::Type<T>' gives Type/Trait."""
    h = re.sub(r"^(unsafe\s+)?impl\b\s*", "", header.strip())
    if h.startswith("<"):
        depth = 0
        for i, c in enumerate(h):
            depth += (c == "<") - (c == ">" and h[i - 1] not in "-=")
            if depth == 0:
                break
        h = h[i + 1:]
    trait, found, ty = re.split(r"\bwhere\b", h)[0].rpartition(" for ")
    return last(ty) + ("/" + last(trait) if found else "")


DERIVES = {"Clone", "Debug", "Default", "Eq", "Hash", "Ord", "PartialEq", "PartialOrd"}
texts = {}


def lines_of(file):
    if file not in texts:
        texts[file] = (ROOT / file).read_text().split("\n")
    return texts[file]


def resolve(m):
    """The name of the impl at a source position, and ! if it comes from #[derive]."""
    file, l0, c0, l1, c1 = m[1], *map(int, m.groups()[1:])
    if not (ROOT / file).exists():
        return "{"
    src = lines_of(file)
    text = "\n".join(src[l0 - 1:l1])[c0 - 1:]
    text = text[:len(text) - (len(src[l1 - 1]) - c1 + 1)]
    at = f"@{file}@{l0:05}@{c0:03}@" * file.startswith("code/")
    if text not in DERIVES or not re.search(r"derive\s*\([\w\s,]*$", src[l0 - 1][:c0 - 1]):
        return impl_name(text) + at
    rest = src[l1 - 1][c1 - 1:c1 + 2000] + "\n" + "\n".join(src[l1:l1 + 40])
    return re.search(r"\b(?:struct|enum)\s+\$?\s*(\w+)", rest)[1] + "/" + text + "!" + at


class Item:
    def __init__(self):
        self.lines, self.uses = defaultdict(set), set()
        self.real = self.const = self.literal = self.derived = self.body = self.acts = False


def mir_items(builds):
    """Every function, constant and static of every build, with its source lines and the items that it uses."""
    items, read = defaultdict(Item), defaultdict(list)
    env = {k: v for k, v in os.environ.items() if k not in ("CARGO_BUILD_BUILD_DIR", "RUSTFLAGS")}
    env["RUSTC_WORKSPACE_WRAPPER"] = str(HERE / "rustc-mir")
    subprocess.run(["cargo", "fetch", "-q"], cwd=ROOT, check=True)
    wasm = subprocess.run([ROOT / "code/wasm/build.sh", "flags"], capture_output=True, text=True, check=True).stdout.strip()

    def build(i):
        target, *args = builds[i][0]
        r = subprocess.run(["cargo", "check", "-q", "--release", "--target", target, "--target-dir", f"target/coverage/{target}",
                            "--message-format=json-render-diagnostics", *args], cwd=ROOT, env=env | {"RUSTFLAGS": wasm * target.startswith("wasm")}, stdout=subprocess.PIPE, text=True)
        return r.stdout if r.returncode == 0 else None

    # Builds for one target share their directory, so they run in turn.
    outs = {}
    targets = {b[0][0] for b in builds}
    list(ThreadPoolExecutor(8).map(lambda t: outs.update({i: build(i) for i, b in enumerate(builds) if b[0][0] == t}), targets))
    for i, (args, _, _) in enumerate(builds):
        out = outs[i]
        if out is None:
            sys.exit(f"coverage: refused: cargo check {' '.join(args)}")
        for a in map(json.loads, out.splitlines()):
            if a["reason"] != "compiler-artifact" or not a["manifest_path"].startswith(f"{ROOT}/code/"):
                continue
            if a["target"]["kind"] == ["custom-build"]:
                read[os.path.relpath(a["target"]["src_path"], ROOT)].append(None)
                continue
            rmeta = Path(a["filenames"][0])
            base = rmeta.with_name(rmeta.stem.removeprefix("lib"))
            read_mir(base.with_suffix(".mir"), a["target"]["name"].replace("-", "_") + "(bin)" * (a["target"]["kind"] == ["bin"]), items)
            for f in base.with_suffix(".d").read_text().split("\n")[0].split(": ")[1].split():
                read[os.path.relpath(ROOT / f, ROOT)].append(set(base.with_suffix(".cfg").read_text().split("\n")))
    # Left out: array lengths and discriminants in type declarations, and constructors of tuple types.
    items = {k: v for k, v in items.items() if v.real and (v.acts or v.const or not k.split("::")[-1][0].isupper())}
    # Impls whose names differ only in arguments get a number: f, f~2, ...
    out = defaultdict(Item)
    for k in sorted(items):
        name, n = re.sub(r"@.*?@\d+@\d+@", "", k), 1
        while name + f"~{n}" * (n > 1) in out:
            n += 1
        out[name + f"~{n}" * (n > 1)] = items[k]
    return out, read


def read_mir(mir, crate, items):
    cur = None
    span = re.compile(r"(?:at|span:) (code/[^:\s]+):(\d+):\d+: (\d+):\d+")
    for line in mir.open():
        if m := re.match(r"(fn|const|static(?: mut)?) (.*)", line):
            name = re.sub(r"<impl at ([^:]+):(\d+):(\d+): (\d+):(\d+)>", resolve, m[2])
            name = re.match(r"(?:[^\s(:]|::)*", name)[0]
            whole = not re.search(r"\{|promoted\[", name)
            name = re.split(r"(?:::)?(?:\{|promoted\[)", name)[0]
            cur = None
            if name:
                cur = items[f"{crate}::{name}".replace("!", "")]
                cur.derived |= "!" in name
                cur.real |= whole or m[1] != "const"
                cur.const |= whole and m[1] == "const"
                cur.literal |= whole and m[1] == "const" and line.endswith(";\n")
                cur.body |= m[1] != "const"
                cur.acts |= m[1].startswith("static") or not whole and m[1] == "fn"
        elif cur:
            cur.acts |= bool(re.match(r"        (?!return;|_0 = [^(]*\(((move|copy) _\d+(, )?)*\);)\S", line))
            for f, a, b in span.findall(line):
                cur.lines[f].update(range(int(a), int(b) + 1))
            if m := re.search(r"val: (?:Value|Unevaluated)\(([<A-Za-z_].*)", line):
                p = m[1]
                if q := re.match(r"<(.*) as (.*?)>::(\w+)\)? \}", p):
                    ty = no_generics(q[1]).strip()
                    p = ty + "/" + last(q[2]) + "::" + q[3]
                cur.uses.add((crate, re.match(r"[\w:/]*", no_generics(p).replace("::::", "::"))[0].rstrip(":")))


def translated():
    """Rust name -> Lean name, from the comments that Aeneas writes."""
    out = {}
    for path in sorted(GEN.rglob("*.lean")) + [CT / "Code.lean"]:
        for doc, name in re.findall(r"^/-- \[((?:(?!-/).)*?)\]:?\s*-/\n(?:@\[.*?\]\s*)?(?:\w+ )*?def\s+(\S+)", path.read_text(), re.M | re.S):
            if "/T/" not in str(path) and not name.split(".")[-1][0].isupper() or name.split(".")[-1].isupper() and path.parent != CT:
                name = name.removeprefix("_root_.") if name.startswith("_root_.") else doc.split("::")[0] + "." + name
                key = re.sub(r"\{(.*)\}", lambda m: impl_name(m[1]), doc).replace("ct_code::", "sylvanite_ct::")
                if key in out:
                    errors.append(f"{key} names two translated items")
                out[key] = name
    return out


def lean(cfg):
    groups, text = [], ""
    for k in ("import", "skip"):
        text += "".join(f"{k} {' '.join(w)}\n" for w, _, _ in cfg[k])
    for words, note, at in cfg["proved"]:
        g, thms, entries = (x.split() for x in " ".join(words).split(" : "))
        thms = [t for x in thms for t in braces(x)]
        if any(x[0] == g[0] and x[4].split(":")[0] != at.split(":")[0] for x in groups):
            errors.append(f"{at}: another list uses the mark {g[0]}")
        groups.append((g[0], thms, entries, note, at))
        text += f"{g[0]} : {' '.join(thms)} : {' '.join(e for x in entries for e in braces(x))}\n"
    mods = [m for w, _, _ in cfg["import"] for m in w]
    kept = Path(os.environ.get("COVERAGE_SELFTEST", "/nonexistent"), hashlib.sha256(text.encode()).hexdigest())
    with tempfile.NamedTemporaryFile("w") as f:
        f.write(text)
        f.flush()
        if kept.exists():
            found = kept.read_text()
        else:
            subprocess.run([ROOT / "tools/lk", "build", *mods], check=True, stdout=subprocess.DEVNULL)
            r = subprocess.run([ROOT / "tools/lk", "env", "lean", "--tstack=1000000", "--run", HERE / "Reach.lean", f.name], capture_output=True, text=True)
            if r.returncode:
                sys.exit("coverage: refused: Reach.lean: " + re.sub(r"^(reach|named|apart) .*\n", "", r.stdout + r.stderr, flags=re.M)[-2000:])
            found = r.stdout
    if kept.parent.exists():
        kept.write_text(found)
    out = {"named": defaultdict(set), "reach": defaultdict(set), "apart": APART}
    for line in found.splitlines():
        k, a, b = line.split()
        out[k][a].add(b)
    entry = defaultdict(list)
    for g, thms, entries, _, at in groups:
        for x in entries:
            es = braces(x)
            # As many parts as theorems: matched one by one. Otherwise every theorem must name every part.
            for t, e in zip(thms, es) if len(es) == len(thms) else [(t, e) for t in thms for e in es]:
                if e not in out["named"][t]:
                    errors.append(f"{at}: the conclusion of {t} does not name {e}")
                if g not in entry[e]:
                    entry[e].append(g)
    return groups, entry, out["reach"]


def scan(file):
    """The lines that hold code outside #[cfg(test)], and the functions with a body: (name, first line, last line)."""
    code = only_code(ROOT / file)

    def end(i):
        """The end of the item or statement that starts at i, and whether it has a block."""
        depth = 0
        for j in range(i, len(code)):
            c = code[j]
            if c == ";" and depth == 0:
                return j + 1, False
            depth += (c in "([{") - (c in ")]}")
            if depth < 0 or c == "}" and depth == 0:
                return j + (depth == 0), depth == 0
        return len(code), False

    while m := re.search(r"#\[cfg\(test\)\]", code):
        j = end(m.end())[0]
        code = code[:m.start()] + re.sub(r"[^\n]", " ", code[m.start():j]) + code[j:]
    at = lambda i: code.count("\n", 0, i) + 1
    fns = [(m[1], at(m.start()), at(e[0] - 1)) for m in re.finditer(r"\bfn\s+\$?(\w+)", code) if (e := end(m.end()))[1]]
    # Each #[cfg] with the range that it guards.
    raw = (ROOT / file).read_text()
    guards = []
    for m in re.finditer(r"#\s*(!?)\s*\[\s*(?:r#)?cfg\s*\(", code):
        close = re.compile(r"\)\s*\]").search(code, m.end())
        guards.append((raw[m.end():close.start()], m.start(), len(code) if m[1] else end(close.end())[0]))
    odd = re.findall(r"\b(global_asm|naked_asm|link_section|cfg_attr|cfg_select)\b|#\s*\[\s*(?:r#)?(link|used|path|export_name)\b|(extern\s+_+\s*\{)|#\s*(\[)\s*(\$\w+)\s*\(", code)
    return {n for n, l in enumerate(code.split("\n"), 1) if l.strip()}, fns, raw, guards, {"".join(x).split()[0] for x in odd}


def holds(pred, cfg):
    pred = re.sub(r"(\w+)\s*=\s*(\"[^\"]*\")|\b(?!(?:all|any|not)\s*\()([a-z_]\w*)\b", lambda m: str((m[3] or f"{m[1]}={m[2]}") in cfg), pred)
    return eval(pred.replace("not", "no").rstrip(", \n"), {"all": lambda *a: all(a), "any": lambda *a: any(a), "no": lambda a: not a})


def unbuilt(cfg, source, read, listed, used):
    """Every file that a build reads is scanned or listed, and code that no build compiles is pinned by its hash."""
    pins = {tuple(w): at for k in ("unbuilt", "foreign") for w, _, at in cfg[k]}
    for f in read:
        if f not in source and f not in listed and not f.endswith(".md"):
            errors.append(f"{f} is compiled into a crate but is not one of its sources")
    for f, (_, _, raw, guards, odd) in source.items():
        found = set(odd) | ({"include"} if re.search(r"\binclude!", raw) else set())
        for pred, a, b in guards:
            around = [p for p, x, y in guards if x <= a < y]
            if not any(all(holds(p, c) for p in around) for c in read[f]):
                found.add(hashlib.sha256(raw[a:b].encode()).hexdigest()[:12])
        found |= set() if read[f] else {"unread"}
        for x in sorted(found):
            if (f, x) in pins:
                used.add(pins[f, x])
            else:
                errors.append(f"{f}: needs a line '{'unbuilt' if len(x) == 12 and x != 'link_section' else 'foreign'} {f} {x} # why'")


def main():
    check = "--check" in sys.argv
    cfg = read_lists()
    (items, read), gen = mir_items(cfg["build"]), translated()
    groups, entry, reach = lean(cfg)
    models = {n.replace("ct_code.", "sylvanite_ct.") for n in re.findall(r"^def (\S+)", (CT / "Prim.lean").read_text(), re.M)}
    crate_of = lambda f: f.split("/")[1]
    files = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "code"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    files = [f for f in files if (ROOT / f).exists()]
    cargo_test = lambda f: (f + "/").split("/")[2] in ("tests", "examples", "benches")
    listed = {w[1]: (w[0], note, at) for w, note, at in cfg["file"]}
    used = set()

    def match(cls, *names):
        for w, note, at in cfg[cls]:
            if any(fnmatch.fnmatchcase(n, p) for p in w for n in names):
                used.add(at)
                return w[0], note

    shims = {}
    for w, note, at in cfg["shim"]:
        if w[0] not in KINDS or any("*" in x for x in w):
            errors.append(f"{at}: a shim entry needs a kind ({', '.join(sorted(KINDS))}) and whole names")
        shims.update({e: (w[0], note, at) for x in w[1:] for e in braces(x)})

    # An untranslated item inside a function belongs to that function, and a helper of thread_local! to the item around it.
    for k in sorted(items, key=len, reverse=True):
        parent = k.rsplit("::", 1)[0]
        inside = lambda f, ls: items[parent].lines[f] and any(min(items[parent].lines[f]) <= n <= max(items[parent].lines[f]) for n in ls)
        if (k not in gen and parent in items and
                (k.split("::")[-1].lower().startswith("__rust_std") or not items[parent].const and any(inside(f, ls) for f, ls in list(items[k].lines.items())))):
            it, p = items.pop(k), items[parent]
            p.uses |= it.uses
            for f, ls in it.lines.items():
                p.lines[f] |= ls
    # Functions that no build above compiles from their own file: other systems.
    source = {f: scan(f) for f in files if f.endswith(".rs") and not cargo_test(f) and f not in listed}
    covered = defaultdict(set)
    for it in items.values():
        for f, ls in it.lines.items():
            covered[f] |= ls
    unbuilt(cfg, source, read, listed, used)
    for f, (_, fns, *_) in source.items():
        for name, a, b in fns:
            if not covered[f] & set(range(a, b + 1)):
                items[f"{f}:{name}"].lines[f] |= set(range(a, b + 1))
        for k, it in items.items():
            if k.startswith(f + ":"):
                covered[f] |= it.lines[f]
    cls = {}
    for k, it in sorted(items.items()):
        home = max(it.lines, key=lambda f: len(it.lines[f]), default="")
        by = [g for g in dict.fromkeys(g for g, *_ in groups) if gen.get(k) in reach[g]]
        if k in shims:
            used.add(shims[k][2])
            cls[k] = ("shim", shims[k][0], shims[k][1])
            if k in gen and shims[k][0] != "format":
                errors.append(f"{k} is translated: prove it or remove it")
        elif by:
            cls[k] = ("proved", by, "")
        elif it.derived or it.literal and not it.body:
            cls[k] = ("derived" if it.derived else "literal", "", "")
        elif m := match("test", k, home):
            cls[k] = ("test", "", m[1])
        else:
            errors.append(f"{k} ({home}): " + ("translated, but no listed theorem reaches it" if k in gen else "no class"))
    for k in gen.keys() - items.keys():
        errors.append(f"{k} is in Gen but in no build")
    # Unproved code may enter proved code only where a theorem speaks of the function itself.
    crates = {k.split("::")[0] for k in items}
    tails = defaultdict(list)
    for k in items:
        tails[k.split("::")[-1].split("~")[0]].append(k)

    def callees(k, crate, path):
        """The items that MIR may mean by path, which can go through re-exports."""
        parts = path.split("::")
        start = max((i for i, x in enumerate(parts) if x in crates), default=None)
        if start is None:
            path = f"{crate}::{path}"
            return [x for x in cls if x == path or x.startswith(path + "~")] if path + "~2" in cls else [path]
        path, ty = "::".join(parts[start:]), parts[-2] if parts[-2][0].isupper() else None
        if path in items or "/" in path or parts[-1][:1].isupper() and not parts[-1].isupper():
            return [path]
        found = [x for x in tails[parts[-1]] if x.split("::")[-2] == ty or not ty and x.split("::")[-2].islower()]
        if not found and cls[k][0] == "shim":
            errors.append(f"{k} uses {path}: cannot tell which item that is")
        return [x for x in found if x.startswith(parts[start] + "::")] or found

    for k, (c, *_) in cls.items():
        for u in {u for x in items[k].uses for u in callees(k, *x)}:
            cu = cls.get(u, ("",))[0]
            if c == "shim" and (cu == "proved" and gen[u] not in entry and not (items[u].const or items[u].derived) or cu == "test"):
                errors.append(f"{k} calls {u}, which is {'test code' if cu == 'test' else 'not an entry of a listed theorem'}")
            # cpu::avx2 and avx512 need no model: extract.py checks that the build with them is the translated program.
            if c == "proved" and (cu == "test" or cu == "shim" and u.replace("::", ".") not in models and "::cpu::avx" not in u):
                errors.append(f"{k} calls {u}, which has no model")
    other = []
    for f in files:
        if f in listed:
            used.add(listed[f][2])
            other.append((f, *listed[f][:2]))
        elif not (f in source or cargo_test(f) and "/examples/" not in f or f.endswith(("Cargo.toml", ".md")) or match("test", f)):
            errors.append(f"{f}: no class")
    deps = dependencies(cfg, used)
    stale = [f"{at}: matches nothing" for k in ("test", "file", "crate", "unbuilt", "foreign") for _, _, at in cfg[k] if at not in used]
    stale += [f"{at}: {k} does not exist" for k, (_, _, at) in shims.items() if k not in cls]
    if check:
        errors.extend(stale)
    elif stale:
        print("\n".join("coverage: warning: " + e for e in stale))
    for e in errors:
        print("coverage: " + e)
    if errors:
        sys.exit(f"coverage: refused: {len(errors)} items; see tools/coverage/README.md")
    text = report(cfg, items, gen, cls, groups, entry, source, other, deps, models)
    (ROOT / "results").mkdir(exist_ok=True)
    (ROOT / "results/coverage.md").write_text(text)
    print("coverage: OK, " + ", ".join(f"{sum(v[0] == c for v in cls.values())} {c}" for c in ("proved", "shim", "derived", "test")))


def dependencies(cfg, used):
    """Outside crate -> (workspace crates that name it, use, crates that it brings in)."""
    uses = {w[0]: (" ".join(w[1:] + [note]), at) for w, note, at in cfg["crate"]}
    out = defaultdict(lambda: (set(), set()))
    for (target, *args), _, _ in cfg["build"]:
        args = [a for a in args if a not in ("--lib", "--bins") and not a.startswith("-Z")]
        r = subprocess.run(["cargo", "tree", "-q", "--target", target, "-e", "normal,build", "--no-dedupe", "--prefix", "depth", "-f", " {p}", *args],
                           cwd=ROOT, capture_output=True, text=True, check=True)
        stack = []
        for line in filter(None, r.stdout.splitlines()):
            depth, name, *rest = line.split()
            stack[int(depth):] = [(name, f"({ROOT}/code/" in line)]
            first = next((i for i, (_, ours) in enumerate(stack) if not ours), None)
            if first:
                out[stack[first][0]][0].add(stack[first - 1][0])
                out[stack[first][0]][1].update(n for n, _ in stack[first + 1:])
    for d in out:
        if d not in uses:
            errors.append(f"crate {d}: say what it is used for")
        else:
            used.add(uses[d][1])
    return {d: (by, uses.get(d, ("",))[0], more) for d, (by, more) in out.items()}


APART = defaultdict(set)


def report(cfg, items, gen, cls, groups, entry, source, other, deps, models):
    order = ["proved", "shim", "test", "derived"]
    dir_of = lambda k: k.split("/")[1] if k.startswith("code/") else "sylvanite" if "(bin)" in k else k.split("::")[0].removeprefix("sylvanite_")
    owner = defaultdict(dict)
    for c in reversed(order):
        for k, v in cls.items():
            for f, ls in items[k].lines.items() if v[0] == c else ():
                if f.split("/")[1] == dir_of(k):
                    owner[f].update({n: c for n in ls})
    size = lambda k: sum(len(ls & source[f][0]) for f, ls in items[k].lines.items() if f in source and f.split("/")[1] == dir_of(k))
    count = defaultdict(lambda: defaultdict(int))
    for f, (code, *_) in source.items():
        # Lines outside functions (types, imports, macros, attributes) take the weakest class in their file.
        present = set(owner[f].values())
        alone = "proved" if any(v[0] == "proved" and k in gen and dir_of(k) == f.split("/")[1] for k, v in cls.items()) else None
        present = present or ({alone} if alone else {c for g in owner if g.split("/")[1] == f.split("/")[1] for c in owner[g].values()})
        rest = next((c for c in ("shim", "proved", "test") if c in present), "shim")
        for n in code:
            c = owner[f].get(n, rest)
            count[f.split("/")[1]][rest if c == "derived" else c] += 1
    short = lambda k: k.split("::", 1)[-1]
    t = [(HERE / "header.md").read_text().rstrip(), "", "## Lines of code", "", "| Crate | Proved | Untranslated | Test or demo |", "|---|---|---|---|"]
    t += [f"| {c} | " + " | ".join(str(v[k]) for k in order[:3]) + " |" for c, v in sorted(count.items())]
    t += ["", "Builds read:", ""]
    t += [f"- {' '.join(w)}" for w, _, _ in cfg["build"]]
    t += ["", "## Theorems and their entry points", "", "† marks a theorem that the proof of no claim uses.", "", "| Mark | Theorems | What they say of the entry points | Entry points |", "|---|---|---|---|"]
    for g, thms, entries, note, _ in groups:
        t.append(f"| {g} | {', '.join(x.removeprefix('Sylvanite.') + '†' * (x in APART[g]) for x in thms)} | {note} | {', '.join(e.split('.', 1)[1] for e in entries)} |")
    t += ["", "## Proved", "", "Each line lists the items of a module by the theorems that reach them. Entry points are in bold.", ""]
    mods = defaultdict(lambda: defaultdict(list))
    for k, v in sorted(cls.items()):
        if v[0] == "proved":
            parts = k.split("::")
            cut = 2 if len(parts) > 2 and parts[1].islower() else 1
            name = "::".join(parts[cut:])
            mods["::".join(parts[:cut])][" ".join(v[1])].append(f"**{name}**" if gen[k] in entry else name)
    t += [f"- {m}. " + " ".join(f"[{g}] {', '.join(ns)}." for g, ns in sorted(by.items())) for m, by in sorted(mods.items())]
    t += ["", "## Untranslated", "", "Trusted. M marks a function that proved code calls through its model in lean/Sylvanite/TCB/Ct/Prim.lean.", "", "| Kind | Item | Lines | Note |", "|---|---|---|---|"]
    t += [f"| {v[1]} | {k}{' (M)' * (k.replace('::', '.') in models)} | {size(k)} | {v[2]} |"
          for k, v in sorted(cls.items(), key=lambda x: (x[1][1], x[0]) if x[1][0] == "shim" else ("", "")) if v[0] == "shim"]
    for c, title in (("test", "Test or demo only"), ("derived", "Derived impls that no theorem reaches"), ("literal", "Literal constants that no theorem reaches")):
        by = defaultdict(list)
        for k, v in sorted(cls.items()):
            if v[0] == c:
                head, _, name = (k.rsplit("::", 1)[0].rpartition("/") if c == "derived" else k.rpartition("::") if "::" in k else k.rpartition(":"))
                by[(v[1], head)] += [name] * (name not in by[(v[1], head)])
        t += ["", f"## {title}", ""] + [f"- {f'({o}) ' * bool(o)}{h}: {', '.join(ns)}" for (o, h), ns in sorted(by.items())] + ["None."] * (not by)
    t += ["", "## Code that no build compiles, and links to other code", ""] + [f"- {' '.join(w)}: {note}" for k in ("unbuilt", "foreign") for w, note, _ in cfg[k]]
    t += ["", "## Other files", "", "| File | Class | Lines | Use |", "|---|---|---|---|"]
    t += [f"| {f} | {c} | {sum(bool(l.strip()) for l in lines_of(f))} | {note} |" for f, c, note in other]
    t += ["", "## Outside crates", "", "Trusted where the library calls them.", "", "| Crate | Used by | For | Brings in |", "|---|---|---|---|"]
    t += [f"| {d} | {', '.join(sorted(by))} | {use} | {', '.join(sorted(more))} |" for d, (by, use, more) in sorted(deps.items())]
    return "\n".join(t) + "\n"


main()
