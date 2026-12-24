#!/usr/bin/env python3
"""decisions.py [list | prune]: refuses any decision of the untranslated client code that tools/coverage/decisions/*.allow does not class.

History can reach untranslated code only through a field, a static, a captured variable, a look into the state of
translated code, or a call of an outside function. All of these are listed, with every branch and comparison, by source
line (Rust from MIR, TypeScript from its syntax tree). README.md gives the classes. list prints the lines to class (run it
again after classing them); prune drops classed lines that match nothing.
"""
import fnmatch
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
cov = {"__file__": str(HERE / "run.py")}
exec((HERE / "run.py").read_text().removesuffix("main()\n"), cov)
ROOT = cov["ROOT"]
CLASSES = {"config", "input", "action", "clock", "io", "error", "format", "machine", "cpu", "erase", "host", "outside"}
NOTED = {"host", "outside"}
VERIFIED = ["sylvanite_" + c.replace("-", "_") for c in (ROOT / "tools/verified-crates").read_text().split()]
OURS = tuple(p.name.replace("-", "_") for p in (ROOT / "code").iterdir())
found = defaultdict(set)  # (file, function, line) -> kinds
calls, owner = defaultdict(set), defaultdict(set)  # the untranslated functions that a line calls, and those that it is in
tail2 = lambda name: "::".join(name.split("::")[-2:])
norm = lambda s: " ".join(s.split())


def read_allow():
    allow, scope, errors = {}, defaultdict(list), []
    for path in sorted((HERE / "decisions").glob("*.allow")):
        for n, l in enumerate(path.read_text().split("\n"), 1):
            at = f"{path.name}:{n}"
            if not l.strip() or l[0] == "#":
                continue
            if l.split()[0] in ("shims", "server", "plain"):
                scope[l.split()[0]] += [(w, at) for x in l.partition(" #")[0].split()[1:] for w in cov["braces"](x)]
            elif l.startswith("[") and l.endswith("]"):
                file = l[1:-1]
            else:
                head, fn, text = l.split(" | ", 2)
                cls, _, note = head.partition(" ")
                if cls not in CLASSES or cls in NOTED and not note:
                    errors.append(f"{at}: needs a class ({', '.join(sorted(CLASSES))}); host and outside need a note")
                if (file, fn, text) in allow:
                    errors.append(f"{at}: twice")
                allow[file, fn, text] = (cls, note, at)
    return allow, scope, errors


allow, scope, errors = read_allow()
used = set()


def match(kind, *names):
    hits = [at + p for p, at in scope[kind] if any(fnmatch.fnmatchcase(n, p) for n in names)]
    used.update(hits)
    return bool(hits)


scans, run = {}, defaultdict(dict)  # run: the lines that clients run, with their functions


def note(file, line, kind, inside, to=found):
    if file not in scans:
        scans[file] = cov["scan"](file)[1]
    fn = min((b - a, f) for f, a, b in scans[file] + [("-", 0, 10 ** 9)] if a <= line <= b)[1]
    key = file, fn, norm(cov["lines_of"](file)[line - 1])
    to[key].add(kind)
    owner[key].add(inside)


def callee(text):
    """The path of a called function, without arguments; a trait method is Trait::method."""
    text = re.sub(r"\b(core|alloc)::", "std::", text)
    if text[0] == "<":
        depth, cut = 0, None
        for i, c in enumerate(text):
            depth += (c == "<") - (c == ">" and text[i - 1] not in "-=")
            cut = i if depth == 1 and text.startswith(" as ", i) else cut
            if depth == 0:
                break
        if cut:
            return cov["no_generics"](text[cut + 4:i]) + re.match(r"::\w+", text[i + 1:])[0], text[1:cut]
    text = re.sub(r"<impl .*?>::(?=\w+(::<|\())", "", text, count=1)
    return re.match(r"[\w:]*", cov["no_generics"](text).replace("::::", "::"))[0].rstrip(":"), ""


def text_at(f, l0, c0, l1, c1):
    src = cov["lines_of"](f)[l0 - 1:l1]
    src[-1] = src[-1][:c1 - 1]
    return "\n".join(src)[c0 - 1:]


def read_mir(mir, crate, _):
    if crate.split("::")[0] in VERIFIED:
        return
    theirs = "|".join(VERIFIED)
    for body in re.split(r"^(?=fn |const |static )", mir.read_text(), flags=re.M)[1:]:
        head = body.split("\n", 1)[0]
        name = re.sub(r"<impl at ([^:]+):(\d+):(\d+): (\d+):(\d+)>", cov["resolve"], re.sub(r"^(fn|const|static( mut)?) ", "", head))
        name = re.split(r"(?:::)?(?:\{|promoted\[)", re.match(r"(?:[^\s(:]|::)*", name)[0])[0]
        name = f"{crate}::" + re.sub(r"@.*?@\d+@\d+@", "", name)
        if "!" in name or match("server", name):
            continue
        types = dict(re.findall(r"let (?:mut )?(_\d+): (.*?);", body) + re.findall(r"(_\d+): (.*?)(?=, _\d+: |\) -> )", head))
        named = set(re.findall(r"debug \w+ => (_\d+);", body))
        flags = {v for v, t in types.items() if t == "bool" and v not in named and
                 not re.search(rf"^\s+{v} = (?!const (true|false);)", body, re.M)}
        last, cleanup = None, False
        for l in body.split("\n"):
            if m := re.match(r"    bb\d+( \(cleanup\))?: \{", l):
                cleanup = bool(m[1])
            code, _, tail = l.partition(" // ")
            if m := re.search(r"at (code/[^:\s]+):(\d+):(\d+): (\d+):(\d+)", tail):
                last = (m[1], *map(int, m.groups()[1:]))
            if head.startswith("static") and "debug" not in l and last:
                if match("shims", last[0]):
                    note(last[0], last[1], "static", name)
                break
            if cleanup or not last or not l.startswith("        ") or not match("shims", last[0]):
                continue
            code, kinds = code.strip(), []
            run[last[0]][last[1]] = tail2(name)
            if m := re.match(r"switchInt\((?:move|copy) (.*?)\)", code):
                if m[1] not in flags and text_at(*last) not in ("}", ";") and not text_at(*last).endswith("?"):
                    kinds.append("branch")
            elif m := re.match(r"(?:.*? = )?(.*)\) -> (\[return|unwind|bb)", code):
                f, ty = callee(m[1])
                if code.startswith(("drop(", "assert(")) or ty.lstrip("&mut ").startswith("{closure@code/"):
                    pass
                elif re.match(r"(move|copy) ", m[1]):
                    kinds.append("call of a value")
                elif f.split("::")[0] in OUTSIDE:
                    kinds += [f] * (not match("plain", f))
                    note(last[0], last[1], cov["last"](ty) + "/" + tail2(f), tail2(name), calls)
                elif "dyn " in ty or re.fullmatch(r"(impl .*|&?(mut )?[A-Z]\w*)", ty) and ty not in LOCAL:
                    kinds.append(f)
                elif f.split("::")[-1] in FOREIGN:
                    kinds.append("foreign")
                else:
                    note(last[0], last[1], tail2(cov["last"](ty) + "/" + tail2(f) if ty else f), tail2(name), calls)
            if code.startswith("asm!"):
                kinds.append("asm")
            if (m := re.match(r"(?:let mut )?(_\d+)(:| =) ", code)) and m[1] in named and re.search(rf"let mut {m[1]}:|debug \w+ => {m[1]};.*\n(.|\n)*\n +{m[1]} = (.|\n)*\n +{m[1]} = ", body) and m[1] != "_0":
                kinds.append("variable")
            if re.search(r"= (Eq|Ne|Lt|Le|Gt|Ge|Cmp)\(", code) and not re.search(r"assert\((move|copy) " + code.split()[0] + r"\b", body):
                kinds.append("compare")
            if re.match(r"\(+\*_\d+\).* = ", code):
                kinds.append("write")
            if "/*tls*/" in code or re.search(r"const \{alloc\d+: (&|\*)", code) and re.search(r"\(static: ", body):
                kinds.append("static")
            if (re.search(rf": (?:[\w:&<' ]*[<& ])?(?:{theirs})[^()]*\)+\.\d+: ", code) or
                    any(re.match(rf"(&|'\w+ |mut |\*const |\*mut |std::boxed::Box<)*(?:{theirs})", types.get(v, "")) for v in re.findall(r"\(\*?(_\d+)\)?(?: as \w+\))?\.\d+: ", code))):
                kinds.append("peek")
            for k in kinds:
                note(last[0], last[1], k, tail2(name))


def fields(file):
    code = cov["only_code"](ROOT / file)
    lines = cov["scan"](file)[0]
    for m in re.finditer(r"\b(?:struct|union)\s+\$?(\w+)[^;{(]*([{(;])", code):
        at = code.count("\n", 0, m.start()) + 1
        if at not in lines or m[2] == ";" or match("server", f"{file}:{m[1]}"):
            continue
        end = code.index("\n}", m.end()) if m[2] == "{" and code[m.end()] == "\n" else m.end()
        for n in range(at, code.count("\n", 0, end) + 2):
            l = norm(cov["lines_of"](file)[n - 1])
            if n == at and end == m.end() or n > at and re.match(r"(pub(\(\w+\))? )?\w+: ", l):
                found[file, "struct " + m[1], l].add("field")


def main():
    global OUTSIDE, LOCAL, FOREIGN
    meta = json.loads(subprocess.run(["cargo", "metadata", "-q", "--format-version", "1", "--all-features"], cwd=ROOT, capture_output=True, text=True, check=True).stdout)
    OUTSIDE = {"std", "core", "alloc"} | {t["name"].replace("-", "_") for p in meta["packages"] if p["id"] not in meta["workspace_members"] for t in p["targets"]}
    LOCAL = set(re.findall(r"\b(?:struct|enum|type) (\w+)", "".join(p.read_text() for p in ROOT.glob("code/*/src/**/*.rs")))) - {"Key", "State"}
    files = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "code"], cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    files = [f for f in files if (ROOT / f).exists() and match("shims", f)]
    FOREIGN = {n for f in files for b in re.findall(r'extern "C" \{(.*?)\}', (ROOT / f).read_text(), re.S) for n in re.findall(r"fn (\w+)", b)}
    cov["read_mir"] = read_mir
    cov["mir_items"](cov["read_lists"]()["build"])
    for f in files:
        if f.endswith(".rs"):
            fields(f)
            # MIR places what a macro wraps inside the macro, and shows no branch for loop.
            code = cov["only_code"](ROOT / f).split("\n")
            for _, a, b in cov["scan"](f)[1]:
                for n in range(a, b + 1) if run[f].keys() & range(a, b + 1) else ():
                    if re.search(r"\b(if|match|while|loop|for .* in)\b|[\w)\]] (&&|\|\|) ", code[n - 1]):
                        note(f, n, "branch", run[f][min(run[f].keys() & range(a, b + 1))])
    pkg = lambda p: subprocess.run([ROOT / "tools/pkg", p], capture_output=True, text=True, check=True).stdout.strip()
    ts = subprocess.run([pkg("nodejs") + "/bin/node", HERE / "decisions.cjs", pkg("typescript_5") + "/lib/node_modules/typescript", "code/wasm/js"], cwd=ROOT, capture_output=True, text=True, check=True)
    for f, fn, line, kind in json.loads(ts.stdout):
        if f not in files:
            errors.append(f"{f}: compiled, but not among the shims")
        elif not match("plain", kind):
            key = f, fn, norm(cov["lines_of"](f)[line - 1])
            (calls if kind[:3] == "to " else found)[key].add(kind.removeprefix("to "))
            owner[key].add(fn)
    # A call of an untranslated function that meets the world or kept state is listed too.
    acts = {o for j in found for o in owner[j] if allow.get(j, ("",))[0] in NOTED | {"io", "clock"}}
    while more := {o for k, fs in calls.items() if fs & acts for o in owner[k]} - acts:
        acts |= more
    for k, fs in calls.items():
        if fs & acts:
            found[k].add("calls " + ",".join(sorted(fs & acts)))
    missing = [k for k in found if k not in allow]
    if sys.argv[1:] == ["list"]:
        for f in dict.fromkeys(k[0] for k in missing):
            print(f"[{f}]")
            order = {norm(l): -n for n, l in enumerate(reversed(cov["lines_of"](f)))}
            for k in sorted((k for k in missing if k[0] == f), key=lambda k: order[k[2]]):
                print(f"? {','.join(sorted(found[k]))} | {k[1]} | {k[2]}")
        return
    if sys.argv[1:] == ["prune"]:
        keep = {at for k, (_, _, at) in allow.items() if k in found}
        for path in (HERE / "decisions").glob("*.allow"):
            lines = enumerate(path.read_text().split("\n"), 1)
            path.write_text("\n".join(l for n, l in lines if l.count(" | ") < 2 or f"{path.name}:{n}" in keep))
        return
    errors.extend(f"not classed ({', '.join(sorted(found[k]))}): {' | '.join(k)}" for k in missing)
    errors.extend(f"{at}: matches nothing" for k, (_, _, at) in allow.items() if k not in found)
    errors.extend(f"{at}: {p} matches nothing" for p, at in scope["shims"] + scope["server"] if at + p not in used)
    for e in errors:
        print("decisions: " + e)
    if errors:
        sys.exit(f"decisions: refused: {len(errors)} items; see tools/coverage/README.md")
    print(f"decisions: OK, {len(found)} lines, " + ", ".join(f"{sum(v[0] == c for v in allow.values())} {c}" for c in ("host", "outside")))


main()
