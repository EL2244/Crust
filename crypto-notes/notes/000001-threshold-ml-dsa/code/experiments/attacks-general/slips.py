#!/usr/bin/env python3
"""slips.py [CRATE...] [--jobs J] [--builds B] [--list] [--write] [--keep FOLDER]  tries one-line slips in the source of crates against their tests.

Each line of slips/crates.txt names a folder, as a path from code/, and then the packages whose tests count beside its own. CRATE picks lines.
The script reads the folder src, apart from tests, hooks for tests, programs, macros and constant functions, and makes three kinds of slip.
    last      a flag that a loop carries keeps only the verdict of the last pass: "x &= v", "x |= v", "x = x && v" and "if c { x = false }"
              become assignments, a test that the flag still stands is dropped, or each pass of the innermost loop puts the flag back
    cancel    "x |= v" in a loop becomes "x ^= v"
    guard     a refusal loses one cause that names a length, a count, a repeat or an order. The cause is still computed, and taken as false.
              The refusal is an "if" that returns an error, None, false or an empty list or lowers a flag, or a call of check or require.
It finds them by patterns of text, so it misses flags and refusals of other shapes, and takes some values that are no verdicts.
It builds all slips into one copy, behind a switch (plays/slips.rs). It runs each test on one fixed seed, under the default features and
the sets of features that check.sh names, and notes the tests in which a slip may change a value. It then runs these tests under each
slip until one fails twice and passes again without it. A slip passes if none does. Many that pass are harmless, since another line
makes the same test. The output marks each one: some test reaches it where it may change a value, tests reach it, or none does.
Under a slip, a test also fails if it takes 60 seconds more than ten times its time, or more than TEST_GIB of memory (24 unless set).
Slips that do not compile, or that no build holds, are counted as not tried. Tests that fail twice on the copy with no slip, such as
those that pin the text of a file, are named and left out, which can depend on the lines that a call picks. Tests in comments, ignored
tests, demos and benchmarks are not run, and neither are the release profile, other processors, the sets none and lean, or the proofs.
Campaigns of hostile messages stop by the clock, so what they catch can vary.
The script compares its result with slips/NAME.out, which --write stores, and exits with 1 if they differ. --list prints the slips and
runs nothing. --jobs is the number of tests and --builds the number of builds that run at once. --keep names a folder that keeps
the builds, and the results for a call on the same crates and source. It must lie outside the note and be new, empty or kept by an earlier call, since
other files under its folders code, specs and commonware are deleted, and else the exit code is 2. TEST_SECONDS bounds a test with no slip (1800). It runs on Linux."""
import argparse
import atexit
import concurrent.futures
import difflib
import hashlib
import json
import os
import random
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from pathlib import Path

given = argparse.ArgumentParser()
given.add_argument("crates", nargs="*")
given.add_argument("--jobs", type=int, default=4)
given.add_argument("--builds", type=int, default=1)
given.add_argument("--list", action="store_true")
given.add_argument("--write", action="store_true")
given.add_argument("--keep")
args = given.parse_args()
home = Path(__file__).resolve().parent
note = home.parents[2]
LIMIT, MEMORY = int(os.environ.get("TEST_SECONDS", "1800")), int(os.environ.get("TEST_GIB", "24"))

INERT = re.compile(r"""//[^\n]*|/\*.*?\*/|b?r(#*)".*?"\1|b?"(?:\\.|[^"\\])*"|b?'(?:\\u\{\w+\}|\\x\w\w|\\.|[^'\\])'""", re.S)
FLAG = r"\*?[a-z_][a-z0-9_]*(?:\.[a-z_0-9]+)*"
HOOK = re.compile(r"#\[cfg\((test|lean|all\(test\b.*|(any\(test, )?feature = \"(lab|testing|cheat|lies|mocks|trapdoor|vectors|trial|insecure-engine)\"\)?)\)\]")
WORDS = re.compile(r"\.len\(\)|(?<![a-z])(count|contains|seen|twice|repeat|distinct|is_new|apart|last|rising|sorted|order|previous|before)|[-+] 1\]")
REFUSAL = re.compile(r"\{\s*((return )?(Err\(|None\b|false\b)|return (self\.fail\(|Vec::new\(\))|" + FLAG + r" = (false\b|Err\())")


def masked(text):
    """The text with comments, strings and characters blanked, at the same places."""
    return INERT.sub(lambda m: re.sub(r"[^\n]", " ", m.group()), text)


def close(code, at):
    """The place of the bracket that closes the one at this place."""
    depth = 0
    for i in range(at, len(code)):
        depth += (code[i] in "([{") - (code[i] in ")]}")
        if depth == 0:
            return i
    raise ValueError("open bracket")


def until(code, at, stop):
    """The first place from here, outside brackets, that holds a character of stop."""
    while code[at] not in stop:
        at = close(code, at) + 1 if code[at] in "([{" else at + 1
    return at


def parts(code, a, b, sign):
    """The spans of code[a:b] between the signs that stand outside brackets."""
    out, i = [], a
    while i < b:
        if code.startswith(sign, i):
            out.append((a, i))
            a = i = i + len(sign)
        else:
            i = close(code, i) + 1 if code[i] in "([{" else i + 1
    return [(x + len(code[x:y]) - len(code[x:y].lstrip()), x + len(code[x:y].rstrip())) for x, y in out + [(a, b)]]


def block(code, at):
    """The place of the brace that opens the block of a loop or a test whose condition begins here."""
    b = until(code, at, "{")
    if not re.search(r"\b(if|match)\b", "".join(code[p:q].split("(")[0] + " " for p, q in parts(code, at, b, " "))):
        return b
    e = close(code, b) + 1
    while code[e:].lstrip().startswith("else"):
        e = close(code, until(code, e, "{")) + 1
    return block(code, e)


def put_back(code, at, first):
    """The flags that the loop with this brace sets to the other constant in a match arm, a branch with else or a longer block."""
    body, out = list(code[at:close(code, at)]), {}
    for m in re.finditer(r"(?<=[;{}])\s*('\w+: )?(for |while |loop )", code[at:at + len(body)]):
        b = block(code, at + m.end())
        body[b - at:close(code, b) - at] = " " * (close(code, b) - b)
    body = "".join(body)
    for m in re.finditer(r"(?<![\w.*])(\w+) = (true|false)\s*[,;}]", body):
        x, whole = m.group(1), re.match(r"\s*;?\s*\}(?!\s*else\b)", body[m.end(2):])
        head = re.search(r"[;{}]\s*if (?!let )[^;{}]*\{\s*$", body[:m.start()])
        if first(x) == {"true": "false", "false": "true"}[m.group(2)] and not (whole and head) and "let mut " + x not in body:
            out[x] = first(x)
    return out


def sites(text):
    """Each place for a slip: function, flag or cause, kinds, and a map from its number to edits (from, to, new text)."""
    code, found = masked(text), []
    blocks, start = [], 0  # the open blocks, each with its kind, its name and the flags that it declares
    i = 0
    while i < len(code):
        if code[i] in ";}":
            if code[i] == "}" and blocks:
                blocks.pop()
            start = i = i + 1
            continue
        if code[i] == "[":
            i = close(code, i) + 1
            continue
        head = code[start:i].strip()
        if code[i] == "{":
            if HOOK.search(text[start:i].split("fn ")[0]) or re.search(r"\bconst (unsafe )?fn\b|macro_rules!|^(pub )?const \w+:", head):
                start = i = close(code, i) + 1
                continue
            name = re.search(r"\bfn (\w+)", head)
            loop = re.match(r"(#\[[^\]]*\]\s*)*('\w+: )?(for|while|loop)\b", head)
            if loop and any(b[0] == "fn" for b in blocks):
                within = blocks[max(k for k, b in enumerate(blocks) if b[0] == "fn"):]
                for x, v in put_back(code, i, lambda x: next((b[2][x] for b in reversed(within) if x in b[2]), None)).items():
                    found.append((within[0][1], "each pass begins with %s = %s" % (x, v), ("last",), lambda n, i=i, x=x, v=v: [
                        (i + 1, i + 1, " %s = slips::restart(%d, %s, %s);" % (x, n, x, v))]))
            blocks.append(["fn" if name else "loop" if loop else "", name and name.group(1), {}])
            start = i = i + 1
            continue
        if head or code[i].isspace():
            i += 1
            continue
        # A statement begins here.
        within = [b for b in blocks[max([0] + [k for k, b in enumerate(blocks) if b[0] == "fn"]):]]
        fn = within[0][1] if within and within[0][0] == "fn" else None

        def carried(x):
            """Whether a loop lies between the declaration of x and this place."""
            for b in reversed(within):
                if x in b[2]:
                    return False
                if b[0] == "loop":
                    return True
            return False

        def first(x):
            return next((b[2][x] for b in reversed(within) if x in b[2]), None)

        def add(what, kinds, edits):
            found.append((fn, " ".join(what.split()), kinds, edits))

        rest = code[i:i + 400]
        if (m := re.match(r"let mut (\w+)(: [^=;]+)? = ([^;]*);", rest)) and blocks:
            blocks[-1][2][m.group(1)] = m.group(3)
        elif (m := re.match(r"let \(?([^=;]*)=", rest)) and blocks:
            blocks[-1][2].update((x, "") for x in re.findall(r"mut (\w+)", m.group(1)))
            if pair := re.match(r"let \(([^=;()]*)\) =\s*\(", rest):
                names, values = pair.group(1).split(","), parts(code, i + pair.end(), close(code, i + pair.end() - 1), ",")
                blocks[-1][2].update((x.split()[-1], code[a:b]) for x, (a, b) in zip(names, values) if "mut " in x)
        elif not fn:
            pass
        elif (m := re.match("(" + FLAG + r") ([&|])= ", rest)) and carried(m.group(1)):
            x, a = m.group(1), i + m.end()
            b = until(code, a, ";}")
            both = m.group(2) == "|" and "<<" not in code[a:b]
            call = "and" if m.group(2) == "&" else "or"
            add(text[i:b], ("last", "cancel") if both else ("last",), lambda n, i=i, a=a, b=b, e=b + (code[b] == ";"), x=x, call=call: [
                (i, a, "{ let slip_value = "), (b, e, "; %s = slips::%s(%d, %s, slip_value); }" % (x, call, n, x))])
        elif (m := re.match("(" + FLAG + r") = \1 (&&|\|\|) ", rest)) and carried(m.group(1)):
            x, a, up = m.group(1), i + m.end(), m.group(2) == "&&"
            b = until(code, a, ";}")
            if len(parts(code, a, b, "||")) == 1 or not up:
                add(text[i:b], ("last",), lambda n, i=i, a=a, b=b, x=x, up=up: [
                    (i, a, "%s = if slips::stands(%d, %s%s) { " % (x, n, "" if up else "!", x)), (b, b, " } else { %s }" % str(not up).lower())])
        elif (m := re.match("(" + FLAG + r") = ([^;]*) (&&|\|\|) \1;", rest)) and carried(m.group(1)) and "||" not in m.group(2):
            x, a, b, call = m.group(1), i + m.start(2), i + m.end(2), "and" if m.group(3) == "&&" else "or"
            add(text[i:i + m.end() - 1], ("last",), lambda n, i=i, a=a, b=b, e=i + m.end(), x=x, call=call: [
                (i, a, "{ let slip_value = "), (b, e, "; %s = slips::%s(%d, %s, slip_value); }" % (x, call, n, x))])
        elif (m := re.match(r"(\w+) = [\w.:]+\((?=\1, )", rest)) and carried(m.group(1)) and first(m.group(1)) in ("None", "true", "false"):
            x, a = m.group(1), i + m.end()
            add(text[i:until(code, i, ";}")], ("last",), lambda n, a=a, x=x, v=first(x): [(a, a + len(x), "slips::restart(%d, %s, %s)" % (n, x, v))])
        elif m := re.match(r"(check|require)\(", rest):
            both = [x for x in parts(code, i + m.end(), close(code, i + m.end() - 1), ",") if x[0] < x[1]]
            holds = [x for x in both if not re.fullmatch(r"\w+::\w+", code[x[0]:x[1]])]
            if len(both) == 2 and len(holds) == 1 and len(parts(code, *holds[0], "||")) == 1:
                for s, t in parts(code, *holds[0], "&&"):
                    if WORDS.search(code[s:t]):
                        add("!(%s)" % text[s:t], ("guard",), lambda n, s=s, t=t: [(s, s, "!slips::refuses(%d, !(" % n), (t, t, "))")])
        elif m := re.match(r"(if|else if|while) (?!let )", rest):
            a = i + m.end()
            b = block(code, a)
            e = close(code, b)
            body, alone = code[b + 1:e].strip(), not re.match(r"\s*else\b", code[e + 1:]) and m.group(1) == "if"
            one = re.fullmatch("(" + FLAG + r") = ([^;]*);?", body)
            mentions = lambda x: re.search(r"(?<![\w.])" + re.escape(x) + r"\b", code[a:b])
            if " let " in code[a:b]:
                pass
            elif one and alone and one.group(2) in ("true", "false") and carried(one.group(1)) and not mentions(one.group(1)):
                add(text[i:e + 1], ("last",), lambda n, i=i, a=a, b=b, e=e, x=one.group(1), v=one.group(2), lines=code.count("\n", b, e): [
                    (i, a, "{ let slip_test = "), (b, e + 1, "; %s = slips::set(%d, %s, slip_test, %s); }" % (x, n, x, v) + "\n" * lines)])
            elif one and alone and first(one.group(1)) in ("Ok(())", "None") and carried(one.group(1)) and not mentions(one.group(1)):
                x, v = one.group(1), first(one.group(1))
                add(text[i:e + 1], ("last",), lambda n, e=e, x=x, v=v: [
                    (e + 1, e + 1, " else if slips::resets(%d, %s.%s()) { %s = %s; }" % (n, x, "is_err" if v == "Ok(())" else "is_some", x, v))])
            else:
                for p, q in parts(code, a, b, "&&") if len(parts(code, a, b, "||")) == 1 else []:
                    g = re.fullmatch("!?(" + FLAG + r")(\.is_ok\(\)|\.is_none\(\))?", code[p:q])
                    x = g and g.group(1)
                    level = "".join(code[s:t] + ";" for s, t in parts(code, b + 1, e, ";"))
                    again = x and re.search(r"(^|[;}])\s*" + re.escape(x) + r" = (?!true;|false;|Some\(|Err\(|None;|" + re.escape(x) + r" )", flat(level))
                    if again and (carried(x) or m.group(1) == "while"):
                        add(text[i:b].strip() + " { .. " + x + " = .. }", ("last",), lambda n, p=p, q=q: [(p, p, "slips::stands(%d, " % n), (q, q, ")")])
            if m.group(1) != "while" and " let " not in code[a:b] and REFUSAL.match(code[b:b + 80]):
                for p, q in parts(code, a, b, "||"):
                    whole = code.startswith("!(", p) and close(code, p + 1) == q - 1
                    joined = max((parts(code, p + 2, q - 1, sign) for sign in ("&&", " & ")), key=len) if whole else []
                    for s, t in joined if len(joined) > 1 and len(parts(code, p + 2, q - 1, "||")) == 1 else []:
                        if WORDS.search(code[s:t]):
                            add("!(%s)" % text[s:t], ("guard",), lambda n, s=s, t=t: [(s, s, "!slips::refuses(%d, !(" % n), (t, t, "))")])
                    if len(joined) < 2 and WORDS.search(code[p:q]):
                        add(text[p:q], ("guard",), lambda n, p=p, q=q: [(p, p, "slips::refuses(%d, " % n), (q, q, ")")])
        loop = re.match(r"('\w+: )?(for|while) ", rest)
        i = block(code, i + loop.end()) if loop and fn else i + 1
    return found


def flat(code):
    """The code with the insides of its blocks taken out."""
    out, depth = "", 0
    for c in code:
        depth -= c == "}"
        out += c if depth == 0 else ""
        depth += c == "{"
    return out


def sources(crate):
    """The files of CRATE/src that are not modules of tests or of hooks for tests."""
    files = sorted((note / crate / "src").rglob("*.rs"))
    hooks, kept = set(), set()
    for f in files:
        below = f.parent if f.name in ("lib.rs", "mod.rs", "main.rs") else f.with_suffix("")
        for m in re.finditer(r"((?:#\[[^\n]*\]\s*)*)(?:pub(?:\(\w+\))? )?mod (\w+);", f.read_text()):
            (hooks if HOOK.search(m.group(1)) else kept).update((below / (m.group(2) + ".rs"), below / m.group(2)))
    return [f for f in files if not (hooks - kept) & {f, *f.parents} and "bin" not in f.relative_to(note / crate / "src").parts]


beside = {x[0]: x[1:] for x in map(str.split, (home / "slips/crates.txt").read_text().splitlines())}
beside = {(note / "code" / c).resolve().relative_to(note): beside[c] for c in args.crates or beside}
crates = list(beside)
table, edits = {}, {}  # number of a slip -> (crate, file, function, text, kind); file -> [(number, edits)]
number = 2
for crate in crates:
    for f in sources(crate):
        for fn, what, kinds, change in sites(f.read_text()):
            table.update((number + k, (crate, f.relative_to(note / crate), fn, what, kind)) for k, kind in enumerate(kinds))
            edits.setdefault(f.relative_to(note), []).append((number, change(number)))
            number += 2
if args.list:
    for n, row in table.items():
        print(n, *row, sep="\t")
    sys.exit(0)

if args.keep:
    work = Path(args.keep).resolve()
    if work.is_relative_to(note) or note.is_relative_to(work):
        print(work, "lies inside the note or holds it", file=sys.stderr)
        sys.exit(2)
    work.mkdir(parents=True, exist_ok=True)
    if any(work.iterdir()) and not (work / ".slips").exists():
        print(work, "holds files that this script did not write", file=sys.stderr)
        sys.exit(2)
    (work / ".slips").touch()
else:
    # Cargo obeys .cargo/config.toml in each folder above a build, so the work lies where no other user can write.
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
    cache.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="slips-", dir=cache))
    atexit.register(shutil.rmtree, work, ignore_errors=True)
say = lambda *words: print(time.strftime("%X"), *words, file=sys.stderr, flush=True)


def put(path, text):
    """Writes a file unless it holds this text, so that cargo builds again only what has changed."""
    if not path.is_file() or path.read_bytes() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text)


def lay(dropped):
    """Writes the changed files with all slips but the dropped ones, and gives the bytes that each slip takes in its file."""
    spans = {}
    for f, slips in edits.items():
        text, out, at, size = (note / f).read_text(), [], 0, 0
        for a, b, new, n in sorted((*e, n) for n, made in slips if n not in dropped for e in made):
            size += len(text[at:a].encode())
            spans.setdefault((work / f, n), [size, 0])[1] = size + len(new)
            out += [text[at:a], new]
            size, at = size + len(new), b
        put(work / f, "".join(out + [text[at:]]).encode())
    return spans


spaces, source = sorted({"code", *(crate.parts[0] for crate in crates)}), hashlib.sha256(repr((table, beside, LIMIT, MEMORY)).encode())
for part in spaces + ["specs"]:
    for folder, below, names in os.walk(note / part):
        below[:] = sorted(b for b in below if b not in ("target", ".git", "__pycache__") and Path(folder, b) != home / "slips")
        for f in (Path(folder, name).relative_to(note) for name in sorted(names)):
            text = (note / f).read_bytes()
            source.update(hashlib.sha256(text).digest() + bytes(f))
            if f.name == "Cargo.toml" and b"[package]" in text:
                text += b'\n[dependencies.slips]\npath = "%s"\n' % str(work / "slips").encode()
            if str(f) == "commonware/Cargo.toml":  # a crate of another note stays in its place
                text = text.replace(b'"../../000002-', b'"%s/000002-' % bytes(note.parent))
                for x in sorted(x for at in ("small/Cargo.toml", "small/asm/*.inc", "small/asm/*x86_64.S", "small/rust/src/*", "parts/*") for x in note.parent.glob("000002-*/code/" + at)):
                    source.update(hashlib.sha256(x.read_bytes()).digest())
            if f not in edits:
                put(work / f, text)
                shutil.copymode(note / f, work / f)
    for f in sorted((work / part).rglob("*"), reverse=True):
        if not (note / f.relative_to(work)).exists():
            f.rmdir() if f.is_dir() else f.unlink()
if not (work / "source").is_file() or (work / "source").read_text() != source.hexdigest():
    for name in ("dropped", "record", "caught"):
        (work / name).unlink(missing_ok=True)
    (work / "source").write_text(source.hexdigest())
put(work / "slips/Cargo.toml", b'[package]\nname = "slips"\nversion = "0.0.0"\nedition = "2024"\n\n[workspace]\n')
# The compiler names each use of a deprecated function, which shows the slips that a build holds.
put(work / "slips/src/lib.rs", (home / "plays/slips.rs").read_bytes().replace(b"pub fn", b"#[deprecated]\npub fn"))

# The packages whose tests count, each under its sets of features.
folders, sets = {}, {}
for space in spaces:
    meta = json.loads(subprocess.run(["cargo", "metadata", "--offline", "--format-version", "1"], cwd=work / space, capture_output=True, check=True).stdout)
    named = (meta.get("metadata") or {}).get("check", {})
    for p in meta["packages"]:
        if p["id"] in meta["workspace_members"]:
            folders[p["name"]] = (space, Path(p["manifest_path"]).parent)
            more = set(p["features"]) - {"default", *p["features"].get("default", [])}
            sets[p["name"]] = ["", *(s for s in named.get(p["name"], {}).get("feature-sets", "all" if more else "").split() if s != "none" and not s.startswith("lean:"))]
users = {crate: [p for p in folders if folders[p][1] == work / crate] + beside[crate] for crate in crates}
forms = sorted({(p, s) for crate in crates for p in users[crate] for s in sets[p]}, key=lambda form: (folders[form[0]], form[1]))


def cargo(lane, form, *command):
    """The messages of a build, in one of the lanes, each with a folder of its own."""
    name, chosen = form
    features = {"": [], "all": ["--all-features"]}.get(chosen) if chosen in ("", "all") else \
        ["--no-default-features"] * chosen.startswith("only:") + ["--features", chosen.removeprefix("only:")]
    target = str(work / ("target-%s-%d" % (folders[name][0], lane)))
    env = dict(os.environ, CARGO_TARGET_DIR=target, CARGO_BUILD_BUILD_DIR=target, CARGO_INCREMENTAL="0")
    run = subprocess.run(["cargo", *command, "--offline", "--message-format=json", "-p", name, *features], cwd=work / folders[name][0], env=env, capture_output=True, text=True)
    return run.returncode, [json.loads(x) for x in run.stdout.splitlines() if x.startswith("{")], run.stderr[-2000:]


def each_form(*command):
    lanes = [forms[len(forms) * k // args.builds:len(forms) * (k + 1) // args.builds] for k in range(args.builds)]
    with concurrent.futures.ThreadPoolExecutor(args.builds) as pool:
        done = pool.map(lambda k: [(form, *cargo(k, form, *command)) for form in lanes[k]], range(args.builds))
        return [x for lane in done for x in lane]


def places(message, space):
    """The files and offsets that a message of the compiler names."""
    for s in message["spans"]:
        while s.get("expansion"):
            s = s["expansion"]["span"]
        yield Path(os.path.normpath(work / space / s["file_name"])), s["byte_start"]


# A slip that does not compile, as in a type with no such operation, is left out.
dropped = set(json.loads((work / "dropped").read_text()) if (work / "dropped").is_file() else [])
while True:
    spans, wrong, other = lay(dropped), set(), []
    for form, code, messages, end in each_form("check", "--tests", "--keep-going"):
        errors = [m["message"] for m in messages if m["reason"] == "compiler-message" and m["message"]["level"] == "error" and m["message"]["spans"]]
        at = [x for e in errors for x in places(e, folders[form[0]][0])]
        hit = {n for (f, n), (a, b) in spans.items() for g, c in at if f == g and a <= c <= b}
        wrong |= hit
        other += [(form, [e["rendered"] for e in errors] or end)] * bool(code and not hit)
    say("slips that do not compile:", len(wrong))
    if not wrong:
        break
    dropped |= wrong
    (work / "dropped").write_text(json.dumps(sorted(dropped)))
if other:
    sys.exit("the copy does not build: %s" % other[0:2])
built, programs = {}, []
for form, code, messages, end in each_form("test", "--no-run"):
    if code:
        sys.exit("the tests of %s do not build: %s" % (form, end))
    for m in messages:
        if m["reason"] == "compiler-message" and (m["message"]["code"] or {}).get("code") == "deprecated":
            for f, c in places(m["message"], folders[form[0]][0]):
                for n in re.findall(rb"slips::\w+\((\d+),", f.read_bytes()[max(c - 7, 0):c + 24]):
                    built.setdefault(int(n), set()).add(form[0])
        if m["reason"] == "compiler-artifact" and m["profile"]["test"] and m["executable"] and m["target"]["kind"] in (["lib"], ["test"], ["bin"]):
            if m["executable"] not in [x[1] for x in programs]:
                programs.append((form, m["executable"], m["target"]["name"]))
say("built", len(built), "places,", len(programs), "programs")


def listed(program, *more):
    out = subprocess.run([program, "--list", *more], capture_output=True, text=True).stdout
    return [x[:-6] for x in out.splitlines() if x.endswith(": test")]


def crowded():
    """Whether the programs in this control group hold two thirds of its memory."""
    group = Path("/sys/fs/cgroup")
    most = (group / "memory.max").read_text().strip() if (group / "memory.max").is_file() else "max"
    return most != "max" and 3 * int(re.search(r"^anon (\d+)", (group / "memory.stat").read_text(), re.M).group(1)) > 2 * int(most)


def run(test, slip, limit, log=None):
    """Whether the test passes under this slip, and its seconds."""
    form, program, _, name = test
    folder = folders[form[0]][1]
    env = dict(os.environ, SLIP=str(slip), CARGO_MANIFEST_DIR=str(folder), CARGO_PKG_NAME=form[0], HARNESS_SEED="slips", **({"SLIP_LOG": log} if log else {}))
    while crowded():
        time.sleep(1)
    start = time.time()
    # A session of its own, so that the time limit ends all that the test started, and a bound on memory for slips that let a length pass.
    with subprocess.Popen(["prlimit", "--data=%d" % (MEMORY << 30), program, "--exact", name], cwd=folder, env=env,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, start_new_session=True) as p:
        try:
            return p.wait(timeout=limit) == 0, time.time() - start
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL)
            return False, time.time() - start


def kept(name, key, make):
    """A result that an earlier call with --keep stored under this key, or a new one."""
    with lock:
        if name not in stores:
            lines = (work / name).read_text().splitlines() if (work / name).is_file() else []
            stores[name] = dict(json.loads(x) for x in lines)
    if key not in stores[name]:
        value = make()
        with lock, open(work / name, "a") as out:
            stores[name][key] = value
            out.write(json.dumps([key, value]) + "\n")
    return stores[name][key]


def record(test):
    def make():
        with tempfile.NamedTemporaryFile(dir=work) as log:
            passes, seconds = run(test, 0, LIMIT, log.name)
            if not passes:
                passes, seconds = run(test, 0, LIMIT, log.name)
            seen = log.read()
        entries = {(seen[i] | seen[i + 1] << 8, seen[i + 2]) for i in range(0, len(seen) - 2, 3)}
        return passes, seconds, sorted({n for n, _ in entries}), sorted(n for n, level in entries if level == 2)
    return kept("record", "%s %s" % (Path(test[1]).name, test[3]), make)


def catcher(n):
    """The first test that fails twice under the slip and then passes without it, or None."""
    def make():
        for seconds, test in sorted(differs.get(n, [])):
            if not any(run(test, n, 60 + 10 * seconds)[0] for _ in range(2)) and run(test, 0, 60 + 10 * seconds)[0]:
                return "%s %s %s" % (test[0][0], test[2], test[3])
    return kept("caught", str(n), make)


lock, stores = threading.Lock(), {}
tests = [(*p, name) for p in programs for name in sorted(set(listed(p[1])) - set(listed(p[1], "--ignored")))]
# Tests of one crate do not all run at once, since some are large.
random.Random(0).shuffle(tests)
say(len(tests), "tests")
ran, differs, failing = set(), {}, set()
with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
    for test, (passes, seconds, reached, other) in zip(tests, pool.map(record, tests)):
        if not passes:
            failing.add((*test[0], test[2], test[3]))
            continue
        counts = lambda n: n in table and test[0][0] in users[table[n][0]]
        ran |= set(filter(counts, reached))
        for n in filter(counts, other):
            differs.setdefault(n, []).append((seconds, test))
    say("recorded")
    live = [n for n in table if built.get(n & ~1, set()) & set(users[table[n][0]])]
    catchers, worst = pool.map(catcher, live), 0
    for crate in crates:
        mine = [n for n in live if table[n][0] == crate]
        passing = [n for n in mine if not next(catchers)]
        lines = ["tests of " + ", ".join(users[crate])]
        lines += ["left out: %s [%s] %s %s" % x for x in sorted(failing) if x[0] in users[crate]]
        lines += ["not tried: %d slips" % (sum(row[0] == crate for row in table.values()) - len(mine))]
        lines += ["%s: %d slips, %d pass" % (kind, sum(table[n][4] == kind for n in mine), sum(table[n][4] == kind for n in passing))
                  for kind in ("last", "cancel", "guard")]
        for n in passing:
            how = "may change a value" if n in differs else "changes no value" if n in ran else "never runs"
            lines.append("\t".join([table[n][4], str(table[n][1]), table[n][2], table[n][3], how]))
        stored = home / "slips" / ("-".join(crate.parts[crate.parts[0] == "code":]) + ".out")
        if args.write:
            put(stored, "\n".join(lines + [""]).encode())
        old = stored.read_text().splitlines() if stored.is_file() else []
        print("%-28s %s" % (crate, "pass" if old == lines else "FAIL"), *difflib.unified_diff(old, lines, "expected", "printed", lineterm="", n=0), sep="\n    ", flush=True)
        worst |= old != lines
sys.exit(worst)
