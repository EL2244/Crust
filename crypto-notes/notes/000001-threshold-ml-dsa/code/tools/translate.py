#!/usr/bin/env python3
"""translate.py [--check] CRATE...  translates Rust crates of this workspace, or of its neighbour ../commonware, to Lean.

CRATE is a package name, and CRATE:MODULE names one of its translations alone. Its folder holds translate.toml:

    module = "Rime"               the output goes to lean/ties/Rust/Rime
    uses = ["mldsa"]              crates of this workspace whose translation, as the tree holds it, is imported
    further = ["RimeMore"]        further translations ([[more]]) of used crates, or of this one, that are imported too
    models = ["RimeMore"]         translations whose hand-written models this one reads
    start = ["crate::sign"]       where Charon starts; the default is the whole crate
    opaque = ["crate::ext"]       items whose bodies are not read; this is the default
    exclude = []  include = []    passed to Charon as they stand
    features = []  rustflags = [] cargo features and compiler flags that select the code to read
    split = true                  one Lean module for each source file
    split-types = true            the same for types, where hand-written models and types need one another
    discriminants = true          write out what the attribute discriminant derives, under the enum's own name, since
                                  Lean gives one name to the instances of two enums with one name in two crates
    prepare = "translate/x.py"    a script that edits the copy of the crate before Charon reads it; it gets the folder
    ext = "Name.Ext"              a hand-written class that stands in place of the generated Ext
    [join]  [move]  [also]        Part = "Other" joins modules; name = "Part" (or "prefix.*") moves declarations;
                                  Part = "Class" gives a module a second instance D
    [[more]]                      a further translation of the crate, with its own module, namespace, start and opaque;
                                  with over = true it imports the first translation and adds to it, models = ["A"]
                                  lets it read the hand-written models of the translation A, and uses names the
                                  crates of this translation alone; bodies = ["m.f"] reads the body of a function
                                  that the first translation holds in Ext, under the name m.f_body

Charon reads a copy of the workspace with overflow checks on, debug assertions off and --cfg=lean, under which the
macro wiped! of common/ct is its body, with no closure and no clearing of the stack, and the macro cleared! of some
Glaze crates is its value.
Other items that a crate marks cfg(lean) or cfg(not(lean)) take the form that the source gives them under this flag.
Aeneas then writes Lean, and this script edits its output in these ways alone:

 1. Imports are set, paths in comments lose line numbers and the place of the registry, and the attributes rust_type,
    rust_fun, rust_const and rust_trait go, since they serve Aeneas's table of names alone.
 2. The copy of the crate gets one empty function for each module name and for some names of Aeneas's library, so that Aeneas gives no local variable that
    name. These functions are dropped from the output.
 3. A declaration that an imported module already holds (Rust.Std, a used crate, or Models.lean or Models/ of an imported unit) is
    dropped. An item of a used crate, or a trait that it declares, is found by its Rust path, and takes the name that it has there. A copy of a used
    crate's type must equal its original.
 4. Each opaque function of a workspace crate that no import defines becomes a field of the class Ext, in Ext.lean, and
    the functions take an instance X of it. So the output holds no axiom. Any other missing name stops the run. Ext
    extends the classes of used crates, or holds them as fields if two of them name a call alike.
 5. toStr becomes Rust.toStr, which needs no native evaluation. Names that Mathlib holds as tokens are quoted. The
    default methods of Eq, PartialOrd and Ord take the forms of Rust.Std that are applied to a trait's instance.
 6. A variable bound to a branching that ends in true or false gets the type Bool, and a comparison inside a returned
    tuple gets decide, since Lean would read both as propositions. A field's name before a dot gets the namespace.
    A parameter's field is read by its full name if the parameter's type wraps the structure and this translation
    declares a method of this name on it.
 7. A definition with a dotted name is declared from _root_, so that Lean opens no namespace around its body.
    An item of a module named import is called by its full name, so that the word starts no name.
 8. With split, each declaration moves unchanged to the module of its source file, and Funs.lean imports them all.

The run stops on forms that this script does not accept, and on a name in the joined output that could be read in
two ways. With --check nothing is written, and any difference from the files in the
tree fails. LEAN_TIES names the folder lean/ties if it lies elsewhere. charon, aeneas and cargo must be on PATH;
tools/README.md names their versions.
"""
import functools
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib
from pathlib import Path

CODE = Path(__file__).resolve().parent.parent
TIES = Path(os.environ.get("LEAN_TIES", CODE.parent / "lean" / "ties")).resolve()
# The workspaces whose crates may be translated. A crate of the second may take crates of the first by path.
SPACES = [CODE] + [w for w in [CODE.parent / "commonware"] if (w / "Cargo.toml").exists()]
TARGET = "x86_64-unknown-linux-gnu"
DECL = re.compile(r"^(?:@\[[^\]\n]*\]\s*)?(?:noncomputable |private )*(structure|inductive|class|def|abbrev|impl_def|axiom)\s+(\S+)", re.M)
TOKENS = re.compile(r"(?<![\w.«'])(over)(?![\w»'])")
GONE = ("rust_type", "rust_fun", "rust_const", "rust_trait")
WORD = re.compile(r"[A-Za-z_«][\w«»'.]*")
KEYWORDS = set("def do else fun if let match then where with structure inductive partial_fixpoint read_discriminant".split())
HELPERS = set("lift loop massert read_discriminant decide".split())
RESERVED = "reserved_name_"


class Stop(Exception):
    pass


def run(command, cwd, log):
    env = {k: v for k, v in os.environ.items() if not re.match(r"CARGO_PROFILE_|.*RUSTFLAGS$|RUSTC(_|$)", k)}
    env.update(CARGO_TARGET_DIR=str(WORK / "target"), CARGO_BUILD_BUILD_DIR=str(WORK / "target" / "build"))
    done = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log.write_text(done.stdout)
    return done


def packages():
    found = {}
    for space in SPACES:
        out = subprocess.run(["cargo", "metadata", "--no-deps", "--format-version", "1", "--locked"], cwd=space, capture_output=True, text=True, check=True)
        found.update({p["name"]: {**p, "space": space} for p in json.loads(out.stdout)["packages"]})
    return found


def settings(name):
    folder = Path(PACKAGES[name]["manifest_path"]).parent
    s = tomllib.loads((folder / "translate.toml").read_text())
    unknown = set(s) - {"module", "uses", "further", "start", "opaque", "exclude", "include", "split", "join", "more", "split-types", "prepare", "ext", "move", "also", "features", "rustflags", "discriminants", "models"}
    if unknown or "module" not in s:
        raise Stop(f"{name}/translate.toml: give the key module, and none of {sorted(unknown)}")
    s = {"uses": [], "further": [], "start": [], "opaque": ["crate::ext"], "exclude": [], "include": [], "split": False, "join": {}, "more": [],
         "split-types": False, "prepare": None, "ext": None, "move": {}, "also": {}, "features": [], "rustflags": [], "discriminants": False,
         **s, "folder": folder.relative_to(PACKAGES[name]["space"]), "source": library(name), "root": PACKAGES[name]["space"], "space": name.replace("-", "_"), "work": name}
    plain = {"further": [], "split": False, "split-types": False, "ext": None, "move": {}, "also": {}}
    s["more"] = [{**s, **plain, **m, "space": m["namespace"], "work": m["module"], "first": s["module"]} for m in s["more"]]
    return s


def library(name):
    """The folder of a crate's lib.rs, which may lie in another crate's folder."""
    lib = next(t["src_path"] for t in PACKAGES[name]["targets"] if "lib" in t["kind"])
    return Path(os.path.normpath(lib)).parent.relative_to(PACKAGES[name]["space"])


def below(name, s=None):
    """The crates that a crate, or one translation of it, uses, each after those that it uses itself."""
    order = []
    for used in (s or settings(name))["uses"]:
        order += [x for x in below(used) + [used] if x not in order]
    return order


def further(name, s, own=False):
    """The further translations that a unit imports, each with its crate: those of used crates, or those of its own crate."""
    found = [(used, m) for used in below(name, s) + [name] for m in settings(used)["more"] if m["module"] in s["further"]]
    if missing := set(s["further"]) - {m["module"] for _, m in found if in_tree(m)}:
        raise Stop(f"translate {' '.join(sorted(missing))} first")
    return [(used, m) for used, m in found if (used == name) == own]


def pieces(text):
    """The even pieces are code, and the odd pieces are comments, strings and the quotation mark as a character."""
    return re.split(r'''(/-.*?-/|--[^\n]*|'\\?"'|"(?:\\.|[^"\\])*")''', text, flags=re.S)


def code(text):
    return " ".join(pieces(text)[::2])


def declared_in(text):
    """The full names that a Lean file declares."""
    names, spaces = [], []
    for line in "".join(p if i % 2 == 0 else "\n" * p.count("\n") for i, p in enumerate(pieces(text))).split("\n"):
        if m := re.match(r"namespace (\S+)", line):
            spaces.append(m[1])
        elif (m := re.match(r"end (\S+)", line)) and spaces and spaces[-1] == m[1]:
            spaces.pop()
        elif m := DECL.match(line):
            names.append(m[2][7:] if m[2].startswith("_root_.") else ".".join(spaces + [m[2]]))
    return names


def blocks_of(text):
    """The head of a file and its declarations, each with its comment. A group mutual .. end stays one block."""
    text = re.sub(r"(?s)\n\nmutual\n\n?(.*?)\n\n?end(?=\n|$)", lambda m: "\n\nmutual\n" + m[1].replace("\n\n", "\n\0") + "\nend", text)
    parts = [b.replace("\n\0", "\n\n").strip("\n") for b in re.split(r"\n\n(?=/--|end |mutual\n)", text)]
    return [b for b in parts[1:] if not b.startswith("end ")]


def names_of(block):
    return [m[1] for m in DECL.findall(code(block).replace("\n ", " ").replace("-/", ""))] or [m[1] for m in DECL.findall(block)]


def split_top(text):
    """The parts of a list, cut at commas outside brackets and strings."""
    parts, depth, start, at = [], 0, 0, 0
    for n, piece in enumerate(pieces(text)):
        for i, c in enumerate("" if n % 2 else piece, at):
            depth += (c in "([") - (c in ")]")
            if depth == 0 and c == ",":
                parts.append(text[start:i])
                start = i + 1
        at += len(piece)
    return parts + [text[start:]]


def attributes(text):
    result, i = [], 0
    while (j := text.find("\n@[", i)) >= 0:
        k, depth, quoted = j + 3, 1, False
        while depth:
            quoted ^= text[k] == '"'
            depth += 0 if quoted else (text[k] == "[") - (text[k] == "]")
            k += 1
        kept = [" ".join(p.split()) for p in split_top(text[j + 3 : k - 1]) if p.split()[0] not in GONE + ("rust_trait_impl",)]
        result.append(text[i:j] + ("\n@[" + ", ".join(kept) + "]" if kept else ""))
        i = k
    return "".join(result) + text[i:]


def typed(text):
    lines = text.split("\n")
    depth = lambda line: len(line) - len(line.lstrip())
    for i in range(len(lines) - 1):
        if re.fullmatch(r" *let (?!_ )[\w«»']+ ←", lines[i]) and re.match(r" *(if|match) ", lines[i + 1]):
            j, inner, ends = i + 1, None, False
            while depth(lines[j]) > depth(lines[i]):
                inner = None if inner is not None and depth(lines[j]) <= inner else inner
                ends |= inner is None and bool(re.search(r"(^ *|then |else |=> )ok (true|false)$", lines[j]))
                inner = depth(lines[j]) if inner is None and re.fullmatch(r" *let .* ←", lines[j]) else inner
                j += 1
            if ends:
                lines[i] = lines[i].replace(" ←", " : Bool ←")
    return "\n".join(lines)


def decided(text):
    compared = re.compile(r"[\w«»'.#]+ (?:=|≠|<|≤|>|≥|<=|>=) [\w«»'.#]+")

    def line(m):
        parts = [p.strip() for p in split_top(m[2])]
        return m[0] if len(parts) < 2 else m[1] + ", ".join(f"decide ({p})" if compared.fullmatch(p) else p for p in parts) + ")"

    return re.sub(r"(?m)^(\s*(?:then |else |=> )?ok \()(.*)\)$", line, text)


def tidy(text):
    text = re.sub(r"Source: '(?:/cargo/registry/src/[^/]+/([^/]+?)-[\d.]+(?:-[\w.]+)?/|/rustc/library/([^/]+)/)?([^']*)', lines [\d:-]+",
                  lambda m: f"Source: '{(m[1] or m[2]) + '/' if m[1] or m[2] else ''}{os.path.normpath(m[3]).replace(f'{WORK}/', '../')}'", text)
    text = re.sub(r"\n    (Name pattern: [^\n]*?|Visibility: public)(?=\n| -/)", "", text)
    text = re.sub(r"(?m)^((?:@\[[^\]\n]*\] )?(?:impl_)?def)\n +", r"\1 ", decided(typed(attributes(text))))
    text = re.sub(r"(core\.cmp\.(?:PartialOrd\.(?:lt|le|gt|ge)|Ord\.(?:max|clamp)|Eq\.assert_fields_are_eq))\.default\b", r"\1.trait_default", text)
    edit = lambda p: re.sub(r"(?<![\w.])toStr\b", "Rust.toStr", TOKENS.sub(r"«\1»", p))
    return "".join(p if i % 2 else edit(p) for i, p in enumerate(pieces(text)))


def qualified(block, space):
    """In a structure, a field's name before a dot names a module, and Lean would read the field."""
    if not re.search(r"(?m)^structure ", block):
        return block
    fields = "|".join(re.findall(r"(?m)^  (\w+) : ", block))
    head, body = re.split(r"(?m)(?<=where)$", block, maxsplit=1)
    return head + re.sub(rf"(?<![\w.])({fields})(?=[.][A-Za-z])", rf"{space}.\1", body) if fields else block


def fielded(block, types, names):
    """Gives a parameter's field its full name where the parameter's type wraps the structure and has a method of this name."""
    def under(name):
        m = re.search(r"def \S+ := (?:(\S+) )?(\S+)\s*$", code(types.get(name, "")))
        plain = m and (not m[1] or re.search(r"def \S+ \((\w+) : Type\) := \1\s*$", code(types.get(m[1], ""))))
        return under(m[2]) if plain else name
    for variable, kind in re.findall(r"\((\w+) : ([\w.]+)\)", code(block).split(":=")[0]):
        for field in members(types.get(under(kind), "")) if under(kind) != kind else []:
            short = field.rsplit(".", 1)[1]
            if f"{kind}.{short}" in names:
                edit = lambda p: re.sub(rf"(?<![\w.]){variable}\.{short}(?!\w)", f"({under(kind)}.{short} {variable})", p)
                block = "".join(p if i % 2 else edit(p) for i, p in enumerate(pieces(block)))
    return block


def bare(block, spaces):
    text = re.sub(r"@\[discriminant [^\n]*\n", "", code(block))
    return "".join(re.sub(rf"(?<![\w.])(?:(?:{'|'.join(spaces)})\.)+", "", text).split())


def path_of(block):
    """The first line of Aeneas's comment, which holds the item's path in Rust."""
    return block.split("\n")[0].removeprefix("/-- ").rstrip(":")


def rename(block, table):
    """Replaces whole names by the table. A longer name that the table does not hold stays."""
    edit = lambda p: WORD.sub(lambda m: table.get(m[0], m[0]), p)
    return "".join(p if i % 2 else edit(p) for i, p in enumerate(pieces(block))) if table else block


def written_out(block):
    """The function and the instance that the attribute discriminant derives, under the name of the enum."""
    m = re.search(r"(?m)^@\[discriminant (\w+)(?: \[([\d, ]*)\])?\]\n(inductive (\S+)((?: \([^()]*\))*) where)$", block)
    if not m:
        return block
    kind, values, head, name, binders = m.groups()
    cases = re.findall(r"(?m)^\| (\S+) :", block)
    numbers = values.replace(",", " ").split() if values else range(len(cases))
    applied = " ".join([name] + [x for b in re.findall(r"\(([^:]*):", binders) for x in b.split()])
    implicit, scalar = binders.replace("(", "{").replace(")", "}"), "Std." + kind.capitalize()
    arms = "".join(f"\n  | {name}.{c} .. => {n}#{kind}" for c, n in zip(cases, numbers))
    return (block.replace(m[0], head) + f"\ndef {name}.read_discriminant{implicit} (x : {applied}) : {scalar} :=\n  match x with{arms}"
            + f"\ninstance {name}.discriminant{implicit} : Discriminant ({applied}) {scalar} := ⟨{name}.read_discriminant⟩")


def unquoted(name):
    return name.replace("«", "").replace("»", "")


def with_instance(blocks, others, spaces, variable):
    """The command impl_def takes no section variable, so a block that reaches the instance X names it."""
    text = {n: code(b) for b in blocks for n in names_of(b)} | others
    under = lambda n: ["", n.split(".")[0] + "."] if n.split(".")[0] in spaces else [""]
    words = {n: {p + w for word in WORD.findall(x) for w in prefixes(word) for p in under(n)} & set(text) for n, x in text.items()}
    reach = {n for n, x in text.items() if re.search(r"[@ (]X\.|\[X ", x)}
    while more := {n for n in text if n not in reach and words[n] & reach}:
        reach |= more
    named = lambda b: re.sub(r"(?m)^(impl_def \S+)", rf"\1 {variable}", b)
    return [named(b) if names_of(b)[0] in reach else b for b in blocks]


def prefixes(word):
    parts = word.removeprefix("_root_.").split(".")
    return [".".join(parts[:i]) for i in range(1, len(parts) + 1)]


def rooted(block):
    return bool(re.search(r"(?m)^(@\[[^\]\n]*\] )?def ", block))


def members(block):
    """The fields and constructors that a type declares."""
    inner = re.findall(r"(?m)^(?:  |\| )([\w«»]+) :", block) if re.search(r"(?m)^(structure|inductive) ", block) else []
    return [f"{names_of(block)[0]}.{x}" for x in inner]


@functools.cache
def plain_names(names):
    return {unquoted(n) for n in names}


def captures(block, own, known):
    """The words of a block that could be read in two ways."""
    text, found, bare = code(block), [], lambda words: [w.strip("«»") for w in words]
    own, known = plain_names(own), plain_names(known)
    text = re.sub(r"([{,\n]|with)\s*[\w«»]+\s*:=", " ", text)
    text = re.sub(r"(?m)^(  |\| )[\w«»]+ :", " :", text) if members(block) else text
    bound = set(re.findall(r"[({\[]((?:[\w«»']+ )+): ", text)) | set(re.findall(r"(?:let|fun|\|) ([^←:=\n]*?) ?(?:: [^←\n]*)?(?:←|:=|=>)", text))
    bound = {w for group in bound for w in WORD.findall(group) if "." not in w}
    for name in names_of(block):
        above, seen_head = name.split("."), False
        for word in WORD.findall(text):
            if word == name and not seen_head:
                seen_head = True
                continue
            parts = word.rstrip(".").split(".")
            meant = max([i for i in range(1, len(parts) + 1) if unquoted(".".join(parts[:i])) in known], default=0)
            if len(parts) > 1 and parts[0] in bound and meant > 1:
                found.append(f"{word} starts with the name of a variable")
            if parts[0] in bound or word in KEYWORDS:
                continue
            if rooted(block):
                tail = max((i for i in range(1, len(parts) + 1) if i < len(above) and bare(parts[:i]) == bare(above[-i:])), default=0)
                found += [f"{word} also names the definition itself"] * (tail >= max(1, meant))
                continue
            for j in range(1, len(above)):
                for i in range(max(1, meant), len(parts) + 1):
                    if unquoted(".".join(above[:j] + parts[:i])) in own:
                        found.append(f"{word} also names {'.'.join(above[:j] + parts[:i])}")
    return [f"in {names_of(block)[0]}, {x}" for x in sorted(set(found))]


HEAD = """-- Written by code/translate.sh from the crate {crate}. Do not edit.
{imports}
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace {space}
{extra}"""


def from_root(block, prefix):
    """Puts the prefix before each dotted name of a definition. A body that starts on that line keeps its columns."""

    def edit(m):
        moved = re.search(r":= (?!do$|\{$)\S", m[2])
        return m[1] + prefix + m[2] + (m[3].replace("\n", "\n" + " " * len(prefix)) if moved else m[3])

    return re.sub(r"(?m)^((?:@\[[^\]\n]*\] )?def )(?=[^\s.]+\.)(.*)((?:\n .*)*)", edit, block)


def module(s, crate, imports, blocks, extra=""):
    head = HEAD.format(crate=crate, imports="\n".join(f"import {x}" for x in imports), space=s["space"], extra=extra)
    blocks = [from_root(b, f"_root_.{s['space']}.") for b in blocks]
    whole = lambda p: re.sub(r"(?<![\w.«])import(?=[.]\w)", f"{s['space']}.import", p)
    blocks = ["".join(p if i % 2 else whole(p) for i, p in enumerate(pieces(b))) for b in blocks]
    return "\n\n".join([head.rstrip("\n")] + blocks + [f"end {s['space']}"]) + "\n"


def in_tree(s):
    """The generated files of a unit as the tree holds them."""
    folder = TIES / "Rust" / s["module"]
    return {str(f.relative_to(folder)): f.read_text() for f in sorted(folder.rglob("*")) if f.is_file() and f.relative_to(folder).parts[0] not in ("Models", "Models.lean")}


def writes_through_copies(crate):
    """The functions that write through a copy of a pointer, a form that this script does not accept."""

    def steps(x):
        if isinstance(x, dict):
            if "Assign" in x:
                yield x["Assign"]
            x = list(x.values())
        for y in x if isinstance(x, list) else []:
            yield from steps(y)

    def followed(place):
        """The local that a place follows first, if it follows one."""
        inner, step = place["kind"].get("Projection", (None, None))
        if inner is None:
            return None
        return inner["kind"]["Local"] if step == "Deref" and "Local" in inner["kind"] else followed(inner)

    found = []
    for f in filter(None, crate["fun_decls"]):
        body = list(steps(f.get("body")))
        copies = {to["kind"]["Local"] for to, value in body if "Local" in to["kind"] and "Copy" in value.get("Use", [{}])[0]}
        written = [to for to, _ in body] + [value["Ref"]["place"] for _, value in body if value.get("Ref", {}).get("kind", "Shared") not in ("Shared", "Shallow")]
        if any(followed(place) in copies for place in written):
            found.append("::".join(e["Ident"][0] if "Ident" in e else "_" for e in f["item_meta"]["name"]))
    return found


def extract(name, s):
    """Runs Charon and Aeneas on a copy of the workspace, and gives the folder of Aeneas's output."""
    copy, out = WORK / s["root"].name, WORK / s["work"]
    for space in {CODE, s["root"]}:
        shutil.rmtree(WORK / space.name, ignore_errors=True)
        shutil.copytree(space, WORK / space.name, ignore=shutil.ignore_patterns("target", ".git"), copy_function=shutil.copy)
    manifest = copy / "Cargo.toml"  # a crate of another note stays in its place
    if (placed := re.sub(r'"(\.\./\.\./\d+-.*?)"', lambda m: json.dumps(str((s["root"] / m[1]).resolve())), manifest.read_text())) != manifest.read_text():
        manifest.write_text(placed)
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    if s["prepare"]:
        subprocess.run([sys.executable, "-I", "-B", s["prepare"], "."], cwd=copy / s["folder"], check=True)
    source = copy / s["source"]
    root = (source / "lib.rs").read_text()
    names = set(re.findall(r"(?m)^\s*(?:pub(?:\([^)]*\))? )?mod (\w+)", root)) | {"core", "alloc", "std"} | HELPERS
    names |= {d["name"].replace("-", "_") for d in PACKAGES[name]["dependencies"] if d["kind"] is None}
    names = sorted(names - {"ok", "fail", "done", "cont", "panic"} - set(re.findall(r"(?m)^(?:pub(?:\([^)]*\))? )?(?:const )?fn (\w+)", root)))
    root += "".join(f'\n#[charon::rename("{x}")]\n#[allow(dead_code)]\nfn {RESERVED}{i}() {{}}\n' for i, x in enumerate(names))
    (source / "lib.rs").write_text(root)
    starts = s["start"] + [f"crate::{RESERVED}{i}" for i in range(len(names))] if s["start"] else []
    # The constants and types of used crates are read whole, so that they take the forms that they have there.
    constants = [re.sub(r"\{[^}]*\}", "_", x) for used, unit in [(u, settings(u)) for u in below(name, s)] + further(name, s) for text in in_tree(unit).values()
                 for x in re.findall(r"/-- \[(\S+)\]\n[^\n]*\n(?:@\[global_simps|(?:@\[[^\n]*\n)?(?:structure|inductive|def \S+ (?:\(.*\) )?:=))", text) if x.startswith(used.replace("-", "_") + "::")]
    if s.get("over"):
        constants += [re.sub(r"\{[^}]*\}", "_", x).replace(s["space"] + "::", "crate::", 1)
                      for unit in [settings(name)] + [m for _, m in further(name, s, True)] for text in in_tree(unit).values()
                      for x in re.findall(r"/-- \[(\S+)\]\n[^\n]*\n(?:@\[global_simps|(?:@\[[^\n]*\n)?(?:structure|inductive|def \S+ (?:\(.*\) )?:=))", text) if x.startswith(s["space"] + "::")]
    # A constant with no name has no pattern of its own, and nothing reads it.
    constants = [x for x in constants if "#" not in x and not x.endswith("::_")]
    flags = ["--rustc-arg=-Zcrate-attr=feature(register_tool)", "--rustc-arg=-Zcrate-attr=register_tool(charon)"]
    flags += [f"--start-from={x}" for x in starts] + [f"--opaque={x}" for x in s["opaque"]]
    flags += [f"--exclude={x}" for x in s["exclude"]] + [f"--include={x}" for x in s["include"] + constants]
    profile = [f"profile.dev{p}.{k}" for p in ("", '.package."*"') for k in ("opt-level=0", "debug-assertions=false", "overflow-checks=true")]
    config = [x for c in profile + [f"target.{TARGET}.rustflags={json.dumps(['-Zmir-opt-level=0', '--cfg=lean'] + s['rustflags'])}"] for x in ("--config", c)]
    cargo = ["-p", name, "--locked", "--target", TARGET] + config
    run(["cargo", "clean", "-q"] + cargo, copy, out / "clean.log")
    done = run(["charon", "cargo", "--preset=aeneas", "--sysroot", "default", *flags, "--dest-file", str(out / "crate.llbc"), "--", "--lib",
                "--no-default-features", "--features", ",".join(s["features"])] + cargo, copy, out / "charon.log")
    if done.returncode or not (out / "crate.llbc").exists() or re.search(r"(?m)^(error|warning: .*extraction)", done.stdout):
        raise Stop("Charon could not read the crate:\n" + done.stdout[-3000:])
    if found := writes_through_copies(json.loads((out / "crate.llbc").read_text())["translated"]):
        raise Stop("these write through a copied pointer, a form that this script does not accept: " + " ".join(found))
    done = run(["aeneas", str(out / "crate.llbc"), "-dest", str(out / "lean"), "-backend", "lean", "-namespace", s["space"], "-split-files",
                "-filter-trait-methods", "-all-computable", "-max-recdepth", "20000", "-sequential", "-no-progress-bar"], out, out / "aeneas.log")
    if done.returncode:
        errors = re.findall(r"(?s)Error\S*\] (.*?)(?:Compiler source|\n\n|\Z)", done.stdout)
        raise Stop("Aeneas left an item out:\n" + "\n".join(errors or [done.stdout[-3000:]]))
    return out / "lean"


def join(name, s, lean, made):
    """Gives the Lean modules of a crate, as a map from file names to texts."""
    space, prefix, refused = s["space"], f"Rust.{s['module']}", []
    read = lambda f: blocks_of(tidy((lean / f).read_text())) if (lean / f).exists() else []
    folder = TIES / "Rust" / s["module"]
    models = lambda x: [*TIES.glob(f"Rust/{x['module']}/Models.lean"), *sorted(TIES.glob(f"Rust/{x['module']}/Models/**/*.lean"))]
    by_hand = [f for used in below(name, s) for f in models(settings(used))] + [f for x in s.get("models", []) for f in models({"module": x})] + models(s)
    by_hand += [f for _, m in further(name, s) + further(name, s, True) for f in models(m)]
    hand = {n.removeprefix(space + "."): ".".join(f.relative_to(TIES).with_suffix("").parts)
            for f in sorted(TIES.glob("Rust/Std/Extra/*.lean")) + by_hand for n in declared_in(f.read_text())}
    # A further translation may take the class that the models of the first one declare.
    classes = {n: ".".join(f.relative_to(TIES).with_suffix("").parts)
               for f in models({"module": s.get("first", s["module"])}) for n in declared_in(f.read_text())} | hand
    known = {n for f in sorted((TIES / "Rust" / "Std").glob("*.lean")) for n in declared_in(f.read_text())}
    first, spaces, class_of, paths = {}, [space], {}, {}
    for used, other, files in [(u, settings(u), made[u]) for u in below(name, s)] + [(u, m, in_tree(m)) for u, m in further(name, s)]:
        spaces.append(other["space"])
        for file, text in files.items():
            if file.endswith(".lean"):
                known |= set(declared_in(text))
                text = re.sub(r"(?s)\ndef \S+\.read_discriminant .*?⟩\n", "\n", text.replace(f"def _root_.{other['space']}.", "def "))
                first.update((f"{other['space']}.{n}", b) for b in blocks_of(text) for n in names_of(b))
                paths.update((path_of(b), f"{other['space']}.{names_of(b)[0]}") for b in blocks_of(text)
                             if (f"Source: '{other['folder']}/" in b or b.startswith("/-- Trait declaration:")) and len(names_of(b)) == 1)
        if "first" in other:
            continue
        fields_of = dict(x[::-1] for x in re.findall(r"/-- (.*) -/\n  (\S+)", made[used].get("Ext.lean", "")))
        for n, field in re.findall(r"def (?:_root_\.\w+\.)?(\S+) := @X\.(\S+)", made[used].get("Ext.lean", "")):
            paths[f"[{fields_of[field]}]"] = f"{other['space']}.{n}"
        if other["ext"] or "Ext.lean" in made[used] or f"{other['space']}.Ext" in hand:
            class_of[used] = other["ext"] or f"{other['space']}.Ext"
    if s.get("over"):
        for file, text in [x for unit in [settings(name)] + [m for _, m in further(name, s, True)] for x in in_tree(unit).items()]:
            if file.endswith(".lean"):
                known |= {n.removeprefix(space + ".") for n in declared_in(text)}
                text = re.sub(r"(?s)\ndef \S+\.read_discriminant .*?⟩\n", "\n", text.replace(f"def _root_.{space}.", "def "))
                first.update((n, b) for b in blocks_of(text) for n in names_of(b))
    # Ext extends the classes of used crates that no other one extends. Lean needs names for them if there are several.
    tops = [u for u in class_of if not any(u in below(v) for v in class_of)]
    parents = sorted({f"to{settings(u)['module']} : " * (len(class_of) > 1) + class_of[u] for u in tops})
    plain = {unquoted(n) for n in known | set(hand)}
    held = lambda n: unquoted(n) in plain
    seen = lambda x: os.path.relpath(x["root"] / x["folder"], s["root"])  # the folder of a used crate, as a source names it
    every_block = [b for f in ("Types", "Funs", "TypesExternal_Template", "FunsExternal_Template") for b in read(f"{f}.lean")]
    renamed = {names_of(b)[0]: paths[path_of(b)] for b in every_block if path_of(b) in paths and names_of(b)[0] != paths[path_of(b)]}
    renamed |= {n: f"{x['space']}.{n}" for x in map(settings, below(name, s)) for b in every_block for n in names_of(b)
                if f"Source: '{seen(x)}/" in b and f"{x['space']}.{n}" in hand}
    calls = re.findall(rf"def (?:_root_\.{space}\.)?(\S+) := @X\.", in_tree(settings(name)).get("Ext.lean", ""))
    refused += [f"bodies names {n}, which the first translation does not hold in Ext" for n in s.get("bodies", []) if n not in calls]
    renamed |= {n: f"{n}_body" for n in s.get("bodies", [])}
    raw, read = read, lambda f: [rename(b, renamed) for b in raw(f)]
    kept = {}
    for kind in ("Types", "Funs"):
        kept[kind] = []
        for block in read(f"{kind}.lean"):
            names = names_of(block)
            if RESERVED in block.split("\n")[0]:
                continue
            if names and all(held(n) for n in names):
                if kind == "Types" and names[0] in first and bare(first[names[0]], spaces) != bare(block, spaces):
                    refused.append(f"the copy of {names[0]} differs from its original")
                continue
            kept[kind].append(written_out(qualified(block, space)) if s["discriminants"] else qualified(block, space))
    shapes, methods = first | {n: b for b in kept["Types"] for n in names_of(b)}, {n for b in kept["Funs"] for n in names_of(b)}
    kept["Funs"] = [fielded(b, shapes, methods) for b in kept["Funs"]]
    fields, defs, outside = [], [], []
    taken = [x for used in below(name, s) for x in re.findall(r"-/\n  (\S+)", made[used].get("Ext.lean", ""))]
    apart = len(set(taken)) < len(taken)
    for kind in ("Types", "Funs"):
        for block in read(f"{kind}External_Template.lean"):
            m = re.search(r"(?s)\naxiom\s+(\S+)(.*)", "\n" + re.sub(r"(?s)^/--.*?-/", "", block))
            source = re.search(r"Source: '([^']*)'", block)
            if not m or RESERVED in block.split("\n")[0]:
                continue
            outside.append(m[1])
            if held(m[1]):
                continue
            if kind == "Types" or not source or not (s["root"] / source[1]).exists():
                refused.append(f"no model of {m[1]}: write one in Rust/Std/Extra or in Rust/{s['module']}/Models.lean, or avoid it")
                continue
            if any(source[1].startswith(f"{seen(settings(u))}/") for u in below(name, s)):
                refused.append(f"the translation of a used crate lacks {m[1]}: start from it there")
                continue
            signature, field = " ".join(m[2].split()), m[1].replace(".", "_")
            field = f"{space}_{field}" if field in taken else field
            fields.append(f"  /-- {re.match(r'/-- .(.*?).:?$', block.splitlines()[0])[1]} -/\n  {field} {signature}")
            defs.append(f"def {m[1]} := @X.{field}")
    own = {n for kind in kept for b in kept[kind] for n in names_of(b)} | {d.split()[1] for d in defs}
    every = own | known | set(hand) | set(outside)
    inner = own | {n for b in kept["Types"] for n in members(b)}
    inner, every = frozenset(inner), frozenset(every)
    refused += [x for kind in kept for b in kept[kind] for x in captures(b, inner, every)]
    if any("alloc.vec.Vec.insert" in b for kind in kept for b in kept[kind]):
        refused.append("Vec::insert: Aeneas's model of it overwrites the item (issue 1288), so avoid it")
    if refused:
        raise Stop("\n".join(refused))
    uses = [f"Rust.{s['first']}.Funs"] if s.get("over") else []
    uses += [f"Rust.{settings(u)['module']}.Funs" for u in s["uses"] if not s.get("over") or u not in below(name)]
    uses += [f"Rust.{m['module']}.Funs" for _, m in further(name, s) + further(name, s, True)]
    own_class = s["ext"] or ("Ext" if "Ext" in hand else None)
    if own_class and fields:
        raise Stop("the hand-written models lack " + " ".join(d.split()[1] for d in defs))
    types = ["Aeneas", "Rust.Std.Types"] + uses
    funs = ["Aeneas", "Rust.Std.Funs"] + (uses if s["split-types"] else [f"{prefix}.Types"]) + [f"{prefix}.Models"] * (folder / "Models.lean").exists()
    files = {"outside.txt": "".join(x + "\n" for x in sorted(outside))}
    if not own_class and (fields or parents):
        head = "/-- The calls that leave the translated code. -/\nclass Ext" + (" extends " + ", ".join(parents) if parents and not apart else "") + " where\n"
        if apart:
            fields = [f"  [{p}]" for p in parents] + fields
            fields.append("\nattribute [instance_reducible, instance] " + " ".join("Ext." + p.split()[0] for p in parents))
        more = sorted({hand[x] for w in WORD.findall(head + " ".join(fields)) for x in prefixes(w) if x in hand} - set(funs))
        files["Ext.lean"] = module(s, name, funs + [f"{prefix}.Types"] * s["split-types"] + more, [head + "\n".join(fields), "variable [X : Ext]"] + defs)
        funs.append(f"{prefix}.Ext")
    variable = f"\nvariable [X : {own_class or 'Ext'}]" if own_class or "Ext.lean" in files else ""
    if variable:
        cut = lambda text: re.split(r"\n(?=/--|@\[|def |abbrev )", text)
        others = {d.split()[1]: d for d in defs} | {n: code(b) for n, b in first.items()}
        for f in by_hand:
            full = declared_in(f.read_text())
            for b in cut(f.read_text()):
                short = [n.removeprefix("_root_.") for n in names_of(b)]
                others |= {n.removeprefix(space + "."): code(b) for x in short for n in full if n == x or n.endswith("." + x)}
        kept["Funs"] = with_instance(kept["Funs"], others, spaces[1:], variable.removeprefix("\nvariable "))
    placed, needs = place(s, kept, hand)
    for part, blocks in placed.items():
        kind, short = part.split(".")[0], part.split(".")[-1]
        extra = (variable if kind == "Funs" or s["ext"] else "") + (f"\nvariable [D : {s['also'][short]}]" if kind == "Funs" and short in s["also"] else "")
        named = [classes[c] for c in WORD.findall(extra) if c in classes]
        base = types if kind == "Types" else funs
        imports = base + sorted({x if x.startswith("Rust.") else f"{prefix}.{x}" for x in [*needs[part], *named]} - set(base))
        files[part.replace(".", "/") + ".lean"] = module(s, name, imports, blocks, extra)
    for kind in ("Types", "Funs"):
        if kind not in placed:
            files[f"{kind}.lean"] = module(s, name, [f"{prefix}.{p}" for p in sorted(placed) if p.startswith(kind)] or (types if kind == "Types" else funs), [])
    return files


def place(s, kept, hand):
    """Puts each declaration in a module, and gives the modules that each one needs."""
    owner, order = {}, []
    for kind, cut in (("Types", s["split-types"]), ("Funs", s["split"])):
        for block in kept[kind]:
            names = names_of(block)
            path = re.search(r"Source: '([^']*)[.]rs'", block)[1].removeprefix(f"{s['source']}/").removeprefix("../")
            part = "".join(w.capitalize() for w in re.split(r"[/_-]", path))
            part = s["join"].get(part, part)
            base = re.sub(r"(_loop\d*)+([.]body)?$", "", names[0])
            moves = [p for n, p in s["move"].items() if n == base or (n.endswith(".*") and base.startswith(n[:-1]))]
            owner.update((n, f"{kind}.{(moves or [part])[-1]}" if cut else kind) for n in names)
            order.append((base, names, block))
    placed, needs = {}, {}
    for base, names, block in order:
        owner.update((n, owner.get(base, owner[n])) for n in names)
    for base, names, block in order:
        part = owner[names[0]]
        placed.setdefault(part, []).append(block)
        needs.setdefault(part, {})
        for word in WORD.findall(re.sub(r"([{,\n]|with)\s*[\w«»]+\s*:=", " ", code(block))):
            parts = word.removeprefix(s["space"] + ".").split(".")
            other = next((x for i in range(len(parts), 0, -1) if (x := ".".join(parts[:i])) in owner or x in hand), None)
            if other and (where := owner.get(other) or hand[other]) != part:
                needs[part][where] = f"{names[0]} names {other}"
    left = set(placed)
    while free := {p for p in left if not set(needs[p]) & left}:
        left -= free
    if left:
        raise Stop("modules need one another in a circle; join them or move an item:\n"
                   + "\n".join(f"{a} needs {b}: {w}" for a in sorted(left) for b, w in needs[a].items() if b in left))
    return placed, needs


def main(names, check):
    bad = False
    for name, _, only in (x.partition(":") for x in names):
        units = [s for s in [settings(name)] + settings(name)["more"] if only in ("", s["module"])]
        if not units:
            raise Stop(f"{name} has no translation {only}")
        made = {used: in_tree(settings(used)) for s in units for used in below(name, s)}
        if missing := [used for used in made if not made[used]]:
            raise Stop(f"translate {' '.join(missing)} first")
        for s in units:
            files, old, folder = join(name, s, extract(name, s), made), in_tree(s), TIES / "Rust" / s["module"]
            changed = sorted(f for f in set(old) | set(files) if old.get(f) != files.get(f))
            if check:
                bad |= bool(changed)
                print(f"{s['work']}: " + (f"differs from the tree in {' '.join(changed)}" if changed else "equal to the tree"))
                continue
            for f in changed:
                if f in files:
                    (folder / f).parent.mkdir(parents=True, exist_ok=True)
                    (folder / f).write_text(files[f])
                else:
                    (folder / f).unlink()
            print(f"{s['work']}: {len(files)} files in {folder}, {len(changed)} changed")
    return bad


if __name__ == "__main__":
    crates = [a for a in sys.argv[1:] if a != "--check"]
    if not crates:
        sys.exit(__doc__)
    cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"  # cargo obeys each folder above a build
    cache.mkdir(parents=True, exist_ok=True)
    WORK = Path(os.environ.get("TRANSLATE_WORK") or tempfile.mkdtemp(prefix="translate-", dir=cache)).resolve()
    WORK.mkdir(parents=True, exist_ok=True)
    PACKAGES = packages()
    try:
        failed = main(crates, "--check" in sys.argv)
    except Stop as stop:
        sys.exit(f"{stop}\nThe logs are in {WORK}.")
    if not os.environ.get("TRANSLATE_WORK"):
        shutil.rmtree(WORK)
    sys.exit(failed)
