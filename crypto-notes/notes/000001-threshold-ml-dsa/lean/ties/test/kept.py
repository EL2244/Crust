#!/usr/bin/env python3
"""kept.py RUST                 judges the models of library calls that crates keep beside their translations
kept.py RUST FILE NAME COPY  writes one such model over its twin in the folder COPY, a copy of RUST

The twin of a model bears its name, lies in RUST/Std or RUST/ModelTest/Models.lean, and is named by a case of model-test
or chain-model-test, in a call or as a field of a trait's record. The first form prints one line for each model: same (it has the text of its twin), play (run.sh plays
it in the place of its twin), alias (it names another such model), left (LEFT says why) or lacking (no case names a twin
of it, or it could hide a twin or a helper of the twins). A model in RUST/Std that a translation calls and no case names is lacking too,
unless its name holds fmt or niche_types.
The script reads text by patterns, so it guards against slips and not against a file that is made to deceive. It stops at
known forms that it cannot read, at a name that stands twice, and at an import that IMPORTS or TWIN_IMPORTS does not list."""
import re
import sys
from collections import Counter
from pathlib import Path

LEFT = {
    ("GyreHelpedRoom/Models.lean", "alloc.vec.Vec.capacity"): "a field of a class, so that the claims hold for each function in its place",
    ("Pingo/Models.lean", "core.hint.black_box"): "one form for values and for loans, whose type differs from that of the twin",
    ("SeedEngineLink/Models.lean", "core.hint.black_box"): "the form that also ends a loan, whose type differs from that of the twin",
    ("RangeKeys/Models.lean", "core.fmt.Formatter.debug_tuple_field2_finish"): "it gives text that no translated code reads",
}
# What models and twins may import. The three modules of Refine, the one of Fips204, Common.Basic and the modules of the libraries pass unread.
IMPORTS = r"Aeneas|Rust\.Std\.\S+|Rust\.\w+\.(Types|Funs|Models)(\.\w+)*|Refine\.MoulinMajorityFull\.Proof\.(StreamXof|HashTables|AbsLine)|Fips204\.Proof\.Keccak"
TWIN_IMPORTS = r"Aeneas|Rust\.Std\.\S+|Rust\.ModelTest\.Types|Mathlib\.\S+|Common\.Basic"
CRATES = ["core", "alloc", "std", "zeroize", "subtle", "ct", "bytes", "rand_core", "commonware_utils"]
TYPES = r"(?:[UIF](?:8|16|32|64|128|size)|Bool|Char|Str|Array|Pair|(?:Shared|Mut)\w+|(?:Slice|Tuple|Box|Option|BTree|VecDeque)\w*)\.Insts\."
LIBRARY = re.compile(rf"(?:\w+\.)*?((?:(?:{'|'.join(CRATES)}|Slice|Array)\.|{TYPES})\S+)")
IMPL = re.compile(r"((?:\w+\.)*)((\w+)\.Insts\.\S+)")  # a library's trait on a type, which is a library's if no crate declares it
OWN_TRAIT = re.compile(rf"\.Insts\.(?!{'|'.join(c.capitalize() for c in CRATES)})")
KINDS = "def|abbrev|structure|class|inductive|impl_def|instance"
HEAD = rf"(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial) )*({KINDS}) (?:\(priority := \w+\) )?"
MORE = r"[ |]|(?:where|termination_by|decreasing_by|partial_fixpoint|deriving)\b"
OTHER = r"(?:import|open|export|namespace|section|end|variable|set_option|theorem)\b|@\[[^\[\]]*\]\s*(?:private |protected )?theorem\b"
WORD = r"(?<![\w.'«])(?:\d+|'\\?.')?"  # a keyword may follow a number or a character
UNREAD = WORD + r"(?:(?<!^)(?:namespace|section|end|export)|alias|irreducible_def|renaming|_unsafe_rec)(?![\w'»])|^(?:namespace|end)(?! [\w.]+$|(?<=end)$)|^section.|^end\n+ "


def bare(path):
    """The text of a file with blanks for its comments, so that the code keeps its columns."""
    text, out, depth, at = path.read_text(encoding="utf-8"), "", 0, 0
    while m := re.compile(r"/-|-/" if depth else r'''('\\?"'|"(?:\\.|[^"\\])*")|/-|--[^\n]*''', re.S).search(text, at):
        out += re.sub(r".", " ", text[at : m.end()]) if depth else text[at : m.start()] + (m[1] or " " * len(m[0]))
        depth, at = depth + (m[0] == "/-") - (m[0] == "-/"), m.end()
    return re.sub(r"(?m) +$", "", out + text[at:])


def unquoted(text):
    return re.sub("[«»]", "", text)


def declared(path):
    """Each definition and exported name of a file: its full name, its kind, the name that it is written with, and its text."""
    space, out, given, text = [], [], [], bare(path)
    for m in re.finditer(rf"(?m)^(?:(namespace|end) (\S+)|{HEAD}(\S+).*(?:\n+(?:{MORE}).*)*|export \S+\s+\(([^)]*))", text):
        if m[5]:
            given += [(unquoted(".".join(space + [x])), "export", x, m[0]) for x in m[5].split()]
        elif m[1]:
            assert m[1] == "namespace" or space[-1:] == [m[2]], f"an end that does not close the last namespace in {path}: {m[2]}"
            space = space + [m[2]] if m[1] == "namespace" else space[:-1]
        else:
            out.append((unquoted(m[4][7:] if m[4].startswith("_root_.") else ".".join(space + [m[4]])), m[3], m[4], m[0]))
    odd = re.search(rf"(?m)^(?!{HEAD}|{MORE}|{OTHER}|$).*|{UNREAD}", text)
    assert not odd, f"a form that is not read in {path}: {odd[0]}"
    assert not space, f"a namespace that is not closed in {path}"
    assert len(re.findall(rf"{WORD}(?:{KINDS})(?![\w'»])", text)) == len(out), f"a definition that does not begin its line in {path}"
    assert len(re.findall(r"\bexport\b", text)) == len({x[3] for x in given}), f"an export that is not read in {path}"
    assert all(re.fullmatch(r"[\w.'!?]*(?:«\w+»)?", x[2]) for x in out if x[1] != "instance"), f"a name that is not read in {path}"
    return out + given


def once(pairs):
    """The pairs as a table, in which no name stands twice."""
    twice = [x for x, n in Counter(x for x, _ in pairs).items() if n > 1]
    assert not twice, f"a name stands twice: {twice[0]}"
    return dict(pairs)


rust = Path(sys.argv[1])
assert not (rust / "ModelTest/Models").exists(), "the twins of ModelTest lie in one file"
plain = lambda text, name: [x for x in text.replace(name, "", 1).replace("_root_.", "").splitlines() if x.strip()]
imported = lambda p: re.findall(r"\bimport\s+(\S+)", bare(p))
homes = [*rust.glob("Std/**/*.lean"), rust / "ModelTest/Models.lean"]
twins = once([(full.removeprefix("model_test." * (p == homes[-1])), (p, name, body)) for p in homes for full, kind, name, body in declared(p) if kind != "instance"])
called = set()  # the twins that the cases of a crate name and import
for unit in ("ModelTest", "ChainModelTest"):
    todo, reached = list(rust.glob(f"{unit}/[TF]*.lean")), set()
    words = {w for p in todo for w in re.findall(r"[\w.]+", unquoted(bare(p)))}
    while todo:
        reached.add(p := todo.pop())
        todo += {q for x in imported(p) if (q := rust / (x.removeprefix("Rust.").replace(".", "/") + ".lean")).exists()} - reached
    called |= {w for w in words if w in twins and twins[w][0] in reached}
files = sorted(p for p in [*rust.glob("*/Models.lean"), *rust.glob("*/Models/**/*.lean")] if p.relative_to(rust).parts[0] not in ("Std", "ModelTest"))
for p in files + homes:
    assert all(re.fullmatch(TWIN_IMPORTS if p in homes else IMPORTS, x) for x in imported(p)), f"an import that is not listed in {p}"
models = [(str(p.relative_to(rust)), *x) for p in files for x in declared(p)]
types = {full for _, full, kind, name, body in models if kind != "def" or re.match(r"[^=]*[:→]\s+Type\b[^:}]*:=", body)}  # a def counts by this pattern, which fits the usual heads of types
for p in [*rust.glob("*/Types.lean"), *rust.glob("*/Types/*.lean")]:
    text = bare(p)
    types |= {f"{space}.{x}" for space in re.findall(r"(?m)^namespace (\S+)", text) for x in re.findall(rf"(?m)^{HEAD}(\S+)", text) for x in x[1:]}


def library(full):
    """The name of the library's item that a model stands for, without the crate's prefix, if it stands for one."""
    m, impl = LIBRARY.fullmatch(full), IMPL.fullmatch(full)
    short = m[1] if m else impl[2] if impl and impl[1] + impl[3] not in types else None
    return short if short and not OWN_TRAIT.search(short) else None


kept = once([((file, full), (library(full), kind, name, body)) for file, full, kind, name, body in models if library(full)])
if len(sys.argv) > 2:
    short, _, name, body = kept[sys.argv[2], sys.argv[3]]
    path, written, old = twins[short]
    target = Path(sys.argv[4]) / path.relative_to(rust)
    own = "import Rust." + ".".join(path.relative_to(rust).with_suffix("").parts)
    imports = re.findall(r"(?m)^import Rust\.Std\.\S+", bare(rust / sys.argv[2])) if path.parent.name != "Std" else []
    text = bare(target)
    assert text.count(old) == 1
    head, _, rest = body.partition(" " + name)  # the lines after the name keep their columns to each other
    new = head + " " + written.ljust(len(name)) + rest.replace("\n", "\n" + " " * (len(written) - len(name)))
    target.write_text("".join(x + "\n" for x in imports if x != own) + text.replace(old, new), encoding="utf-8")
else:
    assert {(file, x[0]) for (file, _), x in kept.items()} >= set(LEFT), "a model that LEFT names was not found"
    names = [x[1] for x in models]
    for (file, full), (short, kind, name, body) in kept.items():
        named, text = re.fullmatch(rf"{HEAD}\S+ := @?(?:_root_\.)?(\S+)", unquoted(body)), bare(rust / file)
        alias = named and not re.search(r"(?m)^export ", text) and [x for x in names if ("." + x).endswith("." + named[2])] == [named[2]] and any(
            other == named[2] != full and kept[f, other][0] == short and f"import Rust.{f[:-5].replace('/', '.')}\n" in text for f, other in kept)
        twin = twins.get(short) if short in called or kind == "structure" and f"{short}.new" in called else None
        moved = twin and len(name) != len(twin[1]) and re.match(r".*:= *(?!(do|by)\n)\S.*\n", body.partition(" " + name)[2])  # the body begins in the line of the name
        same = twin and not moved and plain(body, name) == plain(twin[2], twin[1])
        # An export is never played, and the cases would call a model under their own names in the place of its twin.
        own = kind == "export" or file.startswith("ChainModelTest/") or full.startswith(("model_test.", "chain_model_test."))
        print("lacking" if own else "left" if (file, short) in LEFT else "alias" if alias else "same" if same else "play" if twin else "lacking", file, full)
    helpers = {x for h in twins if not library(h) for x in (h, h.removeprefix("Rust."))}
    helpers |= {w for short, *_ in kept.values() if short in twins for w in re.findall(r"[\w.]{2,}", unquoted(re.split(r":=|\n *\|", twins[short][2], maxsplit=1)[-1]))}
    helpers |= {x.rpartition(".")[0] for x in twins}
    spaces = {""} | {full[: m.end()] for _, full in kept for m in re.finditer(r"\.", full)} | {x.split(".")[0] + "." for x in names}
    spaces |= {s + x.removeprefix("_root_.") + "." for p in files for line in re.findall(r"\bopen\s(.*)", bare(p)) for x in re.findall(r"[\w.]+", line) for s in spaces}
    for file, full, *_ in models:
        if not library(full) and any(full.startswith(s) and full[len(s) :] in helpers for s in spaces):
            print("lacking", file, full)
    for name, (path, _, _) in twins.items():
        if library(name) != name and (library(name) or not name.startswith("Rust.")):  # a crate's model or helper in a folder of twins
            print("lacking", path.relative_to(rust), name)
    std = {full for p in rust.glob("Std/**/*.lean") for full, kind, *_ in declared(p) if kind in ("def", "abbrev", "impl_def")}
    made = [p for p in rust.glob("*/**/*.lean") if not re.search(r"^Std/|/Models|ModelTest/", str(p.relative_to(rust)))]
    used = {w for p in made for w in re.findall(r"[\w.]+", unquoted(p.read_text(encoding="utf-8")))} & std
    assert used, "no call of a model was found"
    # The models of Debug give text that no translated code reads, and no code copies the inner type of a NonZero, so they have no case.
    for name in sorted(n for n in used - called if "fmt" not in n and "niche_types" not in n):
        print("lacking", twins[name][0].relative_to(rust), name)
