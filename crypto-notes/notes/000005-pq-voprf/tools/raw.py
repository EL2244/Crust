#!/usr/bin/env python3
"""raw.py: checks lean/Sylvanite/Gen against the unedited output of Charon and Aeneas, which extract.py keeps in target/raw.

1. The Rust stays in the subset for which the translation and the library models were tested,
   and Aeneas's files use the syntax of tools/syntax.allow only. Gen uses the syntax of these files and that of LAYOUT only,
   and its items have Aeneas's text, which tools/coverage and tools/do read.
2. Lean compiles these files in tools/jail, with one line of Gen's header added (attribute [-instance] optionCoe),
   and tools/Raw.lean checks that Gen defines the same constants by the same terms.
3. Each Lean function mentions the functions and constants that Charon resolved in its Rust body, and no others,
   and binds no variable with the name of a module or item that it mentions.
   This catches a name that Lean reads as another item than the one Aeneas meant.
"""

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from extract import other_text

ROOT = Path(__file__).resolve().parent.parent
RAW, LK = ROOT / "target/raw", ROOT / "tools/lk"
INSTANCES = [f"sylvanite_core.{c}=sylvanite_core.{i}" for c, i in
             [("Perm", "Perm.keccak_rs=sylvanite_core.keccak,OTHER"), ("Hasher", "Hasher.sponge_rs=sylvanite_core.sponge"), ("HashState", "Hasher.toHashState")]]
FILES = ["TypesExternal", "Types", "FunsExternal", "Funs"]
name = lambda x: "::".join(p["Ident"][0] if "Ident" in p else "_" for p in x["item_meta"]["name"])
glue = lambda x: "Builtin" in x["item_meta"]["name"][-1]  # made by the compiler: code that drops fields, tables of methods
derived = lambda x: {"Builtin": "AutomaticallyDerived"} in x["item_meta"]["attr_info"]["attributes"]


def libraries():
    path = subprocess.run([LK, "env", "printenv", "LEAN_PATH"], capture_output=True, text=True, check=True).stdout.strip()
    return ":".join(p for p in path.split(":") if not p.startswith(str(ROOT / "lean/.lake/build")))


# What translate.py adds to Aeneas's text: the header, the classes with their instances, and the proof argument of toStr.
LAYOUT = {"config kernel", "attribute reducible", "hygieneInfo"} | {f"Lean.Parser.{k}.{x}" for k, xs in {
    "Command": """attribute eraseAttr variable moduleDoc structure classTk extends structParent structFields structSimpleBinder optDeriving
        instance declSig whereStructInst""",
    "Term": """instBinder explicitBinder type typeSpec scoped attributes attrInstance attrKind structInstFields structInstField structInstLVal
        structInstFieldDef app paren hygienicLParen byTactic""",
    "Tactic": "tacticSeq tacticSeq1Indented rwSeq rwRuleSeq rwRule decide optConfig configItem posConfigItem"}.items() for x in xs.split()}


def check_syntax(crates, gen, path, pool):
    """Parses the files without running them. Besides what proofs may use, Aeneas's files declare the external items.
    Returns the faults of Gen, and stops at a fault of Aeneas's files."""
    run = lambda *a: subprocess.run(["lean", "--tstack=1000000", "--run", ROOT / "tools/Syntax.lean", *a], cwd=ROOT / "lean",
                                    env=dict(os.environ, LEAN_PATH=path), stdout=subprocess.PIPE, text=True, check=True).stdout.splitlines()
    files = [sorted(d.glob("*.lean")) for d in crates]
    *raw, ours = pool.map(lambda fs: run("list", "Aeneas", "--", "--", *fs), files + [gen])
    use = lambda l: l.partition(": ")[2]
    external = {"Lean.Parser.Command.axiom", *(f"Aeneas.Extract.rust{k}" for k in ("Const", "Fun", "TraitDecl", "TraitImpl", "Type"))}
    allow = set((ROOT / "tools/syntax.allow").read_text().splitlines()) - {""}
    bad = [l for ls in raw for l in ls if use(l) not in allow | external]
    bad += [l for l in run("imports", *sum(files, [])) if set(l.split()[1:]) - {"Init", "Aeneas", *(f"Crate.{f}" for f in FILES)}]
    if bad:
        print(*bad, sep="\n")
        sys.exit("raw: refused before compiling")
    known = allow & ({use(l) for ls in raw for l in ls} | LAYOUT)
    bad = [f"{l}: not the syntax of Aeneas" for l in ours if use(l) not in known]
    bad += other_text(ROOT)
    print(*bad, sep="\n", end="\n" * bool(bad))
    return len(bad)


def compile_crate(d, path):
    """Compiles d/X.lean as the module Crate.X that the files import; a template stands for itself."""
    out = d / "Crate"
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True, exist_ok=True)
    for f in FILES:
        src = next((p for p in (d / f"{f}.lean", d / f"{f}_Template.lean") if p.exists()), None)
        if src:
            # The one edit, as in the header of Gen.
            (out / f"{f}.lean").write_text(src.read_text().replace("\nset_option", "\nattribute [-instance] optionCoe\nset_option", 1))
            r = subprocess.run([ROOT / "tools/jail", out, "--", "lean", "--tstack=1000000", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-R", out.parent,
                            "-o", out / f"{f}.olean", out / f"{f}.lean"], cwd=ROOT / "lean",
                           env=dict(os.environ, LEAN_PATH=f"{path}:{out.parent}"))
            if r.returncode:
                sys.exit(f"raw: refused: Aeneas's {f}.lean for {d.name} does not compile on its own "
                         "(one cause: a provided method of a trait of another crate)")
    return out


def resolved(x, funs, consts):
    """The functions called and the constants read in a body of the .llbc file. Aeneas ignores drops and unwinding."""
    if isinstance(x, list):
        for v in x:
            resolved(v, funs, consts)
    elif isinstance(x, dict):
        for k, v in x.items():
            if k == "Fun" and isinstance(v, int):
                funs.add(v)
            elif k == "Global" and isinstance(v, dict):
                consts.add(v["id"])
            if k not in ("Drop", "on_unwind"):
                resolved(v, funs, consts)


# Statements, places and operations of the .llbc file that the subset allows. Arithmetic panics on overflow.
KINDS = set("""Assign Borrowck Break Call Continue Drop Loop Nop PlaceMention Return StorageDead StorageLive Switch Assert Abort SetDiscriminant
    Conditional Precise Fun Trait Global Local Projection Mut Shallow Shared TwoPhaseMut BuiltinOrAuto Clause ParentClause TraitImpl SelfId""".split())
OPS = ["BitAnd", "BitOr", "BitXor", "Eq", "Ne", "Ge", "Gt", "Le", "Lt", "Not"] + [{o: "Panic"} for o in "Add Sub Mul Div Rem Shl Shr Neg".split()]


TYPE, BOUND = ("ty", "types", "inputs", "output", "Alias", "Ref", "Slice", "RawPtr"), ("trait_refs", "trait_ref", "Trait", "TraitType", "ParentClause")


def shared(x, table):
    """The file writes a type or trait bound once, as Value [n, x], and then as Deduplicated n."""
    for v in x if isinstance(x, list) else x.values() if isinstance(x, dict) else []:
        shared(v, table)
    if isinstance(x, dict) and isinstance(v := x.get("Value"), list) and isinstance(v[1], dict) and "data" not in v[1]:
        table["trait_decl_ref" in v[1], v[0]] = v[1]
    return table


def nodes(x, table, key=None, seen=None):
    """The pairs (key, value) under x, through shared types and bounds. Aeneas ignores unwinding and drops."""
    seen = set() if seen is None else seen
    if isinstance(x, list):
        for i, v in enumerate(x):
            yield from nodes(v, table, "ty" if key == "Array" and i == 0 else key, seen)
    elif isinstance(x, dict):
        if "Deduplicated" in x and key in TYPE + BOUND and (at := (key in BOUND, x["Deduplicated"])) not in seen:
            seen.add(at)
            yield from nodes(table.get(at), table, key, seen)  # bool-like types written as plain strings are not in the table
        for k, v in x.items():
            if k not in ("on_unwind", "Drop"):
                yield k, v
                yield from nodes(v, table, k, seen)


def outside(x, table):
    mutable = lambda t: any(k == "Ref" and isinstance(v, list) and v[2] == "Mut" for k, v in nodes(t, table, "ty"))
    for k, v in nodes(x, table):
        if k == "kind" and isinstance(v, (str, dict)) and (kind := v if isinstance(v, str) else next(iter(v))) not in KINDS:
            yield kind
        if k in ("BinaryOp", "UnaryOp") and v[0] not in OPS and not (isinstance(v[0], dict) and set(v[0].get("Cast", "")) == {"Scalar"}):
            yield str(v[0])[:40]
        if k in ("RawPtr", "Float", "FnPtr", "FnDef", "DynTrait", "Dynamic", "UndefinedBehavior", "NullaryOp"):
            yield k
        # Mutable borrows are arguments and results only.
        if isinstance(v, dict) and v.get("builtin") != "Tuple" and mutable(v.get("generics", {}).get("types")):
            yield "&mut as a type argument"
        if k in ("Struct", "Enum", "Alias") and mutable(v):
            yield "&mut in a field"


WORDS, WIDTH, ARGUMENT = 1 << 14, 64, 128


def large(llbc, table):
    """A trace counts the copy of a value as one step, so a value has at most WORDS scalars. A const parameter is at most WIDTH.
    A type argument of a function or impl has about ARGUMENT scalars at most, which is also what a type parameter counts."""
    consts = {v[0]: v[1][0] for k, v in nodes(llbc, {}) if k == "Value" and isinstance(v, list) and isinstance(v[1], list)}
    def length(c):
        c = consts[c["Deduplicated"]] if "Deduplicated" in c else c["Value"][1][0]
        return int(c["Integer"]["Unsigned"][1]) if "Unsigned" in c.get("Integer", ()) else WIDTH if "Var" in c else 0 if "Integer" in c or "Bool" in c else WORDS + 1
    def size(t, args, above=(), free=ARGUMENT):
        t = table.get((False, t["Deduplicated"])) if "Deduplicated" in t else t["Value"][1] if "Value" in t else t
        if not isinstance(t, dict):
            return 1
        if "Array" in t:
            return length(t["Array"][1]) * size(t["Array"][0], args, above, free)
        if "TypeVar" in t:
            return args[i] if (i := t["TypeVar"].get("Free", len(args))) < len(args) else free
        if "Adt" not in t:
            return 1
        own = [size(x, args, above, free) for x in t["Adt"]["generics"]["types"]]
        if t["Adt"]["builtin"] == "Tuple":
            return sum(own)
        i = t["Adt"]["id"]
        kind = llbc["type_decls"][i]["kind"] if isinstance(i, int) and i not in above else "Opaque"
        fields = lambda fs: sum(size(x["ty"], own, above + (i,)) for x in fs)
        return fields(kind["Struct"]) if "Struct" in kind else 1 + max(map(fields, (v["fields"] for v in kind["Enum"])), default=0) if "Enum" in kind else 1
    yield from (f"a value of {n} scalars" for (bound, _), t in table.items() if not bound and (n := size(t, [])) > WORDS)
    ours = lambda decls, i: isinstance(i, int) and name(llbc[decls][i]).startswith("sylvanite")
    for k, v in nodes(llbc, {}):
        kind = v.get("kind") if isinstance(v, dict) and isinstance(v.get("kind"), dict) else {}
        impl = kind.get("TraitImpl", {})
        for x in [v] * (k == "Adt" and isinstance(v, dict) and ours("type_decls", v["id"]) or "generics" in (v if kind else ()) and (ours("fun_decls", kind.get("Fun")) or "Trait" in kind)) + [impl] * ours("trait_impls", impl.get("id")) + [
                v["skip_binder"] for _ in range(k == "trait_decl_ref") if ours("trait_decls", v["skip_binder"]["id"])]:
            yield from (f"the const parameter {length(c)}" for c in x["generics"]["const_generics"] if length(c) > WIDTH)
            yield from (f"a type argument that is large or repeats a type parameter" for t in x["generics"]["types"] * (k != "Adt")
                        if size(t, []) > ARGUMENT + min(size(t, [], free=0), 16))


def check_subset(d):
    llbc = json.load(open(next(d.glob("*.llbc"))))["translated"]
    table = shared(llbc, {})
    local = lambda k: [x for x in llbc[k] if x and x["item_meta"]["is_local"] and not glue(x)]
    # Derived Debug uses dyn. Formatting is not modelled, and only panics use it.
    debug = lambda f: name(f).endswith("::fmt") and "TraitImpl" in f["src"] and derived(llbc["trait_impls"][f["src"]["TraitImpl"]["impl_ref"]["id"]])
    bad = [f"{name(f)}: {sorted(s)}" for f in local("fun_decls") if not debug(f) and (s := set(outside([f["generics"], f["signature"], f["body"]], table))) or f["signature"]["is_unsafe"]]
    bad += [f"{name(t)}: {sorted(s)}" for t in local("type_decls") if (s := set(outside(t["kind"], table)))]
    # Fields have names.
    bad += [f"{name(t)}: give the fields names" for t in local("type_decls") if any(x["is_positional"] for x in t["kind"].get("Struct", ()))]
    bad += [f"the file name {f!r}" for x in llbc["files"] for f in x["name"].values() if not re.fullmatch(r"[a-z0-9_/]+\.rs", f, re.A)]
    for i in local("trait_impls"):
        trait = name(llbc["trait_decls"][i["impl_trait"]["id"]])
        if s := set(outside({"impl": i["impl_trait"]}, table)):
            bad.append(f"{name(i)}: {sorted(s)}")
        # Comparisons are derived.
        if trait.startswith("core::cmp::") and not derived(i):
            bad.append(f"{name(i)}: derive {trait}")
        # No Drop, and Clone returns its argument.
        text = " ".join((i["item_meta"]["source_text"] or "").split())
        if trait == "core::ops::drop::Drop" or trait == "core::clone::Clone" and not (
                derived(i) or re.fullmatch(r"impl[^{]*{ (#\[inline(\(always\))?\] )?fn clone\(&self\) -> \w+ { \*self } }", text)):
            bad.append(f"{name(i)}: impl {trait}")
    bad += sorted(set(large(llbc, table)))
    # Aeneas does not escape a quotation mark, so the rest of the string would be read as Lean: strings keep to a plain alphabet.
    bad += [f"the string or character {v!r}" for k, v in nodes(llbc, {}) if k == "Char" and isinstance(v, str) or k == "Str" and isinstance(v, str) and not re.fullmatch(r"[\w ,.:;-]*", v, re.A)]
    # Nesting stops before column 60.
    bad += [f"{p.name}: nested too deeply" for p in d.glob("*.lean") if re.search(r"^ {60}", p.read_text(), re.M)]
    for b in bad:
        print(f"outside the subset: {b}")
    return len(bad)


# The first parts of the library names that Aeneas prints.
ROOTS = set("""core alloc Aeneas Std Array Slice SharedArray SharedSlice Global Str Result Option Bool Unit Type ControlFlow Error UScalar IScalar Usize Isize U8 U16 U32 U64 U128
    I8 I16 I32 I64 I128 ok fail lift loop massert uncurry read_discriminant cont done some none panic toStr decide true false""".split())


def check_calls(d, rust):
    uses = {w[0]: w[1:] for l in open(d / "Crate/uses") if (w := re.sub("[«»]", "", l).split())}
    llbc = json.load(open(next(d.glob("*.llbc"))))["translated"]
    names = json.load(open(d / "translation.json"))
    fun = {f["def_id"]: f["lean_name"] for f in names["functions"] if "loop" not in f}
    const = {g["def_id"]: g["lean_name"] for g in names["globals"]}
    items = set(fun.values()) | set(const.values())
    parts = defaultdict(set)
    for f in names["functions"]:
        if not f["is_opaque"]:
            parts[f["def_id"]].add(f["lean_name"])
    for g in filter(None, llbc["global_decls"]):
        funs = set()
        resolved(g, funs, set())
        if g["def_id"] in const and g["item_meta"]["is_local"]:
            (init,) = funs
            parts[init], fun[init] = {const[g["def_id"]]}, const[g["def_id"]]
    bad = 0
    # A Lean name stands for one Rust item in all crates.
    for x in (x for k in ("functions", "globals", "types", "trait_decls", "trait_impls") for x in names[k]):
        lean = re.sub(r"^\w+\.(?=sylvanite_)", "", x["lean_name"])
        if re.search(r"\.(_|(eq|match|proof|omega)_[\d_]*(\.|$)|instDiscriminant|noConfusion)", lean):
            bad += 1
            print(f"{lean}: Lean keeps such names for itself")
        if rust.setdefault(lean, x["rust_name"]) != x["rust_name"]:
            bad += 1
            print(f"{lean} names both {rust[lean]} and {x['rust_name']}")
    # The flag -filter-trait-methods must not have dropped a method that the crate defines.
    for i in names["trait_impls"]:
        for m in llbc["trait_impls"][i["def_id"]]["methods"] if i["is_local"] else []:
            f = m and llbc["fun_decls"][m["skip_binder"]["id"]]
            if f and "TraitImpl" in f["src"] and fun.get(f["def_id"]) not in uses[i["lean_name"]]:
                bad += 1
                print(f"{i['lean_name']} leaves out {name(f)}")
    for f in filter(None, llbc["fun_decls"]):
        if f["item_meta"]["is_local"] and f["def_id"] not in parts and not glue(f):
            bad += 1
            print(f"not translated: {name(f)}")
    for i, lean in parts.items():
        funs, consts = set(), set()
        resolved(llbc["fun_decls"][i]["body"], funs, consts)
        want = {fun[j] for j in funs if j in fun} | {const[j] for j in consts if j in const}
        have = {n for p in lean for n in uses[p] if n in items}
        if want != have:
            bad += 1
            print(f"{fun[i]}: only in Rust: {sorted(want - have)}, only in Lean: {sorted(have - want)}")
    # Variables and fields have names of their own.
    inside = lambda n: n.replace("«", "").replace("»", "").removeprefix(llbc["crate_name"] + ".")
    known = {inside(x["lean_name"]) for k in ("functions", "globals", "types", "trait_decls", "trait_impls") for x in names[k]}
    bound = {inside(w[0]): set(w[1:]) for l in open(d / "Crate/binders") if (w := re.sub("[«»]", "", l).split())}
    for item in re.split(r"^/-- .*?-/", (d / "Types.lean").read_text() + (d / "Funs.lean").read_text(), flags=re.M | re.S):
        for kind, n, code in re.findall(r"\b(def|structure|inductive)\s+(\S+)(.*)", inside(item), re.S):
            for x in bound[n]:
                after = code.partition(f"\n  {x} : ")[2].partition("\n")[2] if kind == "structure" and f"\n  {x} : " in code else code
                if x in ROOTS and (kind == "def" or re.search(rf"(?<![\w.]){x}\b", after)) or any(m[:k] in known for m in re.findall(rf"(?<![\w.]){x}\.[\w.]+", after) for k in range(len(x), len(m) + 1) if m[k:k + 1] in ("", ".")):
                    bad += 1
                    print(f"{n}: the variable {x} has the name of a module or item")
    print(f"raw: {d.name}: {len(parts)} items compared, {bad} faults")
    return bad


def main():
    crates = [RAW / c for c in (ROOT / "tools/verified-crates").read_text().split()]
    gen = ROOT / "lean/Sylvanite/Gen"
    # Not run again on the same inputs unless LK_OFFLINE is set, as in check.sh.
    inputs = [p for d in crates for p in d.glob("*.*")] + [*gen.rglob("*.lean"), *gen.parent.glob("TCB/Model/**/*.*"), *ROOT.glob("tools/[Rr]aw.*"), *ROOT.glob("tools/[Ss]yntax.*"), ROOT / "tools/jail", ROOT / "tools/extract.py"]
    key, stamp = hashlib.sha256(repr([(p, p.read_bytes()) for p in sorted(inputs)]).encode()).hexdigest(), RAW / "accepted"
    if stamp.exists() and stamp.read_text() == key and "LK_OFFLINE" not in os.environ:
        return
    path = [libraries()] * len(crates)
    with ThreadPoolExecutor() as pool:
        if sum(map(check_subset, crates)):
            sys.exit("raw: refused before compiling")
        bad = check_syntax(crates, sorted(gen.rglob("*.lean")), path[0], pool)
        dirs = list(pool.map(compile_crate, crates, path))
    mods = sorted(".".join(p.relative_to(ROOT / "lean").with_suffix("").parts) for d in (gen, gen.parent / "TCB/Model") for p in d.rglob("*.lean"))
    if len(set(mods)) != len(mods):
        sys.exit("raw: refused: a file of Gen that is not a module")
    subprocess.run([LK, "build", *mods], check=True, stdout=subprocess.DEVNULL)
    # Other crates than core call the permutation itself.
    instances = [i.replace(",OTHER", "".join(",sylvanite_" + c.name.replace("-", "_") for c in crates[1:])) for i in INSTANCES]
    bad += subprocess.run([LK, "env", "lean", "--tstack=1000000", "--run", ROOT / "tools/Raw.lean", *dirs, "--", *mods, "--", *instances]).returncode
    rust = {}
    bad += sum(check_calls(d, rust) for d in crates)
    if bad:
        sys.exit("raw: refused")
    stamp.write_text(key)


main()
