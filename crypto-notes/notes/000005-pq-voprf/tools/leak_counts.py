#!/usr/bin/env python3
"""leak_counts.py: checks that Aeneas keeps what the traces of lean/Meta/Instrument.lean are read from.

Run after translate.sh. Aeneas drops dead code that cannot fail. So Charon's output is translated once more, with a numbered
call of an unknown function at the head of every arm of every switch, and with unknown functions in place of the library
functions outside AS_IS. Unknown functions can fail, so Aeneas keeps them. Every number must appear, and without the added calls
the text must be that of target/raw (tied to Gen by raw.py). Aeneas also makes one call of two equal ones. So where a body calls
a function more than once, each call goes to an unknown copy of its own, except in the places of tools/merged.list.
This leaves out arithmetic, indexing and the other functions of AS_IS that do not allocate, copy or compare: of equal ones, a trace shows the first. The calls of public_*, also in the untranslated crates, are those of tools/public.list.
Drops are not checked. The source avoids forms whose size or timing the traces do not see.
"""
import hashlib
import itertools
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

from extract import AENEAS, BIN, PINS, only_code

ROOT = Path(__file__).resolve().parent.parent
BANNED = {r"\b(Vec|Box)\s*(::)?<\s*\(?\s*&|\[\s*&[^\]]*;": "references in a vector, box or array",
          r"&'\w+ mut\b": "a named mutable borrow", r"#\[repr": "repr", r"\bfn\s+\w*_loop": "a function named like a loop", r"\bassert\w*!": "assert",
          r"arm_mark|_kept": "a name that this tool uses", r"\brepeat\b": "repeat, which Aeneas reads as [x; n]"}
# The first line can fail in Aeneas's library too; the second takes a fixed time.
AS_IS = (r"[\w:]+::index(_mut)?|alloc::vec::(push|clone|extend_from_slice|resize|from_elem)|alloc::slice::to_vec|core::slice::(copy_from_slice|fill|split_at(_mut)?)|core::array::clone|core::result::(branch|from_residual)|core::fmt::\w+"
         r"|alloc::vec::(new|len|deref(_mut)?)|alloc::boxed::new|core::slice::len|core::array::(repeat|as_(mut_)?slice)|core::option::is_(some|none)|core::result::is_ok|core::mem::replace|core::num::(wrapping_(add|sub|mul)|(to|from)_[bl]e_bytes)|core::clone::impls::clone|core::cmp::impls::eq")
# Of these, the ones that allocate, copy or compare. Aeneas erases boxes.
COPIES = r"alloc::vec::(push|clone|extend_from_slice|resize|from_elem)|alloc::slice::to_vec|core::slice::(copy_from_slice|fill)|core::array::clone|core::cmp::impls::eq"
MERGED = {tuple(l.split()[:3]) for l in (ROOT / "tools/merged.list").read_text().splitlines() if l and l[0] != "#"}
bad, used = [], set()


def nodes(x, skip="on_unwind"):
    """The objects inside x, apart from unwinding paths."""
    if isinstance(x, dict):
        yield x
        for k, v in x.items():
            if k != skip:
                yield from nodes(v, skip)
    elif isinstance(x, list):
        for v in x:
            yield from nodes(v, skip)


path = lambda f: "::".join(x["Ident"][0] for x in f["item_meta"]["name"] if "Ident" in x)
callee = lambda n: n["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Fun")


def excused(*line):
    used.add(line := tuple(map(str, line)))
    return line in MERGED


def mark(d, bodies):
    """Changes d as said above. Gives the function of each number, the last parts of the replaced names, and the function of each copy."""
    fresh, where, me = itertools.count(10**8), [], len(d["fun_decls"])
    value = lambda x: {"Value": [next(fresh), x]}
    again = lambda span: {"Deduplicated": span["Value"][0]} if "Value" in span else span
    none = {"regions": [], "types": [], "const_generics": [], "trait_refs": []}
    u32 = lambda: value({"Scalar": {"Integer": {"Unsigned": "U32"}}})
    unit = lambda: value({"Adt": {"id": 0, "generics": none, "builtin": "Tuple"}})
    called, calls = set(), []
    for f in bodies:
        s = f["body"]["Structured"]
        var = len(s["locals"]["locals"])
        s["locals"]["locals"].append({"index": var, "name": None, "span": again(s["span"]), "ty": unit()})
        steps = list(nodes(s["body"]))
        called |= {callee(n) for n in steps if "Call" in n}
        calls.append((f, [n for n in steps if "Call" in n]))
        if any(n["BinaryOp"][0].get(op, "Panic") != "Panic" for n in steps if isinstance(n.get("BinaryOp", [0])[0], dict) for op in ("Div", "Rem", "Shl", "Shr")):
            bad.append(f"{path(f)}: a division or shift that cannot fail")
        for arm in [a for n in steps if "Switch" in n for a in n["Switch"]["branches"]]:
            line = lambda kind: {"span": again(arm["span"]), "id": next(fresh), "kind": kind, "comments_before": []}
            call = {"func": {"Regular": {"kind": {"Fun": me}, "generics": none}},
                    "args": [{"Const": value([{"Integer": {"Unsigned": ["U32", str(len(where))]}}, u32()])}],
                    "dest": {"kind": {"Local": var}, "ty": unit()}}
            unwind = {"span": again(arm["span"]), "id": next(fresh), "statements": [line("UnwindResume")]}
            arm["statements"][:0] = [line({"StorageLive": var}), line({"Call": {"call": call, "on_unwind": unwind}}), line({"StorageDead": var})]
            where.append(path(f))
    kept = set()
    for f in filter(None, d["fun_decls"]):
        if f["def_id"] in called and not path(f).startswith("sylvanite_") and not re.fullmatch(AS_IS, path(f)):
            kept.add(path(f).split("::")[-1])
            for name in [f["item_meta"]["name"]] + [e["value"] for e in d["item_names"] + d["short_names"] if e["key"] == {"Fun": f["def_id"]}]:
                name[-1]["Ident"][0] += "_kept"
    name = [{"Ident": ["arm_mark", 0]}, {"Ident": ["arm", 0]}]
    span = {"Untagged": {"data": {"file_id": 0, "beg": {"line": 1, "col": 0}, "end": {"line": 1, "col": 0}}, "generated_from_span": None}}
    d["fun_decls"].append({
        "def_id": me, "item_meta": {"name": name, "span": span, "source_text": None, "attr_info": {"attributes": [], "inline": None, "rename": None, "public": True},
                                    "is_local": False, "opacity": "Foreign", "lang_item": None, "diagnostic_item": None},
        "generics": {k: [] for k in "regions types const_generics trait_clauses regions_outlive types_outlive trait_type_constraints".split()},
        "signature": {"is_unsafe": False, "abi": "Rust", "is_variadic": False, "inputs": [u32()], "output": unit()}, "src": "Normal", "body": "Opaque"})
    d["item_names"].append({"key": {"Fun": me}, "value": name})
    d["short_names"].append({"key": {"Fun": me}, "value": name[1:]})
    d["ordered_decls"].insert(0, {"Fun": {"NonRec": me}})
    known = lambda x: (again(x) if list(x) == ["Value"] else {k: known(v) for k, v in x.items()}) if isinstance(x, dict) else [*map(known, x)] if isinstance(x, list) else x
    bad.extend("recursion, for which calls have no copies" for x in d["ordered_decls"] if "Rec" in x.get("Fun", ()) or "Mixed" in x)
    after, copies = {x["Fun"]["NonRec"]: [x] for x in d["ordered_decls"] if "NonRec" in x.get("Fun", ())}, {}
    trait = {v[0]: v[1]["trait_decl_ref"]["skip_binder"]["id"] for n in nodes(d, None) if isinstance(v := n.get("Value"), list) and "trait_decl_ref" in v[1]}
    for f, sites in calls:
        count = Counter(map(callee, sites))
        # A method of a type parameter has no copy.
        methods = Counter((trait[again(t[0])["Deduplicated"]], t[1]) for n in sites if (t := n["Call"]["call"]["func"].get("Regular", {}).get("kind", {}).get("Trait")))
        bad.extend(f"{path(f)}: calls a method of a type parameter {k} times: read the translation, then list it in tools/merged.list"
                   for k in methods.values() if k > 1 and not excused(path(f), "method", k))
        for n in sites:
            g = callee(n) in after and d["fun_decls"][callee(n)]
            if g and count[g["def_id"]] > 1 and not excused(path(f), path(g), count[g["def_id"]]) and (
                    re.fullmatch(COPIES + r"|sylvanite_.*", path(g)) or not re.fullmatch(AS_IS, path(g))):
                new = known({**g, "def_id": len(d["fun_decls"]), "src": "Normal", "body": "Opaque"})
                new["item_meta"] |= {"name": [{"Ident": ["arm_mark", 0]}, {"Ident": [f"copy{new['def_id']}", 0]}], "is_local": False, "opacity": "Foreign"}
                d["fun_decls"].append(new)
                d["item_names"].append({"key": {"Fun": new["def_id"]}, "value": new["item_meta"]["name"]})
                d["short_names"].append({"key": {"Fun": new["def_id"]}, "value": new["item_meta"]["name"][1:]})
                after[g["def_id"]].append({"Fun": {"NonRec": new["def_id"]}})
                n["Call"]["call"]["func"]["Regular"]["kind"]["Fun"], copies[new["def_id"]] = new["def_id"], g["def_id"]
    kept |= {path(d["fun_decls"][g]).split("::")[-1] for g in copies.values() if re.fullmatch(COPIES, path(d["fun_decls"][g]))}
    d["ordered_decls"] = [y for x in d["ordered_decls"] for y in after.get(x.get("Fun", {}).get("NonRec"), [x])]
    return where, kept, copies


def aeneas(llbc):
    """Funs.lean for this crate. check.sh does not use the cache."""
    key = hashlib.sha256(repr([llbc, PINS["aeneas"], AENEAS]).encode()).hexdigest()
    with tempfile.TemporaryDirectory() as work:
        if subprocess.run([ROOT / "tools/lk", "translation", "get", key, work]).returncode:
            Path(work, "crate.llbc").write_text(llbc)
            r = subprocess.run([BIN / "aeneas", "crate.llbc", *AENEAS], cwd=work, capture_output=True, text=True)
            if r.returncode:
                sys.exit(re.sub(r"(Called from|Re-raised at) .*\n", "", r.stdout + r.stderr)[-2000:] + "\nleak_counts: Aeneas failed on the marked crate")
            Path(work, "crate.llbc").unlink()
            subprocess.run([ROOT / "tools/lk", "translation", "put", key, work], check=True)
        return Path(work, "Funs.lean").read_text()


def words(text, kept):
    """The items by their comments, without layout, added calls, the allocator and the signs that tell whether a step can fail."""
    out = {}
    for c in re.split(r"^(?=/-- )", text, flags=re.M)[1:]:
        head, _, code = c.partition("-/")
        code = re.sub(r"arm_mark\.arm\s+\d+#u32|[()]", " ", code).replace("_kept", "").replace("←", ":=").split()
        out[head] = [last if (last := w.split(".")[-1]) in kept else w for w in code if w not in ("do", "ok", "lift", "Global", "core.core.clone.CloneGlobal")]
    return out


def check(crate):
    for p in sorted((ROOT / "code" / crate / "src").rglob("*.rs")):
        code = only_code(p).partition("#[cfg(test)]")[0]
        bad.extend(f"{p.relative_to(ROOT)}:{code.count(chr(10), 0, m.start()) + 1}: {why}"
                   for r, why in BANNED.items() for m in re.finditer(r, code))
    raw = ROOT / "target/raw" / crate
    top = json.loads((raw / "crate.llbc").read_text())
    d = top["translated"]
    funs = {f["def_id"]: f for f in d["fun_decls"] if f}
    marks = {i for i, g in funs.items() if re.fullmatch("sylvanite_ct::public(64|_bool|_slice)", path(g))}
    bodies = [f for f in funs.values() if f["item_meta"]["is_local"] and isinstance(f["body"], dict) and "Builtin" not in f["item_meta"]["name"][-1]]
    for f in bodies:
        file = d["files"][f["item_meta"]["span"]["Untagged"]["data"]["file_id"]]["name"]["Local"]
        sites[f"{crate}/{Path(file).name}", path(f).split("::")[-1]] += sum(callee(n) in marks for n in nodes(f["body"]) if "Call" in n)
    where, kept, copies = mark(d, bodies)
    text = aeneas(json.dumps(top, separators=(",", ":")))
    lean = {f["def_id"]: f["lean_name"].removeprefix(d["crate_name"] + ".") for f in json.loads((raw / "translation.json").read_text())["functions"] if "loop" not in f}
    text = re.sub(r"arm_mark\.copy(\d+)", lambda m: lean.get(g := copies[int(m[1])]) or path(funs[g]).split("::")[-1].removesuffix("_kept"), text)
    seen = set(re.findall(r"arm_mark\.arm\s+(\d+)#u32", text))
    bad.extend(sorted({f"{f}: an arm is not translated" for i, f in enumerate(where) if str(i) not in seen}))
    have, want = words((raw / "Funs.lean").read_text(), kept), words(text, kept)
    bad.extend(f"{crate}: {k[4:].split(']')[0]}]: Aeneas drops a branch or a call that a trace would show"
               for k in sorted(have | want) if have.get(k) != want.get(k))


sites = Counter()
with ThreadPoolExecutor(4) as pool:
    list(pool.map(check, (ROOT / "tools/verified-crates").read_text().split()))
for p in sorted(ROOT.glob("code/*/src/**/*.rs")):
    crate, code = p.relative_to(ROOT).parts[1], only_code(p)
    if crate != "ct" and re.search(r"sylvanite_ct\s*(::\s*(check|\*|\w+\s+as\b|\{[^;]*(\bcheck\b|\bas\b|\bself\b))|as\b|;)", code):
        bad.append(f"{p.relative_to(ROOT)}: import public_* by name; nothing else of code/ct may mark values")
    for m in re.finditer(r"\bpublic(64|_bool|_slice)\b", code) if crate in ("sylvanite", "wasm") else ():
        sites[f"{crate}/{p.name}", ["-", *re.findall(r"\bfn (\w+)", code[:m.start()])][-1]] += 1
listed = Counter(tuple(l.split()[:2]) for l in (ROOT / "tools/public.list").read_text().splitlines() if l and l[0] != "#")
bad += [f"{f}: {fn}: {sites[f, fn]} calls of public_*, {listed[f, fn]} in tools/public.list"
        for f, fn in sorted(sites | listed) if sites[f, fn] != listed[f, fn]]
bad += [f"tools/merged.list: no such calls: {' '.join(l)}" for l in MERGED - used]
print("\n".join(bad) or "leak_counts: OK")
sys.exit(bool(bad))
