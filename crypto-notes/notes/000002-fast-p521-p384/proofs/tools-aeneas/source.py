#!/usr/bin/env python3
"""source.py CODE: refuses what could make another program of the crate under other targets, features or flags than those translated.
source.txt lists the lines that are allowed all the same, and the hashes of the files that choose by target, without their comment lines.
source.py CODE --write|--tied: also writes or compares translated.txt, the hashes of the files that were translated and of their translation."""
import glob, hashlib, os, re, sys
code, bad = sys.argv[1], []
listed = [l.rstrip("\n").split(" ", 1) for l in open(os.path.dirname(__file__) + "/source.txt") if l[0] != "#"]
pinned, allowed = {f: x for f, x in listed if re.fullmatch("[0-9a-f]{64}", x)}, [tuple(x) for x in listed]
WORDS = r"cfg\w*|\w*env|include\w*|\w*size_of\w*|\w*align_of\w*|offset_of|type_name\w*|type_id|TypeId|BITS|isize|target\w*|debug_assert\w*|Location|file|line|column|" \
        r"module_path|extern|crate_type|macro_rules|macro_use|path|std|alloc|feature|ffi|c_\w+|\w*asm|static|no_mangle|link\w*|export_name|used|\w*_detected|to_ne_bytes|from_ne_bytes|transmute\w*|unsafe|unsafe_code|concat\w*|stringify|f32|f64|Drop|mod"
PATHS = {"core::fmt::Display", "core::fmt::Formatter", "core::fmt::Result", "core::error::Error", "core::hint::black_box"}
NOT_CODE = r'//[^\n]*|b?"(?:[^"\\]|\\.)*"|b?\'(?:[^\'\\]|\\(?:x\w\w|u\{\w+\}|.))\''
tests = {"tests.rs", "checks.rs", "compares.rs", "steps.rs", "cases.rs", "cosim.rs", "kani.rs"}  # behind the listed lines of curve.rs
for path in sorted(glob.glob(code + "/rust/src/**", recursive=True)) + [code + "/Cargo.toml"]:
    f = os.path.basename(path)
    if os.path.isdir(path) and path.rstrip("/") == code + "/rust/src" or f in tests:
        continue
    if b"\r" in open(path, "rb").read():
        bad.append(f"{f} has a carriage return")
    if f.endswith(".rs") and any(x[0] != "/" and re.search(r"\n\s*//", x) for x in re.findall(NOT_CODE, open(path).read(), flags=re.S)):
        bad.append(f"{f} has a string with a line like a comment")
    if f in pinned or not f.endswith(".rs"):
        if pinned.get(f) != (now := hashlib.sha256(re.sub(rb"(?m)^\s*//.*\n", b"", open(path, "rb").read())).hexdigest()):
            bad.append(f"{f} {now}")
        continue
    text = open(path).read()
    bare = re.sub(NOT_CODE, lambda m: re.sub(r"[^\n]", " ", m[0]), text, flags=re.S)
    for line, tokens in zip(text.split("\n"), bare.split("\n")):
        odd = not line.lstrip().startswith("//") and re.search(r'\bcfg|\b[bc]?r#*"', line) or re.search(rf"\b(?:{WORDS})\b|/\*|\br#|\bb?r\"|[^\x00-\x7f]|usize\s*::|\bcore\b(?!::\w+::\w+)", tokens) or set(re.findall(r"core::\w+::\w+", tokens)) - PATHS
        if odd and (f, line.strip()) in allowed:
            allowed.remove((f, line.strip()))  # once each
        elif odd:
            bad.append(f"{f} {line.strip()}")
for f, l in ("x86_64.rs", "X86"), ("aarch64.rs", "A64"):  # the machines, as the join names them
    rust = re.search(r"machines!\([^;]*?\),\s*([\w\s]+)\);", open(f"{code}/rust/src/{f}").read())[1].split()
    lean = re.search(r"def kinds.*", open(os.path.dirname(__file__) + f"/../NistP/Small/Aeneas/Join/Served{l}.lean").read())[0]
    if sorted(zip(rust[1::2], rust[::2])) != sorted(re.findall(r'\("(\w+)",[^()]*\.(\w+)\)', lean)):
        bad.append(f"{f} machines!")
bad += [f + " exists" for f in ("build.rs", ".cargo", "rust-toolchain", "rust-toolchain.toml") if os.path.exists(f"{code}/{f}")]
if sys.argv[2:]:
    here = os.path.dirname(os.path.abspath(__file__))
    files = [f for f in sorted(glob.glob(code + "/rust/src/*")) if os.path.basename(f) not in tests] + [f"{here}/../Fastp/{f}.lean" for f in ("Types", "Funs", "Steps")]
    text = "".join(f"{hashlib.sha256(open(f, 'rb').read()).hexdigest()}  {os.path.basename(f)}\n" for f in files)
    if sys.argv[2] == "--write":
        open(here + "/translated.txt", "w").write(text)
    elif text != open(here + "/translated.txt").read():
        bad.append("translated.txt names other files")
sys.exit("\n".join(bad) or None)
