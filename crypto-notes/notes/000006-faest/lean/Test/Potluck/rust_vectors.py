"""usage: rust_vectors.py OUTDIR RUSTDIR
Builds dump.rs against a private copy of the Rust implementation and writes OUTDIR/rust.json (signatures)
and tables.json (the constants of the CRT tables, little-endian)."""
import json, os, re, shutil, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.abspath(sys.argv[1]); SRC = OUT + "/rust"
run = lambda *a: subprocess.check_output(a, cwd=SRC, text=True)
shutil.copytree(sys.argv[2], SRC, dirs_exist_ok=True, ignore=shutil.ignore_patterns("target"))
shutil.copy(HERE + "/dump.rs", SRC + "/crates/tf-cli/examples")
def dump(name): return dict(line.split(" ") for line in run("cargo", "run", "-q", "--release", "-p", "tf-cli", "--example", "dump", name).splitlines())
def save(name, v): json.dump(v, open(f"{OUT}/{name}.json", "w"), default=bytes.hex)

SETS = ["EM-128f", "128f", "EM-128s", "128s"]
save("rust", [dict(set=s, **dump(s)) for s in SETS for _ in range(2)])
def words(s): return re.findall("0x([0-9a-f]+)", open(f"{SRC}/crates/faest/tables/128-{'17-8' if s[-1] == 'f' else '11-7'}.rs").read())
save("tables", [dict(set=s, file=b"".join(bytes.fromhex(w)[::-1] for w in words(s))) for s in SETS])
