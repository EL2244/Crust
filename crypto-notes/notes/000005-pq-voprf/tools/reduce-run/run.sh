#!/bin/sh
# run.sh [SUITE..]: runs the reductions of code/reduce against toy adversaries, on a copy of the core whose hash calls go to the table.
# ONLY names the programs to run.
# Grinding is cut to 6 bits unless FULL is set (then a game takes minutes and several GB).
set -e
cd "$(dirname "$0")/../.."
W=target/reduce-run
rm -rf "$W"/ct "$W"/core "$W"/reduce "$W"/src; mkdir -p $W/src
cp -r code/ct code/core code/reduce $W/
mkdir $W/src/bin; cp tools/reduce-run/*.rs $W/src/bin/; mv "$W"/src/bin/main.rs "$W"/src/; rm "$W"/src/bin/oracle.rs
python3 - $W <<'E'
import os, re, sys, shutil
from pathlib import Path
w = Path(sys.argv[1])
src = w / "core/src"
lib = (src / "lib.rs").read_text().replace("#![no_std]", "#![allow(unused)]")
shutil.copy("tools/reduce-run/oracle.rs", src / "sponge.rs")
if "FULL" not in os.environ:
    s = src / "suites.rs"
    s.write_text(re.sub(r"grind: \d+", "grind: 6", s.read_text()))
(src / "lib.rs").write_text(lib)
(w / "Cargo.toml").write_text('''[package]
name = "reduce-run"
version = "0.0.0"
edition = "2024"
[dependencies]
sylvanite-core = { path = "core" }
sylvanite-reduce = { path = "reduce" }
sylvanite-ct = { path = "ct" }
[workspace]
members = ["ct", "core", "reduce"]
''' + re.search(r"\[workspace.package\].*?\n\n", Path("Cargo.toml").read_text(), re.S)[0] + '''[workspace.dependencies]
sylvanite-ct = { path = "ct" }
sylvanite-core = { path = "core" }
[profile.release]
overflow-checks = true
''')
E
cd "$W"; cargo build -q --release --bins
for b in ${ONLY:-reduce-run $(ls src/bin | sed 's/\.rs$//')}; do cargo run -q --release --bin $b -- "$@"; done
