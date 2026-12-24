#!/usr/bin/env python3
"""cargo_test.py CRATE FILE...  runs these files of tests of a crate of this workspace, for the rows of reference.py whose
second program is in Rust. Cargo obeys .cargo/config.toml in each folder above the one in which it starts, so it starts
where no other user can write. It builds under this workspace, since the tests hold the paths of their files."""
import os
import subprocess
import sys
import tomllib
from pathlib import Path

code = Path(__file__).resolve().parents[1]
cache = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "threshold-ml-dsa"
cache.mkdir(parents=True, exist_ok=True)
channel = tomllib.loads((code / "rust-toolchain.toml").read_text())["toolchain"]["channel"]
env = dict(os.environ, RUSTUP_TOOLCHAIN=channel, CARGO_TARGET_DIR=str(code / "target"), CARGO_BUILD_BUILD_DIR=str(code / "target"))
line = ["cargo", "test", "--locked", "-q", "--manifest-path", str(code / "Cargo.toml"), "-p", sys.argv[1]]
sys.exit(subprocess.run(line + [word for test in sys.argv[2:] for word in ("--test", test)], cwd=cache, env=env).returncode)
