#!/usr/bin/env python3
"""moved.py FOLDER [PATTERN]  runs the campaigns of the crates, or of those whose name fits, with moved.rs in their place.

It needs rsync. FOLDER takes a copy of the source and the build. The script runs each file of tests that is named hostile, and in other files
each test that calls a campaign, on default features and without ignored tests. It leaves out aggregate, experiments, prototypes
and the harness. A campaign makes at most 300 moves. Each line gives a crate and a file, the campaigns, the moves that were made
and that exist, the tests that failed, and the steps at which a move went unseen. A test fails after its campaign if it reads
the report, and in it if the honest run does not repeat, which the line says. Four files named hostile alter bytes by their own
means and call no campaign, so their lines read "no campaign ended". moved.out holds the lines of a full run."""
import json
import os
import re
import subprocess
import sys
import tomllib
from pathlib import Path

here = Path(__file__).resolve().parent
note, work = here.parents[3], Path(sys.argv[1]).resolve()
work.mkdir(parents=True, exist_ok=True)
part = tomllib.loads((here.parent / "variants/parts/moved.toml").read_text())
changed = "code/" + part["both"][0]["file"]
folders = [str(note / x) for x in ("code", "commonware", "specs")]
subprocess.run(["rsync", "-rlc", "--exclude", "target", "--exclude", "/" + changed, *folders, str(work)], check=True)
manifest = work / "commonware/Cargo.toml"  # a crate of another note stays in its place
manifest.write_text(manifest.read_text().replace('"../../000002-', '"%s/000002-' % note.parent))
text = (note / changed).read_text()
for edit in part["both"]:
    assert text.count(edit["old"]) == 1
    text = text.replace(edit["old"], edit["new"])
for path, new in ((changed, text), ("code/" + part["lay"][0]["to"], (here / "moved.rs").read_text())):
    if not (work / path).exists() or (work / path).read_text() != new:
        (work / path).write_text(new)
for space in ("code", "commonware"):
    ask = ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"]
    packages = json.loads(subprocess.run(ask, cwd=work / space, capture_output=True, check=True).stdout)["packages"]
    for p in sorted(packages, key=lambda p: p["name"]):
        left = re.search("/(aggregate|experiments|prototypes|harness)/", p["manifest_path"])
        if left or not re.search((sys.argv + [""])[2], p["name"]):
            continue
        for t in sorted((t for t in p["targets"] if t["kind"] == ["test"]), key=lambda t: t["name"]):
            tests = re.findall(r"#\[test\]\nfn (\w+)\(\)(.*?)\n}\n", Path(t["src_path"]).read_text(), re.S)
            names = [] if "hostile" in t["name"] else [name for name, body in tests if "campaign" in body]
            if "hostile" not in t["name"] and not names:
                continue
            line = ["cargo", "test", "--locked", "-p", p["name"], "--test", t["name"]]
            line += ["--features", ",".join(t.get("required-features", [])), "--", "--nocapture", "--test-threads=1", *names]
            run = subprocess.run(line, cwd=work / space, capture_output=True, text=True, env=os.environ | {"HOSTILE_MOVES": "300"})
            plays, failed = re.findall(r"play: \S*: (\d+) of (\d+) moves .*\[(.*)\]", run.stdout), re.findall(r"(\d+) failed;", run.stdout)
            steps = ", ".join(sorted({s for play in plays for s in play[2].split(", ") if s})) or "none"
            made, exist = (sum(int(play[i]) for play in plays) for i in (0, 1))
            end = f"{len(plays)} campaigns, {made} of {exist} moves, {failed[0]} failed, unseen: {steps}" if plays and failed else "no campaign ended"
            print(f"{p['name']} {t['name']}: {end}" + "; a run does not repeat" * ("does not repeat" in run.stderr), flush=True)
