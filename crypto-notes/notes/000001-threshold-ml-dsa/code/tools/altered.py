#!/usr/bin/env python3
"""Runs ct.sh on examples in which one message is altered. Use: altered.py [-C commonware] CRATE...

It copies code, commonware and specs to altered/ under CT_TARGET_DIR or target/, where they stay until the next call,
and makes the copy of the meter flip one bit of one message. It fixes HARNESS_SEED. Messages are of one kind if meter,
phase, round, direction and length agree, so that like sessions on one meter count once. With no Valgrind it alters
the first message of up to 40 kinds, spread over meters and phases, at two places. With many meters some of them, or
some of their phases, get no change. The ends are sorted by phase and by the words of the panic, or as borne, and up
to six of them (or CT_ENDS) run under Valgrind, within CT_SECONDS in all. Each must end as it did before. Places in examples,
tests and the harness do not count, since most examples panic at a refusal. Six runs (or CT_JOBS) go side by side. A
change under which the example runs ten times as long is named and left out. An example that passes no message through
a meter gets the verdict no-message.
"""
import fcntl
import os
import re
import shutil
import subprocess
import sys
import time
import xml.etree.ElementTree as tree
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

CODE = Path(__file__).resolve().parents[1]
JOBS = ThreadPoolExecutor(int(os.environ.get("CT_JOBS", 6)))
# Each change of the copy of meter.rs.
EDITS = [
    ("    tamper: Option<Tamper>,", "    tamper: Option<Tamper>,\n    number: usize,"),
    ("            tamper: None,", "            tamper: None,\n            number: METERS.fetch_add(1, Atomic::SeqCst),"),
    ("if self.tamper.is_some() {", "if true {"),
    ("            None => message,\n        };", "            None => message,\n        };\n        let message = altered(self.number, hop, message);"),
]
FLIP = """
use std::sync::atomic::{AtomicUsize as Count, Ordering as Atomic};
static METERS: Count = Count::new(0);
static HOPS: Count = Count::new(0);

fn altered(meter: usize, hop: Hop, mut message: Vec<u8>) -> Vec<u8> {
    let (k, word) = (HOPS.fetch_add(1, Atomic::SeqCst), std::env::var("ALTER").unwrap());
    match word.split_once(':').map(|(k, i)| (k.parse::<usize>().unwrap(), i.parse::<usize>().unwrap())) {
        None => eprintln!("hop {k} {} {meter} {:?} {} {}", message.len(), hop.phase, hop.step, hop.from_party),
        Some((at, i)) if at == k && i < message.len() => message[i] ^= 1,
        _ => (),
    }
    message
}
"""


def end_of(call, change, seconds=None):
    """How a run ends, and what it wrote."""
    try:
        run = subprocess.run(call, env=os.environ | {"ALTER": change}, stderr=subprocess.PIPE, timeout=seconds)
    except subprocess.TimeoutExpired:
        return "too long", ""
    words = run.stderr.decode(errors="replace")
    panic = re.search(r"panicked at (.*):\n(.*)", words)
    return f"{panic[1]}: {panic[2][:400]}" if panic else f"exit {run.returncode}" if run.returncode else "borne", words


def spread(items, most):
    """So many items at even distances, with the first and the last."""
    return [items[i] for i in sorted({i * (len(items) - 1) // max(most - 1, 1) for i in range(most)})] if items else []


def changes(program, say):
    start, kinds, ends = time.time(), {}, {}
    end, words = end_of([program], "list")
    if end != "borne":
        sys.exit(f"the example ends in {end}")
    for k, size, meter, phase, step, way in re.findall(r"^hop (\d+) ([1-9]\d*) (\d+) (\w+) (\d+) (\w+)", words, re.M):
        kinds.setdefault((meter, phase, way), {}).setdefault((step, size), (int(k), int(size), phase))
    seconds, most = 10 * (time.time() - start) + 60, max(40 // (len(kinds) or 1), 2)
    tried = spread(sorted(at for part in kinds.values() for at in spread(list(part.values()), most)), 40)
    calls = [(change, phase) for k, size, phase in tried for change in (f"{k}:{size // 2}", f"{k}:{size - 1}")]
    for (change, phase), (end, _) in zip(calls, JOBS.map(lambda call: end_of([program], call[0], seconds), calls)):
        if end == "too long":
            say(f"message:byte {change}, {phase}: left out, since the example ran over {seconds:.0f} s")
        else:
            ends.setdefault((phase, re.sub(r"\d", "", end)), (change, phase, end))
    chosen = spread(list(ends.values()), int(os.environ.get("CT_ENDS", 6)))
    say(f"altered {len(tried)} of {sum(map(len, kinds.values()))} kinds of message, and chose {len(chosen)} of {len(ends)} ends")
    return chosen


def counts(error):
    folders = [frame.findtext("dir", "") + "/" for frame in error.find("stack").findall("frame")]
    ours = [f.removeprefix(os.environ["ALTERED"]) for f in folders if f.startswith(os.environ["ALTERED"])]
    ours = [f for f in ours if not f.startswith("code/common/ct/src/")]
    return not ours or "/src/" in ours[0] and not ours[0].startswith("code/common/harness/")


def valgrind(real, *words):
    """Stands in for Valgrind, and joins the reports of the altered runs into one."""
    if not words[-1].endswith("/program") or b"7planted4main" in Path(words[-1]).read_bytes():
        os.execv(real, [real, *words])
    report = next(word.split("=")[1] for word in words if word.startswith("--xml-file="))
    joined = tree.Element("valgrindoutput")
    with open(os.environ["ENDS"], "a", buffering=1) as ends:
        chosen = changes(words[-1], lambda line: print("    " + line, file=ends))
        own = lambda change: [word + change * word.startswith("--xml-file=") for word in words]
        for (change, phase, end), (again, text) in zip(chosen, JOBS.map(lambda at: end_of([real, *own(at[0])], at[0]), chosen)):
            sys.stderr.write(text)
            if again != end:
                sys.exit(f"message:byte {change} ends in {again} under Valgrind, and else in {end}")
            joined.extend(filter(counts, tree.parse(report + change).iter("error")))
            print(f"    message:byte {change}, {phase}: {end[:150]}", file=ends)
    tree.ElementTree(joined).write(report)


def copy(target):
    """The variables for ct.sh on a new copy. Builds name the folder of their source, so the copy keeps one place."""
    work = target / "tree"
    shutil.rmtree(work, ignore_errors=True)
    built = lambda folder, names: [n for n in names if n == "target" or Path(folder, n).resolve() == target.parent]
    for part in ("code", "commonware", "specs"):
        shutil.copytree(CODE.parent / part, work / part, symlinks=True, ignore=built)
    (curve := target / "000002-fast-p521-p384").unlink(missing_ok=True)  # commonware takes a crate from there
    curve.symlink_to(CODE.parents[1] / curve.name)
    meter = work / "code/common/harness/src/meter.rs"
    text = meter.read_text()
    for old, new in EDITS:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    meter.write_text(text + FLIP)
    stand_in = work / "valgrind"
    stand_in.write_text(f'#!/bin/sh\nexec python3 "{__file__}" --valgrind "{shutil.which("valgrind")}" "$@"\n')
    stand_in.chmod(0o755)
    return {"PATH": f"{work}:{os.environ['PATH']}", "ALTERED": f"{work}/", "CT_TARGET_DIR": str(target), "HARNESS_SEED": "0"}


def main(*words):
    space, crates = (Path(words[1]).name, words[2:]) if words[:1] == ("-C",) else ("code", words)
    if not crates:
        sys.exit(__doc__)
    target = Path(os.environ.get("CT_TARGET_DIR", CODE / "target")).resolve() / "altered"
    target.mkdir(parents=True, exist_ok=True)
    with open(target / "ends", "a+") as ends:
        fcntl.flock(ends, fcntl.LOCK_EX)
        ends.truncate(0)
        ends.seek(0)
        names, failed = copy(target) | {"ENDS": ends.name}, 0
        for crate in crates:
            call = ["bash", target / "tree/code/ct.sh", "-C", target / "tree" / space, crate]
            run = subprocess.run(call, env=os.environ | names, stdout=subprocess.PIPE, text=True)
            said = ends.read()
            empty = re.findall(r"^\S+ +(\S+) +FAIL ", run.stdout, re.M)
            if said.count("altered 0 of 0 ") == len(empty) > 0 and not re.search("NOT RUN|FAILED", run.stdout):
                print(*(f"{crate} {cpu} no-message" for cpu in empty), sep="\n")
                continue
            failed |= run.returncode
            print(run.stdout + said, end="", flush=True)
    sys.exit(failed)


if __name__ == "__main__":
    valgrind(*sys.argv[2:]) if sys.argv[1:2] == ["--valgrind"] else main(*sys.argv[1:])
