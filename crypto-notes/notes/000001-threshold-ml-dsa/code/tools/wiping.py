#!/usr/bin/env python3
"""Names the files of tests that may look for leftover secrets, as options of cargo test. check.sh calls it.

    wiping.py CRATE       from the folder of the workspace
    wiping.py CRATE SET   those files alone that read or need a feature, for a set as check.sh writes it

A file counts by its name, or if it or a module that it takes has its own allocator or reads raw memory. So files
whose allocator only counts are named too. A file that needs other features than those in force is left out.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

NAME = re.compile(r"wip|eras|freed|stack|leftover|kept|stale|stained|unset")
WATCH = re.compile(r"impl (\w+::)*GlobalAlloc for|read_volatile|/proc/self/mem")
MODULE = re.compile(r'(?:#\[path = "([^"]+)"\]\s*(?:#\[[^\]]*\]\s*)*)?(?:pub(?:\(\w+\))? )?mod (\w+);|include!\("([^"]+)"\)')


def taken(file, seen):
    """The file and the modules that it takes."""
    file = file.resolve()
    if file.is_file() and file not in seen:
        seen.add(file)
        for path, name, included in MODULE.findall(file.read_text()):
            near = [folder / end for folder in (file.parent, file.with_suffix("")) for end in (f"{name}.rs", f"{name}/mod.rs")]
            for module in [file.parent / (path or included)] if path or included else near:
                taken(module, seen)
    return seen


def in_force(package, chosen):
    """The features of a build of the tests under a set."""
    table, found = package["features"], set()
    waiting = list(table) if chosen == "all" else chosen.removeprefix("only:").split(",")
    waiting += ["default"] * (not chosen.startswith("only:"))
    waiting += [name for other in package["dependencies"] if other["name"] == package["name"] for name in other["features"]]
    while waiting:
        name = waiting.pop()
        if name not in found:
            found.add(name)
            waiting += table.get(name, [])
    return found


def wiping(package, chosen=""):
    for target in package["targets"]:
        file, needs = Path(target["src_path"]), set(target.get("required-features", []))
        if target["kind"] == ["test"] and needs <= in_force(package, chosen):
            gated = needs or re.search(r"cfg(_attr)?!?\(.*feature =", file.read_text())
            text = "".join(module.read_text() for module in taken(file, set()))
            if (gated or not chosen) and (NAME.search(target["name"]) or WATCH.search(text)):
                yield target["name"]


if __name__ == "__main__":
    command = ["cargo", "metadata", "--locked", "--no-deps", "--format-version", "1"]
    for package in json.loads(subprocess.run(command, check=True, capture_output=True).stdout)["packages"]:
        if package["name"] == sys.argv[1]:
            print("\n".join(f"--test {name}" for name in wiping(package, *sys.argv[2:])))
