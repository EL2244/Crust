"""Reads llvm-cov's export and lists the regions and branch outcomes of the verified code that no case ran."""

import json
import re
from collections import Counter, defaultdict
from pathlib import Path

from shadow import HERE, ROOT, S, W


def gaps(export, keep):
    """Returns the places not run, as (file, line, function, kind, text) with kind "code", "true" or "false", and the numbers of regions
    and of condition outcomes in the files that keep names. Instances of a generic function count together."""
    regions, branches = defaultdict(int), defaultdict(lambda: [0, 0])
    for f in json.loads(Path(export).read_text())["data"][0]["functions"]:
        names = f["filenames"]
        for l0, c0, l1, c1, n, file, _, kind in f["regions"]:
            if kind == 0:
                regions[names[file], l0, c0, l1, c1] += n
        for l0, c0, l1, c1, t, e, file, *_ in f["branches"]:
            b = branches[names[file], l0, c0, l1, c1]
            b[0] += t
            b[1] += e
    missed = [(k, "code") for k, n in regions.items() if not n]
    missed += [(k, w) for k, b in branches.items() for w, n in zip(("true", "false"), b) if not n]
    total = sum(bool(keep(k[0])) for k in regions), 2 * sum(bool(keep(k[0])) for k in branches)
    out = []
    # A function that the linker dropped has no counters.
    starts = {k[:2] for k in regions}
    for p in sorted((S / "code").rglob("*.rs")):
        for i, l in enumerate(p.read_text().split("\n"), 1):
            if keep(p) and (m := re.match(r"[^/]*\bfn (\w+).*[^;]$", l)) and (str(p), i) not in starts:
                out.append((keep(p), i, m[1], "code", "not instrumented"))
    for (file, l0, c0, l1, c1), kind in sorted(missed):
        if name := keep(file):
            lines = Path(file).read_text().split("\n")
            text = lines[l0 - 1:l1]
            text[-1] = text[-1][:c1 - 1]
            text[0] = text[0][c0 - 1:]
            text = " ".join(" ".join(text).split())
            # A lone token such as ? or } says little: name its line.
            if len(text) < 3:
                text = " ".join(lines[l0 - 1].split()) + f" @{text}"
            fn = next((m[1] for l in reversed(lines[:l0]) if (m := re.search(r"\bfn (\w+)", l))), "")
            out.append((name, l0, fn, kind, text[:120]))
    return out, total


def proved(name):
    """Whether FILE:THEOREM names a theorem that FILE declares once, outside comments."""
    file, _, theorem = name.partition(":")
    p = ROOT / "lean/Sylvanite" / file
    text = re.sub(r"/-.*?-/|--[^\n]*", "", p.read_text(), flags=re.S) if p.is_file() else ""
    return bool(theorem) and len(re.findall(rf"\btheorem {re.escape(theorem)}\s", text)) == 1


def check(constants, only):
    """Refuses, in these crates, places that are neither run nor allowed, and lines of uncovered.allow that are not needed or name
    no theorem. Prints them and returns their number."""
    mine = lambda name: re.split("[/.]", name)[0] in only

    def keep(f):
        p = Path(f).parts[len((S / "code").parts):]
        return Path(f).is_relative_to(S / "code") and p[0] in only and p[2] != "cosim" and p[-1] != "cosim.rs" and "/".join(p)

    missed, total = gaps(W / "cover.json", keep)
    # Lines after the end of the crate's file are wrappers.
    missed = [m for m in missed if m[1] <= (ROOT / "code" / m[0]).read_text().split("\n#[cfg(test)]")[0].count("\n") + 1]
    missed += [(c, 0, "", "constant", "") for c in constants if mine(c)]
    allow = [[x.strip() for x in l.split(" | ")] for l in (HERE / "uncovered.allow").read_text().split("\n") if mine(l)]
    # A line of kind "all" covers a whole function. The other lines count once each.
    whole = {tuple(a[:2]) for a in allow if a[2] == "all"}
    left = Counter(tuple(a[:4]) for a in allow if a[2] != "all")
    bad = []
    for f, line, fn, kind, text in missed:
        left[f, fn, kind, text] -= (f, fn) not in whole
        if left[f, fn, kind, text] < 0:
            bad.append(f"not covered: {f}:{line} | {fn} | {kind} | {text}")
    bad += [f"covered now, remove from uncovered.allow: {' | '.join(a)}" for a in [*+left, *whole - {(m[0], m[2]) for m in missed}]]
    bad += [f"uncovered.allow: no theorem {a[4]}" for a in allow if a[2] != "all" and not proved(a[4])]
    # One printed line is enough for a function that never runs.
    never = {(m[0], m[2]) for m in missed if re.match(r"(pub\S* )?(const )?fn ", m[4])}
    shown = [b for b in bad if not (m := re.match(r"not covered: (\S+):\d+ \| (\w+) \| \w+ \| (?!(pub\S* )?(const )?fn )", b)) or m.group(1, 2) not in never]
    print("\n".join(shown + [f"cover: {total[0]} regions, {total[1]} condition outcomes, {len(missed)} not run, {len(bad)} refused"]))
    return len(bad)
