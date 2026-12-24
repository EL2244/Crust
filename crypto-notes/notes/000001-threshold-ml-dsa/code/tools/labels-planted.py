#!/usr/bin/env python3
"""labels-planted.py [--jobs J] [--rounds R]  tests labels.py on copies of the tree in which two labels or numbers are made equal.

A drawn plant renames one label to another throughout one crate. The two labels are strings of this crate and stand at
the same argument of calls of one function. Both begin with one prefix and a slash, or the function is one of JOINERS,
which frame a short label under a prefix of their own. So after the change one label, framed one way, has two uses.
Each round draws one plant for each crate from a fixed seed. The report parts three classes: the uses lie in one
function, or in two functions at a call that takes these two labels alone, or at a call that takes more. The calls are
taken from the code as labels.py reads it, and the report gives the share of its labels that the draw can reach. A
label that stands alone at its call, comes from another crate, lies in a macro or is built at run time is never drawn.

The named plants reach what the draw does not: the fronts of two parameter sets, a label that one function builds and
another frames, a context that the crate does not sign under, numbers, versions of two crates of one family and a name
in a macro. They are picked by hand and are no sample. Those on numbers in the table of families are the control,
which labels.py must find.

A plant ends in one of five ways, by what the run shows beside the run on the unchanged tree:

  fault    a new hit names it, and labels.py fails
  idle     no hit names it, but labels.py fails since a line of the allow list no longer matches
  allowed  a new hit names it, and a line of the allow list with a star clears it
  differs  only the list of differences from the specifications shows it, which fails no run
  nothing  no hit and no difference shows it

The plants of a round share one copy, so a plant in another crate can move an ending, as between the last two. The exit
code is 1 if the unchanged tree has a fault, a named plant does not apply or the control is missed. With two jobs a run
takes about ten minutes and 3 GB. labels-planted.txt holds the output."""
import argparse
import collections
import fnmatch
import multiprocessing
import random
import re
import sys
import tempfile
from pathlib import Path

import labels

NOTE = Path(__file__).resolve().parents[2]
JOINERS = set("h hk hr g g_under cshake hash hash_owned prf view view_at derive key_of sign identity_sign".split())
# Class, round, crate, file under src/, text and its replacement at each place. Plants of one round lie in different crates.
NAMED = """
two sets   | 1 | code/rime           | frame.rs     | b"rime/masked-87/"                   | b"rime/masked-65/"
built      | 0 | code/nunatak        | engine.rs    | label("end",                         | label("body",
context    | 0 | code/nilas-root     | plain.rs     | [u8; 21] = *b"nilas-root/range-keys" | [u8; 22] = *b"nilas-root/certificate"
in a table | 0 | code/rime           | frame.rs     | const MASK: u8 = 3;                  | const MASK: u8 = 2;
in a table | 0 | code/gyre           | message.rs   | const OF_LINK: u8 = 3;               | const OF_LINK: u8 = 2;
in a table | 1 | code/freshet        | members.rs   | const LOCKED: u8 = 12;               | const LOCKED: u8 = 10;
number     | 0 | code/varve-keys     | batch.rs     | Join = 17,                           | Join = 1,
number     | 0 | code/moulin/block   | task.rs      | const KIND: u8 = 5;                  | const KIND: u8 = 2;
number     | 1 | code/moulin/mpc     | task.rs      | Kind::Reshare => 3,                  | Kind::Reshare => 2,
number     | 1 | code/frazil         | list.rs      | const MASK: u8 = 4;                  | const MASK: u8 = 3;
number     | 1 | code/gyre           | message.rs   | const ECHOED: u8 = 5;                | const ECHOED: u8 = 6;
version    | 0 | code/moulin/lines   | batch.rs     | b"moulin-m-lines-1"                  | b"moulin-m-1"
version    | 1 | code/moulin/helped  | committee.rs | b"moulin-h-1"                        | b"moulin-m-1"
in a macro | 0 | code/moulin/unaided | lib.rs       | *b"moulin-c"                         | *b"moulin-u"
"""
DRAWN = ("one function", "two labels", "more labels")
Plant = collections.namedtuple("Plant", "group crate place old new users")  # users: the crates built from its files


def text_of(file, lo, hi):
    """The string that an argument holds or names, if it is one string of this crate and nothing more."""
    while lo < hi and file.text(lo) in ("&", "*"):
        lo += 1
    if hi - lo == 1 and file.tokens[lo][0] == "str":
        return file.tokens[lo][1]
    if lo < hi and file.text(hi - 1).isupper() and all(file.tokens[j][0] == "id" or file.text(j) == "::" for j in range(lo, hi)):
        found = labels.pick("constants", file.text(hi - 1), file, labels.path_to(file, hi - 1))
        if len(found) == 1 and found[0].at and found[0].file.crate is file.crate:
            return found[0].file.tokens[found[0].at][1]
    return None


def calls(crate):
    """For each function and argument, the strings that it takes and the functions in which they stand. A name with no
    path counts file by file, unless the crate, or else the crates under it, define it once."""
    out = collections.defaultdict(lambda: collections.defaultdict(set))
    for file in (f for f in crate.files if NOTE / crate.folder in f.path.resolve().parents):
        for function in (f for f in file.functions if f.body):
            for i in range(*function.body):
                name = labels.called(file, i) if file.text(i) == "(" and file.function_at(i) is function else None
                if name is None or file.text(name) in labels.MESSAGES or labels.CHECKS.search(file.text(name)):
                    continue
                path = labels.path_to(file, name)
                call = "." * (file.text(name - 1) == ".") + "::".join(path + [file.text(name)])
                fits = lambda cs: [f for c in cs for f in c.functions.get(file.text(name), []) if f.method == (call[0] == ".")]
                once = not path and len(fits([crate]) or fits(crate.below)) == 1
                home = "" if once or (path and path[0] not in ("Self", "self", "super")) else file.where(i).split(":")[0]
                spans = file.split(i + 1, file.partner[i])
                for place, span in enumerate(spans):
                    if text := text_of(file, *span):
                        out[call, place, len(spans), home][text].add((file.path.name, repr(function)))
    return out


def pairs(call, by):
    """The renamings of one label of a call to another, each with its class."""
    space = lambda text: (labels.SPACE.match(text) or [None])[0] if text[-1] != "/" else None
    for old in sorted(by):
        for new in sorted(by):
            if old != new and (call in JOINERS or (space(old) and space(old) == space(new))):
                yield DRAWN[0 if by[old] <= by[new] else 1 if len(by) == 2 else 2], old, new


def draw(rounds):
    """One plant for each crate in each round, on another call where the crate has one, and the reach of the draw."""
    sys.setrecursionlimit(20000)
    out, crates, reached = [[] for _ in range(rounds)], labels.read_crates(NOTE), set()
    for folder, crate in sorted(crates.items()):
        if folder in labels.NO_PROTOCOL or crate.source != folder:
            continue
        groups = [(key[0], list(pairs(key[0], by))) for key, by in sorted(calls(crate).items())]
        groups, coins, taken = [g for g in groups if g[1]], random.Random(folder), set()
        reached |= {(folder, old) for _, choices in groups for _, old, _ in choices}
        users = {k for k, c in crates.items() if any(NOTE / folder in f.path.resolve().parents for f in c.files)}
        coins.shuffle(groups)
        for r in range(rounds if groups else 0):
            call, choices = groups[r % len(groups)]
            choices = [c for c in choices if frozenset(c[1:]) not in taken]
            if choices:
                group, old, new = coins.choice(choices)
                taken.add(frozenset((old, new)))
                out[r].append(Plant(group, folder, call, old, new, users))
    uses = {(u.where.split("/src/")[0], u.text, u.short) for u in labels.uses_of(crates)}
    reach = {u[:2] for u in uses if any(u[0] == f and (t in u[1:] or u[1].endswith("/" + t)) for f, t in reached)}
    return out, len(reach), len({u[:2] for u in uses})


def named():
    out = collections.defaultdict(list)
    for group, r, crate, file, old, new in ([x.strip() for x in line.split("|")] for line in NAMED.strip().splitlines()):
        if (NOTE / crate / "src" / file).read_text().count(old) == 0:
            sys.exit("this plant does not apply: %s %s" % (crate, old))
        out[r].append(Plant(group, crate, file, old, new, {crate}))
    return list(out.values())


def examine(plants):
    """The hits, the allowed hits and the idle lines of labels.py on a copy of the tree with these plants."""
    sys.setrecursionlimit(20000)
    with tempfile.TemporaryDirectory() as folder:
        top = Path(folder).resolve()
        files = [p for space in ("code", "commonware") for kind in ("*.rs", "Cargo.toml") for p in (NOTE / space).rglob(kind)]
        for path in [p.relative_to(NOTE) for p in files + list((NOTE / "specs").glob("*.md"))]:
            if "target" not in path.parts:
                (top / path).parent.mkdir(parents=True, exist_ok=True)
                (top / path).write_bytes((NOTE / path).read_bytes())
        for p in plants:
            source = top / p.crate / "src"
            for path in [source / p.place] if p.place.endswith(".rs") else source.rglob("*.rs"):
                text = path.read_text()
                if p.place.endswith(".rs"):
                    text = text.replace(p.old, p.new)
                else:
                    text = text.replace('[u8; %d] = *b"%s"' % (len(p.old), p.old), '[u8; %d] = *b"%s"' % (len(p.new), p.old))
                    text = text.replace('"%s"' % p.old, '"%s"' % p.new)
                path.write_text(text)
        _, hits, allowed, idle = labels.examine(top)
    plain = lambda hits: {(h.kind, h.crate, h.label, str(h.functions), tuple(h.places)) for h in hits}
    return plain(hits), plain(allowed), {tuple(line[:4]) for line in idle}


def outcome(p, seen, before):
    """How a plant ended. A line names a drawn plant by its crate and its label or the label above, and a named plant by its crate."""
    ends = lambda a, b: re.search(r"(^|/|: |-)%s$" % re.escape(labels.shorten(b)), a) or b.endswith("/" + a)
    word = lambda label, *texts: p.place.endswith(".rs") or any(ends(x, t) for t in texts for x in (label, label.split(": ")[0]))
    here = lambda h: p.crate in h[1].split() or any(x.startswith(p.crate + "/src/") for x in h[4])
    printed = lambda h: p.crate in labels.SPECS.get(h[3], "").split()
    key = lambda hits: {h[:4] for h in hits}
    hits, allowed = ([h for h in now if h[:4] not in key(old)] for now, old in zip(seen[:2], before[:2]))
    if any(h[0] != "differs" and here(h) and word(h[2], p.new) for h in hits):
        return "fault"
    short = (p.old, p.new, labels.shorten(p.old), labels.shorten(p.new))
    for _, crates, label, _ in seen[2] - before[2]:
        if p.users & set(crates.split()) and (word(label, p.old, p.new) or any(fnmatch.fnmatchcase(t, label) for t in short)):
            return "idle"
    if any(h[0] != "differs" and here(h) and word(h[2], p.new) for h in allowed):
        return "allowed"
    if any(h[0] == "differs" and (here(h) or printed(h)) and word(h[2], p.old, p.new) for h in hits):
        return "differs"
    return "nothing"


def main():
    given = argparse.ArgumentParser(usage=__doc__.split("\n")[0])
    given.add_argument("--jobs", type=int, default=2)
    given.add_argument("--rounds", type=int, default=6)
    args = given.parse_args()
    with multiprocessing.get_context("spawn").Pool(args.jobs, maxtasksperchild=1) as pool:
        drawn, reach, known = pool.apply(draw, (args.rounds,))
        runs = named() + drawn
        before, *seen = pool.map(examine, [[]] + runs, chunksize=1)
    faults = [h for h in before[0] if h[0] != "differs"]
    print("unchanged tree: %d faults, %d idle lines, %d hits allowed" % (len(faults), len(before[2]), len(before[1])))
    counts = collections.defaultdict(collections.Counter)
    for plants, result in zip(runs, seen):
        for p in plants:
            end = outcome(p, result, before)
            counts[p.group][end] += 1
            print("%-8s %-12s %s, %s: %s -> %s" % (end, p.group, p.crate, p.place, p.old, p.new))
    ways = "fault idle allowed differs nothing".split()
    print("\n%-12s %7s" % ("", "plants") + "".join("%9s" % w for w in ways))
    for group, c in counts.items():
        print("%-12s %7d" % (group, c.total()) + "".join("%9d" % c[w] for w in ways))
    print()
    for name, c in [(g, counts[g]) for g in DRAWN] + [("all drawn", sum((counts[g] for g in DRAWN), collections.Counter()))]:
        n, k = c.total(), c["fault"]
        error = 100 * (k * (n - k) / n**3) ** 0.5 if n else 0
        print("%s: %d of %d end in a fault, %.0f%% (standard error %.0f points)" % (name, k, n, 100 * k / max(n, 1), error))
    print("the draw can reach %d of the %d labels that labels.py follows, %.0f%%" % (reach, known, 100 * reach / known))
    control = counts["in a table"]
    return 1 if faults or before[2] or control["fault"] < control.total() else 0


if __name__ == "__main__":
    sys.exit(main())
