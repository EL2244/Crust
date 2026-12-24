#!/usr/bin/env python3
"""What the ties from Rust take as given, counted from the table _tie_laws.tsv. Run: python3 tie_laws.py   (under a minute)

The script serves lean/LAWS.md, lean/TIES.md (laws on outside calls) and ideas/methods/formal-methods.md (what stays outside).
The kind, class and verdict of a row are a reading of the Lean text against the Rust code, and no program checks them.
The script tests the table against _tie_premises.txt, the list that lean/ties/test/Premises.lean prints from the compiled ties,
and both against the sources: each top theorem was walked, each tie has rows, each listed clause has one row for each tie and
standing and its text has the stored digest, each name exists, a premise whose own text asks a valid ML-KEM key of all seeds has a row with a count and a crate that does not call kem::lasting_key, each row with a class names its ground, a proved row names a theorem or a definition that builds the structure, and a test that a row names (FILE#TEST) caught a planted fault. It cannot test that the rows
which were added by reading are complete. Controls change the data, and each change must be seen. _tie_sample.tsv holds a
second reading of rows of laws drawn at random.
With --list it writes _tie_premises.txt again (needs the Lean built with its ties; two core-hours, up to 11 GB a job; JOBS=4).
The variable LEAN names another folder for lean/."""
import hashlib
import os
import re
import subprocess
import sys
from collections import Counter, defaultdict, namedtuple
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
NOTE = HERE.parents[2]
LEAN = Path(os.environ.get("LEAN", NOTE / "lean")).resolve()
Row = namedtuple("Row", "kind ties names clauses instance cls verdict up_to ground text")
Premise = namedtuple("Premise", "name module unnamed ties digest clauses nested claimed")
KINDS, CLASSES = ["law", "condition", "game", "model", "form"], ["proved", "run", "outside", "read", "-"]
VERDICTS = ["holds", "ideal", "false", "open", "-", "control", "elsewhere"]
APART = VERDICTS[5:]
UP_TO = ["loop", "count", "negligible", "tables", "function", "build", "sample", "allocation", "stack", "host"]
ALL_SEEDS = re.compile(r"∀ \(?(\w+)[^∀]*?(?:[vV]alid\w*|\.key) \(\S+\.(?:kemKey|ek|gen|keygen) \(?(?:List\.ofFn )?\1\b"
                       r"|∀ (\w+)[^∀]*?\.encaps \(\S+ \2\) \w+ ≠ none|∀ (\w+), ext\.kem_key \3 ⦃[^⦄]*_valid")
HEAD = re.compile(r"(?:@\[[^\]]*\] *)?(?:(?:private|protected|noncomputable|partial|nonrec) +)*"
                  r"(namespace|end|section|mutual|theorem|lemma|def|abbrev|structure|class|inductive|instance)\b *([^\s:({\[]*)")


def lines(name):
    return [line.split("\t") for line in (HERE / name).read_text().splitlines() if not line.startswith("#")]


def table():
    cut = lambda s, c: [x for x in s.split(c) if x and x != "-"]
    return [Row(k, cut(t, ","), cut(n, " "), cut(c, ","), i, cls, v, cut(u, ","), cut(g, "; "), x) for k, t, n, c, i, cls, v, u, g, x in lines("_tie_laws.tsv")]


def source(module):
    return LEAN / ("ties" if module.startswith(("Rust.", "Refine.")) else ".") / (module.replace(".", "/") + ".lean")


def tops():
    """The top theorems of the ties, by the folder of their list: name, module and sentence."""
    found = {}
    for path in sorted((LEAN / "ties/Refine").rglob("TOPS.txt")):
        rows = [line.split(None, 2) for line in path.read_text().splitlines() if len(line.split()) > 2]
        found[path.parent.relative_to(LEAN / "ties/Refine")] = rows
    lacking = sorted({r[1] for rows in found.values() for r in rows if not source(r[1]).exists()})
    if lacking or not found:
        sys.exit(f"{LEAN} lacks modules of top theorems: {' '.join(lacking[:5])}")
    return found


def declarations(wanted):
    """Kind and text of the wanted declarations and of the structures that hold them, read by patterns. Comments and proofs are cut."""
    wanted, found = wanted | {n.rsplit(".", 1)[0] for n in wanted}, {}
    last = {n.rsplit(".", 1)[-1] for n in wanted}
    for path in LEAN.rglob("*.lean"):
        if {".lake", "test"} & set(path.relative_to(LEAN).parts):
            continue
        text, around = re.sub(r"--[^\n]*|/-.*?-/", lambda m: re.sub(r"[^\n]", " ", m[0]), path.read_text(), flags=re.S).split("\n"), []
        for i, line in enumerate(text):
            m = line[:1] not in " -/|" and HEAD.match(line)
            word, name = m.groups() if m else ("", "")
            if word in ("namespace", "section", "mutual"):
                around += name.split(".") if word == "namespace" else [""] * len(name.split("."))
            elif word == "end":
                around = around[:-len(name.split("."))]
            elif word and name.rsplit(".", 1)[-1] in last:
                name = name[7:] if name.startswith("_root_.") else ".".join([x for x in around if x] + [name])
                end = next((j for j in range(i + 1, len(text)) if text[j][:1] not in (" ", "|")), len(text))
                body = "\n".join(text[i:end])
                body = re.split(r":=\s*by\b|:=\s*\n", body)[0] if word in ("theorem", "lemma") else body
                found.setdefault(name, []).append((word, " ".join(body.split())))
    return found


def digest(name, found):
    texts = found.get(name) or found.get(name.rsplit(".", 1)[0], [])
    return hashlib.sha256("\n".join(sorted(t for _, t in texts)).encode()).hexdigest()[:8]


def write_list():
    """Runs Premises.lean on each list of top theorems and joins the lines by premise."""
    groups = tops()
    command = (["lean"] if "LEAN_PATH" in os.environ else ["lake", "env", "lean"]) + ["--run", "test/Premises.lean"]

    def run(rows):  # Modules that declare one name twice cannot load together, so a group that stops is cut in two.
        modules = sorted({r[1] for r in rows})
        done = subprocess.run(command + [",".join(modules)] + [r[0] for r in rows], cwd=LEAN / "ties", capture_output=True, text=True)
        out = done.stdout.splitlines()
        if out[-1:] == ["DONE"] and not done.stderr and not any(line.startswith(("MISSING", "STOPPED")) for line in out):
            return out[:-1]
        if len(modules) < 2:
            sys.exit(f"{modules[0]}: {(done.stdout + done.stderr)[-400:]}")
        half = set(modules[: len(modules) // 2])
        return run([r for r in rows if r[1] in half]) + run([r for r in rows if r[1] not in half])

    with ThreadPoolExecutor(int(os.environ.get("JOBS", 4))) as pool:
        printed = list(pool.map(run, groups.values()))
    side = {r[0] for rows in groups.values() for r in rows if re.search("Witness|Control", r[0] + r[1]) or r[2].startswith(("Witness", "Control"))}
    premises, claimed, assumed = {}, defaultdict(set), set()
    for folder, out in zip(groups, printed):
        for word, *rest in (line.split(" ") for line in out):
            if word == "CLAIMS":
                for name in rest[1:]:
                    claimed[name].add(rest[0])
            elif word == "ASSUMED":
                assumed |= {name.split("@")[0] for name in rest}
            else:
                kinds, name, module, _, _, clauses = rest
                p = premises.setdefault((name, module, kinds == "U"), [set(), set(), []])
                p[0] |= set(kinds)
                p[1].add(folder.parts[0])
                p[2] += [c for c in clauses.split(",") if c and c not in p[2]]
    found = declarations({name for name, _, _ in premises})
    walked = Counter(folder.parts[0] for folder, rows in groups.items() for _ in rows)
    out = ["# python3 tie_laws.py --list\n# the ties, each with its count of top theorems\n"] + [f"{tie}\t{n}\n" for tie, n in sorted(walked.items())]
    out.append("# name, module, kinds, ties, digest of the text, clauses, top theorems whose conclusion contains it (no witness or control)\n")
    for (name, module, unnamed), (kinds, ties, clauses) in sorted(premises.items()):
        by = [] if unnamed else sorted(claimed[name] - side)[:6]
        out.append("\t".join([name, module, "".join(sorted(kinds)), ",".join(sorted(ties)), digest(name, found), ",".join(sorted(clauses) if unnamed else clauses) or "*", " ".join(by) or "-"]) + "\n")
    out.append("# names in rows added by reading that the walk meets: A as assumed, K in a conclusion, T as a top theorem\n")
    top = {r[0] for rows in groups.values() for r in rows}
    for name in sorted({x for r in table() if not r.clauses for n in r.names for x in (n, n.rsplit(".", 1)[0])}):
        kinds = "A" * (name in assumed) + "K" * bool(claimed[name]) + "T" * (name in top)
        out += [f"{name}\t{kinds}\t-\n"] if kinds else []
    (HERE / "_tie_premises.txt").write_text("".join(out))


def tested():
    """The tests of laws that caught a planted fault, by the reports runs/laws*.txt. check.sh mutants tests that these hold for the source."""
    out = set()
    for crate in [x.parents[1] for x in NOTE.glob("co*/**/tests/mutants-laws.tsv")]:
        caught = {x[-1].split("::")[-1] for report in crate.glob("runs/laws*.txt") for x in (line.split("\t") for line in report.read_text().splitlines()) if x[1:2] == ["caught"]}
        for path in [*crate.glob("tests/laws.rs"), *crate.glob("tests/laws/mod.rs"), *crate.glob("src/**/*.rs")]:
            out |= {f"{path.relative_to(NOTE)}#{name}" for name in caught & set(re.findall(r"(?m)^ *#\[test\]\n(?: *#\[.*\n)* *fn (\w+)", path.read_text()))}
    return out


def faults(rows, listed, walked, now, found, caught):
    """What does not fit among the table, the list and the sources."""
    out, covered, twice = [], defaultdict(set), Counter()
    out += [f"not walked as it stands: {tie}" for tie in set(now) | set(walked) if now[tie] != walked[tie]]
    out += [f"no row for the tie {tie}" for tie in set(walked) - {t for r in rows for t in r.ties}]
    out += [f"the text has changed: {p.name}" for ps in listed.values() for p in ps if digest(p.name, found) != p.digest]
    for r in rows:
        if r.clauses:
            fit = [p for p in listed[r.names[0]] if set(r.clauses) <= set(p.clauses) and set(r.ties) <= p.ties]
            for p in fit:
                covered[p[:3]] |= {(c, t) for c in r.clauses for t in r.ties if r.verdict != "elsewhere"}
            twice.update((r.names[0], c, t, r.cls, r.verdict, r.instance) for c in r.clauses for t in r.ties)
            out += [] if fit else [f"no such clause: {r.names[0]} {r.clauses}"]
        out += [f"no such name: {n}" for n in r.names if n not in found and n.rsplit(".", 1)[0] not in found]
        for k, g in enumerate(r.ground):
            if "#" in g:
                out += [] if g in caught else [f"no test with a caught fault: {g}"]
            elif r.cls == "proved" and (k == 0 or "/" not in g):
                out += [] if any(word in ("theorem", "lemma", "instance") or word == "def" and ": Prop :=" not in text for word, text in found.get(g, [])) else [f"no theorem: {g}"]
            elif g.startswith(("code/", "commonware/")) and not (NOTE / g).exists() or g.startswith("lean/") and not (LEAN / g[5:]).exists() or g.startswith("Refine.") and g not in found:
                out.append(f"no such ground: {g}")
        out += [f"no theorem: {r.ground[0]}"] if r.cls == "proved" and "#" in "".join(r.ground[:1]) else []
        unread = r.cls == "-"
        if (r.kind not in KINDS or r.cls not in CLASSES or r.verdict not in VERDICTS or set(r.up_to) - set(UP_TO) or set(r.ties) - set(walked) or unread != (r.verdict == "-")
                or (r.verdict == "ideal") != bool(r.up_to) or r.kind in ("law", "model", "form") and unread or not unread and not r.ground
                or r.text == "-" and (not r.clauses or r.kind == "law" and (r.cls != "proved" or r.verdict != "holds"))):
            out.append(f"a column does not fit: {r.kind} {r.names} {r.clauses} {r.text}")
    counts = {x for r in rows if "count" in r.up_to for n in r.names for x in (n, n.rsplit(".", 1)[0])}
    named = {x for r in rows if r.kind == "law" for n in r.names for x in (n, n.rsplit(".", 1)[0])}
    out += [f"valid keys of all seeds with no count: {n}" for n in sorted(named - counts) if any(ALL_SEEDS.search(text) for _, text in found.get(n, []))]
    out += [f"a blank key on the seed of zeros: {g}" for r in rows if "count" in r.up_to and "blank" in r.text for g in r.ground
            if g.endswith("ext.rs") and (NOTE / g).exists() and "kem::lasting_key" in (NOTE / g).read_text()]
    out += [f"two rows: {key}" for key, n in twice.items() if n > 1]
    for ps in listed.values():
        out += [f"no row: {p.name} {c} {t}" for p in ps for c in p.clauses for t in p.ties if (c, t) not in covered[p[:3]]]
    return out


def main():
    data, rows, listed = lines("_tie_premises.txt"), table(), defaultdict(list)
    walked = Counter({d[0]: int(d[1]) for d in data if len(d) == 2})
    met = {d[0]: d[1] for d in data if len(d) == 3}
    marked = {d[0] for d in data if len(d) == 7 and d[2] != "U"}
    for name, module, kinds, ties, text, clauses, by in (d for d in data if len(d) == 7):
        parts = [c.split(">") for c in clauses.split(",")]
        listed[name].append(Premise(name, module, kinds == "U", set(ties.split(",")), text, [p[0] for p in parts], {p[0] for p in parts if len(p) > 1 and p[1] in marked}, set(by.split())))
    now = Counter(folder.parts[0] for folder, found in tops().items() for _ in found)
    found = declarations(set(listed) | {n for r in rows for n in r.names + r.ground})
    caught = tested()
    wrong = faults(rows, listed, walked, now, found, caught)
    print("table, list and sources:", "\n".join(["FAILED"] + wrong) if wrong else "they fit")
    times, unseen = Counter(r.names[0] for r in rows if r.clauses), 0
    a = next(r for r in rows if r.clauses and r.cls == "outside" and times[r.names[0]] == 1)
    b = next(r for r in rows if r.kind == "condition" and r.cls == "read")
    claim = next(n for n, kinds in met.items() if kinds == "K" and any(": Prop :=" in text for _, text in found.get(n, [])))
    for what, change in [("a row left out", {"rows": [r for r in rows if r != a]}), ("a clause that is not listed", {"rows": rows + [a._replace(clauses=["x"])]}),
                         ("a name that does not exist", {"rows": rows + [a._replace(clauses=[], names=["Refine.None.x"])]}),
                         ("a row given twice", {"rows": rows + [a]}), ("a misspelt class", {"rows": rows + [a._replace(cls="raed")]}), ("a claim in place of a theorem", {"rows": rows + [a._replace(cls="proved", ground=[claim])]}),
                         ("a file that does not exist", {"rows": rows + [a._replace(ground=["code/none.rs"])]}),
                         ("a test that caught no fault", {"caught": set(sorted(caught)[1:])}),
                         ("a condition read with no ground", {"rows": [r._replace(ground=[]) if r is b else r for r in rows]}),
                         ("valid keys of all seeds with no count", {"rows": [r._replace(up_to=["loop"]) if r.names == ["Refine.Seed.Session.Laws"] else r for r in rows]}),
                         ("a crate whose seed of zeros gives a blank key", {"rows": [r._replace(ground=r.ground + ["code/seed-engine/src/ext.rs"]) if r.names == ["Refine.Seed.Session.Laws"] else r for r in rows]}),
                         ("a changed premise", {"found": {**found, a.names[0]: [("def", "True")]}}), ("a theorem that was not walked", {"now": now + Counter(a.ties)})]:
        seen = len(faults(**{"rows": rows, "listed": listed, "walked": walked, "now": now, "found": found, "caught": caught, **change})) > len(wrong)
        unseen += not seen
        print(f"control, {what}:", "seen" if seen else "NOT SEEN")

    first = {}  # A clause counts at the first row that gives it a standing, also where two modules hold one name.
    for i, r in enumerate(rows):
        for c in r.clauses:
            first.setdefault((r.names[0], c, r.cls, r.verdict, r.instance), i)

    def size(r, once=True):  # A row added by reading counts as one clause. A field that only names another listed premise is counted there.
        own = set(r.clauses) - next(p for p in listed[r.names[0]] if set(r.clauses) <= set(p.clauses)).nested if r.clauses else {""}
        return sum(not (once and c) or rows[first[r.names[0], c, r.cls, r.verdict, r.instance]] is r for c in own)

    every = [p for ps in listed.values() for p in ps]
    print(f"\n{len(walked)} ties, {sum(walked.values())} top theorems")
    print(f"listed by the program: {sum(not p.unnamed for p in every)} premises with {sum(len(p.clauses) - len(p.nested) for p in every if not p.unnamed)} clauses, "
          f"and {sum(len(p.clauses) for p in every if p.unnamed)} hypotheses with no name in {sum(p.unnamed for p in every)} claims")
    added = Counter("".join(sorted({k for n in r.names for k in met.get(n, met.get(n.rsplit(".", 1)[0], ""))})) for r in rows if not r.clauses and r.kind in KINDS[:2])
    print(f"rows of laws and conditions added by reading: {sum(n for k, n in added.items() if 'A' in k)} name a premise that the walk meets, "
          f"{sum(n for k, n in added.items() if k and 'A' not in k)} a claim that holds the hypothesis, {added['']} neither")
    counted = [r for r in rows if r.verdict not in APART and size(r)]
    clauses, groups = Counter(), Counter()
    for r in counted:
        for key in [(r.kind,), (r.kind, r.cls), (r.kind, r.cls, r.verdict), (r.kind, "all", r.verdict), (r.kind, "listed" if r.clauses else "added")]:
            clauses[key] += size(r)
            groups[key] += 1
    print("\nclauses (rows), where a clause counts once for each standing that it has")
    print(f"{'':20}" + "".join(f"{v:>14}" for v in VERDICTS[:4] + ["no class", "all"]))
    for kind in KINDS:
        for cls in CLASSES + ["all"]:
            if groups[kind, cls] or cls == "all":
                cells = [(kind, cls, v) for v in VERDICTS[:5]] + [(kind, cls) if cls != "all" else (kind,)]
                print(f"{kind + ', ' + cls:20}" + "".join(f"{f'{clauses[c]} ({groups[c]})' if groups[c] else '':>14}" for c in cells))
    for kind in KINDS[:2]:
        print(f"{kind}: {clauses[kind, 'listed']} ({groups[kind, 'listed']}) from the list, {clauses[kind, 'added']} ({groups[kind, 'added']}) added by reading")
    share = lambda *key: f"{100 * clauses[key] / clauses['law',]:.0f}% of the clauses, {100 * groups[key] / groups['law',]:.0f}% of the rows"
    print("\nlaws that are only read:", share("law", "read"))
    print("laws on outside libraries:", share("law", "outside"))
    print("laws that are ideal:", share("law", "all", "ideal"))
    print("what the ideal laws leave aside, in clauses:", ", ".join(f"{u} {sum(size(r) for r in counted if r.kind == 'law' and u in r.up_to)}" for u in UP_TO))
    proved = [r for r in counted if r.kind == "law" and r.cls == "proved" and r.clauses]
    whole = [r for r in proved if any(p.claimed & set(r.ground) for p in listed[r.names[0]])]
    print(f"proved laws from the list: {sum(map(size, proved))} clauses, {sum(map(size, whole))} of them by a top theorem whose conclusion contains the premise")
    sample = Counter(d[4] for d in lines("_tie_sample.tsv"))
    print(f"a second reading of {sum(sample.values())} rows of laws: the same class and verdict in {sample['same']}, nearer to proved and holds in {sample['nearer']}, further in {sample['further']}")
    for verdict in ["false", "open"] + APART:
        some = [r for r in rows if r.verdict == verdict]
        print(f"\n{verdict}: {sum(map(size, some))} clauses in {len(some)} rows{f', {again} of them on clauses of a row above' if (again := sum(not size(r) for r in some)) else ''};", ", ".join(f"{k} {n}" for k, n in sum((Counter({r.kind: size(r)}) for r in some), Counter()).items()))
        for r in some:
            print(" ", r.kind, r.cls, ",".join(r.ties), " ".join(r.names) or "-", ",".join(r.clauses), "" if r.instance == "-" else "at " + r.instance)
    print("\nclauses of laws by tie: proved, run, outside, read; ideal, false, open")
    for tie in sorted(walked):
        own = [r for r in rows if r.kind == "law" and tie in r.ties and r.verdict not in APART]
        print(f"  {tie:22}", *(f"{sum(size(r, False) for r in own if x in (r.cls, r.verdict)):5}" for x in CLASSES[:4] + VERDICTS[1:4]))
    sys.exit(bool(wrong or unseen))


if __name__ == "__main__":
    write_list() if sys.argv[1:] == ["--list"] else main()
