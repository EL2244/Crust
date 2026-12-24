#!/usr/bin/env python3
"""Writes results/mutants/KIND.txt from logs of tools/mutants.py: the verdicts by file, and each surviving mutant with its reason.

    tally.py KIND RUN LOG [RUN LOG]...
    tally.py --check

RUN describes the run that wrote LOG. A mutant has the best verdict of any run. The reason is that of the
first line of reasons.txt whose two patterns match KIND:PLACE and the change. The record has the hash of
the changed files and of those in JUDGES and, where Lean judges, of the 162 claims as lean/claims.lock has them.
--check fails if a kind has no record, if a hash or a number of possible changes differs from the record,
or if the table in SOUNDNESS.md has other counts.
"""
import collections, hashlib, pathlib, re, sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[3] / "tools/check")]
import mutants, mutants_claims, record

mutants.load()
RESULTS = mutants.NOTE / "results/mutants"
RANK = {"invalid": 0, "survived": 1, "proof": 2, "ct": 2}
show = lambda text: " ".join(text.split())


def witnesses(names):
    """These files of lean/Witness/ and those that they import."""
    seen = {}
    for name in names.split():
        mutants.lean_imports(mutants.NOTE / "lean", "Witness." + name, seen)
    return " ".join(f"lean/{m.replace('.', '/')}.lean" for m in sorted(seen) if m.startswith(("Witness.", "Proof.Model.")))


source = lambda names: " ".join("code/src/" + name for name in names.split()) + " !code/src/*test* !*/asm/*"
VERIFIED = source("aes bytes.rs cpu.rs ct error.rs frodo kernels/frodo.rs kernels/scrub.rs lib.rs secret.rs sha3 std_specs.rs support.rs")
ROUTINES = "lean/Proof/Model lean/Proof/Arm/Routines lean/Proof/X86/Routines"
JUDGES = {
    "code": ROUTINES,
    "planted": ROUTINES,
    "kani": source("cpu cpu.rs frodo/kani_proofs.rs keccak kernels") + " tools/kani.sh",
    "verus": f"{VERIFIED} !*kani* tools/spec code/tests/vectors/frodo.txt",
    "clauses": f"{VERIFIED} !*kani* tools/verus-client.rs tools/verus_draws.py tools/verus_ranges.py",
    "contracts": "lean/tools/verus_to_lean.py " + witnesses("VerusCalls"),
    "claims": witnesses(" ".join(mutants_claims.PINS.values())),
}


def sites(kind):
    found = collections.defaultdict(set)
    for arch in ("x86_64", "aarch64"):
        for path in mutants.files(kind, arch):
            found[str(path.relative_to(mutants.NOTE))].update(mutants.KINDS[kind](path.read_text(), arch))
    return {name: len(s) for name, s in sorted(found.items()) if s}


def outcomes(kind, verdict, detail):
    """The columns in which a mutant counts. For machine code, the reason of the proof and what else was run."""
    if kind not in ("code", "planted") or verdict != "proof":
        return [verdict]
    control = "control proved" if "control: proved" in detail else "control passes the check"
    return [detail.split(";")[0].split()[-1]] + ["tests pass"] * ("tests: survived" in detail) + [control] * ("control: " in detail)


def table(head, rows):
    total = sum(rows.values(), collections.Counter())
    columns = [c for c in ("possible", "drawn") if c in total]
    columns += sorted(set(total) - set(columns), key=lambda c: (RANK.get(c, 3), c))
    rows = [*sorted(rows.items()), ("all" + "\t" * head.count("\t"), total)]
    return ["", "\t".join([head, *columns])] + ["\t".join([k, *(str(c[v]) for v in columns)]) for k, c in rows]


def head(kind, files, runs):
    """The head of a record in the form of tools/check/record.py."""
    files = [*files, *JUDGES.get(kind, "").split()]
    claims = re.findall(r".* FrodoAsm\.Challenge\..*", (mutants.NOTE / "lean/claims.lock").read_text())
    assert len(claims) == 162
    return [f"record: mutants {kind}", f"files: {record.digest(files, mutants.NOTE)} {' '.join(files)}",
            *[f"claims: {hashlib.sha256(' '.join(claims).encode()).hexdigest()[:16]}"] * (kind in ("code", "planted", "contracts", "claims")),
            "command: " + "; ".join(f"tools/mutants.py {run}" for run in runs)]


def tally(kind, runs):
    reasons = [line.split("\t") for line in (HERE / "reasons.txt").read_text().splitlines() if line and line[0] != "#"]
    best, lines = {}, {}
    for log in runs[1::2]:
        for row in (l.split("\t") for l in pathlib.Path(log).read_text().splitlines() if l.count("\t") == 4):
            name, line = row[1].split(":")
            text = lines.setdefault(name, (mutants.NOTE / name).read_text().split("\n"))
            assert kind == "planted" or row[4].startswith(show(text[int(line) - 1])[:160]), f"{row[1]} has changed"
            verdict, key = re.sub("same|open", "survived", row[0]), (name, int(line), row[4])
            best[key] = max(best.get(key, (0,)), (RANK.get(verdict, 3), verdict, row[3], row[2].partition("@")[0]))
    files = {name: collections.Counter(possible=n) for name, n in sites(kind).items()}
    changes, listed = collections.defaultdict(collections.Counter), collections.defaultdict(list)
    for (name, line, change), (_, verdict, detail, op) in sorted(best.items()):
        place, seen = f"{name}:{line}", outcomes(kind, verdict, detail)
        assert op != "none" or verdict == "survived", f"{place}: a change without effect is refused"
        files[name].update(["drawn", *seen])
        changes[f"{name.split('/')[-2] if kind == 'planted' else 'code' if kind == 'guards' else name}\t{op}"].update(seen)
        assert kind != "guards" or verdict != "invalid", place
        if verdict == "ct":
            listed["refused only by tools/ct, with the report in the last column"].append(f"{place}\t{change}\t{detail}")
        elif verdict == "proof" and kind == "verus":
            listed["refused only by a proof, at the place in the last column"].append(f"{place}\t{change}\t{detail}")
        elif (verdict == "survived" and op != "none"
              or kind == "code" and "tests pass" in seen):
            reason = next((r for a, b, r in reasons if re.search(a, f"{kind}:{place}") and re.search(b, change)), None)
            listed[reason or "NO REASON"].append(f"{place}\t{change}")
    assert kind != "guards" or changes["code\tnone"], "no control"
    out = head(kind, files, runs[::2]) + table("file", files)
    if kind in ("claims", "planted", "guards"):
        out += table("file\tchange", changes)
    for reason, found in listed.items():
        out += ["", f"# {len(found)}: {reason}"] + found
    if missing := listed.get("NO REASON"):
        sys.exit("no reason for\n" + "\n".join(missing))
    (RESULTS / f"{kind}.txt").write_text("\n".join(out) + "\n\nPASS\n")


def fault(kind):
    text = (RESULTS / f"{kind}.txt").read_text()
    top, first = text.split("\n\n")[:2]
    rows = [row.split("\t") for row in first.splitlines()]
    said, now = {row[0]: int(row[1]) for row in rows[1:-1]}, sites(kind)
    if said != now:
        return f"possible changes: {sorted(set(said.items()) ^ set(now.items()))}"
    if top.splitlines()[:-1] != head(kind, now, [])[:-1]:
        return "made from other files or claims"
    total = collections.Counter({name: int(n) for name, n in zip(rows[0][1:], rows[-1][1:])})
    none = sum(int(n) for row in re.findall(r"\tnone\t([\d\t]+)$", text, re.M) for n in row.split())
    valid, survived = total["drawn"] - total["invalid"] - none, total["survived"] - none
    row = rf"mutants/{kind}\.txt\).* \| {valid:,} \| {valid - survived:,} \| {survived:,} \|$"
    if not re.search(row, (mutants.NOTE / "SOUNDNESS.md").read_text(), re.M):
        return f"SOUNDNESS.md does not have {valid:,}, {valid - survived:,} and {survived:,}"


if sys.argv[1:] == ["--check"]:
    if faults := [f"{kind}.txt: {found}" for kind in mutants.KINDS if (found := fault(kind))]:
        sys.exit("\n".join(faults))
    print(f"tally.py: {len(mutants.KINDS)} kinds")
else:
    tally(sys.argv[1], sys.argv[2:])
