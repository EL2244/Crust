#!/usr/bin/env python3
"""claims.py [check [X...] | lock [X...] | update | tables | export FILE | report DIR]: the claims of lean/Challenge and their pins.

lean/pins.lock goes beyond lean/claims.lock of the shared checks, which covers the libraries by name only. It holds a SHA-256 for each claim, over its statement and all definitions under it, in this project and in Lean, Mathlib and
Aeneas (tools/kernels/Pins.lean). Proofs are not part of a hash. Translated functions count by their type, since translate.sh --check holds
them to the Rust. Four more hashes cover the theorems on library models (Lib), those that tools/coverage cites, those that the
documents cite or take a number from (lean/cited.txt) and the witnesses
(the theorems of Witness, those named _witness, those that nothing uses, and the definitions of Witness and Proof/Leak that nothing uses).
A line "under NAME" of cited.txt is a definition from which the documents take a number: a claim or a cited theorem must be stated with it.
"hidden" lists definitions whose source can read otherwise: an instance that Lean would not find by itself.

check    lock, after comparing lean/Challenge/X.lean with lean/Sylvanite/Solution/X.lean (tools/comparator, quick form)
lock     compares the built tree with pins.lock, claims.json and claims.txt; with X, only the claims of these files
update   rewrites both, cited.txt and the lines "witness" of claims.txt, which name the theorems of the four groups for the shared checks
tables   without Lean: both name the claims of Challenge, and cited.txt what the documents cite
export   compares the claims in an export file with pins.lock; refuses axioms other than Lean's three
report   writes proofs.md (the theorems that each proof cites), reading.md (the definitions under each claim) and statements.md (the claims with full names)
"""
import collections, hashlib, json, os, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN, EXE = ROOT / "lean", ROOT / "tools/kernels/.lake/build/bin/pins"
LOCK, JSON, CITED, SHARED = LEAN / "pins.lock", LEAN / "claims.json", LEAN / "cited.txt", LEAN / "claims.txt"
GEN, OURS = "Sylvanite.Gen.", "Sylvanite."
ORDER = "Hash Code Live Rom Qrom Traces Keccak Time Clients Tokens Hardening Simulation".split()
module = lambda p: ".".join(p.relative_to(LEAN).with_suffix("").parts)
sha = lambda s: hashlib.sha256(s.encode()).hexdigest()


def stated():
    """The claims as their files state them."""
    out = []
    for f in sorted((LEAN / "Challenge").glob("*.lean"), key=lambda f: (ORDER + [f.stem]).index(f.stem)):
        t = f.read_text()
        for m in re.finditer(r"/--((?:(?!-/).)*)-/\s*theorem (\S+)", t, re.S):
            text, about, model = re.fullmatch(r"(.*?)(?: About: (.*?)\. Model: (.*?)\.)?", " ".join(m[1].split())).groups()
            out.append(dict(n=len(out) + 1, name="Sylvanite.Claim." + m[2], file=str(f.relative_to(ROOT)),
                            line=t.count("\n", 0, m.start(2)) + 1, sentence=text, about=about, model=model))
    return out


def covering():
    """The theorems that tools/coverage cites, and their modules."""
    t = "".join(f.read_text() for f in sorted(ROOT.glob("tools/coverage/*.list")))
    names = [a + s + c for n in " ".join(re.findall(r"^proved \S+ : (.*?) :", t, re.M)).split()
             for a, b, c in re.findall(r"^([^{]*){?([^}]*)}?(.*)$", n) for s in b.split(",")]
    return sorted(set(names)), sorted(set(" ".join(re.findall(r"^import (.*)", t, re.M)).split()))


def citing():
    """The theorems that the paper and the documents name or take a number from, five that give the averages over oracles their meaning, one that a head in Challenge names,
    and the definitions that give a number."""
    sys.path.insert(0, str(ROOT / "writeup/"))
    import repo
    words = [x.strip() for m in ("lean", "leanthm") for _, ns in repo.uses(m) for x in ns.split(",")]
    words += [w for f in repo.HERE.glob("docs/*.in") for w in re.findall(r"\[\[!?(.*?)\]\]", f.read_text())]
    words += "playMean_eq qplayMean_eq measurable_pr_eval mean_eval mean_qrom swept_eq".split()
    proved = lambda n: repo.decls()[n][0] in ("theorem", "lemma")
    found = {n for w in words for x in repo.expand(w) for n in repo.resolve(x) if proved(n)} | set(filter(proved, repo.quoted()))
    found = sorted(found) + sorted("under " + n for n in repo.quoted() if not proved(n))
    return "".join(n + "\n" for n in found if not n.startswith(("Sylvanite.Claim.", "References.")))


def pins(mode, inputs, roots):
    b = subprocess.run([ROOT / "tools/kernels.sh", "build", "pins"], capture_output=True, text=True)
    if b.returncode or mode == "env" and (b := subprocess.run([ROOT / "tools/lk", "build", *inputs], capture_output=True, text=True)).returncode:
        sys.exit("".join(re.findall(r"^error.*\n", b.stdout + b.stderr, re.M)) + "claims: refused: the build fails")
    cmd = f"ulimit -s unlimited; exec {ROOT}/tools/lk {'plain' if mode == 'env' else 'env'} {EXE} \"$@\""
    out = subprocess.run(["bash", "-c", cmd, "pins", mode, *inputs, "--", *roots], stdout=subprocess.PIPE, text=True)
    if out.returncode:
        sys.exit("claims: refused")
    rows = collections.defaultdict(list)
    for l in out.stdout.split("\n")[:-1]:
        r = l.split("\t"); rows[r[0] if r[0] in ("module", "odd", "span", "from", "kernel") else "item"].append(r)
    items = {n: (k, m, sha(t), u.split()) for k, n, m, t, u in rows["item"]}
    if len(items) != len(rows["item"]):
        sys.exit("claims: refused: two constants print alike")
    return items, rows


def closure(items, roots, enter=lambda n: True):
    seen, todo = set(roots), list(roots)
    while todo:
        n = todo.pop()
        new = set(items[n][3]) - seen if enter(n) else set()
        seen |= new
        todo += new
    return seen


digest = lambda items, roots: sha("\n".join(sorted(f"{n} {items[n][2]}" for n in closure(items, roots))))


def computed(claims, whole):
    """The text of the three files, and for each claim the lines to read by module and the theorems that its proof cites."""
    names, cover = [c["name"] for c in claims], covering() if whole else ([], [])
    mods = sorted({"Sylvanite.Solution." + Path(c["file"]).stem for c in claims})
    if whole:
        mods, os.environ["PINS_ALL"] = [module(p) for p in sorted((LEAN / "Sylvanite").rglob("*.lean"))], "1"
    listed = CITED.read_text().splitlines() if whole else []
    cited, under = [l for l in listed if " " not in l], [l.split()[1] for l in listed if " " in l]
    items, rows = pins("env", mods, names + cover[0] + cited)
    bad = [f"missing: {n}" for n in names + cover[0] + cited if n not in items]
    reached = closure(items, [n for n in names + cited if n in items]) if under else ()
    bad += [f"{n} gives the documents a number, but no claim or cited theorem is stated with it" for n in under if n not in reached]
    files = {module(p) for p in (LEAN / "Sylvanite").rglob("*.lean") if not p.is_symlink()}
    bad += [f"no plain file for {r[1]}" for r in rows["module"] if r[1].startswith(OURS) and r[1] not in files]
    bad += [f"{n} has a name of translated code but is defined in {m}" for n, (k, m, _, _) in items.items()
            if k in ("code", "data") and not m.startswith(("Sylvanite.Proof.Leak.", "Sylvanite.TCB.Traces.") if n.startswith("Sylvanite.Leak.Of.") else GEN)]
    if bad:
        sys.exit("\n".join(bad) + "\nclaims: refused")
    span = {n: range(int(a), int(b) + 1) for _, n, a, b, _ in rows["span"]}
    gen = lambda n: items[n][1].startswith(GEN)
    ours = lambda n: items[n][1].startswith((OURS, "Standards.")) and not gen(n)
    read, cites = {}, {}
    for c in claims:
        n = c["name"]
        lines = lambda ns: {(items[x][1], l) for x in ns for l in span.get(x, ())}
        # What only translated code uses is not counted among the definitions.
        read[n] = lines(filter(ours, closure(items, [n], lambda x: ours(x) and items[x][0] != "code")))
        c["lines"], c["gen"] = len(read[n]), len(lines(filter(gen, closure(items, [n]))))
        cites[n] = sorted((m, t) for _, k, m, t, _ in rows["from"] if k == n and m.startswith(OURS))
    lock = [f"{n} {digest(items, [n])}" for n in names]
    lock += [f"kernel {n} {digest(items, [n])}" for n in sorted(r[1] for r in rows["kernel"])]
    others = {n for n, x in items.items() if x[0] == "theorem"} - {*names, *cover[0], *cited}
    library = {n for n in others if items[n][1].startswith("Sylvanite.TCB.Lib.")}
    for g, ns in (("library", library), ("coverage", cover[0]), ("cited", cited), ("witnesses", others - library)) if whole else ():
        lock.append(f"{g} {len(ns)} {digest(items, ns)}" if ns else sys.exit(f"claims: refused: no theorems for {g}"))
    lock += sorted({f"hidden {n}: " + " ".join(re.sub(r"_fvar.[0-9]+", "_", json.loads(t)).split()) for _, n, _, t, _ in rows["odd"]})
    by = collections.defaultdict(list)
    proved = {r[1] for r in rows["item"] if r[3].endswith(" thm")}
    for n in sorted({*others, *cover[0], *cited}):
        m = items[n][1]; n = "*" if n in proved and m.startswith(("Sylvanite.TCB.Lib.", "Sylvanite.Witness.")) else n
        by[m] += [n] * (n not in by[m])
    shared = [l for l in SHARED.read_text().splitlines() if not l.startswith("witness ")] if SHARED.exists() else []
    shared += [f"witness {m} {' '.join(ns)}" for m, ns in sorted(by.items())]
    return lock, "".join(l + "\n" for l in shared), "[\n" + ",\n".join(json.dumps(c, ensure_ascii=False) for c in claims) + "\n]\n", read, cites


sys.setrecursionlimit(100000)
if __name__ == "__main__":
    mode, *only = sys.argv[1:] or ["check"]
    claims = stated()
    bad = [f"{c['name']}: the comment lacks 'About: ... Model: ...'" for c in claims if not c["about"]]
    locked = LOCK.read_text().splitlines() if mode != "update" else []
    if mode == "update":
        if (ROOT / "writeup").exists():  # the trees of tools/kernels/selftest.sh write the list themselves
            CITED.write_text(citing())
        lock, shared, table, *_ = computed(claims, True)
        LOCK.write_text("".join(l + "\n" for l in lock)); JSON.write_text(table); SHARED.write_text(shared)
    elif mode == "tables":
        old = json.loads(JSON.read_text())
        bad += ["claims.json is stale"] * ([{k: o.get(k) for k in c} for o, c in zip(old, claims)] != claims or len(old) != len(claims))
        bad += ["cited.txt is stale"] * (CITED.read_text() != citing())
        bad += ["pins.lock names other claims"] * ([l.split()[0] for l in locked if l.startswith(OURS)] != [c["name"] for c in claims])
    elif mode in ("check", "lock"):
        if unknown := set(only) - {Path(c["file"]).stem for c in claims}:
            sys.exit(f"claims: no file {' '.join(unknown)} in lean/Challenge")
        claims = [c for c in claims if not only or Path(c["file"]).stem in only]
        if mode == "check":
            if subprocess.run([ROOT / "tools/comparator/run.sh", os.environ.get("COMPARE", "quick"), *only]).returncode:
                sys.exit(1)
            names = {w[2] for l in (ROOT / "target/comparator/names").read_text().splitlines() for w in [l.split()]
                     if w[0] == "claim" and (not only or w[1].split(".")[-1] in only)}
            bad += [f"{n}: not both commented and compared" for n in names ^ {c["name"] for c in claims}]
        lock, shared, table, *_ = computed(claims, not only)
        bad += [f"changed, or a definition under it: {l}" for l in lock if l not in locked]
        bad += [f"unused: {l}" for l in locked if l not in lock and not only]
        bad += ["claims.json is stale"] * (not only and JSON.read_text() != table)
        bad += ["claims.txt is stale"] * (not only and SHARED.read_text() != shared)
    elif mode == "export":
        items, rows = pins("export", only, [c["name"] for c in claims])
        bad += [f"{n}: not in the export as pinned" for _, n in rows["kernel"] if f"kernel {n} {digest(items, [n])}" not in locked]
        bad += [f"{n}: not in the export as pinned" for c in claims for n in [c["name"]] if n not in items or f"{n} {digest(items, [n])}" not in locked]
    elif mode == "report" and len(only) == 1:
        *_, read, cites = computed(claims, False)
        short, seen = lambda n: n.removeprefix(OURS), set()
        ledger = ["# Proofs of the claims", "", "The theorems from which lean/Sylvanite/Solution proves each claim.", "", "| Claim | Module | Theorems |", "|---|---|---|"]
        reading = ["# Reading list", "", "Lines of definitions under each claim, without translated code, and the modules that no earlier claim needs.", "",
                   "| Claim | Lines | New modules |", "|---|---|---|"]
        for c in claims:
            n = c["name"]; by = collections.defaultdict(list)
            for m, t in cites[n]: by[m].append(short(t))
            ledger += [f"| {short(n)} | {short(m)} | {', '.join(ts)} |" for m, ts in by.items()]
            new = collections.Counter(m for m, _ in read[n] if m not in seen); seen |= new.keys()
            reading.append(f"| {short(n)} | {c['lines']} | {', '.join(f'{short(m)} {k}' for m, k in sorted(new.items()))} |")
        reading += ["", f"All claims together: {len(set().union(*read.values()))} lines. The values behind num(..) are in Spec/Par*.lean."]
        Path(only[0]).mkdir(exist_ok=True)
        mods = sorted({"Sylvanite.Solution." + Path(c["file"]).stem for c in claims})
        out = subprocess.run([ROOT / "tools/lk", "plain", "lean", "--tstack=1000000", "--run", ROOT / "tools/Print.lean", *mods, "--", *(c["name"] for c in claims)],
                             stdout=subprocess.PIPE, text=True, check=True).stdout
        full = ["# Statements", "", "The claims as Lean reads them (tools/Print.lean). ⋯ is a proof.", "", out.rstrip()]
        for f, t in ("proofs.md", ledger), ("reading.md", reading), ("statements.md", full): Path(only[0], f).write_text("\n".join(t) + "\n")
    else:
        sys.exit(__doc__)
    if bad:
        sys.exit("\n".join(bad) + "\nclaims: refused: if the change is meant, run tools/claims.py update and read the difference")
    print(f"claims: {mode}: {len(claims)} claims")
