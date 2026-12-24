"""What gen.py, check.py and facts.py read from the tree."""
import hashlib, json, os, re, sys
from functools import cache
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LEAN = ROOT / "lean/Sylvanite"
S = {s["name"]: s for s in json.loads((ROOT / "params/suites.json").read_text())["suites"]}
lock = dict(l.split()[:2] for l in (ROOT / "lean/pins.lock").read_text().splitlines() if l.strip())
sys.path.append(str(ROOT / "tools"))
from claims import stated
counted = {c["name"]: c for c in json.loads((ROOT / "lean/claims.json").read_text())}
CLAIMS = {c["name"].split(".")[-1]: counted.get(c["name"], {}) | c | {"lock": lock.get(c["name"], "?")[:16]} for c in stated()}
PAR = {k: int(v) for f in [*LEAN.glob("Spec/Par*.lean"), *LEAN.glob("*/Par.lean")] for k, v in re.findall(r"abbrev (\w+) : Nat := (\d+)", f.read_text())}


def numerals(text):
    """Lean text with each num(e) of Meta/Num.lean replaced by its value."""
    return re.sub(r"num\(((?:[^()]|\([^()]*\))*)\)", lambda m: str(eval(m[1].replace("/", "//").replace("^", "**"), dict(PAR))), text)


@cache
def decls():
    """Full name -> (kind, file, source text) for the declarations, fields and constructors under lean/Sylvanite, and the theorems of references/lock."""
    out = {}
    head = re.compile(r"^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |nonrec )*)"
                      r"(theorem|lemma|def|abbrev|structure|inductive|class|instance) +([^\s({\[:]+)")
    for p in sorted(LEAN.rglob("*.lean")) + sorted(ROOT.glob("references/References/*.lean")):
        text = re.sub(r"/-.*?-/", lambda m: "\n" * m[0].count("\n"), p.read_text(), flags=re.S)
        stack, cur = [], None
        for line in text.split("\n"):
            if m := re.match(r"namespace (\S+)", line):
                stack += m[1].split("."); cur = None
            elif m := re.match(r"(?:noncomputable )?section\b *(\S*)|mutual", line):
                stack += [None] * len((m[1] or "").split(".")); cur = None
            elif re.match(r"end\b", line):
                del stack[-len(line.split()[-1].split(".")):]
                cur = None
            elif m := head.match(line):
                n = m[3][7:] if m[3].startswith("_root_.") else ".".join([s for s in stack if s] + [m[3]])
                cur = out[n] = [m[2], os.path.relpath(p, LEAN), line]
                if "private" in m[1]: del out[n]; cur = None
                name = n
            elif cur and (line.startswith(" ") or line.startswith("|")):
                cur[2] += "\n" + line
                if cur[0] in ("structure", "class") and (m := re.match(r"  \(?([\w' ]+?) +:", line)):
                    for f in m[1].split(): out.setdefault(f"{name}.{f}", ["field", cur[1], line])
                if cur[0] == "inductive" and (m := re.match(r" *\| (\w+)", line)):
                    out.setdefault(f"{name}.{m[1]}", ["ctor", cur[1], line])
            elif line.strip():
                cur = None
    pinned = (ROOT / "references/lock").read_text().split() if (ROOT / "references").exists() else []
    return {n: d for n, d in out.items() if not n.startswith("References.") or n in pinned}


def expand(name):
    return [name.replace("<S>", s) for s in S] if "<S>" in name else [name]


@cache
def ends():
    out = {}
    for n in decls(): out.setdefault(n.split(".")[-1], []).append(n)
    return out


def resolve(name):
    """The full names that end in this name. Names under References are written in full."""
    return [n for n in ends().get(name.split(".")[-1], []) if n == name or n.endswith("." + name) and not n.startswith("References.")]


@cache
def quoted():
    """The declarations from which the documents take numbers: those of constants.txt, those that facts.py reads itself, and the theorem stated with epsZk."""
    names = [l.split(" | ")[1] for l in (HERE / "constants.txt").read_text().splitlines() if l[0] != "#"]
    names += "cl_<S>_zk shown_<S> size_<S> <S>_keyRate <S>_blindFails Privacy.c<S> SuiteId.keyNoGrind SuiteId.keyTight ClientCfg.Ok.zk".split()
    return {r for x in names if x[0] != "@" and "/" not in x for n in expand(x) for r in resolve(n)}


sha = lambda s: hashlib.sha256(s.encode()).hexdigest()[:16]


def digest(name):
    """A hash of the source of a declaration, for a theorem up to its proof, with the values of its numerals."""
    kind, _, src = decls()[resolve(name)[0]]
    src = src.split(":= by")[0] if kind in ("theorem", "lemma") else src
    return sha(numerals(src))


@cache
def sources():
    return {str(p.relative_to(HERE)): re.sub(r"(?<!\\)%.*", "", p.read_text()) for d in ("sec", "app") for p in sorted(HERE.glob(d + "/*.tex"))}


def uses(macro):
    """(place, first argument) of each use of a macro."""
    for p, t in sources().items():
        for m in re.finditer(re.escape("\\" + macro) + r"\{((?:[^{}]|\{[^{}]*\})*)\}", t):
            yield f"{p}:{t.count(chr(10), 0, m.start()) + 1}", m[1]
