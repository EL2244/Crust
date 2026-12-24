#!/usr/bin/env python3
"""lint.py [FILES]: refuses Lean source with holes, with commands that run code or change the syntax, and a changed Lake configuration.
Comments may name the refused words; code may not."""
import json, os, pathlib, re, sys, tomllib, unicodedata
bad = (r"\b(?<!\w\.)(sorry|sorryAx|admit|native_decide|bv_decide|bv_tac|bv_check|axiom|opaque|unsafe|partial|implemented_by|extern|csimp"
       r"|ofReduceBool|trustCompiler|skipKernelTC|run_(cmd|elab|meta|tac)|by_elab|initialize|addDecl\w*|Lean|elab\w*|macro\w*|syntax|notation\d?"
       r"|infix[lr]?|prefix|postfix|binder_predicate|declare_\w+|d?simproc\w*|unif_hint|export)\b|\A\s*(module|prelude)\b|\bimport (?!(Mathlib|Aeneas|Standards|Forms|Sylvanite|Meta)\b)"
       r"""|sorryAx|ofReduceBool|trustCompiler|skipKernelTC|\+native|debug\.|doc\.verso|#(?!(?:[ui](?:8|16|32|64|128|size|scalar))\b)[a-z]|(?<![\w)'])#[a-z]|'\\?"'|\br#*"|«(?!\w+»)""")
known = r'^local (notation "(Word|U|CCz|𝓛|𝓗)" =>|macro "paths" h:ident : tactic =>)'
rc = 0
# Words end where Lean's names end: a keyword can follow a superscript without a space.
find = lambda pattern, code, flags=0: re.finditer(pattern, code, flags | re.A)
# The checks tell folders by the names of modules: Sylvanite and TCB hold folders only, and TCB/Ct holds files only.
for p in [*pathlib.Path("lean").glob("Sylvanite/*.lean"), *pathlib.Path("lean").glob("Sylvanite/TCB/*.lean"), *pathlib.Path("lean").glob("Sylvanite/TCB/Ct/*/")]:
    print(f"{p}: Sylvanite and TCB hold folders only, and TCB/Ct files only"); rc = 1
for d, ds, fs in (w for top in ("lean", "code", "references") for w in os.walk(top)):
    for x in ds + fs:
        if os.path.islink(f"{d}/{x}"):
            print(f"{d}/{x}: a symbolic link hides files from the checks"); rc = 1
    ds[:] = [x for x in ds if x not in (".lake", "node_modules", "target")]
files = lambda d: [p for p in sorted(pathlib.Path(d).rglob("*.lean")) if len(sys.argv) == 1 or str(p) in sys.argv]


def strip(p):
    """The file without comments. Text on which this reading and Lean's could differ is refused."""
    global rc
    s, out, i = p.read_text(), [], 0
    while m := re.compile(r'/-|--|"(\\.|[^"\\])*"', re.S).search(s, i):
        out.append(s[i:m.start()])
        i, odd = m.end(), False
        if m[0][0] == '"':
            out.append(m[0])
            # Braces in a string can hold code, unless the string is an argument of a function.
            plain = p.parts[1] == "Meta" or s.endswith(" ascii ", 0, m.start())
            odd = not plain and "{" in re.sub(r"\{[\w.]+\}", "", m[0]) or "/-" in m[0] or "--" in m[0]
        else:
            # After another character, this can be the end of a token such as // or <-.
            odd = m.start() > 0 and s[m.start() - 1] not in " \n" or s.startswith("/--/", m.start())
            if m[0] == "--":
                i = s.find("\n", i) % (len(s) + 1)
            else:
                depth = 1
                while depth and (n := re.compile("/-|-/").search(s, i)):
                    depth, i = depth + (1 if n[0] == "/-" else -1), n.end()
                odd |= depth > 0
                out.append(" " + "\n" * s.count("\n", m.start(), i))
        if odd:
            print(f"{p}:{s.count(chr(10), 0, m.start()) + 1}: put a space before a comment; no braces or comment marks in strings"); rc = 1
    return "".join(out) + s[i:]


# Letters that look like others, and characters that reorder or hide text.
letters = set("ÂöüŵˢˣΓΔΘΛΞΣΦΨΩαβγδεζηθικλμνξπρστυφχψωᴴᵀᵢᵥᶜᶠᵒᵈ²³¹⁰⁴⁵⁶⁷⁸⁹₀₁₂₃₄₅₆₇₈₉ₐₑₖₗₘₙₚₛₜℂℓℕℚℝℤ𝒜𝒩𝒪𝒳𝓗𝓛𝓝")
for p in files("lean/Sylvanite") + files("lean/Meta") + files("lean/Challenge"):
    s = p.read_bytes().decode()
    for c in set(re.sub(r"\bΧ\b", "", s) if p.parts[2] in ("Proof", "Witness") else s) - letters - {"\n", " "}:
        if unicodedata.category(c)[0] in "CMZ" or c > "~" and (c.isalnum() or "\u2100" <= c <= "\u214f" or "\u0370" <= c <= "\u03ff"):
            print(f"{p}: character U+{ord(c):04X}"); rc = 1
for p in files("lean/Sylvanite") + files("lean/Challenge"):
    code = strip(p)
    if p.parts[1] == "Challenge":  # a claim ends with its missing proof
        code = re.sub(r":=\s+sorry\n(?=\n|\Z)", ":=\n", code)
        if re.search(r"\binclude\b|\bvariable\b(?! \{[^:\n]*: Type\}( \[LinearOrder \S+\])*\n)", code, re.A) or any("/-" in c[2:] for c in re.findall(r"/-.*?-/|--[^\n]*", p.read_text(), re.S)):
            print(f"{p}: a hypothesis outside the theorem, or a comment in a comment"); rc = 1
    code = re.sub(known, "", code, flags=re.M)
    for m in find(bad, code):
        print(f"{p}:{code.count(chr(10), 0, m.start()) + 1}: {m[0]}"); rc = 1
    # Under Of, lean/Meta makes the traces and simulators of the code; only those of the hash (Of.shake) are written by hand.
    for m in find(r"\b(namespace|def|abbrev|theorem|lemma|instance|structure|inductive|class|alias)\s+(\S*\.)?«?Of»?\.(?!shake\.(tr|sim)\b)|\bnamespace\s+(\S*\.)?«?Of»?\s", code):
        print(f"{p}: {m[0]}: hand-written name under Of"); rc = 1
    if m := re.search(r"\bsimulate_with\b(?!( (?!as )[\w.]+)+ as «with»$)|\b(by_elabq|run_tacq)\b", code, re.M | re.A):
        print(f"{p}: {m[0]}"); rc = 1
    # Gen holds definitions only, which tools/raw.py compares with Aeneas's.
    rest = re.sub(r"^(open Aeneas Aeneas.Std Result ControlFlow Error|attribute \[-instance\] optionCoe|set_option (linter.\w+ false|max\w+ \d+)"
                  r"|scoped instance : (\w+) := \3\.\w+_rs)$", "", code, flags=re.M)
    if p.parts[2] == "Gen" and (m := re.search(r"(?<![\w«])(?<![\w»]\.)(instance|attribute|set_option|open|local|scoped|deriving|theorem|lemma|private|example)\b|@\[[^]]*\b(instance|simp|step|coe|ext)\b", rest, re.A)):
        print(f"{p}: {m[0]}"); rc = 1
    if p.parts[2] == "Gen" and any("/-" in c[2:] for c in re.findall(r"/-.*?-/|--[^\n]*", p.read_text(), re.S)):
        print(f"{p}: a comment in a comment"); rc = 1
    if re.search(r"\bimport Meta\b(?!\.Num$)", code, re.M | re.A) and p.parts[2:4] not in (("Proof", "Leak"), ("TCB", "Traces")):
        print(f"{p}: only Sylvanite/Proof/Leak and TCB/Traces may import Meta, but for Meta.Num"); rc = 1
# The files of note 000014 import each other only, and have two notations and one tactic of their own.
for p in map(pathlib.Path, pathlib.Path("tools/standards.list").read_text().split() if os.path.exists("tools/standards.list") else []):
    if p.suffix == ".lean" and p.exists():
        code = re.sub(r'^(macro "bound" : tactic =>|@\[inherit_doc\] scoped infixl:70 " mod " => mod|scoped macro:max A:term noWs "\[" x:term ", " y:term ", " z:term "\]" : term =>)$|#v(?=\[)', "", strip(p), flags=re.M)
        for m in find(bad + r"|\bimport (?!(Standards|Forms)\.)|\b(attribute|set_option)\b|@\[(?!(scoped )?simp\]|ext\]|inherit_doc\])", code):
            print(f"{p}:{code.count(chr(10), 0, m.start()) + 1}: {m[0]}"); rc = 1
# The statements against outside references read as Lean, Mathlib and the references define.
for p in files("references"):
    if p.parts[1] == ".lake":
        continue
    code = re.sub(r"^import (References|VCVio|ToMathlib|Sylvanite)(\.\w+)+$", "", strip(p), flags=re.M)
    odd = "".join(sorted(letters)) + "𝔹ᵗ«»¬·×→↔←∀∃∈∧∨≠≤≥≃∅∘∞▸⊢⟨⟩‹›Σ"
    for m in find(bad + r"|\b(import|instance|attribute|local|private|set_option|alias|include|renaming|match_\w*)\b|(?<![\w?'])_\w+|@\[|[^\n -~" + odd + "]", code):
        print(f"{p}:{code.count(chr(10), 0, m.start()) + 1}: {m[0]}"); rc = 1
    classes = [c for v in re.findall(r"\bvariable\b.*(?:\n .*)*", code, re.A) for c in re.findall(r"\[(?:∀[^,]*, )?(\S*)", v)]
    if (len(p.parts) != 3 or len(re.findall(r"\bnamespace\b", p.read_text(), re.A)) != 1 or set(classes) - {"DecidableEq", "Fintype", "Nonempty", "SampleableType"}
            or any("/-" in c[2:] for c in re.findall(r"/-.*?-/|--[^\n]*", p.read_text(), re.S))):
        print(f"{p}: one folder, one namespace, no hypothesis outside a theorem, no comment in a comment"); rc = 1
# lean/Meta builds terms for Sylvanite/Proof/Leak and TCB/Traces. It may add commands and tactics that start with a keyword, and has no attributes.
# Meta/Num adds the one term num(..).
for p in files("lean/Meta"):
    code = strip(p)
    if str(p) == "lean/Meta/Num.lean":
        code = re.sub(r'^(syntax \(name := numeral\) "num\(" term "\)" : term$|@\[term_elab numeral\] def elabNumeral )', "", code, flags=re.M)
    code = re.sub(r'^(elab|macro) "[\w ]+"( "[^"\\\n]*"| \w+:\w+\*?)* : (command|tactic) =>', "", code, flags=re.M)
    for m in find(r"\b(sorry|axiom|macro|syntax|elab|attribute|macro_rules|elab_rules|declare_\w+|notation\d?|infix[lr]?|prefix|postfix|binder_predicate|unif_hint|export|skipKernelTC"
                         r"|\w*(term_elab|command_elab|delab|unexpander|Parser\.add|addParser|addInstance|modifyEnv|setEnv|addDeclWithoutChecking)\w*"
                         r"|import (Sylvanite\.(?!Spec|Gen|TCB\.(Model|Traces)|Proof\.Leak\.)))\b|@\[|debug\.", code):
        print(f"{p}:{m[0]}"); rc = 1
# No other options, plugins or libraries. tools/sources.py checks the sources of the packages in the manifest.
lake = tomllib.loads(pathlib.Path("lean/lakefile.toml").read_text())
git = {"name": "mathlib", "git": "https://github.com/leanprover-community/mathlib4", "rev": "d13f23b723b8a846827a245b89c10fc7d3f11612"}
if (set(lake) != {"name", "defaultTargets", "enableArtifactCache", "restoreAllArtifacts", "leanOptions", "require", "lean_lib"}
        or lake["leanOptions"] != {"autoImplicit": False, "relaxedAutoImplicit": False, "linter": {"all": False}}
        or any(set(x) != {"name", "globs"} for x in lake["lean_lib"]) or pathlib.Path("lean/lakefile.lean").exists()
        or lake["require"] != [{"name": "aeneas", "path": ".lake/aeneas"}, {"name": "standards", "path": ".lake/standards"}, git]):
    print("lean/lakefile.toml has other entries than expected, or lean/lakefile.lean exists"); rc = 1
sys.exit(rc)
