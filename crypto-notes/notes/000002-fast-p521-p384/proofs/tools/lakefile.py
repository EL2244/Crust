#!/usr/bin/env python3
"""Prints lakefile.toml.  Usage: tools/lakefile.py [--release [--serial]] [PACKAGE_DIRECTORY] > lakefile.toml

The checkers that run inside certificates are compiled to native code: the modules of Machine, Arith, Entries and
Word that depend on no other package, with what they import.  Each is a library of its own, so that a
change rebuilds only the modules that import it.  With --release, `autoImplicit` is off in the statements and
linters are off, as they store paths in the compiled modules.  Lake does not see the files that modules read: run tools-machine/fresh.py before a build.
With --serial the declarations of a module are elaborated one after the other, so that threads do not change their order."""
import os, re, sys
release, serial = "--release" in sys.argv, "--serial" in sys.argv
sys.argv = [a for a in sys.argv if not a.startswith("--")]
root = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
imps, readers, certs, evaluates = {}, {}, set(), set()
for d, _, fs in os.walk(os.path.join(root, "NistP"), followlinks=True):
    for f in fs:
        if f.endswith(".lean") and f[0] != "." and "/Small" not in d and "/GoSmall" not in d:
            p = os.path.join(d, f)
            m, text = os.path.relpath(p, root)[:-5].replace("/", "."), open(p).read()
            imps[m] = re.findall(r"^import\s+(\S+)", re.sub(r"/-.*?-/", "", text, flags=re.S), re.M)
            if re.search(r'native_decide|cert_decide|decide \+kernel|bv_decide|^[a-z_0-9]+ .*"[^"]*"|^def main', text, re.M):
                certs.add(m)
            if re.search(r'native_decide|decide \+kernel|bv_decide', text):
                evaluates.add(m)
            # commands whose files give the contents of statements
            for c in re.finditer(r'^(x86_program|x86_text|a64_program|a64_text|asm_words|fn_table|c_program|c_texts|call_text|sym_run|sym_run64|sym_cases|abi_extract|abi_extract64|sym_extract) .*(\n +.*)*', text, re.M):
                for x in re.findall(r'"([^"]*)"', c[0]):
                    for y in (x, x + ".con", x + ".fn", x + ".abi64") if "_extract" in c[1] else (x,):
                        y = os.path.normpath(os.path.join(os.path.dirname(m.replace(".", "/")), y))
                        if os.path.isfile(os.path.join(root, y)) and not ("_extract" in c[1] and re.search(r"^sym_(run|run64|cases) ", text, re.M)):
                            readers.setdefault(m, set()).add(y)
own = [d for d in ("SmallBase", "Small", "GoSmall") if os.path.isdir(os.path.join(root, "NistP", d))]      # libraries of their own
memo = {}
def core(m):
    if m not in imps:
        return m.split(".")[0] in ("Init", "Std", "Lean", "Isa")
    if m not in memo:
        memo[m] = all(core(i) for i in imps[m])
    return memo[m]
want = set()
def add(m):
    if m in imps and m not in want:
        want.add(m)
        for i in imps[m]:
            add(i)
for m in imps:
    if m.split(".")[1] in ("Machine", "Arith", "Word", "Entries", "Kernel") and core(m) and not re.search(r"Test|CrossCheck|Sound$|Lemmas$", m):
        add(m)
# the same for the checkers of single cores: modules that hold no certificate and read no file
def plain(m):
    if m not in imps:
        return True
    if m not in pmemo:
        pmemo[m] = m in want or (m not in certs and m not in readers and all(plain(i) for i in imps[m]))
    return pmemo[m]
pmemo = {}
for m in imps:
    if re.match(r"NistP\.(Cores|Routines|Entries|Vartime|OverScript|Models\.Link|Inversion\.(Hull|Tree\w*))\b", m) and core(m) and plain(m) \
            and not re.search(r"Test|Sound$|Lemmas$", m):
        add(m)
# and for the parsers and checkers of Edge
def bare(m):
    return m not in imps or m in want or m not in readers and m not in evaluates and all(bare(i) for i in imps[m])
for m in imps:
    if m.startswith("NistP.Edge.") and core(m) and bare(m) and not re.search(r"Test|Sound$|Lemmas$|Rules$|Tactic$|Memory$", m):
        add(m)
# and for what the checkers of Small import
for d in own:
    for f in os.listdir(os.path.join(root, "NistP", d, "Check")):
        for i in re.findall(r"^import\s+(\S+)", open(os.path.join(root, "NistP", d, "Check", f)).read(), re.M):
            add(i)
for m in "Cert.Shell.Basic Cert.Shell.Facts Cores.P521Ifma256.PlainSound Word.OutlineSound Word.SubstSound".split():      # and these
    add("NistP." + m)
# a root stands for the modules below it as well
bad = [m for m in imps if m not in want and any(m.startswith(w + ".") for w in want)]
assert not bad, bad
STRICT = (r"NistP\.(Machine|Spec|Protocol|Edge)\.|NistP\.(Arith\.(Spec|Link|Double)|Entries\.(Compose\w*|Masks\w*|Provides|Run|Spec)|Vartime\.\w*Spec|"
          r"Formulas\.(Repr|Slp)|Cores\.(Common|Key)\.Spec|Cert\.Shell\.(Basic|Facts|Ideal|P\d+\.\w*Defs)|Word\.(Table|Text|Helpers\w+))$")
# with --release every module is a target of the one library that holds its options
name = lambda p, m: '"%s_%s"' % (p, m[6:].replace(".", "_"))
strict = {m for m in imps if m not in want and re.match(STRICT, m)}
below = sorted(x for x in imps if x not in want and x not in strict and any(x.startswith(m + ".") for m in strict))
rest = sorted(m for m in imps if m not in want and m not in below and m not in strict)
targets = ['"NistP"'] + ['"%s"' % d for d in own] + release * (['"Statements"'] + [name("Below", m) for m in below] + [name("Checkers", m) for m in sorted(want)])
print('''# Written by tools/lakefile.py.
name = "nistp"
defaultTargets = [%s]
weakLeanArgs = ["--tstack=8000000"]
''' % ", ".join(targets) + release * ("leanOptions = {linter.all = false%s}\n" % (serial * ", Elab.async = false, maxHeartbeats = 4000000")) + '''
[[require]]
name = "isa"
path = "../../000015-processor-model/lean"

[[require]]
name = "standards"
path = "../../000014-standards/lean"

[[require]]
name = "standards-theorems"
path = "../../000014-standards/theorems"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

[[require]]
name = "aeneas"
path = ".lake/packages/aeneas"

[[lean_lib]]
name = "NistP"
globs = [%s]
''' % (",\n  ".join('"%s"' % m for m in rest) if release else '"NistP.+"'))
# the modules that hold definitions and statements are read without automatic variables
def options(m):
    return "leanOptions = {autoImplicit = false}\n" if release and re.match(STRICT, m) else ""
if release:
    print('[[lean_lib]]\nname = "Statements"\nleanOptions = {autoImplicit = false}\nroots = [')
    for m in sorted(strict):
        print('  "%s",' % m)
    print("]\n")
for m in below * release:
    assert not any(x.startswith(m + ".") for x in strict), m
    print('[[lean_lib]]\nname = %s\nroots = ["%s"]\n' % (name("Below", m), m))
for x in sorted(f[:-5] for f in os.listdir(os.path.join(root, "tools")) if f.endswith(".lean") and re.search(r"^def main", open(os.path.join(root, "tools", f)).read(), re.M)):
    print('[[lean_exe]]\nname = "%s"\nsrcDir = "tools"\nroot = "%s"\nsupportInterpreter = true\n' % (x.lower(), x))
# a module below another one comes later and so belongs to its own library
for m in sorted(want):
    print('[[lean_lib]]\nname = "Checkers_%s"\nroots = ["%s"]\nprecompileModules = true\n%s' % (m[6:].replace(".", "_"), m, options(m)))
# the proofs of the code: the checkers below Check (without Mathlib) are compiled
def globs(d):      # the programs in folders named test are not modules
    if not any(os.path.basename(x) == "test" and any(f.endswith(".lean") for _, _, fs in os.walk(x) for f in fs) for x, _, _ in os.walk(os.path.join(root, d))):
        return [d.replace("/", ".") + ".+"]
    l = sorted(os.listdir(os.path.join(root, d)))
    return [(d + "/" + f[:-5]).replace("/", ".") for f in l if f.endswith(".lean")] + [g for f in l if f != "test" and os.path.isdir(os.path.join(root, d, f))
            and any(y.endswith(".lean") for _, _, fs in os.walk(os.path.join(root, d, f)) for y in fs) for g in globs(d + "/" + f)]
for d in own:
    print('[[lean_lib]]\nname = "%s"\nroots = ["NistP.%s"]\nglobs = [%s]\nleanOptions = {autoImplicit = false}\n' % (d, d, ",\n  ".join('"%s"' % g for g in globs("NistP/" + d))))
    for m in sorted(f[:-5] for f in os.listdir(os.path.join(root, "NistP", d, "Check")) if f.endswith(".lean")):
        print('[[lean_lib]]\nname = "Checkers_%s_Check_%s"\nroots = ["NistP.%s.Check.%s"]\nprecompileModules = true\nleanOptions = {autoImplicit = false}\n' % (d, m, d, m))
# and their copies over other strings
for m in ["Basic", "Ir"] + sorted("Copy." + f[:-5] for f in os.listdir(os.path.join(root, "NistP/Small/Read/Copy")) if re.match(r"(Check|Edge).*lean$", f)) if os.path.isdir(os.path.join(root, "NistP/Small/Read")) else []:
    print('[[lean_lib]]\nname = "Checkers_Small_Read_%s"\nroots = ["NistP.Small.Read.%s"]\nprecompileModules = true\nleanOptions = {autoImplicit = false}\n' % (m.replace(".", "_"), m))
# the Rust crate as Charon and Aeneas translate it, and the proofs about it (tools-aeneas)
print('[[lean_lib]]\nname = "Fastp"\nglobs = ["Fastp.+"]\n')
print('[[lean_lib]]\nname = "SmallAeneas"\nroots = ["NistP.Small.Aeneas"]\nglobs = ["NistP.Small.Aeneas.+"]\nleanOptions = {autoImplicit = false}\n')
