#!/usr/bin/env python3
"""audit.py: refuses words that could bend a proof, and writes Controls.lean, which imports the modules that hold controls: compiled code evaluates them, and nothing rests on them."""
import glob, os, re, sys
os.chdir(os.path.dirname(os.path.abspath(__file__)))
if os.system(sys.executable + ' lowered.py') or os.system(sys.executable + ' lint.py') or os.system(sys.executable + ' addresses.py') or os.system('cd ../..; ' + sys.executable + ' tools-aeneas/source.py ../code/small --tied'): sys.exit(1)
files = [f for f in sorted(glob.glob("**/*.lean", recursive=True)) if f != "Controls.lean" and "/test/" not in f and not f.startswith(tuple(sys.argv[1:]))]      # arguments: what to leave out, for a trial
control = re.compile(r"Faults|A64/Seeded|Dump/Glue|Methods/Glue|Layouts/(More/)?Glue|Rust/(Mends|Carried|Junk|LastTest|ReaderTest|Readings|Promises)|Port/Told|Served/Model|Routed/Unread")
controls = [f for f in files if control.search(f)]
files = [f for f in files if f not in controls]
for f in files:
    if re.search(r"(?m)^#control ", t := open(f).read()) or (x := set(re.findall(r"(?m)^import NistP\.Small\.(\S+)", t)) & {c[:-5].replace("/", ".") for c in controls}): sys.exit(f"{f}: a control")
for f in controls:
    if "/-- STATUS" in open(f).read(): sys.exit(f"{f}: a statement among controls")
fields = [(f, w) for f in "Ifma Ifma128 Avx2 Mulx Neon Sve".split() for w in (0, 1)] + [("Words", 0)]      # every family is checked to be whole
wanted = {f'all_{c} "{f}" {w}' for c in ("cases", "writers", "left") for f, w in fields} | {'all_cases "C" 0', 'all_cases "C" 1', "all_joined"} | {f'all_routed "{f}{(384, 521)[w]}"' for f, w in fields if f != "Ifma128"}
if missing := wanted - {re.sub(r'(routed \S+) .*', r"\1", l) for f in files if re.search("All|Left|Joined", f) for l in re.findall(r"(?m)^all_.*", re.sub(r"(?s)/-.*?-/", "", open(f).read()))}: sys.exit(f"no {sorted(missing)}")
counts = dict(calls=15, cases=15, layouts=1, listed=6, runs=13, crossed=11, detected=11, joined=1, laid=15, left=13, left_under=13, methods=13, new=13, places=13, routed=11, spare=1, under=150, watched=11, writers=13, wrong=13)
texts = [re.sub(r"(?s)/-.*?-/", "", open(f).read()) for f in files if re.search("All|Left|Joined|Cases|Places|Cross|Listed|Spare|Any|Choice|Quiet|Writers", f)]
for c in {c for t in texts for c in re.findall(r'elab "all_([a-z_]+)', t)}:
    if counts.get(c) != len({l for t in texts for l in re.findall(rf"(?m)^all_{c}( .*|$)", t)}): sys.exit(f"all_{c}: another number of families")
open("Controls.lean", "w").write("".join(f"import NistP.Small.{f[:-5].replace('/', '.')}\n" for f in controls) + "/-! Written by audit.py. -/\n")
under, todo = set(), glob.glob("../Routines/**/*.lean", recursive=True) + files      # what is imported from the directories of the routines' checkers
while todo:
    for m in re.findall(r"(?m)^import NistP\.(?!Small\.)(\S+)", open(todo.pop()).read()):
        if (g := "../" + m.replace(".", "/") + ".lean") not in under: under.add(g); todo.append(g)
under = sorted(f for f in under if f.startswith(("../Cores", "../Models", "../Cert", "../Entries")))
for f in [f for f in files if f not in ("Aeneas/Audit/Tool.lean", "Aeneas/Writers/Tactic.lean", "Read/Deep.lean", "Read/ForIr.lean", "Read/Stage.lean")] + controls + glob.glob("../SmallBase/*/*.lean") + glob.glob("../Routines/**/*.lean", recursive=True) + under:
    text = open(f).read()
    if f in ("Check/Net.lean", "Check/Plot.lean", "Clang/AnyAll.lean", "Dump/WrittenFaults.lean", "Check/Over.lean", "Check/Plan.lean", "Check/Stub.lean", "Step/Start.lean", "Text/Time.lean", "Routine/StrictSound.lean"): text = re.sub("unsafe|partial" + "|implemented_by|opaque" * (f == "Check/Net.lean") + "|addDecl" * (f == "Routine/StrictSound.lean"), "", text)      # searches and tactics
    if f[3:-5] in "Cert/Inv/ArithCert Cert/Shell/Run Cert/Shell/Tactic Cores/Glue/Find Cores/Glue/Search Cores/P384Avx2/Solve Cores/P384Ifma256/FlowFind Cores/P521Ifma256/Plain Models/Link/Kernel Models/Link/Record Models/Link/ReplaySound Models/Link/Write".split(): text = re.sub("unsafe|partial|implemented_by|opaque|addDecl", "", text)      # likewise, and commands that hand declarations to the kernel; basis.py refuses statements that reach them
    if f not in controls and re.search(r"\b(native_decide|bv_decide|by_running|ofReduceBool)\b|\+native|native *:=", text): sys.exit(f"{f}: compiled evaluation")
    if m := re.search(r"\b(sorry|admit|axiom|implemented_by|extern|unsafe|partial|csimp|addDecl|skipKernelTC)\b|(?m:^((private|protected|noncomputable|public) +|@\[[^\]]*\] *)*opaque )", re.sub(r'/-.*?-/|--[^\n]*|(?<!\w)r(#*)".*?"\1|\x27\\?"\x27|"(?:\\.|[^"\\])*"', "", text, flags=re.S)):
        sys.exit(f"{f}: {m[0]}")
print(len(files), "modules,", len(controls), "controls")
