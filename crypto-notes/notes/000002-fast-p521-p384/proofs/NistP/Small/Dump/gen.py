#!/usr/bin/env python3
"""gen.py: writes the modules of this folder, and the four constants of the memory layout in ../Check/Tape.lean."""
import glob, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
names = sorted(f[:-4] for f in glob.glob("*.txt"))
import re
for f in glob.glob('*[0-9].lean'): os.remove(f)
t = open("../Check/Tape.lean").read()
for k, v in zip("digitsAt scratchAt fieldAt memoryWords".split(), re.search(r"memory (.*)", open(names[0] + ".txt").read())[1].split()):
    t = re.sub(r"def %s := .*" % k, "def %s := %d" % (k, int(v, 16)), t)
if t != open("../Check/Tape.lean").read(): open("../Check/Tape.lean", "w").write(t)
open("Data.lean", "w").write("import NistP.Small.Check.Tape\nimport NistP.Kernel.Written\n/-! # The dumps, written out -/\nnamespace NistP.Small.Dumps\n\n" +
    "".join(f'written compiled {n} : Dump := .parse (include_str "{n}.txt")\n' for n in names) + "\nend NistP.Small.Dumps\n")
for n in names:
    c, r = ("P521", 576) if n.endswith("521") else ("P384", 384)
    open(n.capitalize() + ".lean", "w").write(f"""import NistP.Small.Main
import NistP.Small.Dump.Data
namespace NistP.Small.Dumps

theorem {n}_ok [Routines] : {n}.Ok {c} (2 ^ {r}) := .plain (by kernel_decide)

end NistP.Small.Dumps
""")
    size = 66 if r == 576 else 48
    open("Glue" + n.capitalize() + ".lean", "w").write(f"""import NistP.Small.Api
import NistP.Small.Dump.{n.capitalize()}
namespace NistP.Small.Dumps

/-- The programs of {n} on the machine of tapeFn (OnTape.of). -/
#control {n}_tape : ((List.range 15).all {{ {n} with narrow := 1, zeros := 0, form.fresh := false }}.tapeOk && (List.range 4).all {{ {n} with narrow := 1, zeros := 0, form.fresh := false }}.writerOk) = true
/-- The functions of fastp.h on the model of the glue: signing for all lengths of the digest up to the size of n, verification for two (OnGlue.of). -/
#control {n}_glue : ([(0, 0), (1, 0), (5, 0), (3, 32), (3, {size}), (4, 32), (4, {size})] ++ (List.range {size + 1}).map (2, ·)).all (fun x : ℕ × ℕ => {{ {n} with form.fresh := false }}.glueOk x.1 x.2) = true

end NistP.Small.Dumps
""")
formats = dict(portable384="format384", portable521="format521", mulx384="formatMulx384", mulx521="X86.formatMulx521", neon384="Small.neon384", neon521="Small.neon521",
               ifma384="X86.formatIfma384", ifma521="X86.formatIfma521", avx2521="(Avx2.format521 dg)",
               avx2384="Avx2.format384", sve384="Small.sve384", sve521="Small.sve521", words384="Small.words384")
formats.update(ifma128521=formats["ifma521"], ifma128384=formats["ifma384"])
top = lambda imports, doc: "".join(f"import NistP.{m}\n" for m in imports) + f"/-! # {doc} -/\nnamespace NistP.Small.Dumps\nset_option maxRecDepth 100000\nset_option exponentiation.threshold 700\n\n"
end = "\nend NistP.Small.Dumps\n"
shape = lambda n, k: (n[-3:], re.findall(r"shape (\w+ \w+ \w+)", open(n + ".txt").read())[k == "img"])
rep = {(n, k): min(m for m in names if shape(m, k) == shape(n, k)) for n in names for k in ("img", "pub")}  # one list of residues for each shape
reps = sorted({(r, k) for (n, k), r in rep.items()})
for f in glob.glob("Entries*.lean"): os.remove(f)
open("Tables.lean", "w").write(top(["Small.Witness", "Small.Dump.All"], "The tables of G that fastp_init made, in the words of each field, and their residues") + "".join(
    f'written {n}_{k} : List Isa.W := (imageOf (include_str "{n}.{k}")).1\n' for n in names for k in ("img", "pub")) + "".join(
    f'written residues_{r}_{k} : List ℕ := (imageOf (include_str "{r}.{k}")).2\n' for r, k in reps) + end)
for r, k in reps:
    open(f"Entries{r.capitalize()}{k}.lean", "w").write(top(["Small.Dump.Tables", "Kernel.All"], "The residues are the entries of a comb of G") +
        f"theorem entries_{r}_{k} : entriesOk P{r[-3:]} ({r}.consts.shape {int(k == 'img')}) residues_{r}_{k} = true := by kernel_decide\n" + end)
parts = dict(mulx384=("Words.Avx2", "format384, limbFormat, Class.Fits"), mulx521=("X86.Mulx521Base", "X86.limbsMulx521, limbFormat, Class.Fits"), neon384=("Words.Signed", "Small.sve384, Tabled, Signed.format, Signed.Fits"), words384=("Words.Format", "Tabled, format384, limbFormat, Class.Fits, if_neg (show ¬ 0 = 9 by decide)"),
             neon521=("Words.Halves", "halves521, Tabled, Fits29, if_neg (show ¬ 0 = 9 by decide), if_neg (show ¬ 0 = 10 by decide), if_neg (show ¬ 0 = 4 by decide), if_neg (show ¬ 0 = 5 by decide)"),
             ifma384=("Words.Ifma", "X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide)"), ifma521=("Words.Ifma", "X86.raised, limbFormat, Class.Fits, if_pos (show 0 < 200 by decide)"), avx2521=("Words.Avx2", ""), avx2384=("Words.Avx2", ""),
             sve384=("Words.Signed", "Tabled, Signed.format, Signed.Fits"), sve521=("Words.Signed", "Tabled, Signed.format, Signed.Fits"))
parts.update(ifma128521=parts["ifma521"], ifma128384=parts["ifma384"])
entry = lambda n, f: f"def {n}_{f} (l : List Isa.W) (v : ℕ) : Bool := @decide (Avx2.Plain Avx2.layout{n[-3:]} 0 l (v : ZMod params{n[-3:]}.p)) (by simp only [Avx2.Plain, Avx2.Fits]; infer_instance)\n"
one_by_one = lambda n: entry(n, "entry") + f"""def {n}_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all fun i => {n}_entry (Avx2.entry Avx2.layout{n[-3:]} l i) (t.getD i 0)
theorem {n}_sound {dg(n)}(k l t) (h : {n}_is k l t = true) : {formats[n]}.is k l t := by
  simp only [{n}_is, {n}_entry, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h; exact h
"""
dg = lambda n: "{dg} " * (n == "avx2521")
formatted = [n for n in names if n in formats]
for n in formatted:
    c, x, a, b = n[-3:], formats[n], rep[n, "img"], rep[n, "pub"]
    m, unfolded = parts.get(n, ("Words.Format", "limbFormat, Class.Fits"))
    more, unfolded = ["Small." + m], "simp only [" + unfolded
    open(f"Image{n.capitalize()}.lean", "w").write(top([f"Small.Dump.Entries{a.capitalize()}img"] + more, "A witness") + (one_by_one(n) if "avx2" in n else f"""def {n}_at : {{Q : ℕ → List Isa.W → List ℕ → ℕ → Prop // ∀ k l t, {x}.is k l t = (t.length ≤ k ∧ ∀ i < t.length, Q k l t i)}} := ⟨_, fun _ _ _ => rfl⟩
def {n}_entry (k : ℕ) (l : List Isa.W) (t : List ℕ) (i : ℕ) : Bool := @decide ({n}_at.1 k l t i) (by
  unfold {n}_at; {unfolded}]; infer_instance)
def {n}_is (k : ℕ) (l : List Isa.W) (t : List ℕ) : Bool := t.length ≤ k && (List.range t.length).all ({n}_entry k l t)
theorem {n}_sound (k l t) (h : {n}_is k l t = true) : {x}.is k l t := by
  simp only [{n}_is, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact {n}_at.2 k l t ▸ ⟨h.1, fun i hi => @of_decide_eq_true _ (_) (h.2 i hi)⟩
""") + f"""/-- STATUS: the dumped words hold the secret comb of G in the format of the field. -/
theorem {n}_image {dg(n)}: Image P{c} {n} {x} {n}_img :=
  .of {n}_ok residues_{a}_img ((show {a}.consts.shape 1 = {n}.consts.shape 1 by kernel_eval) ▸ entries_{a}_img) {n}_sound (by kernel_decide)
""" + end)
    open(f"Public{n.capitalize()}.lean", "w").write(top([f"Small.Dump.Entries{b.capitalize()}pub"] + more, "A witness") + (entry(n, "fits") if "avx2" in n else f"""def {n}_fits (l : List Isa.W) (v : ℕ) : Bool := @decide ({x}.rep 0 l (v : ZMod params{c}.p)) (by
  unfold {x}; {unfolded}, if_neg (show ¬ 0 = 200 by decide)]; infer_instance)
""") + f"""/-- STATUS: the dumped words hold the public comb of G in the format of the field. -/
theorem {n}_public {dg(n)}: PublicImage P{c} {n} {x} {n}_pub :=
  .of {n}_ok residues_{b}_pub ((show {b}.consts.shape 0 = {n}.consts.shape 0 by kernel_eval) ▸ entries_{b}_pub) (test := {n}_fits) (fun _ _ => (@of_decide_eq_true _ (_) ·)) (by kernel_decide) (by kernel_decide)
""" + end)
open("Images.lean", "w").write("".join(f"import NistP.Small.Dump.{k}{n.capitalize()}\n" for n in formatted for k in ("Image", "Public")))
open("GlueAll.lean", "w").write("".join(f"import NistP.Small.Dump.Glue{n.capitalize()}\n" for n in names))
open("All.lean", "w").write("".join(f"import NistP.Small.Dump.{n.capitalize()}\n" for n in names))
