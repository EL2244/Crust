import NistP.Small.Served.A64Base
import NistP.Small.Served.Paced
import NistP.Small.Prep.Joined
/-! # The writers of combs on the AArch64 machine, for one group of modes -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : ℕ} {X : Format C.p} {U : Setup} {d : Done} {D : Dump} {ms : List Mode} {i : ℕ}

theorem writers_stepped (hl : Loaded env p) (P : Planned (onlyEnv (offered 0) env) (only (offered 0) p) C R X d)
    (h : writtenPasses p (only early p) (only steady p) (only (offered 0) p) (only (offered 8) p) (only (offered 16) p) U d D ms) (le : U.le = X.le) (ok : D.Ok C R) (hi : i < 4) (k cpu pace) :
    Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ v, Performs env p (aapcs m.2) (call p U.F (writerRun (inMode D m.1 cpu v) l)) 0 f) C R X (inMode D k cpu pace) state inState i :=
  let ⟨steps, a, b⟩ := writtenPasses_steps hl P h le ok hi k cpu pace
  ⟨steps, a.imp fun _ _ ⟨w, f, r, s⟩ => ⟨w, f, fun m hm u => let ⟨⟨c, v, o, t, _⟩, _⟩ := r m hm cpu u; ⟨c, .inr ⟨v, fun q => nomatch q.1⟩, o, t, by omega⟩, s⟩, b⟩

def forWord (D : Dump) (cpu : ℕ) : Dump := { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu }

omit [Routines] in
theorem among {cpu : ℕ} (h : [(0 : W), 1].all fun d => ms.contains (cpu &&& 280, d)) : ∀ dit ∈ [(0 : W), 1], (cpu &&& 280, dit) ∈ ms := by simpa only [List.all_eq_true, List.contains_iff_mem] using h

theorem prepares_of {F cpu dit} (w : ∀ v ∈ pacesOf 99, Cleans env machine (aapcs dit) (call machine F (wipeRun ((forWord D cpu).paced v))) false) (h : dit ∈ [(0 : W), 1])
    (s : Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ v, Performs (onlyEnv plain env) base (aapcs m.2) (call base F (writerRun (inMode D m.1 cpu v) l)) 0 f) C R X (forCpu D cpu 0) state inState i)
    (hm : ∀ dit ∈ [(0 : W), 1], (cpu &&& 280, dit) ∈ ms) (c : Prep.fit D state inState i) :
    Prep.Joined env machine (aapcs dit) (call machine F) writerRun state C X (forWord D cpu) i false (pacesOf 99) (List.range 16) :=
  .of w ((Prep.Stepped.unpaced (D := forWord D cpu) (v := 0) (base_stepped (stepped s hm))).mono fun _ _ q v _ => q dit h v) ((Prep.fit_set ..).trans c) Prep.a64_nodup fun _ => Prep.a64_form _

end NistP.Small.A64
