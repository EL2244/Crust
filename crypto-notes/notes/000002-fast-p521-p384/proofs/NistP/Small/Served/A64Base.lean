import NistP.Small.Served.Joined
import NistP.Small.Prep.Builds
import NistP.Small.A64.Writers
import NistP.Small.A64.Machine
/-! # Modes and steps for the AArch64 runs -/
namespace NistP.Small.A64
variable [Routines]
open Isa Isa.Core Isa.X86
variable {env : Env} {p : Program} {C : Curve} {R : C.S} {X : Format C.p}

def forCpu (D : Dump) (cpu pace : ℕ) : Dump := inMode D (cpu &&& 280) cpu pace

theorem group_mem (cpu : ℕ) : ∃ ms ∈ [modesWith 0, modesWith 256], ∀ dit ∈ [(0 : W), 1], (cpu &&& 280, dit) ∈ ms := by
  have : cpu &&& 280 = cpu % 2 ^ 9 &&& 280 := ((Nat.and_assoc cpu (2 ^ 9 - 1) 280).symm.trans (congrArg (· &&& 280) (Nat.and_two_pow_sub_one_eq_mod cpu 9)))
  have few : (List.range (2 ^ 9)).all fun c => [modesWith 0, modesWith 256].any fun ms => [(0 : W), 1].all fun d => ms.contains (c &&& 280, d) := by decide +kernel
  simpa only [this, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] using List.all_eq_true.1 few _ (List.mem_range.2 (Nat.mod_lt cpu (by decide)))

theorem mode_mem (cpu : ℕ) {dit : W} (h : dit ∈ [(0 : W), 1]) : (cpu &&& 280, dit) ∈ modes :=
  let ⟨_, a, b⟩ := group_mem cpu
  List.mem_flatten.2 ⟨_, a, b dit h⟩

theorem stepped {F D cpu i} {ms : List Mode} (h : Prep.Stepped (fun l f => ∀ m ∈ ms, ∀ v, Performs env p (aapcs m.2) (call p F (writerRun (inMode D m.1 cpu v) l)) 0 f) C R X (forCpu D cpu 0) state inState i)
    (hm : ∀ dit ∈ [(0 : W), 1], (cpu &&& 280, dit) ∈ ms) :
    Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env p (aapcs dit) (call p F (writerRun (forCpu D cpu v) l)) 0 f) C R X (forCpu D cpu 0) state inState i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, f, r, s⟩ => ⟨w, f, fun dit hd => r (cpu &&& 280, dit) (hm dit hd), s⟩, b⟩

theorem cleans {F dit D} (h : Wipes env p F dit D) : Cleans env p (aapcs dit) (call p F (wipeRun D)) :=
  let ⟨c, v, o, r, _, w, s, z⟩ := h
  ⟨rfl, rfl, c, v, o, r, w, s, z⟩

/-! The fields without SVE are proved where its instructions do not run. -/

theorem base_loaded (hl : Loaded env machine) : Loaded (onlyEnv plain env) base := base_eq ▸ only_loaded hl
theorem base_call : call base = call machine := by
  have : frame base = frame machine := by kernel_decide
  funext F r; simp only [call, this]; rw [← base_eq]; rfl
theorem base_performs {A g i f} (h : Performs (onlyEnv plain env) base A g i f) : Performs env machine A g i f := by
  rw [← base_eq] at h
  exact h.imp fun _ h => ⟨h.1.imp only_over fun k => ⟨only_valid k.1, k.2⟩, h.2⟩
theorem base_cleans {A g} (h : Cleans (onlyEnv plain env) base A g) : Cleans env machine A g := by
  rw [← base_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.imp fun _ h => ⟨only_valid h.1, h.2⟩⟩
theorem base_stepped {F D cpu i} (h : Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs (onlyEnv plain env) base (aapcs dit) (call base F (writerRun (forCpu D cpu v) l)) 0 f) C R X (forCpu D cpu 0) state inState i) :
    Prep.Stepped (fun l f => ∀ dit ∈ [(0 : W), 1], ∀ v, Performs env machine (aapcs dit) (call machine F (writerRun (forCpu D cpu v) l)) 0 f) C R X (forCpu D cpu 0) state inState i :=
  let ⟨steps, a, b⟩ := h
  ⟨steps, a.imp fun _ _ ⟨w, f, r, s⟩ => ⟨w, f, fun dit hd v => base_call ▸ base_performs (r dit hd v), s⟩, b⟩

end NistP.Small.A64
