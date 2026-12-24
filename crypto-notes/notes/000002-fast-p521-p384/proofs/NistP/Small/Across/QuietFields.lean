import NistP.Small.Across.QuietMachine
import NistP.Small.Across.FieldsX86
import NistP.Small.Across.FieldsA64
/-! # The programs on secrets of all fields wipe -/
namespace NistP.Small.Across
variable [Routines]
open Isa Isa.Core Isa.X86 Aeneas.Join
set_option maxRecDepth 100000
set_option exponentiation.threshold 700
variable {env : Isa.Core.Env} {D : Dump}

def bare (D : Dump) : Bool := D.numbers.all fun i => 100 ≤ i || !(D.run i).secret || [0, 1, 2, 12].contains i && (D.run i).memOut.isEmpty && !(D.run i).memIn.contains 119 && (i == 2 || !paired (D.run i))

theorem bare_with (h : bare D) (l) : bare { D with constants := l } := by simpa only [bare, Dump.numbers, paired, Text.run_with D l] using h

theorem bare_elim (h : bare D) {i} (hi : i ∈ D.numbers) (s : ((D.runOf i).secret && i < 100) = true) :
    i < 100 ∧ i ∈ [0, 1, 2, 12] ∧ (D.run i).secret = true ∧ ((D.runOf i).memOut = [] ∧ 119 ∉ (D.runOf i).memIn) ∧ (i = 2 ∨ paired (D.runOf i) = false) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at s
  rw [Dump.runOf, if_pos s.2] at s ⊢
  have := List.all_eq_true.1 h i hi
  simp only [s.1, Nat.not_le.2 s.2, decide_false, Bool.not_true, Bool.false_or, Bool.and_eq_true, List.contains_iff_mem, List.isEmpty_iff, Bool.not_eq_true', ← Bool.not_eq_true, Bool.or_eq_true, beq_iff_eq] at this
  exact ⟨s.2, this.1.1.1, s.1, ⟨this.1.1.2, this.1.2⟩, this.2.imp_right Bool.eq_false_iff.2⟩

theorem silent86 {C : Curve} {X : Format C.p} {f} (b : bare D) (cl : closed D) (secret : ∀ v < 16, ∀ i ∈ X86.secrets, X86.Keeps env X86.machine C X (X86.field f) (D.paced v) i)
    (signs : ∀ v ∈ pacesOf 2, X86.Keeps env X86.machine C X (X86.field f) (D.paced v) 2) : Silent env X86.machine [sysV] (call86 f) D where
  wipes := List.forall_mem_singleton.2 fun v i hi hv s => by
    obtain ⟨lt, m, se, -, e⟩ := bare_elim b hi s
    have : X86.Keeps env X86.machine C X (X86.field f) (D.paced v) i := e.elim (· ▸ signs v (low_le hv)) fun e => secret v (low_lt e hv) i m
    rw [X86.Keeps, if_pos (by rw [Dump.run_paced]; exact se)] at this
    obtain ⟨c, y, a, o, r, w, -⟩ := this
    rw [call86_run cl v hi, Dump.runOf, if_pos lt]
    exact ⟨c, y, _, .of_over a, o, r, w⟩
  bare := fun i hi s => (bare_elim b hi s).2.2.2.1

theorem silent64 {F cpu} (b : bare D) {spec : A64.Mode → ℕ → ℕ → List W → List W → Prop}
    (runs : ∀ m ∈ A64.modes, ∀ v, ∀ i ∈ [0, 1, 2, 12], A64.Keeps env A64.machine m.2 (A64.call A64.machine F ((A64.inMode D m.1 cpu v).run i)) (spec m v i)) :
    Silent env A64.machine abis (A64.call A64.machine F) { D with constants := (D.constants.set 129 (cpu &&& 280)).set 109 cpu } where
  wipes := both fun dit hd v i hi _ s => by
    obtain ⟨lt, m, se, -⟩ := bare_elim (bare_with b _) hi s
    obtain ⟨c, y, a, o, r, -⟩ := runs _ (A64.mode_mem cpu hd) v i m
    rw [Dump.runOf, if_pos (by omega)]
    rw [if_pos (by rw [Text.run_with] at se; show ((A64.inMode D _ cpu v).run i).secret = true; rw [show A64.inMode D _ cpu v = { D with constants := _ } from rfl, Text.run_with]; exact se)] at a
    exact ⟨c, y, _, .of_over a.1, o, r, a.2.1⟩
  bare := fun i hi s => (bare_elim (bare_with b _) hi s).2.2.2.1

end NistP.Small.Across
