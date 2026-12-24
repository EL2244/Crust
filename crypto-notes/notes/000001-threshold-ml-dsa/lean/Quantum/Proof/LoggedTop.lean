import Quantum.Proof.LoggedUnder
import Quantum.Proof.LoggedCut
import Quantum.Proof.BaseForm
import Common.Prog
import Common.Oracle
/-! # Counts, Logged, Under and CutOff, with a witness -/
noncomputable section
namespace Quantum.Log
open Classical Common Matrix

/-- One slot with a bit as its answer, and one bit of memory. -/
abbrev bit : Regs := { X := Unit, V := ZMod 2, W := Fin 2, K := 1 }
/-- The measurement of the memory. -/
def reads (i : Fin 2) : Matrix bit.Basis bit.Basis ℂ := diagonal fun z => if z.2.2 = i then 1 else 0
/-- The memory starts at 0 and a layer leaves it alone, so the branch of the outcome 1, with two classical calls, is dead. -/
def idle : Attacker Unit Unit (fun _ => ZMod 2) Unit := ⟨bit, fun z => if z = (fun _ => (), 0, 0) then 1 else 0, fun _ =>
  .layer {0} (fun _ => .ask () .ret) (.act 1 reads fun i => if i = 0 then .ret () else .ask () fun _ => .ask () fun _ => .ret ())⟩
/-- The caps need two classical calls, and live branches make none. So Counts and Logged give a program of the usual
model whose runs make no classical call, where Unroll alone allows two. -/
def DeadBranch : Prop := idle.Caps (fun _ => true) 1 1 1 2 ∧ ¬ idle.Caps (fun _ => true) 1 1 1 1 ∧
  (idle.tree ()).Live (fun _ => true) idle.start 0
theorem reads_apply (i : Fin 2) (ψ : bit.Basis → ℂ) (z) : (reads i *ᵥ ψ) z = (if z.2.2 = i then 1 else 0) * ψ z :=
  mulVec_diagonal ..
theorem reads_sum [inst : DecidableEq bit.Basis] : ∑ i, (reads i)ᴴ * reads i = 1 := by
  ext z z'
  have : z.2.2 = 0 ∨ z.2.2 = 1 := (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) z.2.2
  by_cases e : z = z'
  · subst e
    rcases this with h | h <;> simp [reads, Matrix.sum_apply, h]
  · simp [reads, Matrix.sum_apply, e]
theorem deadBranch : DeadBranch := by
  refine ⟨⟨?_, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le, le_rfl,
    reads_sum (inst := _), fun i => ?_⟩⟩, fun h => ?_, ?_⟩
  · show mass (S := bit) (fun z => if z = (fun _ => (), 0, 0) then 1 else 0) = 1
    simp [mass, apply_ite (‖·‖ : ℂ → ℝ)]
  · fin_cases i
    exacts [trivial, ⟨by decide, fun _ => ⟨by decide, fun _ => trivial⟩⟩]
  · exact absurd (((h.2 ()).2.2.2.2 1).2 0).1 (by decide)
  · refine Live.all _ fun v (i : Fin 2) hi => ?_
    suffices e : i = 0 by subst e; trivial
    by_contra e
    change i ∈ (born (S := bit) reads (shift {0} v fun z => if z = (fun _ => (), 0, 0) then 1 else 0)).support at hi
    generalize hψ : shift (S := bit) {0} v (fun z => if z = (fun _ => (), 0, 0) then 1 else 0) = ψ at hi
    by_cases z : ψ = 0
    · rw [z, born_zero] at hi; exact e ((PMF.mem_support_pure_iff _ _).1 hi)
    refine (mem_support_born (reads_sum (inst := _)) z i).1 hi (funext fun y => ?_)
    rw [reads_apply, ← hψ]
    by_cases a : y.2.2 = i
    · have : ¬ y.2.2 = 0 := a ▸ e
      simp [shift, this]
    · simp [a]
theorem all : Counts ∧ Logged ∧ Under ∧ DeadBranch ∧ CutOff := ⟨counts, logged, under, deadBranch, cutOff⟩
end Quantum.Log
