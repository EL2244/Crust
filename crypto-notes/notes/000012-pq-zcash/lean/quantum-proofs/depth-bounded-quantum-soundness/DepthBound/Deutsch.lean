import DepthBound.Attacks
import DepthBound.Fourier
/-! One query in superposition gives H 0 + H 1 with certainty. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

abbrev Two := St Unit (ZMod 2) (ZMod 2) 1
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1
/-- The Hadamard transform on the query and answer registers. -/
def had : Matrix Two Two ℂ := fun w' w => sgn (w'.2.1 0 * w.2.1 0 + w'.2.2 0 * w.2.2 0) / 2
theorem two_sum (f : Two → ℂ) : ∑ w, f w = ∑ a : ZMod 2, ∑ b : ZMod 2, f ((), fun _ => a, fun _ => b) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_unique]
  rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  exact Finset.sum_congr rfl fun _ _ => ((Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp _).symm
theorem z2_sum (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f
theorem z2 (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide
theorem z2_two : (1 : ZMod 2) + 1 = 0 := by decide
theorem had_iso : hadᴴ * had = 1 := by
  ext ⟨_, x, η⟩ ⟨_, x', η'⟩
  rw [mul_apply, two_sum, one_apply]
  simp only [z2_sum, conjTranspose_apply, had, Prod.mk.injEq, funext_iff, Fin.forall_fin_one, true_and]
  rcases z2 (x 0) with a | a <;> rcases z2 (x' 0) with b | b <;> rcases z2 (η 0) with c | c <;>
    rcases z2 (η' 0) with d | d <;> simp [a, b, c, d, sgn, z2_two] <;> norm_num
def deutsch : Attacker Unit (ZMod 2) (ZMod 2) 1 :=
  oneBatch (fun w => sgn (w.2.2 0) / 2) (by
    have (w : Two) : ‖sgn (w.2.2 0) / 2‖ ^ 2 = 1 / 4 := by unfold sgn; split_ifs <;> norm_num
    simp only [this, sum_const, card_univ]
    simp) had (con_iff.1 (con_of_iso had_iso))
theorem deutsch_final (H : ZMod 2 → ZMod 2) (w : Two) :
    ‖deutsch.final H w‖ = if w = ((), fun _ => H 0 + H 1, fun _ => 1) then 1 else 0 := by
  obtain ⟨_, x, η⟩ := w
  rw [deutsch, oneBatch_final, mulVec, dotProduct, two_sum]
  simp only [z2_sum, had, Prod.mk.injEq, funext_iff, Fin.forall_fin_one, true_and]
  rcases z2 (x 0) with a | a <;> rcases z2 (H 0) with b | b <;> rcases z2 (η 0) with c | c <;>
    rcases z2 (H 1) with d | d <;> simp [a, b, c, d, sgn, z2_two] <;> norm_num

end DepthBound
