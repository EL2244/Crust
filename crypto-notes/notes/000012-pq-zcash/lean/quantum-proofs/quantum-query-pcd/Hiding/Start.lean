import Hiding.Hybrids
import Hiding.LeaveHidTools
/-! The first state. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
theorem start_nn (m0 : M) : nn (S.start m0) = 1 := by
  have := S.π.plain_law (cl := (some : Cu → Option Cu)) (fun x => if x.2 = m0 then ((√(Fintype.card (Φ →ₗ[K] Y)))⁻¹ : ℝ) else 0) fun _ _ => True
  rw [cut_true, cut_true] at this
  refine this.trans ?_
  have pos : (0:ℝ) < Fintype.card (Φ →ₗ[K] Y) := by exact_mod_cast Fintype.card_pos
  simp only [nn, Fintype.sum_prod_type]
  rw [sum_congr rfl fun f _ => sum_eq_single m0 (fun x _ n => by simp [n]) (by simp)]
  simp [pos.ne']
theorem start_sm (m0 : M) : Sm S.π none 0 (S.start m0) := by
  have e : ∀ x, S.start m0 x = if x.1 = S.π.c0 ∧ x.2.2 = m0 then unif x.2.1 else 0 := fun x => S.π.plain_start m0 x
  refine ⟨fun x n i hi => n ?_, fun ⟨c, D, m'⟩ n => ?_⟩
  · rw [e, unif, prod_eq_zero (mem_univ i) (by rw [hi]; rfl), ite_self]
  rw [Pic.comp, ctl_apply] at n
  simp only [e] at n
  by_cases k : c = S.π.c0 ∧ m' = m0
  swap
  · simp [k, mulVec, dotProduct] at n
  refine ⟨k.1 ▸ S.π.uses0, Nat.le_zero.2 (card_eq_zero.2 (eq_empty_of_forall_notMem fun i hi => n ?_))⟩
  obtain ⟨a, b⟩ : i ≠ none ∧ D i ≠ none := by simpa [dom] using hi
  simp only [k, and_self, if_true]
  exact swS_unif _ D i (S.π.mem_free.2 ⟨by simpa using a, by simp [S.π.B0]⟩) b
end Zk
end QueryPcd
