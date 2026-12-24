import Quantum.Lift.Proof.Alone
/-! # Controls for the solver with one oracle alone -/
noncomputable section
namespace Quantum.Cells.Witness
open Classical Common
/-- With the whole table as the key, the term for the permutation is 0. So the bound says something on cost only at a
family with a short key. -/
def TableKey : Prop := ∀ (Y : Type) [Fintype Y] [Nonempty Y] D, TwoStep.sprp (K := Equiv.Perm Y) (fun π => π) D = 0
/-- Close refuses a point mass against a fair coin at the shares 1/2, and admits it at the share 1. -/
def Shares : Prop := ¬ Close (unif Bool) (PMF.pure true) (1 / 2) (1 / 2) ∧ Close (unif Bool) (PMF.pure true) 1 0
theorem witnesses : TableKey ∧ Shares := by
  refine ⟨fun Y _ _ D => ?_, ?_, unif Bool, fun a => by simp, fun a => ?_⟩
  · unfold TwoStep.sprp
    simp only
    rw [abs_eq_zero, sub_eq_zero]
  · rintro ⟨μ, a, b⟩
    have a := a false
    have b := b false
    simp [PMF.pure_apply] at a b
    norm_num at a
    linarith
  · cases a <;> simp [PMF.pure_apply] <;> norm_num [abs_le]
end Quantum.Cells.Witness
