import Common.Prog
open Common

noncomputable section
namespace Shared.Games
namespace Ring
open Classical Finset Function
open scoped ENNReal

variable {n : ℕ} {α : Type}

theorem each_pmf_apply (p : Fin n → PMF α) (v : Fin n → α) : each n p v = ∏ i, p i (v i) := by
  induction n with
  | zero =>
    rw [Subsingleton.elim v Fin.elim0]
    show PMF.pure _ _ = _
    simp
  | succ n ih =>
    show ((p 0).bind fun a => (each n fun i => p i.succ).bind fun w => PMF.pure (Fin.cons a w)) v = _
    rw [PMF.bind_apply, Fin.prod_univ_succ]
    rw [tsum_eq_single (v 0)]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail v)]
      · rw [PMF.pure_apply, if_pos (Fin.cons_self_tail v).symm, mul_one, ih]; rfl
      · intro w hw
        rw [PMF.pure_apply, if_neg, mul_zero]
        intro e; apply hw; rw [e]; rfl
    · intro a ha
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 (fun w => ?_), mul_zero]
      rw [PMF.pure_apply, if_neg, mul_zero]
      intro e; apply ha; rw [e]; rfl

end Ring

end Shared.Games
