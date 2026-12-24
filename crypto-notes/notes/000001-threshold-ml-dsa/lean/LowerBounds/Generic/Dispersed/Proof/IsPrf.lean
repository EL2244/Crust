import LowerBounds.Generic.Dispersed.Proof.Tables
/-! # The advantage against a keyed function is the common one -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact

theorem isPrf : IsPrf := by
  intro K X Y _ _ _ _ F D
  unfold keyed prf
  congr 1
  · refine congrArg _ (congrArg _ (funext fun k => ?_))
    rw [via_via]
    exact congrArg (Prog.via · D) (funext fun x => (via_call _ _).symm)
  · rw [pr_random, pr_closed, mean_aside, lawWith_via]
    refine congrArg _ (Match.run (Rel := fun T u => u.1 = T) (fun x T u h => ?_) _ rfl _ _ fun _ _ _ _ => rfl)
    subst h
    rw [lawWith_call]
    exact Match.ro (unif _) (o := u.1 x) (s₁ := u.1) (s₂ := u) rfl (fun _ => rfl) (ro_elim _ _ _) rfl

end LowerBounds.Generic.Dispersed
