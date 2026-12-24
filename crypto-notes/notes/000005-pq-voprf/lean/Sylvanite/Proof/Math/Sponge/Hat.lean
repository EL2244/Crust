import Sylvanite.Proof.Math.Sponge.Ratio
/-! Indifferentiability from the two halves of the proof. -/
open ENNReal
namespace Sylvanite.Sponge
variable {M R C α : Type} (S : Sponge M R C)

/-- The walks at the end do not change the output, whatever answers the queries. -/
theorem run_hat {σ : Type} (h : ∀ q, σ → PMF (SumR (fun _ => R × C) (fun _ => R) q × σ))
    (c : Prog M R C α) (ms : List M) (s : σ) :
    ((S.hat c ms).run h s).map Prod.fst = (c.run h s).map Prod.fst := by
  induction c generalizing ms s with
  | pure a =>
    rw [hat, ← Comp.bind_def, Comp.run_bind, PMF.map_bind]
    simp [PMF.pure_map]
  | query q k ih => rcases q with q | m <;> simp only [hat, Comp.run_query, PMF.map_bind, ih]
  | sample p k ih => simp only [hat, Comp.run_sample, PMF.map_bind, ih]

variable [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R] [Nonempty C] [DecidableEq R]
  [DecidableEq C] {l : ℕ}

theorem ideal_run (c : Prog M R C α) : (S.ideal l).run c = (S.idealRun l c).map Prod.fst :=
  (congrArg (PMF.bind · _) (PMF.pure_map ..)).trans (PMF.pure_bind ..)

omit [DecidableEq M] [Nonempty R] [Nonempty C] in
theorem rpm_hat (c : Prog M R C α) : S.rpm.run (S.hat c []) = S.rpm.run c :=
  congrArg (PMF.bind _) (funext fun π => S.run_hat _ c [] π)

theorem indiff_of_bad (h : S.BadGoal l) : S.Indiff l fun N => (N : ℝ≥0∞) ^ 2 / Fintype.card C := by
  intro α c N hc hl
  refine Close.symm (Close.of_le fun E => ?_)
  have e : (S.idealRun l c).map Prod.fst = (S.idealRun l (S.hat c [])).map Prod.fst :=
    (S.run_hat _ c [] _).symm
  rw [ideal_run, e, Privacy.Pr_map, ← rpm_hat]
  refine le_trans ?_ (add_le_add (S.ratio (l := l) α _ E) (h α c N hc hl))
  refine le_trans (Privacy.Pr_mono _ fun o _ ho => ?_) (Privacy.Pr_or _ _ _)
  exact (em (S.Full o.2)).imp_left fun hf => ⟨ho, hf⟩

end Sylvanite.Sponge
