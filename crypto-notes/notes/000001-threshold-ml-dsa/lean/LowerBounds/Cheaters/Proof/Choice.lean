import LowerBounds.Cheaters.Statement.Choice
/-! # Proof of the bounds on free choices -/
noncomputable section
namespace LowerBounds.Cheaters
open Classical Common
open scoped ENNReal

theorem mean_le_of_ratio {V : Type} {π : ℝ≥0∞} {p p' : PMF V} (h : ∀ v, π * p v ≤ p' v) (g : V → ℝ≥0∞) :
    π * mean p g ≤ mean p' g := by
  unfold mean
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun v => ?_
  rw [← mul_assoc]
  gcongr
  exact h v

theorem freeChoice_holds : FreeChoice := by
  intro W V O rest honest cheat verdict π h E
  unfold chance session
  simp only [mean_bind]
  rw [← mean_mul]
  refine mean_mono _ fun w _ => ?_
  exact mean_le_of_ratio (h w) _

theorem alwaysOneValue_holds : AlwaysOneValue := by
  intro W V O rest honest pick verdict π h E
  refine freeChoice_holds W V O rest honest _ verdict π (fun w v => ?_) E
  by_cases hv : v = pick w
  · subst hv; simpa using h w
  · simp [PMF.pure_apply, hv]

theorem manyChoices_holds : ManyChoices := by
  intro S W V O rest honest cheat next verdict π h E n
  induction n with
  | zero => intro s; simp [sessions]
  | succ n ih =>
    intro s
    unfold chance at ih ⊢
    simp only [sessions, mean_bind]
    rw [← mean_mul]
    refine mean_mono _ fun w _ => ?_
    rw [pow_succ', mul_assoc]
    calc π * (π ^ n * mean (cheat s w) fun v => mean (next s w v) fun s' =>
            mean (sessions rest cheat next verdict n s') fun o => ind (E o))
        = π * mean (cheat s w) (fun v => mean (next s w v) fun s' =>
            π ^ n * mean (sessions rest cheat next verdict n s') fun o => ind (E o)) := by
          congr 1; rw [← mean_mul]; congr 1; funext v; rw [← mean_mul]
      _ ≤ π * mean (cheat s w) (fun v => mean (next s w v) fun s' =>
            mean (sessions rest honest next verdict n s') fun o => ind (E o)) := by
          gcongr
          exact mean_mono _ fun v _ => mean_mono _ fun s' _ => ih s'
      _ ≤ _ := mean_le_of_ratio (h s w) _

end LowerBounds.Cheaters
