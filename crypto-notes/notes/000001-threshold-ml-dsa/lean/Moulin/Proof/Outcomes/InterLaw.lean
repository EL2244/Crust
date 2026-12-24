import Moulin.Proof.Outcomes.InterProc

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Outcomes.InterD

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.Inter Moulin.Proof.Outcomes

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {V D : Type} [Countable V] [Fintype D] {Y : Layout ι J}
variable {β : Type} [Fintype β] [DecidableEq β]

section Law

variable {ρ Smax cap : ℝ} {A A' : ActsD Y V D} {L' : Acts Y (V × D)}
  {al be : J → V × D → (ι → ℝ) → ℝ}

lemma respondD_univ (hp0 : ∀ j a d x, 0 ≤ A'.p j a d x) (hp1 : ∀ j a x, ∑ d, A'.p j a d x ≤ 1)
    (x : β → ι → ℝ) (m : Move β J V) : respondD ρ A' x m Set.univ = 1 := by
  rcases hm : (m : Option (β × J × V)) with _ | ⟨B, j, a⟩
  · simp [respondD]
  · show stepD ρ A' j a (x B) Set.univ = 1
    have hmd : ∀ d, Measurable fun z : ι → ℝ =>
        ((some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) : ObsD D ι) := fun d =>
      measurable_const.prodMk ((measurable_mask' _).comp (by fun_prop))
    have hu : ∀ d, ((γ ι).map fun z =>
        ((some d, mask (Y.I j) (x B + A'.v j a + √(1 - ρ ^ 2) • z)) : ObsD D ι)) Set.univ = 1 :=
      fun d => by rw [Measure.map_apply (hmd d) MeasurableSet.univ, Set.preimage_univ, measure_univ]
    simp only [stepD, Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply,
      smul_eq_mul, hu, mul_one, Measure.dirac_apply_of_mem (Set.mem_univ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun d _ => hp0 j a d (x B),
      ← ENNReal.ofReal_add (sum_nonneg fun d _ => hp0 j a d (x B)) (sub_nonneg.2 (hp1 j a (x B)))]
    simp

lemma lik_nonnegL (hρ : ρ ^ 2 < 1) (hg0' : ∀ j b, 0 < L'.g j b) (hg1' : ∀ j b, L'.g j b < 1)
    (hal : ∀ j b x, 0 ≤ al j b x) (hbe : ∀ j b x, 0 ≤ be j b x) (s : St ι J (V × D)) (x : ι → ℝ) :
    0 ≤ lik ρ L' al be s x := by
  unfold lik
  refine prod_nonneg fun j _ => ?_
  split
  · exact zero_le_one
  · exact mul_nonneg (div_nonneg (hal _ _ _) (hg0' _ _).le) (nI_pos hρ _ _ _ _ _).le
  · exact div_nonneg (hbe _ _ _) (sub_nonneg.2 (hg1' _ _).le)

lemma likL_upd (hL : SpecLik ι J (V × D)) (hρ : ρ ^ 2 < 1) (hg0' : ∀ j b, 0 < L'.g j b)
    (hg1' : ∀ j b, L'.g j b < 1) (x : β → ι → ℝ) (B : β) (j : J) (a : V) (d : D)
    (s : St ι J (V × D)) (hs : s.1 j = none) (o : Obs ι) :
    lik ρ L' al be (upd Y B (some (B, j, (a, d)) : Move β J (V × D)) o s) (x B) =
      lik ρ L' al be s (x B) * kdL ρ L' al be x (some (B, j, a) : Move β J V) (some d, o) := by
  obtain ⟨-, -, -, hl⟩ := hL Y ρ L' hρ hg0' hg1'
  obtain ⟨-, -, hup⟩ := hl al be
  obtain ⟨ha, hr⟩ := hup s j (a, d) hs (x B)
  rcases o with ⟨_ | _, z⟩
  · rw [upd_self_rej, hr, kdL_rej]
  · rw [upd_self_acc, ha, kdL_acc]
    simp only [accU, nI_merge]

end Law

end Moulin.Proof.Outcomes.InterD
