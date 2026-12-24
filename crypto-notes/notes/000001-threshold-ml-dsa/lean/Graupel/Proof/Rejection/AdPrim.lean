import Graupel.Proof.Rejection.AdPrimA
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

namespace PrimP

open Mldsa.LawG.Ad.TameP Mldsa.LawG.Ad.MgP Mldsa.LawG.Ad.Upd

lemma lr_inv_pow (v z : ι → ℝ) (θ : ℕ) :
    (lr v z)⁻¹ ^ θ = wl ((θ : ℝ) • v) z * Real.exp (θ * (θ + 1) * normSq v / 2) := by
  unfold lr wl
  rw [← Real.exp_neg, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  have h1 : z ⬝ᵥ ((θ : ℝ) • v) = θ * (v ⬝ᵥ z) := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
  have h2 : normSq ((θ : ℝ) • v) = (θ : ℝ) ^ 2 * normSq v := by
    simp only [normSq, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]
  have h3 : v ⬝ᵥ v = normSq v := by simp [normSq, dotProduct, pow_two]
  rw [h1, h2, h3]; ring

lemma ell_pos (ρ : ℝ) (A : Acts Y V) (s : St ι J V) : 0 < ell ρ A s := Real.exp_pos _

lemma sq_nonneg' (u : ι → ℝ) : 0 ≤ normSq u := sum_nonneg fun _ _ => sq_nonneg _

lemma sup_NQ (A : Acts Y V) (hg : ∀ j b, 0 ≤ A.g j b ∧ A.g j b ≤ 1) (q : ℕ) {G : (ι → ℝ) → ℝ}
    (hG : Tame G) : Sup A (NQ Y q G) := by
  have hT : ∀ d : Dst J V, Tame fun w => TQ Y d G w ^ (2 * q) := fun d => (tame_TQ d hG).pow _
  refine ⟨fun d => (tame_NQ q d hG).meas, fun s j b hs => ?_, fun s j b hs => ?_⟩
  · exact (tame_NQ q _ hG).merge_left (Y.I j) s.2
      |>.integrable
  · unfold Estep
    have e : ∫ z, NQ Y q G (accU Y s j b z) ∂(gaussian ι) = NQ Y q G s := by
      show ∫ z, LawG.mg (Unt Y (Function.update s.1 j (some (b, true))))
          (fun w => TQ Y (Function.update s.1 j (some (b, true))) G w ^ (2 * q))
          (merge (Y.I j) s.2 z) ∂(gaussian ι) = _
      rw [TQ_acc s.1 j hs b]
      show LawG.mg (Y.I j) (LawG.mg _ _) s.2 = _
      rw [mg_mg _ _ (hT s.1), ← unt_acc s.1 j hs b]; rfl
    have hr : NQ Y q G (rejU s j b) ≤ NQ Y q G s := by
      show LawG.mg (Unt Y (Function.update s.1 j (some (b, false))))
        (fun w => TQ Y (Function.update s.1 j (some (b, false))) G w ^ (2 * q)) s.2 ≤ _
      rw [TQ_rej s.1 j hs b hG]
      have ptw : ∀ w, LawG.mg (Y.I j) (TQ Y s.1 G) w ^ (2 * q) ≤
          LawG.mg (Y.I j) (fun z => TQ Y s.1 G z ^ (2 * q)) w := fun w =>
        jensen_even ((tame_TQ s.1 hG).merge_left (Y.I j) w) (even_two_mul q)
      refine (mg_mono (((tame_TQ s.1 hG).mgT _).pow _) ((hT s.1).mgT _) ptw s.2).trans (le_of_eq ?_)
      rw [mg_mg _ _ (hT s.1)]
      congr 1
      rw [unt_rej s.1 j hs b, union_comm]
    rw [e, one_mul]
    have := hg j b
    nlinarith

lemma abs_le_t (x t : ℝ) (ht : 0 < t) (n : ℕ) : |x| ≤ t + |x| ^ (n + 1) / t ^ n := by
  by_cases hx : |x| ≤ t
  · have : 0 ≤ |x| ^ (n + 1) / t ^ n := by positivity
    linarith
  · push Not at hx
    have h1 : 1 ≤ (|x| / t) ^ n := one_le_pow₀ ((one_le_div ht).2 hx.le)
    have e : |x| ^ (n + 1) / t ^ n = |x| * (|x| / t) ^ n := by
      rw [div_pow, pow_succ]; ring
    have : |x| ≤ |x| * (|x| / t) ^ n := le_mul_of_one_le_right (abs_nonneg x) h1
    linarith

end PrimP

end Mldsa.LawG.Ad
