import Ml87.Quantum.Proof.SquaredPlan
import Quantum.Proof.BaseForm
-- A copy of `Quantum.Proof.SquaredAct` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Squared: acts and leaves -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
variable {W : Type} {S : Regs} [Fintype W]

/-- The mean of a family of vectors. -/
def bar (r : W → S.Basis → ℂ) : S.Basis → ℂ := ((Fintype.card W : ℂ))⁻¹ • ∑ w, r w
theorem drift_eq (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : drift ψ Ψ = √(mass (bar fun w => Ψ w - ψ)) := by
  unfold drift bar
  congr 2
  funext z
  simp [Finset.sum_apply, div_eq_inv_mul]
theorem card_pos' [Nonempty W] : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
theorem spread_nonneg (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : 0 ≤ spread ψ Ψ := Real.sqrt_nonneg _
theorem drift_nonneg (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : 0 ≤ drift ψ Ψ := Real.sqrt_nonneg _
theorem slack_nonneg {u : ℝ} (hu : 0 ≤ u) (ψ : S.Basis → ℂ) (Ψ : W → S.Basis → ℂ) : 0 ≤ slack u ψ Ψ := by
  have := mass_nonneg ψ; have := spread_nonneg ψ Ψ; have := drift_nonneg ψ Ψ
  unfold slack; positivity
theorem bar_mulVec (M : Matrix S.Basis S.Basis ℂ) (r : W → S.Basis → ℂ) : bar (fun w => M *ᵥ r w) = M *ᵥ bar r := by
  unfold bar
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
/-- Cauchy and Schwarz, for products of two roots. -/
theorem sum_sqrt_sqrt_le {ι : Type} (s : Finset ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    ∑ i ∈ s, √(a i) * √(b i) ≤ √(∑ i ∈ s, a i) * √(∑ i ∈ s, b i) := by
  have k := sum_sqrt_mul_le s a b (fun i _ => ha i) fun i _ => hb i
  rw [Real.sqrt_mul (Finset.sum_nonneg fun i _ => ha i)] at k
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => (Real.sqrt_mul (ha i) _).symm)) k

theorem actStep : ActStep := by
  intro W _ _ S m op u ψ Ψ hop hu
  have hN : (0 : ℝ) < Fintype.card W := card_pos'
  have e1 := sum_mass_op hop ψ
  have d : ∑ i, √(mass (op i *ᵥ ψ)) * drift (op i *ᵥ ψ) (fun w => op i *ᵥ Ψ w) ≤ √(mass ψ) * drift ψ Ψ := by
    have k := sum_sqrt_sqrt_le univ (fun i => mass (op i *ᵥ ψ)) (fun i => mass (op i *ᵥ bar fun w => Ψ w - ψ))
      (fun _ => mass_nonneg _) fun _ => mass_nonneg _
    rw [e1, sum_mass_op hop, ← drift_eq] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) k
    rw [drift_eq, ← bar_mulVec]
    simp only [Matrix.mulVec_sub]
  have g : ∑ i, √(mass (op i *ᵥ ψ)) * spread (op i *ᵥ ψ) (fun w => op i *ᵥ Ψ w) ≤ √(mass ψ) * spread ψ Ψ := by
    have k := sum_sqrt_sqrt_le univ (fun i => mass (op i *ᵥ ψ))
      (fun i => (∑ w, mass (op i *ᵥ (Ψ w - ψ))) / Fintype.card W) (fun _ => mass_nonneg _)
      fun _ => div_nonneg (Finset.sum_nonneg fun _ _ => mass_nonneg _) hN.le
    rw [e1, ← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun w _ => sum_mass_op hop (Ψ w - ψ)] at k
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) k
    unfold spread
    simp only [Matrix.mulVec_sub]
  unfold slack
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [e1]
  have := mul_le_mul_of_nonneg_left g hu
  linarith

theorem leafStep : LeafStep := by
  intro W _ _ S gone r u ψ Ψ hg hr hru
  have hu : 0 ≤ u := hr.trans hru
  refine ⟨slack_nonneg hu ψ Ψ, ?_⟩
  have hN : (0 : ℝ) < Fintype.card W := card_pos'
  set N : ℝ := (Fintype.card W : ℝ) with hNe
  set n := √(mass ψ) with hn
  have n0 : 0 ≤ n := Real.sqrt_nonneg _
  have n2 : n ^ 2 = mass ψ := Real.sq_sqrt (mass_nonneg ψ)
  set x : W → ℝ := fun w => (star ψ ⬝ᵥ (Ψ w - ψ)).re with hx
  have low (w : W) : mass ψ + 2 * x w ≤ mass (Ψ w) := by
    have e := mass_add ψ (Ψ w - ψ)
    rw [add_sub_cancel] at e
    have := mass_nonneg (Ψ w - ψ)
    simp only [hx]; linarith
  -- The mean of x is the inner product with the mean difference.
  have all : -(n * drift ψ Ψ) * N ≤ ∑ w, x w := by
    have e : ∑ w, x w = (star ψ ⬝ᵥ bar fun w => Ψ w - ψ).re * N := by
      unfold bar
      rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
      have : ((Fintype.card W : ℂ))⁻¹ = ((N⁻¹ : ℝ) : ℂ) := by simp [hNe]
      rw [this, Complex.re_ofReal_mul, Complex.re_sum]
      field_simp
      rfl
    rw [e, drift_eq]
    refine mul_le_mul_of_nonneg_right ?_ hN.le
    have a := norm_dot_le ψ (bar fun w => Ψ w - ψ)
    have b := Complex.abs_re_le_norm (star ψ ⬝ᵥ bar fun w => Ψ w - ψ)
    have c := neg_abs_le (star ψ ⬝ᵥ bar fun w => Ψ w - ψ).re
    linarith
  set G := univ.filter gone with hG
  have hc : (#G : ℝ) ≤ r ^ 2 * N := by
    have : share gone = #G / N := by unfold share; congr
    rw [this, div_le_iff₀ hN] at hg; exact hg
  have part : ∑ w ∈ G, x w ≤ n * (r * spread ψ Ψ * N) := by
    have a : ∑ w ∈ G, x w ≤ n * ∑ w ∈ G, √1 * √(mass (Ψ w - ψ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [Real.sqrt_one, one_mul]
      exact (Complex.re_le_norm _).trans (norm_dot_le _ _)
    have b := sum_sqrt_sqrt_le G (fun _ => 1) (fun w => mass (Ψ w - ψ)) (fun _ => zero_le_one) fun _ => mass_nonneg _
    have c : √(∑ _w ∈ G, (1 : ℝ)) ≤ r * √N := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Real.sqrt_sq hr, ← Real.sqrt_mul (sq_nonneg r)]
      exact Real.sqrt_le_sqrt hc
    have d : √(∑ w ∈ G, mass (Ψ w - ψ)) ≤ spread ψ Ψ * √N := by
      unfold spread
      rw [← Real.sqrt_mul' _ hN.le, ← hNe, div_mul_cancel₀ _ hN.ne']
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => mass_nonneg _)
    have e : r * √N * (spread ψ Ψ * √N) = r * spread ψ Ψ * N := by
      have := Real.mul_self_sqrt hN.le
      calc _ = r * spread ψ Ψ * (√N * √N) := by ring
        _ = _ := by rw [this]
    have f := mul_le_mul c d (Real.sqrt_nonneg _) (mul_nonneg hr (Real.sqrt_nonneg _))
    exact a.trans (mul_le_mul_of_nonneg_left (by linarith) n0)
  have main : ∑ w, (mass ψ + 2 * x w) - ∑ w ∈ G, (mass ψ + 2 * x w) ≤ ∑ w, if gone w then 0 else mass (Ψ w) := by
    rw [hG, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    by_cases h : gone w
    · simp [h]
    · simp only [h, if_false, sub_zero]; exact low w
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_univ] at main
  rw [← hNe] at main
  rw [← sub_le_iff_le_add, le_div_iff₀ hN]
  unfold slack
  rw [← hn]
  have g0 := spread_nonneg ψ Ψ
  have m0 := mass_nonneg ψ
  have s1 : #G * mass ψ ≤ u ^ 2 * mass ψ * N := by
    have : r ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hr hru 2
    have := mul_le_mul_of_nonneg_right this hN.le
    nlinarith
  have s2 : n * (r * spread ψ Ψ * N) ≤ u * n * spread ψ Ψ * N := by
    have := mul_le_mul_of_nonneg_right hru (mul_nonneg (mul_nonneg n0 g0) hN.le)
    nlinarith
  nlinarith
end Quantum.Telling
