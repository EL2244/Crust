import LowerBounds.Reject.AnyLaw.Covariance.Proof.Piece
/-! # The bound for one piece, in two blocks -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec)
open scoped ENNReal NNReal

/-- The envelope of a shifted density has mass at most 1. -/
theorem mass_le_one {R n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) {f : Vec R n → ℝ≥0} (hf : Measurable f) (hf1 : ∫⁻ y, f y = 1)
    (ρ : Fin R → ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∫⁻ z, envelope (keyDist n ρ) δ (fun u => f (z - mul C u)) ≤ 1 := by
  have : IsProbabilityMeasure (keyDist n ρ) := by unfold keyDist; infer_instance
  have m : Measurable fun q : Vec R n × Vec R n => (f (q.1 - mul C q.2) : ℝ≥0∞) :=
    (hf.comp (measurable_fst.sub ((measurable_mul' C).comp measurable_snd))).coe_nnreal_ennreal
  refine (lintegral_mono fun z => envelope_le_mean _ h0 h1 _).trans ?_
  rw [lintegral_lintegral_swap m.aemeasurable]
  have e : ∀ u, ∫⁻ z, (f (z - mul C u) : ℝ≥0∞) = 1 := fun u =>
    (lintegral_sub_right_eq_self (fun y => (f y : ℝ≥0∞)) _).trans hf1
  simp [e]

theorem sum_split {M : Type*} [AddCommMonoid M] (g : Fin 11 → M) :
    ∑ r, g r = ∑ r with r.val < 5, g r + ∑ r with 5 ≤ r.val, g r := by
  rw [← sum_filter_add_sum_filter_not univ fun r : Fin 11 => r.val < 5]
  simp only [not_lt]

theorem twoBlocks_of (h1 : OnePiece) : TwoBlocks := by
  intro C f ρ₁ ρ₂ σ₁ σ₂ α₁ α₂ Ω₁ Ω₂ K k₁ k₂ ν h hC hf hf1 hρ₁ hρ₂ hσ₁ hσ₂ hα₁ hα₂ hS hK hk₁ hk₂ hν hΩ₁ hΩ₂ hB hh
  have a1 : 49 * (Ω₁ / 1280) ≤ h := hh ▸ mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have a2 : 49 * (Ω₂ / 1536) ≤ h := hh ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have h0 : 0 ≤ h := le_trans (by positivity) a1
  rcases h0.eq_or_lt with rfl | h0
  · refine ⟨Measure.dirac 0, inferInstance, by simp, by simp, ?_⟩
    refine (mass_le_one C hf hf1 _ (tail_pos K) (tail_le_one K)).trans (le_add_right (le_of_eq ?_))
    simp
  have hsum : ∑ r, ENNReal.ofReal ((blocks (Ω₁ / 5) (Ω₂ / 6) r / ((256 : ℕ) * 49 * blocks ρ₁ ρ₂ r)) ^ 2) *
      trace C (volume.withDensity fun y => f y) r ≤ 1 := by
    rw [sum_split,
      sum_congr rfl (g := fun r => ENNReal.ofReal ((Ω₁ / 5 / ((256 : ℕ) * 49 * ρ₁)) ^ 2) *
        trace C (volume.withDensity fun y => f y) r) fun r hr => by simp only [blocks, if_pos (mem_filter.1 hr).2],
      sum_congr (s₁ := filter (fun r : Fin 11 => 5 ≤ r.val) univ) rfl
        (g := fun r => ENNReal.ofReal ((Ω₂ / 6 / ((256 : ℕ) * 49 * ρ₂)) ^ 2) *
        trace C (volume.withDensity fun y => f y) r) fun r hr => by
          simp only [blocks, if_neg (not_lt.2 (mem_filter.1 hr).2)],
      ← mul_sum, ← mul_sum]
    refine (add_le_add (mul_le_mul_right hS.1 _) (mul_le_mul_right hS.2 _)).trans ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_one.2 (le_of_eq_of_le ?_ hB)
    push_cast; field_simp; ring
  obtain ⟨μ, hμ, hA, hA2, hm⟩ := h1 11 256 C f (blocks ρ₁ ρ₂) (blocks (Ω₁ / 5) (Ω₂ / 6)) 49 K k₁ k₂ ν h (by norm_num)
    (by norm_num) hC hf hf1 (fun r => by unfold blocks; split_ifs <;> assumption) hK hk₁ hk₂ hν
    (fun r => by unfold blocks; split_ifs <;> positivity) hsum h0 fun r => by
      unfold blocks; split_ifs <;> push_cast <;> linarith
  have hs : ∑ r, blocks (Ω₁ / 5) (Ω₂ / 6) r = Ω₁ + Ω₂ := by
    simp [blocks, Fin.sum_univ_succ]; ring
  rw [hs] at hm
  refine ⟨μ, hμ, hA, hA2, hm.trans (le_of_eq ?_)⟩
  congr 1
  refine lintegral_congr_ae (hA.mono fun A hA => ?_)
  have hl : 0 < depth K / (A + k₁ * h) :=
    div_pos (depth_pos K) (add_pos ((mul_pos (hK.trans hk₂) h0).trans_le hA) (mul_pos hk₁ h0))
  simp only [fall]
  set l := depth K / (A + k₁ * h)
  have e1 : (1 + 2 * l * 49 * Ω₁ / 1280) ^ (-(1280 / (2 * 49) : ℝ)) =
      ((1 + 2 * l * 49 * (Ω₁ / 5) / (256 : ℕ)) ^ (-((256 : ℕ) / (2 * 49) : ℝ))) ^ 5 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1 <;> push_cast <;> ring
  have e2 : (1 + 2 * l * 49 * Ω₂ / 1536) ^ (-(1536 / (2 * 49) : ℝ)) =
      ((1 + 2 * l * 49 * (Ω₂ / 6) / (256 : ℕ)) ^ (-((256 : ℕ) / (2 * 49) : ℝ))) ^ 6 := by
    rw [← rpow_natCast, ← rpow_mul (by positivity)]
    congr 1 <;> push_cast <;> ring
  rw [e1, e2]
  congr 3
  simp only [blocks, Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.val_zero, Fin.val_succ]
  norm_num
  ring

end LowerBounds.Reject.AnyLaw.Covariance
