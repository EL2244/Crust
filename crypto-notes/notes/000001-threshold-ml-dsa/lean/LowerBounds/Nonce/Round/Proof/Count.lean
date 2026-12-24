import LowerBounds.Nonce.Round.Proof.Window
/-! # A radial mass is at most one over the volume of a ball -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
noncomputable section
namespace LowerBounds.Nonce.Round
open Common Classical Finset Real MeasureTheory
open scoped ENNReal Nat

theorem ball_volume {R : ℝ} (hR : 0 ≤ R) :
    volume {x : Fin (5 * 256) → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ √R} = .ofReal ((π * R) ^ 640 / 640 !) := by
  refine (volume_sum_rpow_le (Fin (5 * 256)) one_le_two _).trans ?_
  rw [Fintype.card_fin, Gamma_add_one (by norm_num), Gamma_one_half_eq,
    show ((5 * 256 : ℕ) : ℝ) / 2 = (640 : ℕ) by norm_num, Gamma_nat_eq_factorial, ← ENNReal.ofReal_pow (sqrt_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), show 5 * 256 = 2 * 640 from rfl, pow_mul, pow_mul, sq_sqrt hR,
    show 2 * (1 / 2 * √π) = √π by ring, sq_sqrt pi_pos.le, mul_pow, mul_div_assoc, mul_div_assoc', mul_comm (R ^ 640),
    mul_div_assoc]

theorem radial_le {o : Vec 5 ℤ} {μ : PMF (Vec 5 ℤ)} (h : Radial o μ) (y : Vec 5 ℤ) (hy : (7 * 10 ^ 13 : ℝ) ≤ sqDist o y) :
    μ y ≤ .ofReal (640 ! / (π * (199999 / 200000 * sqDist o y)) ^ 640) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = sqDist o y := ⟨_, rfl⟩
  rw [← hT] at hy ⊢
  let I : Set (Vec 5 ℤ) := {z | ∑ i, z i ^ 2 ≤ sqDist o y}
  have cover : {x : Fin (5 * 256) → ℝ | (∑ i, |x i| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ √(199999 / 200000 * T)} ⊆
      ⋃ z ∈ I, Set.Icc (fun i => (z i : ℝ) - 1 / 2) fun i => (z i : ℝ) + 1 / 2 := fun x hx => by
    have hx' : ∑ i, x i ^ 2 ≤ 199999 / 200000 * T := by
      have := Set.mem_setOf.1 hx
      rw [← sqrt_eq_rpow, sqrt_le_sqrt_iff (by positivity)] at this
      simpa only [rpow_two, sq_abs] using this
    refine Set.mem_biUnion (x := fun i => round (x i)) ?_ ⟨fun i => ?_, fun i => ?_⟩
    · have : ∀ i, (round (x i) : ℝ) ^ 2 ≤ 500001 / 500000 * x i ^ 2 + 500001 / 4 := fun i => by
        have a := abs_le.1 (abs_sub_round (x i))
        have b : (x i - round (x i)) ^ 2 ≤ (1 / 2) ^ 2 := sq_le_sq' a.1 a.2
        nlinarith [sq_nonneg (x i + 500000 * (x i - round (x i)))]
      have s := sum_le_sum fun i (_ : i ∈ univ) => this i
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
      have : ((∑ i, round (x i) ^ 2 : ℤ) : ℝ) ≤ T := by push_cast at s ⊢; linarith
      exact Int.cast_le.1 (this.trans_eq hT)
    · have := abs_le.1 (abs_sub_round (x i)); linarith
    · have := abs_le.1 (abs_sub_round (x i)); linarith
  have v := (measure_mono cover).trans (measure_biUnion_le volume (Set.to_countable I) _)
  rw [ball_volume (by positivity)] at v
  have one : ∀ z : Vec 5 ℤ, volume (Set.Icc (fun i => (z i : ℝ) - 1 / 2) fun i => (z i : ℝ) + 1 / 2) = 1 := fun z => by
    rw [volume_Icc_pi]; exact prod_eq_one fun i _ => by rw [show (z i : ℝ) + 1 / 2 - (z i - 1 / 2) = 1 by ring]; simp
  simp only [one] at v
  have m : μ y * ∑' _ : I, 1 ≤ 1 := by
    rw [← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_le_tsum (g := fun z : I => μ (o + z)) fun z => (mul_one _).trans_le (h _ _ ?_)).trans
      ((ENNReal.tsum_comp_le_tsum_of_injective (f := fun z : I => o + z.1)
        (fun a b e => Subtype.ext (add_left_cancel e)) μ).trans_eq μ.tsum_coe)
    exact le_trans (le_of_eq (by simp [sqDist])) z.2
  have p : 0 < (π * (199999 / 200000 * T)) ^ 640 / 640 ! := by have := pi_pos; positivity
  rw [← inv_div, ENNReal.ofReal_inv_of_pos p, ENNReal.le_inv_iff_mul_le]
  exact (mul_le_mul_right v _).trans m

end LowerBounds.Nonce.Round
