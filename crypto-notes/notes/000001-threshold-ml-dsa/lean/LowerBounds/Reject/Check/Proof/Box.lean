import LowerBounds.Reject.Check.Proof.Chain
import LowerBounds.Reject.Proof.Box
/-! # Boxes with an error and the verifier's check

The weight of party `j` is uniform on the box that lies `b_j` inside its own. At a response outside that box the weight
is 0, and key parts that shift the coefficient by `b_j` the other way give the response no chance at all. The mass on
the verifier's set of the product of the weights factors over the 1,280 coefficients, as in `boxExact`. -/
noncomputable section
namespace LowerBounds.Reject.Check
open Classical Common Function Finset
open scoped ENNReal

/-- The uniform weight on the box that lies `b` inside the box of half-width `a`. -/
def wBox (a b : ℕ) (z : Vec 5 ℤ) : ℝ≥0∞ :=
  (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ * ∏ i, (if -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b then (1 : ℝ≥0∞) else 0)

theorem wBox_eq (a b : ℕ) (z : Vec 5 ℤ) : wBox a b z =
    if ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b then (((2 * a : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0 := by
  unfold wBox
  rw [prod_boole]
  split_ifs with h1 h2 h2 <;> simp_all

theorem wBox_mass (a b : ℕ) (hb : b ≤ a) : ∑' z, wBox a b z = (((a - b : ℕ) : ℝ≥0∞) / a) ^ 1280 := by
  simp only [wBox]
  rw [ENNReal.tsum_mul_left, tsum_pi_prod (fun _ t => if -(a : ℤ) + 1 + b ≤ t ∧ t ≤ a - b then (1 : ℝ≥0∞) else 0)]
  simp_rw [tsum_interval]
  rw [prod_const, card_univ, Fintype.card_fin]
  have hn : ((a : ℤ) - b + 1 - (-(a : ℤ) + 1 + b)).toNat = 2 * (a - b) := by omega
  have h3 : ∀ (n : ℕ) (N M : ℝ≥0∞), (M ^ n)⁻¹ * N ^ n = (N / M) ^ n := by
    intro n N M; rw [div_eq_mul_inv, mul_pow, ENNReal.inv_pow, mul_comm]
  rw [hn, h3, show (1280 : ℕ) = 5 * 256 by norm_num]
  refine congrArg (fun t : ℝ≥0∞ => t ^ (5 * 256)) ?_
  rw [Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

theorem wBox_mass_le (a b : ℕ) (hb : b ≤ a) : ∑' z, wBox a b z ≤ 1 := by
  rw [wBox_mass a b hb]
  refine pow_le_one₀ zero_le (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]; exact_mod_cast Nat.sub_le a b

theorem wBox_weighted (c : Fin 256 → ℤ) (κ : PMF (Vec 5 ℤ)) (a b : ℕ) (π : ℝ≥0∞)
    (E : ErrorMeasure (Vec 5 ℤ) (Vec 5 ℤ)) (hE : E.err = l1Error κ) (hπ : π ≠ 0) (ha : 1 ≤ a)
    (hq : Reaches c κ b π) : Weighted (boxParty c κ a) E (wBox a b) (1 + π⁻¹) := by
  refine weighted_quantile (boxParty c κ a) E hE (wBox a b) π hπ fun z => ?_
  have hw : 2 * a - 1 + 1 = 2 * a := by omega
  by_cases hin : ∀ i, -(a : ℤ) + 1 + b ≤ z i ∧ z i ≤ a - b
  · refine (hq 0).1.trans (mean_mono _ fun s _ => ?_)
    have h1 : (boxParty c κ a).shown 1 s z ≤ wBox a b z := by
      rw [wBox_eq, if_pos hin, box_shown, boxInt_apply, hw]
      split_ifs
      · exact le_rfl
      · exact zero_le
    rw [if_pos h1]; split_ifs <;> simp
  · obtain ⟨i, hi⟩ := not_forall.1 hin
    have hz : ∀ s, ¬ (-(a : ℤ) + 1 ≤ (z - scale c s) i ∧ (z - scale c s) i ≤ -(a : ℤ) + 1 + ((2 * a - 1 : ℕ) : ℤ)) →
        (boxParty c κ a).shown 1 s z ≤ wBox a b z := by
      intro s hs
      rw [box_shown, boxInt_apply, if_neg fun h => hs (h i)]
      exact zero_le
    by_cases hlo : -(a : ℤ) + 1 + b ≤ z i
    · refine (hq i).2.trans (mean_mono _ fun s _ => ?_)
      by_cases h : scale c s i ≤ -(b : ℤ)
      · rw [if_pos h, if_pos (hz s (by simp only [Pi.sub_apply]; omega))]
      · rw [if_neg h]; exact zero_le
    · refine (hq i).1.trans (mean_mono _ fun s _ => ?_)
      by_cases h : (b : ℤ) ≤ scale c s i
      · rw [if_pos h, if_pos (hz s (by simp only [Pi.sub_apply]; omega))]
      · rw [if_neg h]; exact zero_le

theorem ceiling_wBox {T : ℕ} (a b : Fin T → ℕ) :
    ceilingOf (fun j => wBox (a j) (b j)) Verifies = boxFactorAt a b ^ 1280 := by
  unfold ceilingOf
  simp_rw [wBox_eq]
  let g : (Fin T → ℤ) → ℝ≥0∞ := fun v => if (∀ j, -(a j : ℤ) + 1 + b j ≤ v j ∧ v j ≤ a j - b j) ∧ |∑ j, v j| < 524092
    then ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ else 0
  have hg : ∀ z : Fin T → Vec 5 ℤ, (if z ∈ Verifies then ∏ j, (if ∀ i, -(a j : ℤ) + 1 + b j ≤ z j i ∧ z j i ≤ a j - b j
      then (((2 * a j : ℕ) : ℝ≥0∞) ^ (5 * 256))⁻¹ else 0) else 0) = ∏ i, g (fun j => z j i) := by
    intro z
    have e1 : ∀ v : Fin T → ℤ, g v = (if (∀ j, -(a j : ℤ) + 1 + b j ≤ v j ∧ v j ≤ a j - b j) ∧ |∑ j, v j| < 524092
        then 1 else 0) * ∏ j, ((2 * a j : ℕ) : ℝ≥0∞)⁻¹ := by
      intro v; simp only [g]; split_ifs <;> simp
    simp_rw [e1]
    rw [prod_mul_distrib, prod_boole, prod_const, card_univ, Fintype.card_fin, ← prod_pow]
    simp_rw [ENNReal.inv_pow]
    have hV : z ∈ Verifies ↔ ∀ i, |∑ j, z j i| < 524092 := by
      show size (∑ j, z j) < 524288 - 196 ↔ _
      rw [size_lt_iff]
      simp only [Finset.sum_apply]
    by_cases h1 : ∀ i, (∀ j, -(a j : ℤ) + 1 + b j ≤ z j i ∧ z j i ≤ a j - b j) ∧ |∑ j, z j i| < 524092
    · rw [if_pos (hV.2 fun i => (h1 i).2), if_pos (fun i _ => h1 i), one_mul]
      refine prod_congr rfl fun j _ => ?_
      rw [if_pos (fun i => (h1 i).1 j)]
    · have hn : ¬ ∀ i ∈ (univ : Finset (Fin (5 * 256))), (∀ j, -(a j : ℤ) + 1 + b j ≤ z j i ∧ z j i ≤ a j - b j) ∧
          |∑ j, z j i| < 524092 := fun h => h1 fun i => h i (mem_univ i)
      rw [if_neg hn, zero_mul]
      by_cases h2 : z ∈ Verifies
      · rw [if_pos h2]
        push Not at h1
        obtain ⟨i, hi⟩ := h1
        have hi' : ¬ ∀ j, -(a j : ℤ) + 1 + b j ≤ z j i ∧ z j i ≤ a j - b j :=
          fun h => absurd (hV.1 h2 i) (not_lt.2 (hi h))
        push Not at hi'
        obtain ⟨j, hj⟩ := hi'
        refine prod_eq_zero (mem_univ j) ?_
        rw [if_neg]
        intro h; have := h i; exact absurd this.2 (not_le.2 (hj this.1))
      · rw [if_neg h2]
  simp_rw [hg]
  rw [← (Equiv.piComm fun (_ : Fin T) (_ : Fin (5 * 256)) => ℤ).symm.tsum_eq]
  simp only [Equiv.piComm_symm, Equiv.piComm_apply]
  rw [tsum_pi_prod (fun _ v => g v), prod_const, card_univ, Fintype.card_fin,
    show (1280 : ℕ) = 5 * 256 by norm_num]
  rfl

theorem boxErrorAndCheck_holds : BoxErrorAndCheck := by
  rintro D T g a b π ε ⟨hπ, hab, hq, hland, E, hE, hkf⟩
  have h := errorAndCheck_holds D _ _ _ T g E (fun j => wBox (a j) (b j)) (fun _ => 1 + π⁻¹) (fun _ => Verifies) ε
    (fun d j => by
      obtain ⟨c, κ, hc, hr⟩ := hq d j
      have hEd := hE d j
      rw [hc] at hEd ⊢
      exact wBox_weighted c κ (a j) (b j) π (E d j) hEd hπ (hab j).1 hr)
    (fun j => wBox_mass_le (a j) (b j) (hab j).2) hland hkf
  rw [ceiling_wBox, mean_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc] at h
  exact h

theorem boxFactorAtLargest_holds : BoxFactorAtLargest := by
  intro T a η
  unfold boxFactor boxFactorAt
  refine tsum_congr fun v => ?_
  push_cast
  rfl

end LowerBounds.Reject.Check
