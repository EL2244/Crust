import AllLive.Proof.Facts.Marginal
import Rime.Proof.Figures.Samp
import Common.Hops.Proof.RenyiBase
/-! # What Sample's law gives for pads -/
noncomputable section
namespace AllLive.Proof
open Common Common.Hop Real Rime.Lemmas.Sampler Function
open Finset hiding image
open scoped ENNReal

/-- The fibres of a map cover its domain. -/
theorem tsum_fibres {Ω : Type} [Fintype Ω] (f : Ω → ℤ) : ∑' y, ((univ.filter fun ω => f ω = y).card : ℝ≥0∞) = Fintype.card Ω := by
  have e : ∀ y, ((univ.filter fun ω => f ω = y).card : ℝ≥0∞) = ∑ ω, if f ω = y then 1 else 0 := fun y => by
    rw [card_filter]; push_cast; rfl
  calc _ = ∑' y : ℤ, ∑' ω : Ω, (if f ω = y then (1 : ℝ≥0∞) else 0) := tsum_congr fun y => by rw [e, tsum_fintype]
    _ = ∑' ω : Ω, ∑' y : ℤ, (if f ω = y then (1 : ℝ≥0∞) else 0) := ENNReal.tsum_comm
    _ = ∑' _ω : Ω, (1 : ℝ≥0∞) := tsum_congr fun ω => by
      rw [tsum_eq_single (f ω) fun y hy => if_neg (Ne.symm hy), if_pos rfl]
    _ = _ := by rw [tsum_fintype, sum_const, card_univ, nsmul_eq_mul, mul_one]
/-- The masses of one value of Sample sum to one at most. -/
theorem pv_tsum (B : Blk) : ∑' y, ENNReal.ofReal (PV B y) ≤ 1 := by
  have hN : (0 : ℝ) < 2 ^ (105 + B.m.sum) := by positivity
  have e : ∀ y, ENNReal.ofReal (PV B y) = (valCount B y : ℝ≥0∞) / 2 ^ (105 + B.m.sum) := fun y => by
    rw [PV, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  simp only [e, div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, ← div_eq_mul_inv]
  have hc : ∑' y, (valCount B y : ℝ≥0∞) = 2 ^ (105 + B.m.sum) := by
    unfold valCount
    rw [tsum_fibres]
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun]
    push_cast; ring
  rw [hc, ENNReal.div_self (by positivity) (by simp)]
/-- A second argument at most `k ≥ 1` times another costs `k^(a-1)` in the moment. -/
theorem moment_ratio {α : Type} {a : ℝ} (ha : 1 < a) (P Q R : PMF α) {k : ℝ≥0∞} (hk : k ≠ ⊤) (hk1 : 1 ≤ k)
    (h : ∀ x, Q x ≤ k * R x) (w : α → ℝ≥0∞) : moment a P R w ≤ k ^ (a - 1) * moment a P Q w := by
  unfold moment
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  have hb : 0 < a - 1 := by linarith
  have e1 : (1 - a) = -(a - 1) := by ring
  have k0 : k ^ (a - 1) ≠ 0 := by
    have : (1 : ℝ≥0∞) ≤ k ^ (a - 1) := ENNReal.one_le_rpow hk1 hb
    exact (lt_of_lt_of_le one_pos this).ne'
  have kt : k ^ (a - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hb.le hk
  have hQk : Q x ^ (a - 1) ≤ k ^ (a - 1) * R x ^ (a - 1) := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hb.le]; exact ENNReal.rpow_le_rpow (h x) hb.le
  have key : R x ^ (1 - a) ≤ k ^ (a - 1) * Q x ^ (1 - a) := by
    rw [e1, ENNReal.rpow_neg, ENNReal.rpow_neg]
    have : (R x ^ (a - 1))⁻¹ ≤ (Q x ^ (a - 1) / k ^ (a - 1))⁻¹ :=
      ENNReal.inv_le_inv.2 (ENNReal.div_le_of_le_mul (by rwa [mul_comm]))
    refine this.trans (le_of_eq ?_)
    rw [ENNReal.inv_div (.inl kt) (.inl k0), div_eq_mul_inv]
  calc P x ^ a * R x ^ (1 - a) * w x ≤ P x ^ a * (k ^ (a - 1) * Q x ^ (1 - a)) * w x := by gcongr
    _ = k ^ (a - 1) * (P x ^ a * Q x ^ (1 - a) * w x) := by ring
end AllLive.Proof
