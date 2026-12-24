import Ml87.Glaze.Centred.Game.Proof.Fixed.Base
import Ml87.Glaze.Groups.Proof.Fixed.Lines
import Ml87.Glaze.Groups.Proof.Fixed.Under
-- A copy of `Ml87.Glaze.Joined.Proof.Fixed.Base` for keys on small groups.
/-! # The price of the integer draw at the variances of the lines -/
noncomputable section
namespace Glaze.Game.Joined.Fix
open Finset Classical Real JointTest JointTest.Proof
open Fixed.Third (moment renyi_le sampled_le under_of InRange)
open Common Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S Rime.Lemmas.Sampler.S.Cert Rime.Constants Rime.Mldsa87.Constants
open scoped ENNReal
set_option exponentiation.threshold 2700

def bounds : List ((ℕ × ℕ) × ℕ) := (groups ++ further).flatMap (·.2)
theorem moment_le {v : ℕ × ℕ} {n : ℕ} (h : (v, n) ∈ bounds) (ok : InRange v) (lo : 496 * v.2 < v.1) :
    moment v ≤ .ofReal (exp (16383 * (n / 2 ^ 131))) := by
  obtain ⟨g, hg, hp⟩ := List.mem_flatMap.1 h
  have u := under_both g hg
  have := (Fixed.close_under ok.1 lo ok.2.2 (under_of u _ hp)).1
  rw [Nat.cast_ofNat, show (16384 - 1 : ℝ) = 16383 by norm_num] at this
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) this
  rw [gauss_DV ok.pos, div_eq_mul_inv, ← ENNReal.rpow_neg, neg_sub]

theorem small : ∀ L ∈ lines, let ρ := L.toRow; Rime.Mldsa87.Constants.Fits (Spec.variance ρ 0) (Spec.variance ρ 2) ∧ (∀ b, InRange (Spec.variance ρ b) ∧ 496 * (Spec.variance ρ b).2 < (Spec.variance ρ b).1) ∧
    ∃ a ∈ bounds, a.1 = Spec.variance ρ 0 ∧ ∃ b ∈ bounds, b.1 = Spec.variance ρ 1 ∧ ∃ c ∈ bounds, c.1 = Spec.variance ρ 2 ∧
      256 * ∑ p, ![a.2, b.2, c.2] (Spec.part ρ p) + 2 ^ 14 ≤ 1080000000000000 := by
  unfold Rime.Mldsa87.Constants.Fits; decide +kernel
theorem baseProgram {L : Line} (hL : L ∈ lines) : renyi 16384 (Spec.sampled L.toRow) (gaussVec L.devs) ≤ .ofReal (exp (16383 * 2 ^ (-81.05 : ℝ))) := by
  obtain ⟨fit, ok, ⟨_, a⟩, ha, rfl, ⟨_, b⟩, hb, rfl, ⟨_, c⟩, hc, rfl, sum⟩ := small L hL
  have m (j : Fin 3) : moment (Spec.variance L.toRow j) ≤ .ofReal (exp (16383 * ((![a, b, c] j : ℕ) / 2 ^ 131))) :=
    moment_le (by fin_cases j; exacts [ha, hb, hc]) (ok j).1 (ok j).2
  have fig : (1080000000000000 : ℝ) / 2 ^ 131 ≤ 2 ^ (-81.05 : ℝ) := le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by positivity) (by
    rw [← rpow_natCast ((2 : ℝ) ^ (-81.05 : ℝ)), ← rpow_mul zero_le_two, show (-81.05 * (20 : ℕ) : ℝ) = -(1621 : ℕ) by norm_num,
      rpow_neg zero_le_two, rpow_natCast]; norm_num)
  rw [show L.devs = _ from funext fun i => dev_root (x := 0) (κ := 0) hL i.divNat]
  refine (renyi_le _ _ (sampled_le fit) fun i => m _).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2
    (mul_le_mul_of_nonneg_left (le_trans ?_ fig) (by norm_num))))
  have u : (2 : ℝ) ^ (-118.1 : ℝ) ≤ 2⁻¹ ^ 118 := by
    rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]; exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have s := (Nat.cast_le (α := ℝ)).2 sum
  have e : ∑ i : Fin (15 * 256), ((![a, b, c] (Spec.part L.toRow i.divNat) : ℕ) : ℝ) = 256 * ∑ p, (![a, b, c] (Spec.part L.toRow p) : ℕ) := by
    refine (finProdFinEquiv.symm.sum_comp fun y : Fin 15 × Fin 256 => ((![a, b, c] (Spec.part L.toRow y.1) : ℕ) : ℝ)).trans ?_
    simp [Fintype.sum_prod_type, mul_sum]
  rw [← sum_div, e]
  push_cast at s ⊢
  linarith

end Glaze.Game.Joined.Fix
