import Graupel.Proof.Delivery.HintMoreTop
import Graupel.Proof.Delivery.IdealXCond
import Graupel.Proof.Delivery.ZTailSharp
/-! # Graupel: the generator's ideal game at given sizes of the committee

The test accepts with chance at least 0.453 at each good challenge. In the first form the rate is the chance of a good
challenge among 16 times 0.453 - δz, less the tail of the second part. In the second form it is
κ goodShare (0.453 - δz - δ1 - δ2) less that tail at rank 0, where κ bounds the chance of a light hint from below and δ1
and δ2 bound the chance that the shares are not typical. -/
noncomputable section
namespace Graupel.Luck.Ideal
open Classical Finset Function Common Graupel.Live Real
open Graupel.Luck.Tail (narrowOne narrowProxy narrowTail0 narrowTail_by NarrowTail0 proxy_pos)
variable {n : ℕ} {L κ δz δ1 δ2 r r' : ℝ}

theorem narrowOne_le (m : ℕ) {f d : ℝ} (f0 : 0 ≤ f) (h : m + f ≤ 227900 ^ 2 / (2 * narrowProxy n))
    (hd : 3076 ≤ d * (2.7182818283 ^ m * (1 + f + f ^ 2 / 2))) : narrowOne n ≤ d := by
  have a : (2.7182818283 : ℝ) ^ m ≤ exp m := by
    rw [← mul_one (m : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _
  have b : 2.7182818283 ^ m * (1 + f + f ^ 2 / 2) ≤ exp (227900 ^ 2 / (2 * narrowProxy n)) :=
    (mul_le_mul a (quadratic_le_exp_of_nonneg f0) (by positivity) (exp_pos _).le).trans (by rw [← exp_add]; exact exp_le_exp.2 h)
  have p : (0 : ℝ) < 2.7182818283 ^ m * (1 + f + f ^ 2 / 2) := by positivity
  have d0 : 0 ≤ d := by by_contra n; nlinarith [not_le.1 n]
  rw [narrowOne, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact hd.trans (mul_le_mul_of_nonneg_left b d0)
/-- The tail of the second part at one challenge, for 8, 32, 64, 96 and 128 signers. -/
theorem narrowOnes : narrowOne 8 ≤ 6e-8 ∧ narrowOne 32 ≤ 1.5e-7 ∧ narrowOne 64 ≤ 4.5e-7 ∧ narrowOne 96 ≤ 1.3e-6 ∧
    narrowOne 128 ≤ 3.3e-6 :=
  ⟨narrowOne_le 24 (f := 0.84) (by norm_num) (by norm_num [narrowProxy]) (by norm_num),
    narrowOne_le 23 (f := 0.89) (by norm_num) (by norm_num [narrowProxy]) (by norm_num),
    narrowOne_le 22 (f := 0.73) (by norm_num) (by norm_num [narrowProxy]) (by norm_num),
    narrowOne_le 21 (f := 0.68) (by norm_num) (by norm_num [narrowProxy]) (by norm_num),
    narrowOne_le 20 (f := 0.73) (by norm_num) (by norm_num [narrowProxy]) (by norm_num)⟩
theorem idealX_mono (h : IdealX n r) (le : r' ≤ r) : IdealX n r' := fun E t p a ne hn has st =>
  le_trans (mul_le_mul_of_nonneg_right le (pow_nonneg st.1 _)) (h E t p a ne hn has st)

/-- The second form, from a tail of z and the bounds on the hint. -/
theorem idealX_from (h128 : n ≤ 128) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (hZ : ZTail n δz) (hH : Hint.Hinted n L κ)
    (hs : Hint.SpansOften δ1) (hl : Hint.ShortOften n L δ2) :
    IdealX n (κ * (goodShare * (0.453 - δz - (δ1 + δ2))) - narrowOne n) := by
  have j := idealX_at h128 (by linarith) (by linarith) acceptsAt hZ (narrowTail0 n) (Hint.factor_of hH) hs hl
  rwa [sub_sub_cancel] at j
/-- The second form at 8, 32, 64, 96 and 128 signers. -/
theorem idealX_rates : IdealX 8 (0.01601 * goodShare - 6e-8) ∧ IdealX 32 (0.01139 * goodShare - 1.5e-7) ∧
    IdealX 64 (0.004924 * goodShare - 4.5e-7) ∧ IdealX 96 (0.002535 * goodShare - 1.3e-6) ∧
    IdealX 128 (0.000788 * goodShare - 3.3e-6) := by
  obtain ⟨z8, -, z32, z64, -, z96, -, z128⟩ := Graupel.Luck.ZTail.sharp_ztails
  obtain ⟨n8, n32, n64, n96, n128⟩ := narrowOnes
  obtain ⟨sp, ⟨h8, s8⟩, ⟨h32, s32⟩, ⟨h64, s64⟩, ⟨h96, s96⟩, h128, s128⟩ := Hint.More.sizes
  have g := goodShare_nonneg
  exact ⟨idealX_mono (idealX_from (by norm_num) (by norm_num) (by norm_num) z8 h8 sp s8) (by linarith),
    idealX_mono (idealX_from (by norm_num) (by norm_num) (by norm_num) z32 h32 sp s32) (by linarith),
    idealX_mono (idealX_from (by norm_num) (by norm_num) (by norm_num) z64 h64 sp s64) (by linarith),
    idealX_mono (idealX_from (by norm_num) (by norm_num) (by norm_num) z96 h96 sp s96) (by linarith),
    idealX_mono (idealX_from (by norm_num) (by norm_num) (by norm_num) z128 h128 sp s128) (by linarith)⟩
end Graupel.Luck.Ideal
