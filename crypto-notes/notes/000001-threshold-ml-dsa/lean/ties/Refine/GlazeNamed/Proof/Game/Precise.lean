import Refine.GlazeNamed.Proof.Game.Programs
import Refine.GlazeNamed.Proof.Tables.Series
import Refine.Glaze.Proof.Normal.Standard
/-! # The routine of the code and the table of precisions -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Pad Pair Dig)
open Common.KeyOnly (Public)
open Fips204 (R Rq)
open Mldsa (read intProduct)
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Finset Real

theorem floor_up (c : ℤ) : ⌊(c : ℝ) / 2 ^ 64 + 1 / 2⌋ = roundedUp c 64 := by
  rw [show (c : ℝ) / 2 ^ 64 + 1 / 2 = ((c + 2 ^ 63 : ℤ) : ℝ) / ((2 ^ 64 : ℕ) : ℝ) by push_cast; ring, Int.floor_div_natCast,
    Int.floor_intCast]
  rfl
theorem share_ge : (2.45 : ℝ) / 2 ^ 64 ≤ 2 ^ (-62.7 : ℝ) := by
  have : (2.45 : ℝ) ≤ 2 ^ (1.3 : ℝ) := by
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 10 ≠ 0 by norm_num)).1 ?_
    rw [← rpow_natCast ((2 : ℝ) ^ (1.3 : ℝ)), ← rpow_mul (by norm_num), show (1.3 : ℝ) * (10 : ℕ) = (13 : ℕ) by norm_num, rpow_natCast]
    norm_num
  rw [show (-62.7 : ℝ) = 1.3 - (64 : ℕ) by norm_num, rpow_sub (by norm_num), rpow_natCast]
  gcongr
theorem exp_ge {x : ℝ} (h : -0.8755 ≤ x) : 0.41 ≤ exp x := by
  have a := add_one_le_exp (x + 1)
  have b := exp_one_lt_d9
  have c : exp (x + 1) = exp x * exp 1 := exp_add _ _
  have d := exp_pos x
  nlinarith

theorem keeps (t : Shape) (c : ℤ) : JointTest.Keeps (c / 2 ^ 64) fun v => (series t).keep c v / 2 ^ 64 := by
  intro v hv
  rw [floor_up]
  have hr := abs_le.1 (roundedUp_near c 64 (by norm_num))
  simp only [series]
  have ef : (c : ℝ) / 2 ^ 64 - roundedUp c 64 = ((c - roundedUp c 64 * 2 ^ 64 : ℤ) : ℝ) / 2 ^ 64 := by push_cast; ring
  rw [ef]
  have r1 : -2 ^ 63 ≤ c - roundedUp c 64 * 2 ^ 64 ∧ c - roundedUp c 64 * 2 ^ 64 ≤ 2 ^ 63 := by omega
  generalize c - roundedUp c 64 * 2 ^ 64 = r at r1
  have hs := abs_le.1 (rounded_near (r * r) 64 (by norm_num))
  have v1 := abs_le.1 hv
  have rr : 0 ≤ r * r ∧ r * r ≤ 2 ^ 126 := ⟨mul_self_nonneg _, by nlinarith⟩
  have vr : -(224 * 2 ^ 63) ≤ v * r ∧ v * r ≤ 224 * 2 ^ 63 := by
    have := abs_le.1 ((abs_mul v r).trans_le (mul_le_mul hv (abs_le.2 r1) (abs_nonneg _) (by norm_num))); omega
  have e2 : 2 * v * r = 2 * (v * r) := mul_assoc _ _ _
  have ex : (2 * v * ((r : ℝ) / 2 ^ 64) - (r / 2 ^ 64) ^ 2 - 224) / 512 =
      (2 * ((v * r : ℤ) : ℝ) - ((r * r : ℤ) : ℝ) / 2 ^ 64) / 2 ^ 73 - 7 / 16 := by push_cast; ring
  rw [ex, e2]
  generalize v * r = a at vr
  generalize r * r = b at rr hs
  generalize rounded b 64 = s at hs
  have near := abs_le.1 (Tb.keep_near ((2 * a - s) * 2 ^ 40) (abs_le.2 (by omega)))
  unfold Glaze.series at near
  generalize Normal.chebyshev (ints tables.KEEP.val) ((2 * a - s) * 2 ^ 40) = K at near
  have k1 : ((2 ^ 48 * (K / 2 ^ 48) : ℤ) : ℝ) ≤ K ∧ (K : ℝ) ≤ ((2 ^ 48 * (K / 2 ^ 48) + 2 ^ 48 : ℤ) : ℝ) := by
    constructor <;> exact Int.cast_le.2 (by omega)
  generalize K / 2 ^ 48 = k at k1
  have a1 : -(224 * 2 ^ 63 : ℝ) ≤ a := by exact_mod_cast vr.1
  have b1 : (b : ℝ) ≤ 2 ^ 126 := by exact_mod_cast rr.2
  have s1 : -(2 : ℝ) ^ 63 ≤ 2 ^ 64 * s - b ∧ 2 ^ 64 * (s : ℝ) - b ≤ 2 ^ 63 := ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have split : (((2 * a - s) * 2 ^ 40 : ℤ) : ℝ) / 2 ^ 112 / 2 - 7 / 16 =
      ((2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) + (b - 2 ^ 64 * s) / 2 ^ 137 := by push_cast; ring
  rw [split, exp_add] at near
  have E := exp_ge (x := (2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) (by linarith)
  have d : |(b - 2 ^ 64 * s : ℝ) / 2 ^ 137| ≤ 1 / 2 ^ 74 := abs_le.2 ⟨by linarith, by linarith⟩
  have d' := abs_le.1 ((abs_exp_sub_one_le (d.trans (by norm_num))).trans (mul_le_mul_of_nonneg_left d (by norm_num)))
  generalize exp ((2 * a - b / 2 ^ 64) / 2 ^ 73 - 7 / 16) = X at near E
  generalize exp ((b - 2 ^ 64 * s : ℝ) / 2 ^ 137) = Y at near d'
  push_cast at k1
  refine le_trans ?_ share_ge
  have X0 : 0 < X := by linarith
  rw [div_sub_one X0.ne', abs_div, abs_of_pos X0, div_le_iff₀ X0]
  have m1 := mul_le_mul_of_nonneg_left d'.1 X0.le
  have m2 := mul_le_mul_of_nonneg_left d'.2 X0.le
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

theorem normal_lt (t : Shape) (x : Word 192) : |(series t).normal x| < 2 ^ 84 := by
  simp only [series]
  cases e : Normal.standard (opening (le 24 x)) 0 with
  | none => norm_num
  | some y => exact (standard_le e).1
theorem fix_eq {ρ t} (h : (series t).Sharp ρ) {z} (hz : Long z) : (rowRoutine ρ t).fix z = (programs ρ (series t)).fix z := by
  funext e
  refine same_direction _ ?_ ?_ e
  · let w : _root_.Glaze.Vec 257 := WithLp.toLp 2 fun j => ((series t).normal (z j) : ℝ) / 2 ^ 80
    have near : ‖normals z - w‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine (sum_le_card_nsmul _ _ ((2⁻¹ ^ 78) ^ 2) fun j _ => ?_).trans (by rw [card_univ, Fintype.card_fin]; norm_num)
      exact sq_le_sq' (by have := abs_le.1 (h.normal _ (hz.1 j)); simp only [normals, w, PiLp.sub_apply]; linarith)
        (by have := abs_le.1 (h.normal _ (hz.1 j)); simp only [normals, w, PiLp.sub_apply]; linarith)
    have n1 := abs_le_of_sq_le_sq' near (by norm_num)
    have n2 := norm_sub_norm_le (normals z) w
    have n3 : 1 ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith [hz.2]) 2
    rw [EuclideanSpace.real_norm_sq_eq] at n3
    simp only [w, div_pow, ← sum_div] at n3
    rw [le_div_iff₀ (by positivity)] at n3
    have : (((2 ^ 74) ^ 2 : ℤ) : ℝ) ≤ ((∑ j, (series t).normal (z j) ^ 2 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · refine (sum_le_card_nsmul _ _ ((2 ^ 84) ^ 2) fun j _ => ?_).trans_lt (by rw [card_univ, Fintype.card_fin]; norm_num)
    have := abs_lt.1 (normal_lt t (z j))
    exact sq_le_sq' this.1.le this.2.le

theorem precise (ρ t e) (h : (series t).Sharp ρ) (m : (programs ρ (series t)).Meets e) : (rowRoutine ρ t).Meets e := by
  refine ⟨fun z hz => ?_, fun f => m.radius f, m.base, fun x κ hp => ?_⟩
  · rw [fix_eq h hz]; exact m.direction z hz
  · obtain ⟨M, hM, a⟩ := m.keyed x κ hp
    refine ⟨M, hM, fun z ω s hs u hz => ?_⟩
    rw [fix_eq h hz]
    exact a z ω s hs u hz

end Refine.Glaze.Play
