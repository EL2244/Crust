import Common.Ladder.Proof.Gaussians
import Common.Ladder.Proof.Nearest
import Common.Tools.GaussCentre
/-! # A stock coefficient plus its rest moves by at most `40 δ` when the centre moves by `δ` -/
noncomputable section
namespace Common.Ladder
open Real
open scoped ENNReal

theorem class_floor {a : ℝ} (ha : 2 ≤ a) (u : ℝ) (x : ℤ) : 1 ≤ 7 * (9 * classMass 9 (gauss a u) x) := by
  have r := ratio_small ha
  have r4 := pow_le_pow_left₀ (exp_pos _).le r 4
  have h := (abs_le.1 (class_gauss ha u x)).1
  have t := classMass_ne_top 9 (gauss a u) x
  rw [← ENNReal.ofReal_toReal t, ← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_ofNat 7, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold slack at h; norm_num at h r r4 ⊢; linarith

theorem statDist_split_centre {a : ℝ} (ha : 2 ≤ a) (u u' : ℝ) :
    statDist (conv nine (rest a u)) (conv nine (rest a u')) ≤ 40 * |u - u'| := by
  have a0 : a ≠ 0 := by linarith
  set p := gauss a u; set p' := gauss a u'; set W := conv nine (rest a u); set W' := conv nine (rest a u')
  have split (v : ℝ) (x : ℤ) : gauss a v x = 9 * classMass 9 (gauss a v) x * conv nine (rest a v) x :=
    (deconvolution.1 4 _ ((deconvolution.2 a v a0).2 _) (.inl (deconvolution.2 a v a0).1)).1 x
  have even (x : ℤ) : 9 * classMass 9 W' x = 1 := by
    have : classMass 9 W' x = 1 / (9 : ℕ) := (nearest 4 p (rest a u')).1 x
    rw [this, one_div, Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let E (x : ℤ) := ∑' k : ℤ, (p' (x + (9 : ℕ) * k) - p (x + (9 : ℕ) * k))
  have each (x : ℤ) : W x - W' x ≤ 7 * (p x - p' x) + 7 * (9 * (W' x * E x)) := by
    have c : classMass 9 p' x ≤ classMass 9 p x + E x := by
      rw [classMass, classMass, ← ENNReal.tsum_add]; exact ENNReal.tsum_le_tsum fun k => le_add_tsub
    have k : 9 * classMass 9 p x * (W x - W' x) ≤ (p x - p' x) + 9 * (W' x * E x) := by
      rw [ENNReal.mul_sub fun _ _ => ENNReal.mul_ne_top (by norm_num) (classMass_ne_top 9 _ x), ← split u x, tsub_le_iff_right]
      calc p x ≤ p x - p' x + p' x := le_tsub_add
        _ ≤ p x - p' x + 9 * (classMass 9 p x + E x) * W' x := by rw [split u' x]; gcongr
        _ = _ := by ring
    calc W x - W' x = 1 * (W x - W' x) := (one_mul _).symm
      _ ≤ 7 * (9 * classMass 9 p x) * (W x - W' x) := mul_le_mul_left (class_floor ha u x) _
      _ ≤ 7 * ((p x - p' x) + 9 * (W' x * E x)) := by rw [mul_assoc 7]; exact mul_le_mul_right k _
      _ = _ := by ring
  have back : 9 * ∑' x, W' x * E x = excess p' p := by
    simp only [E, ← ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_comm]
    have sh (k : ℤ) : ∑' x : ℤ, 9 * (W' x * (p' (x + (9 : ℕ) * k) - p (x + (9 : ℕ) * k))) =
        ∑' y : ℤ, 9 * (W' (y + (9 : ℕ) * (-k)) * (p' y - p y)) := by
      rw [← (Equiv.addRight (((9 : ℕ) : ℤ) * k)).tsum_eq fun y : ℤ => 9 * (W' (y + (9 : ℕ) * (-k)) * (p' y - p y))]
      exact tsum_congr fun x => by simp
    simp only [sh]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun y => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← mul_assoc,
      show ∑' k : ℤ, W' (y + (9 : ℕ) * -k) = classMass 9 W' y from (Equiv.neg ℤ).tsum_eq fun k : ℤ => W' (y + (9 : ℕ) * k)]
    rw [even, one_mul]
  have g := excess_le_ofReal (Gauss.statDist_gauss_centre ha u u')
  refine (statDist_le_iff (by positivity)).2 ((ENNReal.tsum_le_tsum each).trans ?_)
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, back, excess_comm p' p]
  calc 7 * excess p p' + 7 * excess p p' = 14 * excess p p' := by ring
    _ ≤ .ofReal 14 * .ofReal (5 * |u - u'| / a) := by rw [ENNReal.ofReal_ofNat]; exact mul_le_mul_right g _
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have := div_le_div_of_nonneg_left (by positivity : 0 ≤ 5 * |u - u'|) two_pos ha
      linarith [abs_nonneg (u - u')]
end Common.Ladder
