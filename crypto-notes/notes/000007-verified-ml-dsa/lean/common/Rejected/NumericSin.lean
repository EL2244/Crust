import Rejected.NumericE
open Finset Real
namespace Rejected
namespace Numeric

/-- u X / 2^64 bounds w_a(x) for |x| ≥ X. -/
def Ub (a : ℝ) (u : ℕ → ℕ) : Prop := ∀ (X : ℕ) (x : Zq), 1 ≤ X → (X : ℤ) ≤ size x → w a x ≤ (u X : ℝ) / 2 ^ 64

/-- A lower bound on 2^64 sin(π X / q), by sin 3t = 3 sin t - 4 sin³ t and sin t > t - t³/6. -/
def sinLow (X : ℕ) : ℕ :=
  force (2 ^ 64 * 3141592 * X / (3 * 8380417000000)) fun t =>
  force (t - (t ^ 3 / (6 * 2 ^ 128) + 1)) fun s => 3 * s - (4 * s ^ 3 / 2 ^ 128 + 1)

def ub2 (an ad X : ℕ) : ℕ :=
  force (sinLow X) fun y => if y = 0 then 2 ^ 64 else min (2 ^ 64) (2 ^ 128 * ad / (an * y) + 1)

theorem cast_sub_le (a b : ℕ) (c : ℝ) (h0 : 0 ≤ c) (h : (a : ℝ) - b ≤ c) : ((a - b : ℕ) : ℝ) ≤ c := by
  rcases Nat.le_total a b with h1 | h1
  · rw [Nat.sub_eq_zero_of_le h1, Nat.cast_zero]; exact h0
  · rw [Nat.cast_sub h1]; exact h

theorem sin_three_low (t s : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ π / 6) (hs0 : 0 ≤ s) (hs : s ≤ sin t) :
    3 * s - 4 * s ^ 3 ≤ sin (3 * t) := by
  have h1 : sin t ≤ 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_pos]) ht
  rw [sin_three_mul]
  generalize sin t = u at hs h1
  have h2 : 0 ≤ 3 - 4 * (u ^ 2 + u * s + s ^ 2) := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hs) h2]

theorem sinLow_le (X : ℕ) (z : ℝ) (h1 : (X : ℝ) ≤ z) (h2 : z ≤ 4190208) :
    (sinLow X : ℝ) / 2 ^ 64 ≤ sin (π * z / (q : ℕ)) := by
  have hq : ((q : ℕ) : ℝ) = 8380417 := by rw [q_val]; norm_num
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hp := pi_gt_d6
  rw [hq]
  unfold sinLow
  rw [force_eq, force_eq]
  have ht := Nat.cast_div_le (α := ℝ) (m := 2 ^ 64 * 3141592 * X) (n := 3 * 8380417000000)
  generalize 2 ^ 64 * 3141592 * X / (3 * 8380417000000) = t at ht ⊢
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  have ht0 : (0 : ℝ) ≤ (t : ℝ) / 2 ^ 64 := by positivity
  have ht1 : 3 * ((t : ℝ) / 2 ^ 64) ≤ π * z / 8380417 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hE (by norm_num)]
    rw [le_div_iff₀ (by positivity)] at ht
    push_cast at ht
    have : (3.141592 : ℝ) * X ≤ π * z := by nlinarith
    nlinarith
  have ht2 : π * z / 8380417 ≤ π / 2 := by rw [div_le_iff₀ (by norm_num)]; nlinarith [pi_pos]
  have hmono : sin (3 * ((t : ℝ) / 2 ^ 64)) ≤ sin (π * z / 8380417) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) ht2 ht1
  have hsn : 0 ≤ sin ((t : ℝ) / 2 ^ 64) := sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith [pi_pos])
  have hsc : (t : ℝ) / 2 ^ 64 - ((t : ℝ) / 2 ^ 64) ^ 3 / 6 ≤ sin ((t : ℝ) / 2 ^ 64) := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; simp
    · exact (sin_gt_sub_cube h).le
  have hs : ((t - (t ^ 3 / (6 * 2 ^ 128) + 1) : ℕ) : ℝ) / 2 ^ 64 ≤ sin ((t : ℝ) / 2 ^ 64) := by
    rw [div_le_iff₀ hE]
    apply cast_sub_le _ _ _ (mul_nonneg hsn hE.le)
    have h3 := ceil_div (t ^ 3) (6 * 2 ^ 128) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right hsc hE.le
    have h5 : ((t : ℝ) / 2 ^ 64 - ((t : ℝ) / 2 ^ 64) ^ 3 / 6) * 2 ^ 64 = t - ((t ^ 3 : ℕ) : ℝ) / ((6 * 2 ^ 128 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    linarith
  generalize t - (t ^ 3 / (6 * 2 ^ 128) + 1) = s at hs ⊢
  have h6 := sin_three_low _ _ ht0 (by linarith) (by positivity) hs
  have h7 : 0 ≤ sin (π * z / 8380417) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos])
  rw [div_le_iff₀ hE]
  apply cast_sub_le _ _ _ (mul_nonneg h7 hE.le)
  have h3 := ceil_div (4 * s ^ 3) (2 ^ 128) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right (le_trans h6 hmono) hE.le
  have h5 : (3 * ((s : ℝ) / 2 ^ 64) - 4 * ((s : ℝ) / 2 ^ 64) ^ 3) * 2 ^ 64
      = ((3 * s : ℕ) : ℝ) - ((4 * s ^ 3 : ℕ) : ℝ) / ((2 ^ 128 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  linarith

theorem ub2_ok (an ad : ℕ) (han : 0 < an) (had : 0 < ad) : Ub ((an : ℝ) / ad) (ub2 an ad) := by
  intro X x hX h
  have hs := size_le x
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : size (0 : Zq) = 0 := by unfold size; rw [ZMod.valMinAbs_zero]; rfl
    omega
  have hsl := sinLow_le X ((size x : ℤ) : ℝ) (by exact_mod_cast h) (by exact_mod_cast hs)
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  have h1 : w ((an : ℝ) / ad) x * 2 ^ 64 ≤ ((2 ^ 64 : ℕ) : ℝ) := by
    have := mul_le_mul_of_nonneg_right (w_le_one ((an : ℝ) / ad) x) hE.le
    rw [one_mul] at this; rw [Nat.cast_pow, Nat.cast_ofNat]; exact this
  rw [le_div_iff₀ hE]
  unfold ub2
  rw [force_eq]
  generalize sinLow X = y at hsl ⊢
  split_ifs with hy
  · exact h1
  · rw [Nat.cast_min]
    refine le_min h1 ?_
    have hy0 : 0 < y := Nat.pos_of_ne_zero hy
    refine le_trans ?_ (ceil_div _ _ (Nat.mul_pos han hy0))
    have hw : w ((an : ℝ) / ad) x ≤ 1 / ((an : ℝ) / ad * sin (π * ((size x : ℤ) : ℝ) / (q : ℕ))) := by
      unfold w; rw [if_neg hx0]; exact min_le_right _ _
    have han' : (0 : ℝ) < an := by exact_mod_cast han
    have had' : (0 : ℝ) < ad := by exact_mod_cast had
    have hy' : (0 : ℝ) < y := by exact_mod_cast hy0
    have h3 : 1 / ((an : ℝ) / ad * sin (π * ((size x : ℤ) : ℝ) / (q : ℕ)))
        ≤ 1 / ((an : ℝ) / ad * ((y : ℝ) / 2 ^ 64)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsl (by positivity))
    refine le_trans (mul_le_mul_of_nonneg_right (le_trans hw h3) hE.le) (le_of_eq ?_)
    push_cast
    field_simp
    norm_num

end Numeric
end Rejected
