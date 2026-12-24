import Rejected.NumericF
open Finset Real
namespace Rejected
namespace Numeric

/-- acc plus the sum of g X Y over blocks [X, Y) of relative length 1 / D up to (q - 1)/2. -/
def blocksG (g : ℕ → ℕ → ℕ) (D : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, X, acc => acc + g X 4190209
  | n + 1, X, acc => force (X + X / D + 1) fun Y =>
      if Y ≤ 4190208 then force (acc + g X Y) fun acc' => blocksG g D n Y acc' else acc + g X 4190209

theorem blocksG_le (G : ℕ → ℝ) (g : ℕ → ℕ → ℕ) (D : ℕ)
    (hG : ∀ X Y, 1 ≤ X → X < Y → Y ≤ 4190209 → ∑ t ∈ Ico X Y, G t ≤ g X Y) :
    ∀ n X acc, 1 ≤ X → X ≤ 4190208 → acc + ∑ t ∈ Ico X 4190209, G t ≤ (blocksG g D n X acc : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro X acc h1 h2
    have := hG X 4190209 h1 (by omega) le_rfl
    unfold blocksG; rw [Nat.cast_add]; linarith
  | succ n ih =>
    intro X acc h1 h2
    unfold blocksG
    rw [force_eq]
    generalize X / D = z
    split_ifs with hY
    · rw [force_eq]
      have h3 := ih (X + z + 1) (acc + g X (X + z + 1)) (by omega) hY
      have h4 := hG X (X + z + 1) h1 (by omega) (by omega)
      have h5 := Finset.sum_Ico_consecutive G (show X ≤ X + z + 1 by omega) (show X + z + 1 ≤ 4190209 by omega)
      rw [Nat.cast_add] at h3
      linarith
    · have := hG X 4190209 h1 (by omega) le_rfl
      rw [Nat.cast_add]; linarith

/-- An upper bound on 2^65 times the sum of w_a on [X, Y). -/
def trap (an ad X Y : ℕ) : ℕ :=
  force (sinLow X) fun y => force (sinLow (Y - 1)) fun z =>
    if y = 0 ∨ z = 0 then (Y - X) * 2 ^ 65
    else (Y - X) * min (2 ^ 65) ((2 ^ 128 * ad / (an * y) + 1) + (2 ^ 128 * ad / (an * z) + 1))

theorem f_le (an ad X : ℕ) (han : 0 < an) (had : 0 < ad) (hX : X ≤ 4190208) (hy : sinLow X ≠ 0) :
    f X / ((an : ℝ) / ad) * 2 ^ 64 ≤ ((2 ^ 128 * ad / (an * sinLow X) + 1 : ℕ) : ℝ) := by
  have hsl := sinLow_le X X le_rfl (by exact_mod_cast hX)
  unfold f
  generalize sinLow X = y at hsl hy ⊢
  have hy0 : 0 < y := Nat.pos_of_ne_zero hy
  refine le_trans ?_ (ceil_div _ _ (Nat.mul_pos han hy0))
  have han' : (0 : ℝ) < an := by exact_mod_cast han
  have had' : (0 : ℝ) < ad := by exact_mod_cast had
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy0
  have h3 : 1 / sin (π * X / (q : ℕ)) ≤ 1 / ((y : ℝ) / 2 ^ 64) := one_div_le_one_div_of_le (by positivity) hsl
  refine le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity))
    (le_of_eq ?_)
  push_cast
  field_simp
  norm_num

theorem w_le_f (a : ℝ) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 4190208) : w a (t : Zq) ≤ f t / a := by
  have hs := size_natCast t h2
  have hx0 : (t : Zq) ≠ 0 := by
    intro h
    rw [h] at hs
    have : size (0 : Zq) = 0 := by unfold size; rw [ZMod.valMinAbs_zero]; rfl
    omega
  unfold w; rw [if_neg hx0]
  refine le_trans (min_le_right _ _) (le_of_eq ?_)
  unfold size at hs
  rw [hs, Int.cast_natCast]
  unfold f
  rw [div_div, mul_comm]

theorem trap_le (an ad : ℕ) (han : 0 < an) (had : 0 < ad) (X Y : ℕ) (h1 : 1 ≤ X) (h2 : X < Y) (h3 : Y ≤ 4190209) :
    ∑ t ∈ Ico X Y, w ((an : ℝ) / ad) (t : Zq) * 2 ^ 65 ≤ (trap an ad X Y : ℝ) := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have A : ∑ t ∈ Ico X Y, w ((an : ℝ) / ad) (t : Zq) * 2 ^ 65 ≤ ((Y - X : ℕ) : ℝ) * ((2 ^ 65 : ℕ) : ℝ) := by
    refine block_le _ _ X Y fun t _ _ => ?_
    have := mul_le_mul_of_nonneg_right (w_le_one ((an : ℝ) / ad) (t : Zq)) (show (0 : ℝ) ≤ 2 ^ 65 by positivity)
    rw [one_mul] at this; rw [Nat.cast_pow, Nat.cast_ofNat]; exact this
  unfold trap
  rw [force_eq, force_eq]
  split_ifs with h
  · rw [Nat.cast_mul]; exact A
  · rw [Nat.cast_mul, Nat.cast_min, mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    refine le_min A ?_
    have B1 := f_le an ad X han had (by omega) (fun h' => h (Or.inl h'))
    have B2 := f_le an ad (Y - 1) han had (by omega) (fun h' => h (Or.inr h'))
    have T := trapezoid X Y h1 h2 h3
    rw [Nat.cast_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add B1 B2) (Nat.cast_nonneg _))
    have C : ∑ t ∈ Ico X Y, w ((an : ℝ) / ad) (t : Zq) ≤ (∑ t ∈ Ico X Y, f t) / ((an : ℝ) / ad) := by
      rw [sum_div]
      exact sum_le_sum fun t ht => w_le_f _ t (by have := (mem_Ico.1 ht).1; omega) (by have := (mem_Ico.1 ht).2; omega)
    rw [← sum_mul]
    generalize (an : ℝ) / ad = a at ha C ⊢
    have T' := div_le_div_of_nonneg_right T ha.le
    have e1 : ((Y - X : ℕ) : ℝ) * (f X / a * 2 ^ 64 + f (Y - 1) / a * 2 ^ 64)
        = ((Y - X : ℕ) : ℝ) * (f X + f (Y - 1)) / a * 2 ^ 64 := by ring
    have hE : (0 : ℝ) ≤ 2 ^ 64 := by positivity
    have h5 : 2 * ∑ t ∈ Ico X Y, w a (t : Zq) ≤ ((Y - X : ℕ) : ℝ) * (f X + f (Y - 1)) / a :=
      le_trans (mul_le_mul_of_nonneg_left C zero_le_two) (by rw [← mul_div_assoc]; exact T')
    rw [e1, show (2 : ℝ) ^ 65 = 2 * 2 ^ 64 by norm_num, ← mul_assoc, mul_comm _ (2 : ℝ)]
    exact mul_le_mul_of_nonneg_right h5 hE

/-- An upper bound on 2^64 times the sum of w_a over Z_q. -/
def sigmaT (an ad D : ℕ) : ℕ := 2 ^ 64 + blocksG (trap an ad) D (10 * D + 100) 1 0

theorem sigmaT_le (an ad D : ℕ) (han : 0 < an) (had : 0 < ad) :
    ∑ x : Zq, w ((an : ℝ) / ad) x ≤ (sigmaT an ad D : ℝ) / 2 ^ 64 := by
  have ha : (0 : ℝ) < (an : ℝ) / ad := div_pos (by exact_mod_cast han) (by exact_mod_cast had)
  have hE : (0 : ℝ) < 2 ^ 64 := by positivity
  have h1 := sum_zmod_le (n := q) (fun t => w ((an : ℝ) / ad) (t : Zq)) (fun t => w_nonneg ha _)
  simp only [w_natAbs] at h1
  have h2 : q / 2 + 1 = 4190209 := by rw [q_val]
  rw [h2, Nat.cast_zero, w_zero] at h1
  have h3 := blocksG_le _ _ D (trap_le an ad han had) (10 * D + 100) 1 0 le_rfl (by omega)
  rw [← Finset.sum_mul, Nat.cast_zero, zero_add, show (2 : ℝ) ^ 65 = 2 ^ 64 * 2 by norm_num] at h3
  rw [le_div_iff₀ hE]
  unfold sigmaT
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  have := mul_le_mul_of_nonneg_right h1 hE.le
  linarith

/-- An upper bound on 1024 |x| w_a(x) for |x| ≤ Y. -/
def lin (an ad Y : ℕ) : ℕ :=
  1024 * ad * (6 * 8380417000000 ^ 3) / (an * 3141592 * (6 * 8380417000000 ^ 2 - (3141592 * Y) ^ 2)) + 1

theorem lin_ok (an ad Y : ℕ) (han : 0 < an) (had : 0 < ad) (hY : Y ≤ 4190208) (x : Zq) (h1 : 1 ≤ size x)
    (h2 : size x ≤ Y) : w ((an : ℝ) / ad) x * size x ≤ (lin an ad Y : ℝ) / 1024 := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ, size x = s := ⟨(size x).toNat, by omega⟩
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : size (0 : Zq) = 0 := by unfold size; rw [ZMod.valMinAbs_zero]; rfl
    omega
  have hw : w ((an : ℝ) / ad) x ≤ 1 / ((an : ℝ) / ad * sin (π * ((size x : ℤ) : ℝ) / (q : ℕ))) := by
    unfold w; rw [if_neg hx0]; exact min_le_right _ _
  rw [hs] at hw h1 h2 ⊢
  rw [Int.cast_natCast] at hw ⊢
  have hsub : (3141592 * Y) ^ 2 < 6 * 8380417000000 ^ 2 := by
    have : (3141592 * Y) ^ 2 ≤ (3141592 * 4190208) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hY) 2
    exact lt_of_le_of_lt this (by norm_num)
  have hsY : (s : ℝ) ≤ Y := by exact_mod_cast h2
  have hs0 : (0 : ℝ) < s := by exact_mod_cast h1
  have hsl := sin_lower s s (by omega) le_rfl (le_trans hsY (by exact_mod_cast hY))
  have hD : 0 < an * 3141592 * (6 * 8380417000000 ^ 2 - (3141592 * Y) ^ 2) :=
    Nat.mul_pos (Nat.mul_pos han (by omega)) (Nat.sub_pos_of_lt hsub)
  rw [le_div_iff₀ (by norm_num)]
  unfold lin
  refine le_trans ?_ (ceil_div _ _ hD)
  have han' : (0 : ℝ) < an := by exact_mod_cast han
  have had' : (0 : ℝ) < ad := by exact_mod_cast had
  have hc : ((6 * 8380417000000 ^ 2 - (3141592 * Y) ^ 2 : ℕ) : ℝ) = 6 * 8380417000000 ^ 2 - (3141592 * Y : ℝ) ^ 2 := by
    rw [Nat.cast_sub hsub.le]; push_cast; ring
  have hpos : (0 : ℝ) < 6 * 8380417000000 ^ 2 - (3141592 * Y : ℝ) ^ 2 := by
    rw [← hc]; exact_mod_cast Nat.sub_pos_of_lt hsub
  have hG : 6 * 8380417000000 ^ 2 - (3141592 * Y : ℝ) ^ 2 ≤ 6 * 8380417000000 ^ 2 - (3141592 * s : ℝ) ^ 2 :=
    sub_le_sub_left (pow_le_pow_left₀ (by positivity) (by linarith) 2) _
  have hsl' := le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ 3141592 * s by positivity)) (by positivity)) hsl
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hc]
  generalize (6 * 8380417000000 ^ 2 - (3141592 * Y : ℝ) ^ 2) = G at hpos hsl'
  have h3 : 1 / ((an : ℝ) / ad * sin (π * s / (q : ℕ)))
      ≤ 1 / ((an : ℝ) / ad * ((3141592 * s : ℝ) * G / (6 * 8380417000000 ^ 3))) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsl' (by positivity))
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans hw h3) hs0.le)
    (show (0 : ℝ) ≤ 1024 by norm_num)
  refine le_trans h4 (le_of_eq ?_)
  push_cast
  field_simp
  norm_num

end Numeric
end Rejected
