import MoulinCores.Statement.KeyValues
import MoulinCores.Proof.Fit
import Common.Tools.RoundingCount
import Common.Tools.Ratio

/-! # The arithmetic of key generation -/
noncomputable section
namespace MoulinCores
open Common Common.Negacyclic Finset Classical
open scoped ENNReal
namespace KeyValues

theorem val_int {m : ℤ} (h0 : 0 ≤ m) (h1 : m < prime) : ((m : Fp).val : ℤ) = m := by
  rw [ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem lifted_int {m : ℤ} (h0 : -4 ≤ m) (h1 : m + 4 < prime) : unwrapped (m : Fp) = m := by
  have : (m : Fp) + 4 = ((m + 4 : ℤ) : Fp) := by push_cast; rfl
  rw [unwrapped, this, val_int (by omega) h1]; omega

theorem val_add_cases {n : ℕ} [NeZero n] (a b : ZMod n) : (a + b).val = a.val + b.val ∨ (a + b).val + n = a.val + b.val := by
  by_cases h : a.val + b.val < n
  · exact .inl (ZMod.val_add_of_lt h)
  · exact .inr (ZMod.val_add_val_of_le (not_lt.1 h)).symm
/-- The test bit says whether the value is at most the cap. -/
theorem testBit_eq (Y y R : Fp) : testBit Y y R = if Y.val ≤ y.val then 1 else 0 := by
  have a := val_add_cases Y R
  have b := val_add_cases (Y + R - y) y
  rw [sub_add_cancel] at b
  have h1 := ZMod.val_lt Y; have h2 := ZMod.val_lt y; have h3 := ZMod.val_lt R
  have h4 := ZMod.val_lt (Y + R); have h5 := ZMod.val_lt (Y + R - y)
  unfold testBit
  generalize (Y + R - y).val = E at *
  generalize (Y + R).val = D at *
  generalize Y.val = Y at *
  generalize y.val = y at *
  generalize R.val = R at *
  generalize prime = P at *
  split_ifs <;> omega

theorem abs_mul_le {a b : Fin 256 → ℤ} (ha : ∀ k, |a k| ≤ 4) (hb : ∀ k, |b k| ≤ 4) (k) : |mul a b k| ≤ 4096 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 16 fun e _ => ?_).trans (by simp))
  rw [abs_mul]
  refine (mul_le_mul (b := 4) (d := 4) ?_ (hb e) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  split_ifs
  · exact ha _
  · rw [abs_neg]; exact ha _
theorem abs_cross_le {s : Vec 5 ℤ} (hs : size s ≤ 4) (k) : |cross s s k| ≤ 20480 := by
  have h4 (j) : |s j| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 hs j
  rw [cross_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 4096 fun l _ => abs_mul_le (fun _ => h4 _) (fun m => ?_) k).trans (by simp))
  unfold conj
  split_ifs
  · exact h4 _
  · rw [abs_neg]; exact h4 _
theorem cross_nonneg (s : Vec 5 ℤ) : 0 ≤ cross s s 0 := by
  rw [cross_apply]
  exact sum_nonneg fun l _ => by rw [← dot_eq]; exact sum_nonneg fun k _ => mul_self_nonneg _
theorem sides_le {s : Vec 5 ℤ} (hs : size s ≤ 4) : sideSquares (cross s s) ≤ 256 * 20480 ^ 2 := by
  refine (sum_le_card_nsmul _ _ (20480 ^ 2) fun i _ => ?_).trans ?_
  · rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_cross_le hs i) 2
  · rw [nsmul_eq_mul]
    have : #{i : Fin 256 | 1 ≤ i.val ∧ i.val ≤ 127} ≤ 256 := (card_filter_le _ _).trans (by simp)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) (by norm_num)

/-- A coefficient under a hidden piece. -/
theorem moved_ratio {s : Vec 5 ℤ} (hs : size s ≤ 4) : RatioLe (.ofReal ((1 + 1 / 2 ^ 23) ^ 1280))
    ((boxInt 5 0 (2 ^ 26 - 1)).map (s + ·)) (boxInt 5 (-4) (2 ^ 26 + 7)) := by
  intro v
  have h4 (j) : |s j| ≤ 4 := by exact_mod_cast size_le_iff_abs.1 hs j
  rw [map_apply_of_unique _ (s + ·) (a := v - s) (add_sub_cancel s v) fun x e => by rw [← e, add_sub_cancel_left], boxInt_apply,
    boxInt_apply]
  split_ifs with h h'
  · rw [ENNReal.ofReal_pow (by norm_num), ← mul_pow]
    refine pow_le_pow_left' (le_of_eq ?_) _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by norm_num),
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    norm_num
  · refine (h' fun i => ?_).elim
    have a := h i; have b := abs_le.1 (h4 i)
    simp only [Pi.sub_apply] at a
    norm_num at a ⊢
    omega
  · exact zero_le
  · exact zero_le

/-- A value under a mask on `[0, m)`. -/
def masked (m : ℕ) [NeZero m] (Y : Fp) : PMF Fp := (unif (Fin m)).map fun R => Y + R.val
theorem masked_apply {m : ℕ} [NeZero m] (hm : m ≤ prime) (Y : Fp) (R : Fin m) : masked m Y (Y + R.val) = (m : ℝ≥0∞)⁻¹ := by
  rw [masked, map_apply_of_unique _ _ (a := R) rfl fun x e => ?_, unif_apply, Fintype.card_fin]
  have := congrArg ZMod.val (add_left_cancel e)
  rw [ZMod.val_natCast_of_lt (x.2.trans_le hm), ZMod.val_natCast_of_lt (R.2.trans_le hm)] at this
  exact Fin.ext this
theorem unif_Fp (D : Fp) : unif Fp D = (prime : ℝ≥0∞)⁻¹ := by rw [unif_apply, ZMod.card]
theorem masked_ratio (Y : Fp) : RatioLe (.ofReal (prime / shortRange)) (masked shortRange Y) (unif Fp) := by
  intro D
  by_cases h : D ∈ (masked shortRange Y).support
  · obtain ⟨R, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
    rw [masked_apply (by norm_num), unif_Fp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg _ (by field_simp))
  · rw [(PMF.apply_eq_zero_iff _ _).2 h]; exact zero_le
theorem factor_le : (1 + 1 / 2 ^ 23 : ℝ) ^ 1280 * ((prime / shortRange) * ((prime / shortRange) * 1)) ≤ 1.0044 := by
  have a : (1 + 1 / 2 ^ 23 : ℝ) ^ 1280 ≤ 1.00016 := by
    calc (1 + 1 / 2 ^ 23 : ℝ) ^ 1280 ≤ Real.exp (1 / 2 ^ 23) ^ 1280 :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / 2 ^ 23)]) _
      _ = Real.exp (1280 / 2 ^ 23) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 1 / (1 - 1280 / 2 ^ 23) := Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  refine (mul_le_mul_of_nonneg_right a (by positivity)).trans ?_
  norm_num
end KeyValues
open KeyValues

theorem move : Move := by
  intro n r s hn hr hs
  have c : Nat.choose 25 12 = 5200300 := by decide +kernel
  have b : ∑ U, r U ≤ 5200300 * (2 ^ 26 - 1) := by
    refine (sum_le_card_nsmul _ _ (2 ^ 26 - 1) fun U _ => Nat.le_sub_one_of_lt (hr U)).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (c ▸ hn)
  have a := abs_le.1 hs
  have e := lifted_int (m := s + (∑ U, r U : ℕ)) (by omega) (by
    have p : (prime : ℤ) = 362484545617921 := by norm_num
    rw [p]; omega)
  push_cast at e ⊢
  rw [e]; ring

theorem maskedTest : MaskedTest := by
  intro s R₁ R₂ hs
  have a := abs_le.1 (abs_cross_le hs 0)
  have b := sides_le hs
  have v1 := val_int (cross_nonneg s) (a.2.trans_lt (by norm_num))
  have v2 := val_int (m := sideSquares (cross s s)) (sum_nonneg fun _ _ => sq_nonneg _) (b.trans_lt (by norm_num))
  have c1 : (9125 : Fp).val = 9125 := by decide +kernel
  have c2 : (10212485 : Fp).val = 10212485 := by decide +kernel
  rw [testBit_eq, testBit_eq, c1, c2, KeyTest]
  split_ifs <;> simp <;> omega

theorem keyRatio : KeyRatio := by
  intro s hs
  have e : opened s = ((boxInt 5 0 (2 ^ 26 - 1)).map (s + ·)).bind fun v => (masked shortRange (cross s s 0)).bind fun D₁ =>
      (masked shortRange (sideSquares (cross s s))).bind fun D₂ => pure (v, D₁, D₂) := by
    simp only [masked, PMF.bind_map]; rfl
  rw [e]
  refine ((moved_ratio hs).bind fun v _ => (masked_ratio _).bind fun D₁ _ => (masked_ratio _).bind fun D₂ _ =>
    RatioLe.refl _).mono ?_
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal factor_le

end MoulinCores
