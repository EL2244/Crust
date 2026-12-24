import Common.Tools.SpectrumRound
import Glaze.Proof.Spectrum
/-! # Real parts of the values at the roots, and the errors of one value -/
noncomputable section
namespace Refine.Glaze.Start
open Finset Real Common Common.Spectrum _root_.Glaze _root_.Glaze.Proof

theorem cs_eq (t z : Fin 128) : cs t z = cos (π * (t : ℕ) * (2 * (z : ℕ) + 1) / 256) := by
  rw [cs, Spectral.zz, Spectral.om, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast; ring
/-- The self-adjoint part. -/
def sym (x : Elt) (t : Fin 128) : ℝ := if t.val = 0 then x 0 else (x (.ofNat 256 t) - x (.ofNat 256 (256 - t))) / 2
/-- The root among the first 128 with the same real parts. -/
def twin (j : Fin 256) : Fin 128 := if h : j.val < 128 then ⟨j, h⟩ else ⟨255 - j, by omega⟩
theorem twin_low (z : Fin 128) : twin (z.castLE (by norm_num)) = z := dif_pos z.2
theorem re_twin (j : Fin 256) (k : ℕ) : (Spectral.zz j ^ k).re = (Spectral.zz (twin j) ^ k).re := by
  unfold twin; split_ifs with h
  · rfl
  · have e (i : ℕ) : (Spectral.zz i ^ k).re = cos (π * k * (2 * i + 1) / 256) := by
      rw [Spectral.zz, Spectral.om, ← pow_mul, ← Complex.exp_nat_mul, ← Complex.exp_ofReal_mul_I_re]
      congr 2
      push_cast; ring
    rw [e, e, Nat.cast_sub (by omega), show π * k * (2 * ((255 : ℕ) - (j : ℕ)) + 1) / 256 =
      (k : ℕ) * (2 * π) - π * k * (2 * (j : ℕ) + 1) / 256 by push_cast; ring, cos_nat_mul_two_pi_sub]
theorem value_re (x : Elt) (j : Fin 256) : (value x j).re = vals (sym x) (twin j) := by
  let z := twin j
  let c (k : ℕ) := (Spectral.zz z ^ k).re
  let y (k : ℕ) := x (.ofNat 256 k)
  have mid : c 128 = 0 := by have := re_mirror z 128 (by norm_num); norm_num at this; simp only [c]; linarith
  have one : (value x j).re = ∑ k ∈ range 256, y k * c k := by
    rw [value, Complex.re_sum, ← Fin.sum_univ_eq_sum_range fun k => y k * c k]
    refine sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul, root_eq, re_twin]
    exact congrArg (· * _) (congrArg x (Fin.ext (Nat.mod_eq_of_lt k.2).symm))
  have two : vals (sym x) z = y 0 * c 0 + ∑ t ∈ Ico 1 128, (y t * c t + y (256 - t) * c (256 - t)) := by
    let g (t : ℕ) := if t = 0 then y 0 * c 0 else y t * c t + y (256 - t) * c (256 - t)
    have : vals (sym x) z = ∑ t ∈ range 128, g t := by
      rw [vals, ← Fin.sum_univ_eq_sum_range g]
      refine sum_congr rfl fun t _ => ?_
      by_cases h : t.val = 0
      · have : t = 0 := Fin.ext h
        subst this; simp [twice, sym, g, y, c, cs]
      · have n : t ≠ 0 := fun e => h (congrArg _ e)
        simp only [twice, sym, g, if_neg h, if_neg n, c, y, re_mirror z t (by omega), cs]; ring
    rw [this, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by norm_num)]
    exact congrArg₂ _ (if_pos rfl) (sum_congr rfl fun t ht => if_neg (by have := (mem_Ico.1 ht).1; omega))
  rw [one, two, sum_add_distrib, range_eq_Ico, ← sum_Ico_consecutive _ (show 0 ≤ 128 by norm_num) (show 128 ≤ 256 by norm_num),
    sum_eq_sum_Ico_succ_bot (show 0 < 128 by norm_num), sum_eq_sum_Ico_succ_bot (show 128 < 256 by norm_num), mid,
    sum_Ico_reflect (fun k => y k * c k) 1 (show 128 ≤ 256 + 1 by norm_num)]
  ring

/-- Values in [0, 2.5] bound each coefficient, and through their variance the sum of the sizes. -/
theorem sizes {A : Fin 128 → ℝ} (h : ∀ z, 0 ≤ vals A z ∧ vals A z ≤ 2.5) : (∀ t, |A t| ≤ 2.5) ∧ ∑ t, twice t * |A t| ≤ 22.5 := by
  have each (t) : |A t| ≤ 2.5 := by
    rw [← coef_vals A, coef, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), div_le_iff₀ (by norm_num)]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 2.5 fun z _ => ?_).trans (by simp [mul_comm]))
    rw [abs_mul, abs_of_nonneg (h z).1]
    exact (mul_le_of_le_one_right (h z).1 (abs_cs_le t z)).trans (h z).2
  refine ⟨each, ?_⟩
  let B (t : Fin 128) := if t = 0 then A 0 - 1.25 else A t
  have shift (z) : vals B z = vals A z - 1.25 := by
    simp only [vals]
    rw [← add_sum_erase _ _ (mem_univ 0), ← add_sum_erase univ _ (mem_univ 0),
      sum_congr rfl fun t ht => by rw [show B t = A t from if_neg (ne_of_mem_erase ht)]]
    simp only [B, twice, if_true, cs_zero]; ring
  have var : ∑ t, twice t * B t ^ 2 ≤ 1.5625 := by
    rw [← mean_vals_sq, div_le_iff₀ (by norm_num)]
    refine (sum_le_card_nsmul _ _ 1.5625 fun z _ => ?_).trans (by simp [mul_comm])
    rw [shift]; nlinarith [(h z).1, (h z).2]
  have step : ∑ t, twice t * |A t| ≤ ∑ t, (6.375 * (twice t * B t ^ 2) + if t = 0 then 2.5 else 1 / 12.75) := sum_le_sum fun t _ => by
    by_cases c : t = 0
    · subst c; simp only [twice, if_true]; nlinarith [each 0, sq_nonneg (B 0)]
    · simp only [twice, B, if_neg c]; nlinarith [sq_nonneg (12.75 * |A t| - 1), sq_abs (A t)]
  have last : ∑ t : Fin 128, (if t = 0 then 2.5 else 1 / 12.75 : ℝ) ≤ 12.5 := by
    rw [← add_sum_erase _ _ (mem_univ 0), if_pos rfl, sum_congr rfl fun t ht => if_neg (ne_of_mem_erase ht), sum_const,
      card_erase_of_mem (mem_univ _)]
    simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [sum_add_distrib, ← mul_sum] at step
  linarith
theorem vals_near {B C : Fin 128 → ℝ} {e : ℝ} (h : ∀ t, |B t - C t| ≤ e) (z) : |vals B z - vals C z| ≤ 255 * e := by
  rw [vals, vals, ← sum_sub_distrib]
  have : ∑ t : Fin 128, twice t * e = 255 * e := by
    rw [← sum_mul, ← add_sum_erase _ _ (mem_univ 0), sum_congr rfl fun t ht => show twice t = 2 from if_neg (ne_of_mem_erase ht)]
    simp [twice]; norm_num
  rw [← this]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  have p : 0 ≤ twice t := by unfold twice; split_ifs <;> norm_num
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg p]
  exact (mul_le_of_le_one_right (by positivity) (abs_cs_le t z)).trans (mul_le_mul_of_nonneg_left (h t) p)

theorem floor_near (a b : ℤ) (hb : 0 < b) : (a : ℝ) - b < b * (a / b : ℤ) ∧ (b : ℝ) * (a / b : ℤ) ≤ a := by
  have e := Int.mul_ediv_add_emod a b
  have l := Int.emod_lt_of_pos a hb
  have n := Int.emod_nonneg a hb.ne'
  constructor <;> [exact_mod_cast (by omega : a - b < b * (a / b)); exact_mod_cast (by omega : b * (a / b) ≤ a)]
/-- The quotient by a number within a relative e of u. -/
theorem quotient_near {s : ℤ} {u e M : ℝ} (u1 : u ≤ 2.5) (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 20) (hs : |s - 2 ^ 64 * u| ≤ 2 ^ 64 * u * e)
    (M0 : 0 < M) (hM : 1.001 ≤ M * u) : let y : ℤ := 2 ^ 48 * 2 ^ 64 / s
    |u * (y / 2 ^ 48) - 1| ≤ e * 1.001 + 2⁻¹ ^ 46 ∧ |(y : ℝ)| ≤ M * 2 ^ 48 := by
  intro y
  have u0 : 0 < u := pos_of_mul_pos_left (by linarith) M0.le |> fun (h : 0 < u) => h
  obtain ⟨a, b⟩ := abs_le.1 hs
  have low : 2 ^ 64 * u * (1 - e) ≤ s := by linarith
  have e2 : e ≤ 1 / 1048576 := e1.trans (by norm_num)
  have s0 : (0 : ℝ) < s := lt_of_lt_of_le (by have : 0 < 1 - e := by linarith
                                              positivity) low
  obtain ⟨c, d⟩ := floor_near (2 ^ 48 * 2 ^ 64) s (by exact_mod_cast s0)
  have y0 : (0 : ℝ) ≤ y := by exact_mod_cast Int.ediv_nonneg (by norm_num) (by exact_mod_cast s0.le)
  change _ < (s : ℝ) * y at c; change (s : ℝ) * y ≤ _ at d
  push_cast at c d
  set w := u * (y / 2 ^ 48) with hw
  have w0 : 0 ≤ w := by positivity
  have up : w * (1 - e) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right low y0
    rw [hw]; linarith
  have down : 1 ≤ (w + u / 2 ^ 48) * (1 + e) := by
    have := mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ 2 ^ 64 * u * (1 + e) by linarith) (add_nonneg y0 zero_le_one)
    rw [hw]; linarith
  have w1 : w ≤ 1.001 := by nlinarith
  refine ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  rw [abs_of_nonneg y0]
  refine le_of_mul_le_mul_left ?_ u0
  rw [hw] at w1; linarith

end Refine.Glaze.Start
