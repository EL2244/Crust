import Quantum.Proof.RangePolyBeta
import Quantum.Proof.RangePolySmall
/-! # The products of the nodes are at most 2 -/
noncomputable section
namespace Quantum.Range.Poly
open Finset

theorem rr_le (D i : ℕ) : (rr D i : ℝ) ≤ 2 * D ^ 3 / 3 / i ^ 2 := by
  have := @Nat.cast_div_le ℝ _ _ _ (2 * D ^ 3) (3 * i ^ 2)
  rw [div_div]; unfold rr; push_cast at this; exact this
theorem rr_ge (D i : ℕ) (hi : 1 ≤ i) : 2 * D ^ 3 / 3 / i ^ 2 - 1 ≤ (rr D i : ℝ) := by
  have h : 2 * D ^ 3 < 3 * i ^ 2 * (rr D i + 1) := Nat.lt_mul_div_succ _ (by positivity)
  have h' : (2 * D ^ 3 : ℝ) < 3 * i ^ 2 * (rr D i + 1) := by exact_mod_cast h
  have : (0 : ℝ) < i := by exact_mod_cast hi
  rw [div_div, sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith

/-- One factor, where m is the distance of i and j. -/
theorem factor_le {A i j d m y a b : ℝ} (hA : 0 < A) (hi : 1 ≤ i) (hj : 1 ≤ j) (hd : j ≤ d) (hm : m = |i - j|) (m1 : 1 ≤ m)
    (hy : y = i ^ 2 * d ^ 2 / (A * (i + d))) (y1 : y < 1) (a1 : a ≤ A / i ^ 2) (a2 : A / i ^ 2 - 1 ≤ a)
    (b1 : b ≤ A / j ^ 2) (b2 : A / j ^ 2 - 1 ≤ b) :
    0 < |b - a| ∧ a / |b - a| ≤ j ^ 2 / |i ^ 2 - j ^ 2| * Real.exp (y / (m - y)) := by
  have d0 : 0 < d := by linarith
  have e1 : |i ^ 2 - j ^ 2| = m * (i + j) := by
    rw [show i ^ 2 - j ^ 2 = (i - j) * (i + j) by ring, abs_mul, ← hm, abs_of_pos (by linarith : 0 < i + j)]
  set w := A * (m * (i + j)) / (i ^ 2 * j ^ 2) with hw
  have e2 : |A / j ^ 2 - A / i ^ 2| = w := by
    rw [show A / j ^ 2 - A / i ^ 2 = A * (i ^ 2 - j ^ 2) / (i ^ 2 * j ^ 2) by field_simp, abs_div, abs_mul, e1,
      abs_of_pos hA, abs_of_pos (by positivity : 0 < i ^ 2 * j ^ 2)]
  have g1 : w - 1 ≤ |b - a| := by
    rw [← e2]
    have := abs_sub_abs_le_abs_sub (A / j ^ 2 - A / i ^ 2) (b - a)
    have : |A / j ^ 2 - A / i ^ 2 - (b - a)| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have g2 : m ≤ w * y := by
    have k : j ^ 2 * (i + d) ≤ d ^ 2 * (i + j) := by
      have : 0 ≤ (d - j) * (i * (d + j) + d * j) := mul_nonneg (by linarith) (by positivity)
      nlinarith
    have : w * y = m * (d ^ 2 * (i + j) / (j ^ 2 * (i + d))) := by rw [hw, hy]; field_simp
    rw [this]
    exact le_mul_of_one_le_right (by linarith) ((one_le_div (by positivity)).2 k)
  have w0 : 0 < w := by positivity
  have my : 0 < m - y := by linarith
  have g3 : w * (m - y) / m ≤ |b - a| := by
    refine le_trans ?_ g1
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have p3 : 0 < w * (m - y) / m := by positivity
  refine ⟨p3.trans_le g3, ?_⟩
  calc a / |b - a| ≤ (A / i ^ 2) / (w * (m - y) / m) := div_le_div₀ (by positivity) a1 p3 g3
    _ = j ^ 2 / |i ^ 2 - j ^ 2| * (y / (m - y) + 1) := by rw [e1, hw]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity)

theorem one_le_dist {i j : ℕ} (h : j ≠ i) : (1 : ℝ) ≤ |(i : ℝ) - j| := by
  have : (1 : ℤ) ≤ |(i : ℤ) - j| := Int.one_le_abs (by omega)
  exact_mod_cast this

theorem y_le {d i : ℕ} (hi : i ∈ Icc 1 d) :
    (i : ℝ) ^ 2 * d ^ 2 / (2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 * (i + d)) ≤ 3 / 4 := by
  obtain ⟨h1, h2⟩ := mem_Icc.1 hi
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  have i2 : (i : ℝ) ≤ d := by exact_mod_cast h2
  push_cast
  rw [div_le_iff₀ (by positivity)]
  have a : (d : ℝ) ^ 3 ≤ (d + 1) ^ 3 := by gcongr; linarith
  have b : 2 * (i : ℝ) ^ 2 ≤ d * (i + d) := by nlinarith
  have c : 2 * (i : ℝ) ^ 2 * d ^ 2 ≤ d ^ 3 * (i + d) := by nlinarith [mul_le_mul_of_nonneg_right b (sq_nonneg (d : ℝ))]
  nlinarith [mul_le_mul_of_nonneg_right a (by linarith : (0 : ℝ) ≤ i + d)]

theorem sum_inv_le {d i : ℕ} (hi : i ∈ Icc 1 d) {y : ℝ} (hy : y ≤ 3 / 4) :
    ∑ j ∈ (Icc 1 d).erase i, 1 / (|(i : ℝ) - j| - y) ≤ 4 / 9 * (d - 1) + 352 / 45 := by
  have one (a : ℕ) (c : ℝ) (hc : 0 ≤ c) : ∑ j ∈ (Icc 1 d).erase i, (if j = a then c else 0) ≤ c := by
    rw [sum_ite_eq']; split_ifs <;> linarith
  have h1 := (mem_Icc.1 hi).1
  have card : (((Icc 1 d).erase i).card : ℝ) = d - 1 := by
    rw [card_erase_of_mem hi, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_sub (h1.trans (mem_Icc.1 hi).2)]; simp
  calc _ ≤ ∑ j ∈ (Icc 1 d).erase i, (4 / 9 + (if j = i + 1 then 32 / 9 else 0) + (if j = i - 1 then 32 / 9 else 0) +
        (if j = i + 2 then 16 / 45 else 0) + (if j = i - 2 then 16 / 45 else 0) : ℝ) := by
        refine sum_le_sum fun j hj => ?_
        have hji := ne_of_mem_erase hj
        have bound (k : ℕ) (c : ℝ) (hk : (k : ℤ) ≤ |(i : ℤ) - j|) (hc : 1 / (k - 3 / 4 : ℝ) ≤ c) (k1 : 1 ≤ k) :
            1 / (|(i : ℝ) - j| - y) ≤ c := by
          have : (k : ℝ) ≤ |(i : ℝ) - j| := by exact_mod_cast hk
          have k1' : (1 : ℝ) ≤ k := by exact_mod_cast k1
          exact (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hc
        have b1 := bound 1 4 (Int.one_le_abs (by omega)) (by norm_num) le_rfl
        by_cases c1 : j = i + 1 ∨ j = i - 1
        · rcases c1 with c | c <;> simp only [if_pos c] <;> split_ifs <;> linarith
        have b2 := bound 2 (4 / 5) (le_abs.2 (by omega)) (by norm_num) (by norm_num)
        by_cases c2 : j = i + 2 ∨ j = i - 2
        · rcases c2 with c | c <;> simp only [if_pos c] <;> split_ifs <;> linarith
        have b3 := bound 3 (4 / 9) (le_abs.2 (by omega)) (by norm_num) (by norm_num)
        split_ifs <;> linarith
    _ ≤ _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, card]
        linarith [one (i + 1) (32 / 9) (by norm_num), one (i - 1) (32 / 9) (by norm_num),
          one (i + 2) (16 / 45) (by norm_num), one (i - 2) (16 / 45) (by norm_num)]

theorem factor_rr {d i j : ℕ} (hi : i ∈ Icc 1 d) (hj : j ∈ (Icc 1 d).erase i) :
    let y := (i : ℝ) ^ 2 * d ^ 2 / (2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 * (i + d))
    0 < |(rr (d + 1) j : ℝ) - rr (d + 1) i| ∧ (rr (d + 1) i : ℝ) / |(rr (d + 1) j : ℝ) - rr (d + 1) i| ≤
      (j : ℝ) ^ 2 / |(i : ℝ) ^ 2 - j ^ 2| * Real.exp (y / (|(i : ℝ) - j| - y)) := by
  obtain ⟨j1, j2⟩ := mem_Icc.1 (mem_of_mem_erase hj)
  have i1 := (mem_Icc.1 hi).1
  exact factor_le (A := 2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3) (d := d) (by positivity) (by exact_mod_cast i1) (by exact_mod_cast j1)
    (by exact_mod_cast j2) rfl (one_le_dist (ne_of_mem_erase hj)) rfl ((y_le hi).trans_lt (by norm_num))
    (rr_le _ _) (rr_ge _ _ i1) (rr_le _ _) (rr_ge _ _ j1)

theorem alpha_big {d i : ℕ} (hd : 25 ≤ d) (hi : i ∈ Icc 1 d) :
    ∏ j ∈ (Icc 1 d).erase i, (rr (d + 1) i : ℝ) / |(rr (d + 1) j : ℝ) - rr (d + 1) i| ≤ 2 := by
  set y := (i : ℝ) ^ 2 * d ^ 2 / (2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 * (i + d)) with hy
  refine (prod_le_prod₀ (fun _ _ => by positivity) fun j hj => (factor_rr hi hj).2).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum]
  refine (mul_le_mul_of_nonneg_right (beta_le d i hi) (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.2 ?_)
  have d25 : (25 : ℝ) ≤ d := by exact_mod_cast hd
  have i1 : (1 : ℝ) ≤ i := by exact_mod_cast (mem_Icc.1 hi).1
  have s := sum_inv_le hi (y := y) (y_le hi)
  have s2 : 4 / 9 * ((d : ℝ) - 1) + 352 / 45 ≤ 2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 / d ^ 2 := by
    push_cast; rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (d : ℝ)]
  have e : ∑ j ∈ (Icc 1 d).erase i, y / (|(i : ℝ) - j| - y) = y * ∑ j ∈ (Icc 1 d).erase i, 1 / (|(i : ℝ) - j| - y) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [mul_one_div]
  have e2 : y * (2 * ((d + 1 : ℕ) : ℝ) ^ 3 / 3 / d ^ 2) = i ^ 2 / (d + i) := by rw [hy]; field_simp; ring
  have := mul_le_mul_of_nonneg_left (s.trans s2) (show 0 ≤ y by positivity)
  rw [e]; linarith

theorem alpha_le {d i : ℕ} (hi : i ∈ Icc 1 d) :
    ∏ j ∈ (Icc 1 d).erase i, (rr (d + 1) i : ℝ) / |(rr (d + 1) j : ℝ) - rr (d + 1) i| ≤ 2 := by
  by_cases hd : 25 ≤ d
  · exact alpha_big hd hi
  have h := small (d + 1) (by omega) i hi
  rw [Nat.add_sub_cancel] at h
  have dist (a b : ℕ) : ((Nat.dist a b : ℕ) : ℝ) = |(a : ℝ) - b| := by
    rcases le_total a b with c | c
    · rw [Nat.dist_eq_sub_of_le c, Nat.cast_sub c, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast c))]
    · rw [Nat.dist_eq_sub_of_le_right c, Nat.cast_sub c, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast c))]
  rw [prod_div_distrib, div_le_iff₀ (prod_pos fun j hj => (factor_rr hi hj).1)]
  have h' := (Nat.cast_le (α := ℝ)).2 h
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_prod] at h'
  simpa only [dist, Nat.cast_ofNat] using h'
end Quantum.Range.Poly
