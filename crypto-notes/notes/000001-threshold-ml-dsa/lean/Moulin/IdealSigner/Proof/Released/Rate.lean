import Moulin.IdealSigner.Statement.Released
import Moulin.Proof.Acceptance
/-! # The public probability of acceptance is at most 0.607 -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Finset Classical Moulin.Acceptance
namespace Rate

theorem geometric_le (a b : ℕ) (h : a ≤ b) :
    ∑ n ∈ Ico a b, Real.exp (-(n : ℝ) / scale) ≤ (scale + 1) * (Real.exp (-(a : ℝ) / scale) - Real.exp (-(b : ℝ) / scale)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    have s := scale_pos
    have e : Real.exp (-(b : ℝ) / scale) = Real.exp (-((b + 1 : ℕ) : ℝ) / scale) * Real.exp (1 / scale) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have l : 1 / scale + 1 ≤ Real.exp (1 / scale) := Real.add_one_le_exp _
    have p := Real.exp_pos (-((b + 1 : ℕ) : ℝ) / scale)
    have k : (scale + 1) * Real.exp (-((b + 1 : ℕ) : ℝ) / scale) ≤ scale * Real.exp (-(b : ℝ) / scale) := by
      rw [e, mul_comm (Real.exp _) (Real.exp (1 / scale)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      calc scale + 1 = scale * (1 / scale + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left l s.le
    nlinarith
theorem between {p : ℕ} [NeZero p] (v y : ZMod p) {f l lo hi M : ℕ} (h : hi + M < p) (b1 : (v - y).val ≤ l) (b2 : f ≤ (v - y).val)
    (b3 : l < f + M) (a1 : lo ≤ (v - l).val) (a2 : (v - l).val ≤ (v - f).val) (a3 : (v - f).val < hi) : lo ≤ y.val ∧ y.val < hi := by
  have ev : v = y + ((v - y).val : ℕ) := by rw [ZMod.natCast_zmod_val]; ring
  have eu : v - (l : ZMod p) = ((v - l).val : ℕ) := (ZMod.natCast_zmod_val _).symm
  generalize (v - y).val = r at *
  generalize (v - (l : ZMod p)).val = u at *
  have ey : y = ((u + (l - r) : ℕ) : ZMod p) := by rw [Nat.cast_add, Nat.cast_sub b1, ← eu, ev]; ring
  have ef : v - (f : ZMod p) = ((u + (l - f) : ℕ) : ZMod p) := by rw [Nat.cast_add, Nat.cast_sub (b2.trans b1), ← eu]; ring
  have lt : u < hi := a2.trans_lt a3
  rw [ef, ZMod.val_natCast_of_lt (show u + (l - f) < p by omega)] at a3
  rw [ey, ZMod.val_natCast_of_lt (show u + (l - r) < p by omega)]
  omega
theorem cell (r p M : ℕ) (h : r < p) (m : 0 < M) : r ≤ min (M * (r / M) + M) p - 1 ∧ M * (r / M) ≤ r ∧
    min (M * (r / M) + M) p - 1 < M * (r / M) + M := by
  have := Nat.div_add_mod r M; have := Nat.mod_lt r m
  omega
theorem window (ρ : Row) (h : ρ.hi + 2 ^ 37 < P) (v y : Fp) (a : Accepts ρ v (v - y)) : ρ.lo ≤ y.val ∧ y.val < ρ.hi :=
  let c := cell _ P (2 ^ 37) (ZMod.val_lt (v - y)) (Nat.two_pow_pos _)
  between v y h c.1 c.2.1 c.2.2 a.1 a.2.1 a.2.2
theorem sum_val_le {p : ℕ} [NeZero p] (t : Finset (ZMod p)) (s : Finset ℕ) (f : ℕ → ℝ) (f0 : ∀ n, 0 ≤ f n)
    (h : ∀ y ∈ t, y.val ∈ s) : ∑ y ∈ t, f y.val ≤ ∑ n ∈ s, f n := by
  rw [← sum_image (g := fun y : ZMod p => y.val) (f := f) fun a _ b _ e => ZMod.val_injective p e]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => f0 _
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hn
  exact h y hy
theorem rising (l : ℝ) (N : ℕ) : l * ∑ n : Fin N, Real.exp (l * n.val) ≤ Real.exp (l * N) - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => Real.exp (l * n)) N]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, Nat.cast_succ, mul_add, mul_one, Real.exp_add]
    nlinarith [Real.add_one_le_exp l, Real.exp_pos (l * N)]
theorem density_le : 0 < density ∧ scale * density ≤ 1.0112 := by
  refine ⟨(mul_pos_iff_of_pos_left scale_pos).1 (lt_of_lt_of_le (by norm_num) density_ge), ?_⟩
  set a : ℝ := 1 / scale * 2 ^ 31 with ha
  set x := Real.exp (-a) with hx
  have a0 : 0 < a := by have := scale_pos; positivity
  have a1 : a ≤ 0.00076 := by rw [ha, scale_eq]; norm_num
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := _root_.Real.exp_lt_one_iff.2 (by linarith)
  have pw (i : ℕ) : x ^ 2 ^ i = Real.exp (-(1 / scale * 2 ^ (31 + i))) := by
    rw [hx, ← Real.exp_nat_mul, ha]; congr 1; push_cast; ring
  have fac (i : ℕ) : 1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i))) = (1 + x ^ 2 ^ i)⁻¹ := by
    rw [pw, Real.exp_neg]; have := Real.exp_pos (1 / scale * 2 ^ (31 + i)); field_simp; ring
  set top := x ^ 2 ^ 11 with ht
  have t0 : 0 < top := pow_pos x0 _
  have t1 : top < 1 := pow_lt_one₀ x0.le x1 (by norm_num)
  have t3 : top ^ 3 ≤ 0.00953 := by
    rw [ht, pw, ← Real.exp_nat_mul, mul_neg]
    refine exp_neg_le (y := 4.654) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    rw [scale_eq]; norm_num
  have prod : ∏ i : Fin 11, (1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i.val)))) = (1 - x) / (1 - top) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 1 / (1 + Real.exp (1 / scale * 2 ^ (31 + i)))) 11, prod_congr rfl fun i _ => fac i,
      prod_inv_distrib, ht, ← digits x 11]
    have : ∏ i ∈ range 11, (1 + x ^ 2 ^ i) ≠ 0 := (prod_pos fun i _ => by positivity).ne'
    have : 1 - x ≠ 0 := by linarith
    field_simp
  have r := rising (1 / scale) (2 ^ 31)
  have s0 : 0 ≤ ∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val) := sum_nonneg fun _ _ => (Real.exp_pos _).le
  have e : scale * density = (1 - x) / a / (1 - top ^ 3) * ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 := by
    have : density = (1 - x) / (1 - top) * (1 / (1 + top + top ^ 2)) *
        ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 / 2 ^ 31 := by
      rw [← prod, ht, pw]; rfl
    rw [this, show 1 - top ^ 3 = (1 - top) * (1 + top + top ^ 2) by ring, ha]
    generalize ((∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) / 2 ^ 31) ^ 4 = S
    have := scale_pos.ne'; have : 1 - top ≠ 0 := by linarith
    field_simp
  rw [e]
  generalize (∑ n : Fin (2 ^ 31), Real.exp (1 / scale * n.val)) = S at r s0 ⊢
  have up := Real.exp_bound' a0.le (by linarith) (n := 3) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at up
  norm_num at up
  have smooth : S / 2 ^ 31 ≤ 1.000381 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← ha] at r
    have : a * (S / 2 ^ 31) = 1 / scale * S := by rw [ha]; field_simp
    refine le_of_mul_le_mul_left ?_ a0
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left a1 a0.le, mul_le_mul_of_nonneg_left a1 (mul_pos a0 a0).le]
  have one : (1 - x) / a ≤ 1 := by rw [div_le_one a0]; linarith [Real.add_one_le_exp (-a)]
  have two : (1 - x) / a / (1 - top ^ 3) ≤ 1.009622 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine (mul_le_mul two (pow_le_pow_left₀ (by positivity) smooth 4) (by positivity) (by norm_num)).trans (by norm_num)
theorem chance_le (ρ : Row) (h : ρ.hi + 2 ^ 37 < P) (h' : ρ.lo ≤ ρ.hi) {l u : ℝ} (hl : Real.exp (-(ρ.lo : ℝ) / scale) ≤ l)
    (hu : u ≤ Real.exp (-(ρ.hi : ℝ) / scale)) (h0 : 0 ≤ l - u) (v : Fp) : publicChance ρ v ≤ 1.0113 * (l - u) := by
  have a := (sum_val_le (univ.filter fun y : Fp => Accepts ρ v (v - y)) (Ico ρ.lo ρ.hi) (fun n => Real.exp (-(n : ℝ) / scale))
    (fun _ => (Real.exp_pos _).le) fun y hy => mem_Ico.2 (window ρ h v y (mem_filter.1 hy).2)).trans ((geometric_le _ _ h').trans
    (mul_le_mul_of_nonneg_left (sub_le_sub hl hu) (by linarith [scale_pos])))
  obtain ⟨d0, d⟩ := density_le
  refine (mul_le_mul_of_nonneg_left a d0.le).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [scale_eq] at d ⊢; linarith
end Rate
open Rate in
theorem rate : Rate := fun k v => by
  cases k
  · refine (chance_le .small (by decide) (by decide) (l := 0.6229) (u := 0.02289) ?_ ?_ (by norm_num) v).trans (by norm_num)
    · rw [neg_div]
      refine exp_neg_le (y := 0.47339) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
      rw [scale_eq]; norm_num [Row.small]
    · refine (exp_neg_ge (y := 0.94417) (by norm_num) (by norm_num) 4 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
      rw [scale_eq]; norm_num [Row.small]
  · refine (chance_le .large (by decide) (by decide) (l := 0.568) (u := 0) ?_ (Real.exp_pos _).le (by norm_num) v).trans (by norm_num)
    rw [neg_div]
    refine exp_neg_le (y := 0.5674) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    rw [scale_eq]; norm_num [Row.large]
end Moulin.IdealSigner.Released
