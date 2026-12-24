import Graupel.Proof.HeadCloseTools
open Graupel.Rejection
namespace Graupel.Proof.Head.Count
open Finset Real
open Graupel.Proof.Head.Fix

noncomputable def approx (cs : List ℤ) (A : ℕ) (C : ℚ) (x : ℤ) : ℝ :=
  C * ∑ r ∈ range 11, (co cs r : ℝ) * exp (-(A * x ^ 2 * (1 + ((r : ℝ) - 5) / 128) / natScale))
theorem nat_pos : (0 : ℝ) < natScale := by norm_num [natScale, natUnits]
theorem node (A : ℕ) (x : ℝ) (r : ℕ) : exp (-(A * x ^ 2 * (1 + ((r : ℝ) - 5) / 128) / natScale)) =
    exp (-(A * 123 / (128 * natScale) * x ^ 2)) * exp (-(A / (128 * natScale) * x ^ 2)) ^ r := by
  rw [← exp_nat_mul, ← exp_add]; congr 1; field_simp [nat_pos.ne']; ring

theorem list_sum (m : ℕ) (f : ℕ → ℕ) : ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

variable {n A B c q1 q w1 w : ℕ} {cs : List ℤ} {C : ℚ} {P N : List ℕ}
theorem approx_close (ok : Ok n A cs B c C q1 q w1 w P N) (hs : sums n c q1 q w1 w P N (table n B c) (2 ^ 61) = true)
    (s : Finset ℤ) : ∑ x ∈ s, |mass n x - approx cs A C x| ≤ 4 / 10 ^ 20 := by
  obtain ⟨hB, hc, hA, C0, C1, -, -, e1, e2, e3, e4, hP, hN, p1, n1⟩ := ok
  rw [sums, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, table_eq c hB, tot_eq, zero_add] at hs
  obtain ⟨s1, s2⟩ := hs
  have np := nat_pos
  have A0 : (17365 : ℝ) ≤ A := by exact_mod_cast hA
  set α : ℝ := A * 123 / (128 * natScale) with hα
  set β : ℝ := A / (128 * natScale) with hβ
  have a0 : 264 / 10 ^ 9 ≤ α := by
    rw [hα, le_div_iff₀ (by positivity)]; norm_num [natScale, natUnits]; linarith
  have b0 : 0 ≤ β := by positivity
  have f1 := exp_fits e1; have f2 := exp_fits e2; have f3 := exp_fits e3; have f4 := exp_fits e4
  push_cast at f1 f2 f3 f4
  have L := loop_spec (P := P) (N := N) (α := α) (β := β) (by linarith) b0 f2 f4 p1 n1 (by simp [hP]) (by simp [hN])
    (fun i => count n i / 2 ^ c / 2 ^ 128) (fun i => count n i / 2 ^ c) (fun i => floor_fits _ c) (2 ^ 14) 0
    (2 ^ 128) q1 (2 ^ 128) w1 0 (by norm_num) (by norm_num [Fits]) (by simpa using f1.mono (e' := 5) (by norm_num))
    (by norm_num [Fits]) (by simpa using f3.mono (e' := 5) (by norm_num))
  have s1' := (Nat.cast_le (α := ℝ)).2 s1
  rw [show ((List.range' 0 (2 ^ 14)).map fun i : ℕ => count n i / 2 ^ c).headD 0 = count n 0 / 2 ^ c from rfl,
    ← List.range_eq_range', list_sum] at s2
  have f := far a0
  have z1 : ((2 ^ 14 : ℕ) : ℝ) = 2 ^ 14 := by norm_num
  generalize (2 ^ 14 : ℕ) = T at s1' s2 L f z1
  clear s1
  set D : ℝ := 591361 ^ n / 2 ^ c with hD
  have D1 : 2 ^ 127 ≤ D := by
    rw [hD, le_div_iff₀ (by positivity), ← pow_add, add_comm]; exact_mod_cast hc
  have hm (i : ℤ) : (count n i : ℝ) / 2 ^ c = D * mass n i := by rw [mass_eq, hD]; field_simp
  have ex (i : ℝ) : exp (-(α * i ^ 2)) ≤ 1 ∧ ∀ r, exp (-(β * i ^ 2)) ^ r ≤ 1 :=
    ⟨exp_le_one_iff.2 (by nlinarith [sq_nonneg i]), fun r => pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.2 (by nlinarith [sq_nonneg i, mul_nonneg b0 (sq_nonneg i)]))⟩
  have point (i : ℕ) : D * |mass n i - approx cs A C i| ≤ |count n i / 2 ^ c / 2 ^ 128 - exp (-(α * i ^ 2)) *
      (value P (exp (-(β * i ^ 2))) - value N (exp (-(β * i ^ 2))))| * 2 ^ 128 + 11 := by
    have d : |exp (-(α * i ^ 2)) * (value P (exp (-(β * i ^ 2))) - value N (exp (-(β * i ^ 2)))) * 2 ^ 128 -
        D * approx cs A C i| ≤ 11 := by
      rw [hP, hN, value_range, value_range, ← sum_sub_distrib, approx, mul_sum, mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1 fun r _ => ?_).trans (by simp))
      have w0 : (((whole n c C cs r).toNat : ℕ) : ℝ) - ((-whole n c C cs r).toNat : ℕ) = whole n c C cs r := by
        exact_mod_cast Int.toNat_sub_toNat_neg _
      have w1 : |(whole n c C cs r : ℝ) - D * C * co cs r| ≤ 1 := by
        have u := (Rat.cast_le (K := ℝ)).2 (Int.floor_le (591361 ^ n / 2 ^ c * C * co cs r))
        have v := (Rat.cast_le (K := ℝ)).2 (Int.lt_floor_add_one (591361 ^ n / 2 ^ c * C * co cs r)).le
        push_cast at u v
        rw [abs_le, whole]; constructor <;> linarith
      rw [Int.cast_natCast, node, show ∀ g t a b y : ℝ, g * (a / 2 ^ 128 * t - b / 2 ^ 128 * t) * 2 ^ 128 - D * (C * (y * (g * t))) =
        g * t * (a - b - D * C * y) by intros; field_simp, w0, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_one₀ (mul_le_one₀ (ex i).1 (by positivity) ((ex i).2 r)) (abs_nonneg _) w1
    have t1 (x y : ℝ) : |x / 2 ^ 128 - y| * 2 ^ 128 = |x - y * 2 ^ 128| := by
      rw [show x - y * 2 ^ 128 = (x / 2 ^ 128 - y) * 2 ^ 128 by field_simp, abs_mul,
        abs_of_pos (show (0 : ℝ) < 2 ^ 128 by positivity)]
    have t2 (x y : ℝ) : D * |x - y| = |D * x - D * y| := by rw [← mul_sub, abs_mul, abs_of_pos (show 0 < D by linarith)]
    rw [hm, t1, t2]
    exact (abs_sub_le _ _ _).trans (add_le_add le_rfl d)
  have inner : D * ∑ i ∈ range T, |mass n i - approx cs A C i| ≤ 2 ^ 61 + 2 ^ 51 := by
    rw [mul_sum]
    refine (sum_le_sum fun i _ => point i).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_const, card_range, range_eq_Ico, nsmul_eq_mul]
    rw [zero_add, Nat.cast_zero, zero_add] at L
    have z2 : ((2 ^ 61 : ℕ) : ℝ) = 2 ^ 61 := by norm_num
    rw [z1] at L ⊢; rw [z2] at s1'
    linarith
  have kept : D * (1 - (2 * ∑ i ∈ range T, mass n i - mass n 0)) ≤ 2 ^ 60 := by
    have h := (Nat.cast_le (α := ℝ)).2 s2
    push_cast at h
    have u : ∑ i ∈ range T, ((count n i / 2 ^ c : ℕ) : ℝ) ≤ D * ∑ i ∈ range T, mass n i := by
      rw [mul_sum]; exact sum_le_sum fun i _ => by rw [← hm]; exact Nat.cast_div_le.trans_eq (by push_cast; rfl)
    have v := (floor_fits (count n 0) c).2
    rw [div_mul_cancel₀ _ (by positivity), hm] at v
    have e : (591361 : ℝ) ^ n = D * 2 ^ c := by rw [hD]; field_simp
    rw [e, ← add_mul] at h
    have h' := le_of_mul_le_mul_right h (by positivity)
    linarith
  have out (i : ℕ) : |mass n i - approx cs A C i| ≤ mass n i + exp (-(α * i ^ 2)) := by
    refine (abs_sub _ _).trans (add_le_add (abs_of_nonneg (mass_nonneg ..)).le ?_)
    have C1' := (Rat.cast_le (K := ℝ)).2 C1
    have C0' : (0 : ℝ) < C := by exact_mod_cast C0
    push_cast at C1'
    rw [approx, abs_mul, abs_of_pos C0']
    refine le_trans (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)) C0'.le)
      (le_trans (by rw [← sum_mul, ← mul_assoc]) (mul_le_of_le_one_left (exp_pos _).le C1'))
    rw [Int.cast_natCast, node, abs_mul, abs_of_pos (show 0 < exp _ * exp _ ^ r by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (exp_pos _).le ((ex i).2 r)) (abs_nonneg _)
  obtain ⟨m, m1, m2⟩ : ∃ m : ℕ, T ≤ m + 1 ∧ s ⊆ Icc (-m : ℤ) m :=
    ⟨T + s.sup Int.natAbs, by omega, fun x hx => by
      have := le_sup (f := Int.natAbs) hx
      rw [mem_Icc]; omega⟩
  have ev := even_sum (f := fun x => |mass n x - approx cs A C x|) (fun x => by simp [mass_neg, approx]) m
  have em := even_sum (mass_neg n) m
  have all := mass_sum n (Icc (-m : ℤ) m)
  rw [← sum_range_add_sum_Ico _ m1] at ev em
  have tail := sum_le_sum (s := Ico T (m + 1)) fun i _ => out i
  rw [sum_add_distrib] at tail
  have f := f (m + 1)
  have i0 := sum_nonneg (s := range T) fun (i : ℕ) _ => abs_nonneg (mass n i - approx cs A C i)
  have i1 : ∑ i ∈ range T, |mass n i - approx cs A C i| ≤ (2 ^ 61 + 2 ^ 51) / 2 ^ 127 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have k1 : 1 - (2 * ∑ i ∈ range T, mass n i - mass n 0) ≤ 2 ^ 60 / 2 ^ 127 := by
    rw [le_div_iff₀ (by positivity)]
    by_contra k
    nlinarith [not_le.1 k]
  refine (sum_le_sum_of_subset_of_nonneg m2 fun _ _ _ => abs_nonneg _).trans ?_
  rw [ev]
  linarith [abs_nonneg (mass n 0 - approx cs A C 0)]

theorem mix_close (ok : Ok n A cs B c C q1 q w1 w P N) (hs : sums n c q1 q w1 w P N (table n B c) (2 ^ 61) = true)
    (s : Finset ℤ) : ∑ x ∈ s, |mass n x - mix cs A x| ≤ 1 / 10 ^ 19 := by
  have h := approx_close ok hs s
  obtain ⟨-, -, hA, C0, -, c1, c2, -⟩ := ok
  have C0' : (0 : ℝ) < C := by exact_mod_cast C0
  have A0 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
  have k1 := (Rat.cast_le (K := ℝ)).2 c1
  have k2 := (Rat.cast_le (K := ℝ)).2 c2
  push_cast at k1 k2
  have np := nat_pos
  have y0 : 0 < π * natScale / A := by positivity
  have l1 : 1 - 1 / 10 ^ 20 ≤ (C * √(π * natScale / A)) ^ 2 := by
    rw [mul_pow, sq_sqrt y0.le]; refine k1.trans ?_; gcongr; exact pi_gt_d20.le
  have l2 : (C * √(π * natScale / A)) ^ 2 ≤ 1 + 1 / 10 ^ 20 := by
    rw [mul_pow, sq_sqrt y0.le]; refine le_trans ?_ k2; gcongr; exact pi_lt_d20.le
  have e (x : ℤ) : mix cs A x = (C * √(π * natScale / A))⁻¹ * approx cs A C x := by
    rw [mix, approx]; field_simp
  have z0 : 0 < C * √(π * natScale / A) := by positivity
  generalize C * √(π * natScale / A) = z at *
  have z1 : |1 - z⁻¹| ≤ 1 / 10 ^ 20 := by
    have u1 : 1 - 6 / 10 ^ 21 ≤ z := by nlinarith
    have u2 : z ≤ 1 + 6 / 10 ^ 21 := by nlinarith
    rw [show 1 - z⁻¹ = (z - 1) / z by field_simp, abs_div, abs_of_pos z0, div_le_iff₀ z0, abs_le]
    constructor <;> linarith
  have t (x : ℤ) : |mass n x - mix cs A x| ≤ |mass n x - approx cs A C x| +
      1 / 10 ^ 20 * (mass n x + |mass n x - approx cs A C x|) := by
    refine (abs_sub_le _ (approx cs A C x) _).trans (add_le_add le_rfl ?_)
    rw [e, ← one_sub_mul, abs_mul]
    refine mul_le_mul z1 ?_ (abs_nonneg _) (by norm_num)
    have := abs_sub_abs_le_abs_sub (approx cs A C x) (mass n x)
    rw [abs_of_nonneg (mass_nonneg ..), abs_sub_comm] at this; linarith
  refine (sum_le_sum fun x _ => t x).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib]
  linarith [mass_sum n s]
end Graupel.Proof.Head.Count
