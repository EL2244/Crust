import RerandomisableKeys.TablesStep
import RerandomisableKeys.GaussianSigner
/-! The forward and backward tables of a line meet the bounds of Theorem 1. -/
namespace EitherOrderSigning.ManyMessageSet.Tables
open Real Finset
open scoped ENNReal
theorem sm0 {c : ℝ} (h : 0 < c) : Summable fun n : ℤ => exp (-c * n ^ 2) := by simpa using sm h 0
theorem theta_le {c q : ℝ} (h : 0 < c) (hq : exp (-c) ≤ q) (q1 : q < 1) : ∑' n : ℤ, exp (-c * n ^ 2) ≤ 1 + 2 * (q / (1 - q ^ 3)) := by
  have q0 := (exp_pos _).le.trans hq
  have g := (hasSum_geometric_of_lt_one (pow_nonneg q0 3) (pow_lt_one₀ q0 q1 three_ne_zero)).mul_left q
  have s1 : Summable fun n : ℕ => exp (-c * (n : ℤ) ^ 2) := (sm0 h).comp_injective Nat.cast_injective
  have s2 : Summable fun n : ℕ => exp (-c * ((n + 1 : ℕ) : ℤ) ^ 2) := (summable_nat_add_iff 1).2 s1
  have b : ∑' n : ℕ, exp (-c * ((n + 1 : ℕ) : ℤ) ^ 2) ≤ q / (1 - q ^ 3) := (s2.tsum_le_tsum (fun n => by
    rw [← pow_mul, ← pow_succ']
    refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hq _)
    rw [← exp_nat_mul, exp_le_exp]; push_cast
    have : (n : ℝ) ≤ n ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    nlinarith) g.summable).trans_eq g.tsum_eq
  have e : ∀ n : ℕ, exp (-c * (-(n + 1) : ℤ) ^ 2) = exp (-c * ((n + 1 : ℕ) : ℤ) ^ 2) := fun n => by push_cast; ring_nf
  rw [tsum_of_nat_of_neg_add_one (f := fun n : ℤ => exp (-c * n ^ 2)) s1 (s2.congr fun n => (e n).symm), s1.tsum_eq_zero_add, tsum_congr e]
  simp only [Nat.cast_zero, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, exp_zero]
  linarith
/-- Poisson, both ways: a line weighs E up to the dual terms -/
theorem poisson_abs {a : ℝ} (h : 0 < a) (s : ℝ) :
    |∑' u : ℤ, exp (-a * (u + s) ^ 2) - √(π / a)| ≤ √(π / a) * (∑' n : ℤ, exp (-(π ^ 2 / a) * n ^ 2) - 1) := by
  have p := pi_pos
  have k := Complex.tsum_exp_neg_quadratic (a := (a / π : ℝ)) (by rw [Complex.ofReal_re]; positivity) (-a * s / π : ℝ)
  set f : ℤ → ℂ := fun n => Complex.exp (-π / (a / π : ℝ) * (n + Complex.I * (-a * s / π : ℝ)) ^ 2) with hf
  have e : ∀ n : ℤ, ‖f n‖ = exp (a * s ^ 2) * exp (-(π ^ 2 / a) * n ^ 2) := fun n => by
    rw [hf, Complex.norm_exp, ← exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_div, Complex.re_ofReal_mul]
    simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im]
    congr 1; field_simp; ring
  have π0 : (π : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have a0 : (a : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have f0 : f 0 = (exp (a * s ^ 2) : ℝ) := by
    rw [hf, Complex.ofReal_exp]; beta_reduce; congr 1; push_cast; rw [zero_add, mul_pow, Complex.I_sq]; field_simp
  have l : ∀ n : ℤ, Complex.exp (-π * (a / π : ℝ) * n ^ 2 + 2 * π * (-a * s / π : ℝ) * n) = (exp (a * s ^ 2) * exp (-a * (n + s) ^ 2) : ℝ) := fun n => by
    rw [← exp_add, Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring
  have s0 := sm0 (c := π ^ 2 / a) (by positivity)
  have sn : Summable fun n => ‖f n‖ := (s0.mul_left _).congr fun n => (e n).symm
  simp only [l] at k
  rw [← Complex.ofReal_tsum, tsum_mul_left, sn.of_norm.tsum_eq_add_tsum_ite 0, f0, show (1 / 2 : ℂ) = (1 / 2 : ℝ) by simp,
    ← Complex.ofReal_cpow (by positivity), ← sqrt_eq_rpow, ← Complex.ofReal_one, ← Complex.ofReal_div, ← sqrt_one, ← sqrt_div zero_le_one, one_div_div,
    mul_add, ← Complex.ofReal_mul, ← sub_eq_iff_eq_add', ← Complex.ofReal_sub] at k
  have k := congrArg norm k
  rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_of_nonneg (sqrt_nonneg _), mul_comm √_ (exp _), ← mul_sub, norm_mul,
    norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs] at k
  refine le_of_mul_le_mul_left (k.le.trans ?_) (exp_pos (a * s ^ 2))
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  have t := (hasSum_ite_sub_hasSum (s0.mul_left (exp (a * s ^ 2))).hasSum 0)
  refine (tsum_of_norm_bounded t fun n => by split_ifs <;> simp [e]).trans_eq ?_
  rw [tsum_mul_left]; simp [mul_sub]
theorem exp_neg_bound {x b : ℝ} (h : 0 ≤ x) (n : ℕ) (b0 : 0 < b) (k : 1 ≤ b * ∑ i ∈ range n, x ^ i / i.factorial) : exp (-x) ≤ b := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact k.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg h n) b0.le)
theorem alpha {W} (h : Win W) : 0.3594 ≤ W * log 2 / 2 ^ 26 ∧ W * log 2 / 2 ^ 26 ≤ 0.3942981 := by
  have := ln2; have := h.1; have := h.2
  rw [le_div_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]; constructor <;> nlinarith
/-- 1 + eps_0 -/
theorem eps0 {α : ℝ} (h : 0 < α) (l : α ≤ 0.3942981) : ∑' n : ℤ, exp (-π ^ 2 * n ^ 2 / (4 * α)) ≤ 1.00383131 := by
  have p := pi_gt_d6
  have x : exp (-(π ^ 2 / (4 * α))) ≤ 0.00191565 := (exp_le_exp.2 (neg_le_neg ((le_div_iff₀ (by linarith)).2 (by nlinarith)))).trans
    (exp_neg_bound (x := 6.2577) (by norm_num) 30 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial]))
  refine (le_of_eq_of_le (tsum_congr fun n => by congr 1; ring) (theta_le (by positivity) x (by norm_num))).trans (by norm_num)
theorem exp25 : exp (-25) ≤ 1.4e-11 := exp_neg_bound (by norm_num) 60 (by norm_num) (by norm_num [sum_range_succ, Nat.factorial])
theorem G_sum {W p : ℝ} (h : Win W) : Summable (G W p) ∧ |∑' u, G W p u - 2 ^ 32| ≤ 1 := by
  have a := alpha h; have a0 : 0 < W * log 2 / 2 ^ 26 := by linarith
  have p1 := pi_gt_d2
  have k := poisson_abs a0 (p / W)
  have t := theta_le (c := π ^ 2 / (W * log 2 / 2 ^ 26)) (by positivity)
    ((exp_le_exp.2 (neg_le_neg ((le_div_iff₀ a0).2 (by nlinarith)))).trans exp25) (by norm_num)
  have e : invE W * √(π / (W * log 2 / 2 ^ 26)) = 2 ^ 32 := by
    rw [invE, mul_assoc, ← sqrt_mul (by positivity), div_mul_div_comm, mul_comm _ π, div_self (by positivity), sqrt_one, mul_one]
  have i := invE_range h
  refine ⟨(sm a0 _).mul_left _, ?_⟩
  unfold G
  rw [tsum_mul_left, ← e, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
  refine (mul_le_mul_of_nonneg_left k (by linarith)).trans ?_
  rw [← mul_assoc, e]; norm_num at t ⊢; linarith
theorem G_nonneg {W p u} : 0 ≤ G W p u := by unfold G invE; positivity
theorem G_window {W p : ℝ} (h : Win W) (hp : |p| ≤ 0.50001 * W) : 2 ^ 32 - 3 ≤ ∑ u ∈ Icc (-8) 8, G W p u ∧ ∑ u ∈ Icc (-8) 8, G W p u ≤ 2 ^ 32 + 1 ∧
    1315000000 ≤ G W p 0 := by
  obtain ⟨s, b⟩ := G_sum (p := p) h
  have b := abs_le.1 b; have a := alpha h; have i := invE_range h; have w := h.1
  have r : |p / W| ≤ 0.50001 := by rw [abs_div, abs_of_pos (show 0 < W by linarith), div_le_iff₀ (by linarith)]; exact hp
  have r := abs_le.1 r
  refine ⟨?_, (s.sum_le_tsum _ fun _ _ => G_nonneg).trans (by linarith), ?_⟩
  · have s0 := (sm0 (c := 0.01) (by norm_num)).mul_left (invE W * exp (-25))
    have t := theta_le (c := 0.01) (q := 0.9901) (by norm_num) (exp_neg_bound (by norm_num) 2 (by norm_num) (by norm_num [sum_range_succ])) (by norm_num)
    have : ∑' u, G W p u ≤ ∑ u ∈ Icc (-8) 8, G W p u + ∑' n : ℤ, invE W * exp (-25) * exp (-0.01 * n ^ 2) := by
      rw [← (tsum_eq_sum (s := Icc (-8) 8) (f := fun u => if u ∈ Icc (-8) 8 then G W p u else 0) (L := .unconditional ℤ) fun u m => if_neg m).trans
        (sum_congr rfl fun u m => if_pos m), ← Summable.tsum_add (summable_of_ne_finset_zero (s := Icc (-8) 8) fun u m => if_neg m) s0]
      refine s.tsum_le_tsum (fun u => ?_) ((summable_of_ne_finset_zero (s := Icc (-8) 8) fun u m => if_neg m).add s0)
      split_ifs with m
      · exact le_add_of_nonneg_right (by unfold invE; positivity)
      · rw [zero_add, G, mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith)
        have : 0.3594 * (u + p / W) ^ 2 ≤ W * log 2 / 2 ^ 26 * (u + p / W) ^ 2 := mul_le_mul_of_nonneg_right a.1 (sq_nonneg _)
        rcases (show 9 ≤ u ∨ u ≤ -9 by rw [mem_Icc] at m; omega) with m | m
        · have : (9 : ℝ) ≤ u := by exact_mod_cast m
          nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ u - 0.50001 by linarith) (show u - 0.50001 ≤ u + p / W by linarith) 2]
        · have : (u : ℝ) ≤ -9 := by exact_mod_cast m
          nlinarith [pow_le_pow_left₀ (show (0 : ℝ) ≤ -u - 0.50001 by linarith) (show -u - 0.50001 ≤ -(u + p / W) by linarith) 2]
    rw [tsum_mul_left] at this
    have e := exp25; have e0 := exp_pos (-25)
    have : invE W * exp (-25) * ∑' n : ℤ, exp (-0.01 * n ^ 2) ≤ 1521600000 * 1.4e-11 * 70 :=
      mul_le_mul (mul_le_mul i.2 e e0.le (by norm_num)) (t.trans (by norm_num)) (tsum_nonneg fun _ => (exp_pos _).le) (by norm_num)
    linarith
  · have : 1 - 0.0986 + 0.0986 ^ 2 / 2 - 0.0986 ^ 3 / 6 ≤ exp (-0.0986 : ℝ) := by
      have := abs_le.1 (exp_bound (x := -0.0986) (by norm_num [abs_le]) (n := 5) (by norm_num))
      norm_num [sum_range_succ, Nat.factorial, abs_of_neg] at this ⊢; linarith [this.1]
    have k : exp (-0.0986 : ℝ) ≤ exp (-(W * log 2 / 2 ^ 26) * ((0 : ℤ) + p / W) ^ 2) := exp_le_exp.2 (by
      have : (p / W) ^ 2 ≤ 0.50001 ^ 2 := sq_le_sq' r.1 r.2
      simp only [Int.cast_zero, zero_add]; nlinarith [sq_nonneg (p / W)])
    unfold G; nlinarith [mul_le_mul i.1 (this.trans k) (by norm_num) (by linarith)]
/-- 1 + eta_K -/
def ηa : ℚ := 1 + 305 / 10 ^ 8
theorem bwd_le {W p : ℝ} (h : Win W) (hp : |p| ≤ 0.50001 * W) (u : ℤ) : 0 ≤ bwd ⌊W⌋ ⌊p⌋ u ∧ bwd ⌊W⌋ ⌊p⌋ u ≤ ηa * G W p u := by
  have t := tm_near h hp
  have s : ∀ v, 0 ≤ side ⌊W⌋ ⌊p⌋ v ∧ side ⌊W⌋ ⌊p⌋ v ≤ (if v = 0 then 0 else G W p v) ∧
      (v ∈ Icc (-8) 8 → G W p v - (if v = 0 then G W p 0 else 248) ≤ side ⌊W⌋ ⌊p⌋ v) := fun v => by
    have := t v; have g := G_nonneg (W := W) (p := p) (u := v)
    unfold side; split_ifs with a b b
    · exact (a.1 b).elim
    · push_cast; exact ⟨le_max_right .., max_le (by linarith) g, fun _ => le_max_of_le_left (by linarith)⟩
    · simp [b]
    · exact ⟨le_rfl, by simpa using g, fun m => (a ⟨b, abs_le.2 (mem_Icc.1 m)⟩).elim⟩
  have w := G_window h hp
  have e : (1 : ℝ) ≤ ηa := by norm_num [ηa]
  unfold bwd; split_ifs with z
  · have a := sum_le_sum fun v (_ : v ∈ Icc (-8 : ℤ) 8) => (s v).2.1
    have b := sum_le_sum fun v (m : v ∈ Icc (-8 : ℤ) 8) => (s v).2.2 m
    have c : ∑ v ∈ Icc (-8 : ℤ) 8, (if v = 0 then 0 else G W p v) = ∑ v ∈ Icc (-8 : ℤ) 8, G W p v - G W p 0 := by
      rw [eq_sub_iff_add_eq, ← if_pos (c := (0 : ℤ) ∈ Icc (-8) 8) (by decide) (t := G W p 0) (e := 0), ← sum_ite_eq', ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by split_ifs <;> simp
    have d : ∑ v ∈ Icc (-8 : ℤ) 8, (if v = 0 then G W p 0 else 248) = G W p 0 + 16 * 248 := by
      rw [show Icc (-8 : ℤ) 8 = insert 0 ((Icc (-8) 8).erase 0) by decide, sum_insert (notMem_erase _ _), if_pos rfl,
        sum_congr rfl fun v m => if_neg (ne_of_mem_erase m), sum_const, show #((Icc (-8 : ℤ) 8).erase 0) = 16 by decide]; norm_num
    rw [sum_sub_distrib, d] at b; rw [c] at a
    rw [← Int.cast_nonneg_iff (R := ℝ), z]; push_cast; norm_num [ηa] at *
    constructor <;> linarith [w.1, w.2.1, w.2.2]
  · exact ⟨(s u).1, ((s u).2.1.trans_eq (if_neg z)).trans (le_mul_of_one_le_left G_nonneg e)⟩
theorem bwd_sum (V a : ℤ) : ∑ u ∈ Icc (-8) 8, bwd V a u = 2 ^ 32 ∧ ∀ u ∉ Icc (-8) 8, bwd V a u = 0 := by
  refine ⟨?_, fun u m => by rw [bwd, if_neg (by rintro rfl; exact m (by decide)), side, if_neg fun z => m (mem_Icc.2 (abs_le.1 z.2))]⟩
  have : ∀ u, bwd V a u = (if u = 0 then 2 ^ 32 - ∑ v ∈ Icc (-8) 8, side V a v else 0) + side V a u := fun u => by
    unfold bwd; split_ifs with z <;> simp [side, z]
  simp [this, sum_add_distrib]
theorem fwd_near {W p : ℝ} (h : Win W) (hp : |p| ≤ 0.50001 * W) (u : ℤ) :
    0 < fwd ⌊W⌋ ⌊p⌋ u ∧ 4278571057 / 2 ^ 31 * G W p u ≤ fwd ⌊W⌋ ⌊p⌋ u ∧ fwd ⌊W⌋ ⌊p⌋ u ≤ 4278571057 / 2 ^ 31 * G W p u + 456 := by
  obtain ⟨a, b, c⟩ := tm_near h hp u
  have d := div_bounds (4278571057 * tm ⌊W⌋ ⌊p⌋ u) (b := 2 ^ 31) (by norm_num)
  refine ⟨by unfold fwd; omega, ?_⟩
  rw [fwd, Int.cast_add]; generalize (4278571057 * tm ⌊W⌋ ⌊p⌋ u / 2 ^ 31 : ℤ) = y at *
  push_cast at d ⊢; constructor <;> linarith [d.1, d.2]
end EitherOrderSigning.ManyMessageSet.Tables
#print axioms EitherOrderSigning.ManyMessageSet.Tables.bwd_le
#print axioms EitherOrderSigning.ManyMessageSet.Tables.fwd_near
