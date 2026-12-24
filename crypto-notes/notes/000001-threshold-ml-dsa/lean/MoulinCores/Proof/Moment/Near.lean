import MoulinCores.Proof.Moment.Defs
import Graupel.Adaptive.Proof.Slope

/-! # The slope of the ripple near the centre: a theta function less the deficit of the table -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real

theorem bell_pos (u : ℝ) : 0 < bell u := exp_pos _
theorem bell_neg (u : ℝ) : bell (-u) = bell u := by simp [bell]
theorem bell_anti {u w : ℝ} (h : u ^ 2 ≤ w ^ 2) : bell w ≤ bell u := exp_le_exp.2 (by linarith)
theorem bell_eq (u : ℝ) : bell u = rho √(153 / 107) u := by
  rw [bell, rho, sq_sqrt (by norm_num)]; congr 1; ring
theorem wt_nonneg (x : ℤ) : 0 ≤ wt x := mul_nonneg (mass_nonneg x) (exp_pos _).le
theorem wt_neg (x : ℤ) : wt (-x) = wt x := by simp [wt, mass_neg]
theorem wt_of_lt {x : ℤ} (h : 28 < |x|) : wt x = 0 := by simp [wt, mass_of_lt h]
theorem wt_pos {x : ℤ} (h : |x| ≤ 28) : 0 < wt x := mul_pos (mass_pos h) (exp_pos _)
theorem ripple_pos (t : ℝ) : 0 < ripple t :=
  sum_pos (fun x hx => mul_pos (wt_pos (abs_le.2 (mem_Icc.1 hx))) (bell_pos _)) ⟨0, by simp⟩
theorem ripple_neg (t : ℝ) : ripple (-t) = ripple t := by
  refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_ <;> simp only [mem_Icc, neg_neg, implies_true]
  · intro x hx; omega
  · intro x hx; omega
  · intro x _; rw [wt_neg, ← bell_neg]; push_cast; ring_nf

/-- One term, to the right. -/
theorem bell_rise {x l u a b : ℝ} (hl : l ≤ a) (hab : a ≤ b) (hu : b ≤ u) :
    bell (x - b) - bell (x - a) ≤ (b - a) * (107 / 153 * (max (x - l) 0 * bell (max (x - u) 0))) := by
  have e : bell (x - a) = bell (x - b) * exp (-(107 / 306 * ((b - a) * (2 * x - a - b)))) := by
    rw [bell, bell, ← exp_add]; congr 1; ring
  have h1 := add_one_le_exp (-(107 / 306 * ((b - a) * (2 * x - a - b))))
  have h2 : bell (x - b) ≤ bell (max (x - u) 0) := bell_anti (by
    rcases le_total (x - u) 0 with h | h
    · rw [max_eq_right h]; nlinarith [sq_nonneg (x - b)]
    · rw [max_eq_left h]; nlinarith)
  have h3 : 2 * x - a - b ≤ 2 * max (x - l) 0 := by linarith [le_max_left (x - l) 0]
  have h4 := bell_pos (x - b)
  have h5 : 0 ≤ max (x - l) 0 := le_max_right _ _
  calc _ ≤ bell (x - b) * (107 / 306 * ((b - a) * (2 * x - a - b))) := by rw [e]; nlinarith
    _ ≤ bell (x - b) * (107 / 306 * ((b - a) * (2 * max (x - l) 0))) := by gcongr
    _ ≤ bell (max (x - u) 0) * (107 / 306 * ((b - a) * (2 * max (x - l) 0))) := by gcongr
    _ = _ := by ring
/-- One term, to the left. -/
theorem bell_fall {x l u a b : ℝ} (hl : l ≤ a) (hab : a ≤ b) (hu : b ≤ u) :
    bell (x - a) - bell (x - b) ≤ (b - a) * (107 / 153 * (max (u - x) 0 * bell (max (l - x) 0))) := by
  have := bell_rise (x := -x) (l := -u) (u := -l) (a := -b) (b := -a) (by linarith) (by linarith) (by linarith)
  rw [← bell_neg (x - a), ← bell_neg (x - b)]
  convert this using 2 <;> ring_nf

theorem far_term {y z w : ℝ} (hy : 61 ≤ y) (hz : z ≤ y + 30) (hz0 : 0 ≤ z) (hw : y - 30 ≤ w) :
    107 / 153 * (z * bell w) ≤ exp (-80) * rho 4 y := by
  have h1 : z ≤ exp (y ^ 2 / 30) := by nlinarith [add_one_le_exp (y ^ 2 / 30)]
  have h2 : bell w ≤ bell (y / 2) := bell_anti (by nlinarith)
  calc _ ≤ 1 * (exp (y ^ 2 / 30) * bell (y / 2)) := by
        have := bell_pos w
        gcongr; norm_num
    _ ≤ _ := by
        rw [one_mul, bell, rho, ← exp_add, ← exp_add]; exact exp_le_exp.2 (by nlinarith)

theorem slope_sum : √(153 / 107) * √(2 * π) * (2 * π * ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * √(153 / 107) ^ 2 * n ^ 2)) ≤
    2.09 / 10 ^ 11 := by
  have one : (1 : ℝ) ≤ √(153 / 107) := le_sqrt_of_sq_le (by norm_num)
  set r : ℝ := 5.53 / 10 ^ 13 with hr
  have hc : exp (-(28.2252 : ℝ)) ≤ r := by
    have h1 : (2.7182818283 : ℝ) ^ 28 ≤ exp 28 := by
      rw [show (28 : ℝ) = (28 : ℕ) * 1 by norm_num, exp_nat_mul]; gcongr; exact exp_one_gt_d9.le
    have h2 := sum_le_exp_of_nonneg (x := 0.2252) (by norm_num) 5
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h2
    have h3 : 1 / r ≤ exp 28.2252 := by
      rw [show (28.2252 : ℝ) = 28 + 0.2252 by norm_num, exp_add]
      refine le_trans ?_ (mul_le_mul h1 h2 (by norm_num) (exp_pos _).le)
      norm_num [hr]
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num [hr]), ← one_div]; exact h3
  have g := hasSum_coe_mul_geometric_of_norm_lt_one (r := r) (by rw [norm_eq_abs, abs_of_pos (by norm_num [hr])]; norm_num [hr])
  have g2 : HasSum (fun n : ℤ => |(n : ℝ)| * r ^ n.natAbs) (r / (1 - r) ^ 2 + r / (1 - r) ^ 2 - |((0 : ℤ) : ℝ)| * r ^ (0 : ℤ).natAbs) :=
    HasSum.of_nat_of_neg (f := fun n : ℤ => |(n : ℝ)| * r ^ n.natAbs) (by simpa using g) (by simpa using g)
  have le : ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * √(153 / 107) ^ 2 * n ^ 2) ≤ 1.107 / 10 ^ 12 := by
    refine ((Graupel.Adaptive.summable_slope one).tsum_le_tsum (fun n => ?_) g2.summable).trans (g2.tsum_eq.le.trans (by norm_num [hr]))
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le hc _)) (abs_nonneg _)
    rw [← exp_nat_mul, sq_sqrt (by norm_num)]
    refine exp_le_exp.2 ?_
    have h1 : ((n.natAbs : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (n.natAbs : ℤ) ≤ n ^ 2 := by rw [← Int.natAbs_sq]; exact_mod_cast Nat.le_self_pow two_ne_zero _
      rw [← Int.cast_natCast, ← Int.cast_pow]; exact Int.cast_le.2 this
    have h2 : (28.2252 : ℝ) ≤ 2 * π ^ 2 * (153 / 107) := by nlinarith [pi_sq_gt]
    nlinarith [mul_le_mul h2 h1 (Nat.cast_nonneg _) (by positivity)]
  have p : √(153 / 107) * √(2 * π) ≤ 2.9975 := by
    rw [← sqrt_mul (by norm_num)]; exact sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d6]⟩
  have n0 : 0 ≤ ∑' n : ℤ, |(n : ℝ)| * exp (-2 * π ^ 2 * √(153 / 107) ^ 2 * n ^ 2) := tsum_nonneg fun n => by positivity
  have q : (2.9975 : ℝ) * (2 * 3.141593 * (1.107 / 10 ^ 12)) ≤ 2.09 / 10 ^ 11 := by norm_num
  refine le_trans ?_ q
  gcongr; exact pi_lt_d6.le

theorem top_le : wt 0 ≤ 0.133 := by
  simp only [wt, mass, Table.mag, Table.magList]; norm_num

theorem theta_four : theta 4 0 ≤ 21 := by
  have h := (theta_mem (a := 4) (s := 4) (by norm_num) le_rfl 0).2
  have d := delta_lt_one (a := 4) (by norm_num)
  have p : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d6]⟩
  nlinarith [delta_nonneg 4, sqrt_nonneg (2 * π)]

theorem exp_eighty : exp (-80) ≤ 1 / 10 ^ 20 := by
  have h1 : (2.7 : ℝ) ^ 80 ≤ exp 80 := by
    rw [show (80 : ℝ) = (80 : ℕ) * 1 by norm_num, exp_nat_mul]; gcongr; linarith [exp_one_gt_d9]
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; exact le_trans (by norm_num) h1

/-- A difference of the ripple, from a bound `g` on each term of the deficit. -/
theorem ripple_sub (top : ∀ x, wt x ≤ wt 0) {a b d : ℝ} (hd : |a - b| = d) (g : ℤ → ℝ) (g0 : ∀ x, 0 ≤ g x)
    (hg : ∀ x : ℤ, bell (x - b) - bell (x - a) ≤ d * g x) (far : ∀ x : ℤ, 60 < |x| → g x ≤ exp (-80) * rho 4 x) :
    ripple a - ripple b ≤ d * (2.8 / 10 ^ 12 + ∑ x ∈ Icc (-60 : ℤ) 60, (wt 0 - wt x) * g x) := by
  have one : (1 : ℝ) ≤ √(153 / 107) := le_sqrt_of_sq_le (by norm_num)
  have d0 : 0 ≤ d := hd ▸ abs_nonneg _
  have sb (t : ℝ) : HasSum (fun x : ℤ => bell (x - t)) (theta √(153 / 107) t) := by
    simp only [bell_eq]; exact (summable_rho (by linarith) t).hasSum
  have sw (t : ℝ) : HasSum (fun x : ℤ => wt x * bell (x - t)) (ripple t) :=
    hasSum_sum_of_ne_finset_zero fun x hx => by rw [wt_of_lt (by rw [mem_Icc, ← abs_le] at hx; omega), zero_mul]
  have s1 : HasSum (fun x : ℤ => (wt 0 - wt x) * (bell (x - b) - bell (x - a)))
      (ripple a - ripple b - wt 0 * (theta √(153 / 107) a - theta √(153 / 107) b)) := by
    have := (((sb b).sub (sb a)).mul_left (wt 0)).sub ((sw b).sub (sw a))
    rw [show ripple a - ripple b - wt 0 * (theta √(153 / 107) a - theta √(153 / 107) b) =
      wt 0 * (theta √(153 / 107) b - theta √(153 / 107) a) - (ripple b - ripple a) by ring]
    exact this.congr_fun fun x => by ring
  have s2 : HasSum (fun x : ℤ => if x ∈ Icc (-60 : ℤ) 60 then (wt 0 - wt x) * g x else 0) (∑ x ∈ Icc (-60 : ℤ) 60, (wt 0 - wt x) * g x) := by
    rw [show ∑ x ∈ Icc (-60 : ℤ) 60, (wt 0 - wt x) * g x = ∑ x ∈ Icc (-60 : ℤ) 60, if x ∈ Icc (-60 : ℤ) 60 then (wt 0 - wt x) * g x else 0 from
      sum_congr rfl fun x hx => (if_pos hx).symm]
    exact hasSum_sum_of_ne_finset_zero fun x hx => if_neg hx
  have s3 : HasSum (fun x : ℤ => exp (-80) * rho 4 x) (exp (-80) * theta 4 0) := by
    simpa [theta] using ((summable_rho (s := 4) (by norm_num) 0).hasSum).mul_left (exp (-80))
  have le := hasSum_le (fun x => ?_) s1 ((s2.add s3).mul_left d)
  · have t := (abs_le.1 (Graupel.Adaptive.theta_sub_le one le_rfl a b)).2
    rw [hd] at t
    have t2 : theta √(153 / 107) a - theta √(153 / 107) b ≤ 2.09 / 10 ^ 11 * d := t.trans (by gcongr; exact slope_sum)
    have t3 : wt 0 * (theta √(153 / 107) a - theta √(153 / 107) b) ≤ 0.133 * (2.09 / 10 ^ 11 * d) :=
      (mul_le_mul_of_nonneg_left t2 (wt_nonneg 0)).trans (by gcongr; exact top_le)
    have t4 : exp (-80) * theta 4 0 ≤ 1 / 10 ^ 20 * 21 := by
      gcongr; exacts [(theta_pos (by norm_num) 0).le, exp_eighty, theta_four]
    nlinarith [mul_le_mul_of_nonneg_left t4 d0]
  · have w0 : 0 ≤ wt 0 - wt x := sub_nonneg.2 (top x)
    have r0 : 0 ≤ exp (-80) * rho 4 x := mul_nonneg (exp_pos _).le (rho_pos _ _).le
    refine (mul_le_mul_of_nonneg_left (hg x) w0).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ d0
    split_ifs with hx
    · linarith
    · have := far x (by rw [mem_Icc, ← abs_le] at hx; omega)
      have w1 : wt 0 - wt x ≤ 1 := by linarith [top_le, wt_nonneg x]
      nlinarith [g0 x]

/-- The deficit's slope to the right and to the left, on the interval from `l` to `u`. -/
def rise (l u : ℝ) : ℝ := 2.8 / 10 ^ 12 + ∑ x ∈ Icc (-60 : ℤ) 60, (wt 0 - wt x) * (107 / 153 * (max (x - l) 0 * bell (max (x - u) 0)))
def fall (l u : ℝ) : ℝ := 2.8 / 10 ^ 12 + ∑ x ∈ Icc (-60 : ℤ) 60, (wt 0 - wt x) * (107 / 153 * (max (u - x) 0 * bell (max (l - x) 0)))

theorem near_step (top : ∀ x, wt x ≤ wt 0) {l u a b : ℝ} (h0 : -1 ≤ l) (hl : l ≤ a) (hab : a ≤ b) (hu : b ≤ u) (h1 : u ≤ 30) :
    ripple a - ripple b ≤ (b - a) * rise l u ∧ ripple b - ripple a ≤ (b - a) * fall l u := by
  have z (y : ℝ) : 0 ≤ exp (-80) * rho 4 y := mul_nonneg (exp_pos _).le (rho_pos _ _).le
  constructor
  · refine ripple_sub top (by rw [abs_sub_comm, abs_of_nonneg (by linarith)]) _
      (fun x => by have := bell_pos (max (x - u) 0); positivity) (fun x => bell_rise hl hab hu) fun x hx => ?_
    rcases lt_abs.1 hx with h | h
    · have h : (61 : ℝ) ≤ x := by exact_mod_cast h
      exact far_term h (max_le (by linarith) (by linarith)) (le_max_right _ _) (le_max_of_le_left (by linarith))
    · have h : (61 : ℝ) ≤ -x := by exact_mod_cast h
      rw [max_eq_right (by linarith : (x : ℝ) - l ≤ 0)]; simpa using z x
  · refine ripple_sub top (by rw [abs_of_nonneg (by linarith)]) _
      (fun x => by have := bell_pos (max (l - x) 0); positivity) (fun x => bell_fall hl hab hu) fun x hx => ?_
    rcases lt_abs.1 hx with h | h
    · have h : (61 : ℝ) ≤ x := by exact_mod_cast h
      rw [max_eq_right (by linarith : u - (x : ℝ) ≤ 0)]; simpa using z x
    · have h : (61 : ℝ) ≤ -x := by exact_mod_cast h
      rw [← rho_neg]
      exact far_term h (max_le (by linarith) (by linarith)) (le_max_right _ _) (le_max_of_le_left (by linarith))

theorem exp_le_one_sub {n d : ℝ} (hn : 0 < n) (hn1 : n ≤ 1 / 100) (d0 : 0 ≤ d) (d1 : d ≤ 1) : exp (-(n * (100 / 99 * d))) ≤ 1 - n * d := by
  have h := add_one_le_exp (n * (100 / 99 * d))
  have nd : n * d ≤ 1 / 100 := by nlinarith
  have nd0 : 0 ≤ n * d := by positivity
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by linarith)]
  refine le_trans ?_ h
  rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith

/-- The slopes on both sides of a cell near the centre. -/
theorem near_slopes (top : ∀ x, wt x ≤ wt 0) {lo hi m S p₁ n₁ p₂ n₂ : ℝ} (h0 : 0 ≤ lo) (hl : lo ≤ m) (hu : m ≤ hi) (h1 : hi ≤ 29)
    (hS : S ≤ ripple m) (a0 : 0 ≤ p₁ ∧ 0 ≤ n₁ ∧ 0 ≤ p₂ ∧ 0 ≤ n₂) (a1 : n₁ ≤ 1 ∧ p₂ ≤ 1)
    (r₁ : rise (lo - 1 / 100) hi ≤ p₁ * S) (f₁ : fall (lo - 1 / 100) hi ≤ n₁ * S)
    (r₂ : rise lo (hi + 1 / 100) ≤ p₂ * S) (f₂ : fall lo (hi + 1 / 100) ≤ n₂ * S) :
    Slopes m p₁ (100 / 99 * n₁) ∧ Slopes (-m) n₂ (100 / 99 * p₂) := by
  obtain ⟨b1, b2, b3, b4⟩ := a0
  have R := ripple_pos m
  have key {n up d R' : ℝ} (hn : 0 < n) (hn1 : n ≤ 1 / 100) (u0 : 0 ≤ up) (d0 : 0 ≤ d) (d1 : d ≤ 1) (x : R' - ripple m ≤ n * (up * S))
      (y : ripple m - R' ≤ n * (d * S)) : exp (-(n * (100 / 99 * d))) * ripple m ≤ R' ∧ R' ≤ exp (n * up) * ripple m := by
    have x' : n * (up * S) ≤ n * (up * ripple m) := by gcongr
    have y' : n * (d * S) ≤ n * (d * ripple m) := by gcongr
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right (exp_le_one_sub hn hn1 d0 d1) R.le]
    · nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp (n * up)) R.le]
  constructor
  · intro n hn hn1
    obtain ⟨x, y⟩ := near_step top (l := lo - 1 / 100) (u := hi) (a := m - n) (b := m) (by linarith) (by linarith) (by linarith) hu (by linarith)
    rw [sub_sub_cancel] at x y
    exact key hn hn1 b1 b2 a1.1 (x.trans (by gcongr)) (y.trans (by gcongr))
  · intro n hn hn1
    obtain ⟨x, y⟩ := near_step top (l := lo) (u := hi + 1 / 100) (a := m) (b := m + n) (by linarith) hl (by linarith) (by linarith) (by linarith)
    rw [add_sub_cancel_left] at x y
    rw [ripple_neg, show -m - n = -(m + n) by ring, ripple_neg]
    exact key hn hn1 b4 b3 a1.2 (y.trans (by gcongr)) (x.trans (by gcongr))

end MoulinCores.Moment
