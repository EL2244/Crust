import MoulinCores.Proof.Moment.Near

/-! # The slope of the ripple beyond the last value of the table, by Jensen's inequality -/
noncomputable section
namespace MoulinCores.Moment
open Common Common.Gauss Finset Real

/-- The mean of `28 - x` under the weights at `t`. -/
def behind (t : ℝ) : ℝ := (∑ x ∈ Icc (-28 : ℤ) 28, wt x * bell (x - t) * (28 - x)) / ripple t
theorem behind_nonneg (t : ℝ) : 0 ≤ behind t := div_nonneg (sum_nonneg fun x hx => by
  have : (x : ℝ) ≤ 28 := by exact_mod_cast (mem_Icc.1 hx).2
  exact mul_nonneg (mul_nonneg (wt_nonneg x) (bell_pos _).le) (by linarith)) (ripple_pos t).le

theorem jensen (t τ : ℝ) : exp (107 / 153 * (τ * (28 - t - behind t - τ / 2))) * ripple t ≤ ripple (t + τ) := by
  set y := 107 / 153 * (τ * (28 - t - behind t - τ / 2)) with hy
  have R := ripple_pos t
  have e : exp y * ripple t = ∑ x ∈ Icc (-28 : ℤ) 28, wt x * bell (x - t) * (exp y * (107 / 153 * (τ * (x - t - τ / 2)) - y + 1)) := by
    have : ∀ x : ℤ, wt x * bell (x - t) * (exp y * (107 / 153 * (τ * (x - t - τ / 2)) - y + 1)) =
        exp y * (107 / 153 * τ * behind t + 1) * (wt x * bell (x - t)) - exp y * (107 / 153 * τ) * (wt x * bell (x - t) * (28 - x)) :=
      fun x => by rw [hy]; ring
    simp only [this, sum_sub_distrib, ← mul_sum]
    have h : ∑ x ∈ Icc (-28 : ℤ) 28, wt x * bell (x - t) * (28 - x) = behind t * ripple t := by rw [behind, div_mul_cancel₀ _ R.ne']
    rw [h, ← ripple]; ring
  rw [e]
  refine sum_le_sum fun x _ => ?_
  have b : bell (x - (t + τ)) = bell (x - t) * (exp y * exp (107 / 153 * (τ * (x - t - τ / 2)) - y)) := by
    rw [bell, bell, ← exp_add, ← exp_add]; congr 1; ring
  rw [b, mul_assoc]
  have := wt_nonneg x; have := bell_pos (x - t)
  gcongr; exact add_one_le_exp _

/-- The weight of `x` over that of 28, at the centre `t`. -/
def rel (x t : ℝ) : ℝ := exp (-(107 / 306 * ((28 - x) * (2 * t - x - 28))))
theorem bell_rel (x t : ℝ) : bell (x - t) = bell (t - 28) * rel x t := by rw [bell, bell, rel, ← exp_add]; congr 1; ring
theorem rel_anti {x : ℤ} (hx : x ∈ Icc (-28 : ℤ) 28) {t t' : ℝ} (h : t ≤ t') : rel x t' ≤ rel x t := by
  have : (x : ℝ) ≤ 28 := by exact_mod_cast (mem_Icc.1 hx).2
  exact exp_le_exp.2 (by nlinarith)
def relSum (t : ℝ) : ℝ := ∑ x ∈ Icc (-28 : ℤ) 28, wt x * rel x t
def relMean (t : ℝ) : ℝ := ∑ x ∈ Icc (-28 : ℤ) 28, wt x * rel x t * (28 - x)
theorem ripple_rel (t : ℝ) : ripple t = bell (t - 28) * relSum t := by
  rw [ripple, relSum, mul_sum]; exact sum_congr rfl fun x _ => by rw [bell_rel]; ring
theorem relSum_anti {t t' : ℝ} (h : t ≤ t') : relSum t' ≤ relSum t :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (rel_anti hx h) (wt_nonneg x)
theorem relMean_anti {t t' : ℝ} (h : t ≤ t') : relMean t' ≤ relMean t := sum_le_sum fun x hx => by
  have : (x : ℝ) ≤ 28 := by exact_mod_cast (mem_Icc.1 hx).2
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rel_anti hx h) (wt_nonneg x)) (by linarith)
theorem last_le_relSum (t : ℝ) : wt 28 ≤ relSum t := by
  have := single_le_sum (f := fun x : ℤ => wt x * rel x t) (s := Icc (-28 : ℤ) 28)
    (fun x _ => mul_nonneg (wt_nonneg x) (exp_pos _).le) (a := 28) (by simp)
  simpa [rel, relSum] using this
theorem behind_le {t E : ℝ} (h : relMean t ≤ E * relSum t) : behind t ≤ E := by
  rw [behind, div_le_iff₀ (ripple_pos t), ripple_rel]
  have : ∑ x ∈ Icc (-28 : ℤ) 28, wt x * bell (x - t) * (28 - x) = bell (t - 28) * relMean t := by
    rw [relMean, mul_sum]; exact sum_congr rfl fun x _ => by rw [bell_rel]; ring
  rw [this]; nlinarith [bell_pos (t - 28)]

/-- The slopes on both sides, at a point from 28 on. -/
theorem edge_slopes {m E M : ℝ} (h : 28 ≤ m) (hE : ∀ t, m - 1 / 100 ≤ t → t ≤ m → behind t ≤ E)
    (hM : 107 / 153 * (m - 28 + E + 1 / 200) ≤ M) : Slopes m M (1 / 280) ∧ Slopes (-m) (1 / 280) M := by
  have up {a b x y : ℝ} (hb : 0 < b) (j : exp x * a ≤ b) (hxy : -x ≤ y) : a ≤ exp y * b := by
    have : a ≤ exp (-x) * b := by rw [exp_neg, ← div_eq_inv_mul, le_div_iff₀ (exp_pos _)]; linarith
    exact this.trans (by gcongr)
  have R := ripple_pos m
  constructor
  · intro n hn hn1
    constructor
    · refine le_trans ?_ (jensen m (-n)); gcongr
      nlinarith [behind_nonneg m, mul_nonneg hn.le (behind_nonneg m)]
    · have j := jensen (m - n) n
      rw [sub_add_cancel] at j
      refine up R j ?_
      have := hE (m - n) (by linarith) (by linarith)
      nlinarith
  · intro n hn hn1
    rw [ripple_neg, show -m - n = -(m + n) by ring, ripple_neg]
    constructor
    · refine le_trans ?_ (jensen m n); gcongr
      have := hE m (by linarith) le_rfl
      nlinarith
    · have j := jensen (m + n) (-n)
      rw [add_neg_cancel_right] at j
      refine up R j ?_
      nlinarith [behind_nonneg (m + n), mul_nonneg hn.le (behind_nonneg (m + n))]

end MoulinCores.Moment
