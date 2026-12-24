import Common.Projection.Proof.Defs

/-! # Tail bounds on the periodised Gaussian. For a Q^2 >= 40 (which a = 2.5/b^2 and Q >= 4 b give) and |x| <= Q/2:
Theta(x) <= exp(-a x^2) + exp(-a (Q - |x|)^2) + 4 exp(-40). -/

open scoped BigOperators Real

namespace Common.Projection

lemma summable_theta_terms {a Q : ℝ} (ha : 0 < a) (hQ : 0 < Q) (x : ℝ) :
    Summable (fun k : ℤ => Real.exp (-a * (x + k * Q) ^ 2)) := by
  have hc : 0 < a * Q ^ 2 / 2 := by positivity
  have hq : Real.exp (-(a * Q ^ 2 / 2)) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(a * Q ^ 2 / 2) < 0 by linarith); simpa using this
  have hg : Summable (fun n : ℕ => Real.exp (a * x ^ 2) * Real.exp (-(a * Q ^ 2 / 2)) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  have key : ∀ k : ℤ, Real.exp (-a * (x + k * Q) ^ 2) ≤
      Real.exp (a * x ^ 2) * Real.exp (-(a * Q ^ 2 / 2)) ^ k.natAbs := by
    intro k
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    have h1 : ((k.natAbs : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : ((k.natAbs : ℕ) : ℝ) = |(k : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      rcases eq_or_ne k 0 with h | h
      · simp [h]
      · have : (1 : ℝ) ≤ |(k : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
        nlinarith [sq_abs (k : ℝ)]
    have h2 : (k : ℝ) ^ 2 * Q ^ 2 / 2 - x ^ 2 ≤ (x + k * Q) ^ 2 := by nlinarith [sq_nonneg (x + k * Q + x)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hc)]
  apply Summable.of_nat_of_neg
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hg
    have := key n; simpa using this
  · refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) (fun n => ?_) hg
    have := key (-n); simpa using this

lemma theta_neg (a Q x : ℝ) : theta a Q (-x) = theta a Q x := by
  unfold theta
  rw [← (Equiv.neg ℤ).tsum_eq]
  congr 1; funext k
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 2; ring

lemma theta_nonneg (a Q x : ℝ) : 0 ≤ theta a Q x := tsum_nonneg (fun _ => (Real.exp_pos _).le)

lemma theta_le_of_nonneg {a Q x : ℝ} (ha : 0 < a) (hQ : 0 < Q) (h40 : 40 ≤ a * Q ^ 2) (hx0 : 0 ≤ x)
    (hx : 2 * x ≤ Q) :
    theta a Q x ≤ Real.exp (-a * x ^ 2) + Real.exp (-a * (Q - x) ^ 2) + 4 * Real.exp (-40) := by
  set r := Real.exp (-40) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show (-40 : ℝ) < 0 by norm_num); simpa [hr] using this
  have hr2 : r ≤ 1 / 2 := by
    have : Real.exp (-40) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by norm_num)
    have h2 : Real.exp (-1) < 1 / 2 := by
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
    linarith
  set f : ℤ → ℝ := fun k => Real.exp (-a * (x + k * Q) ^ 2) with hf
  have hs := summable_theta_terms ha hQ x
  -- the positive side
  have hpos : ∀ n : ℕ, f ((n : ℤ) + 1) ≤ r ^ (n + 1) := by
    intro n
    simp only [hf, hr]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h1 : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h2 : ((n : ℝ) + 1) ^ 2 * Q ^ 2 ≤ (x + ((n : ℝ) + 1) * Q) ^ 2 := by
      have : 0 ≤ ((n : ℝ) + 1) * Q := by positivity
      nlinarith
    have h3 : 40 * ((n : ℝ) + 1) ≤ a * (x + ((n : ℝ) + 1) * Q) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 ha.le
      have h4 : 40 * ((n : ℝ) + 1) ≤ a * Q ^ 2 * ((n : ℝ) + 1) ^ 2 := by
        have := mul_le_mul h40 h1 (by positivity) (by positivity); linarith
      nlinarith
    nlinarith
  -- the negative side, from its second term on
  have hneg : ∀ n : ℕ, f (-(((n + 1 : ℕ) : ℤ) + 1)) ≤ r ^ (n + 1) := by
    intro n
    simp only [hf, hr]
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    have h1 : 2 * ((n : ℝ) + 1) ≤ ((n : ℝ) + 3 / 2) ^ 2 := by nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h2 : ((n : ℝ) + 3 / 2) * Q ≤ ((n : ℝ) + 1 + 1) * Q - x := by nlinarith
    have h2' : ((n : ℝ) + 3 / 2) ^ 2 * Q ^ 2 ≤ (x + -((n : ℝ) + 1 + 1) * Q) ^ 2 := by
      have h0 : 0 ≤ ((n : ℝ) + 3 / 2) * Q := by positivity
      have : (x + -((n : ℝ) + 1 + 1) * Q) ^ 2 = (((n : ℝ) + 1 + 1) * Q - x) ^ 2 := by ring
      rw [this]; nlinarith
    have h4 : 80 * ((n : ℝ) + 1) ≤ a * Q ^ 2 * ((n : ℝ) + 3 / 2) ^ 2 := by
      have := mul_le_mul h40 h1 (by positivity) (by positivity); linarith
    have := mul_le_mul_of_nonneg_left h2' ha.le
    nlinarith
  have hgeo : Summable (fun n : ℕ => r ^ (n + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective (add_left_injective 1)
  have hgeo_sum : ∑' n : ℕ, r ^ (n + 1) ≤ 2 * r := by
    rw [show (fun n : ℕ => r ^ (n + 1)) = (fun n : ℕ => r * r ^ n) from funext (fun n => by ring),
      tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    have : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    nlinarith
  have hs1 : Summable (fun n : ℕ => f ((n : ℤ) + 1)) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hpos hgeo
  have hs2 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    have := hs.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (by intro p q h; simpa using h)
    exact this
  rw [show theta a Q x = ∑' k : ℤ, f k from rfl, tsum_of_add_one_of_neg_add_one hs1 hs2]
  have hs3 : Summable (fun n : ℕ => f (-(((n + 1 : ℕ) : ℤ) + 1))) :=
    Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) hneg hgeo
  rw [hs2.tsum_eq_zero_add]
  have e0 : f 0 = Real.exp (-a * x ^ 2) := by simp [hf]
  have e1 : f (-(((0 : ℕ) : ℤ) + 1)) = Real.exp (-a * (Q - x) ^ 2) := by
    simp only [hf]; congr 1; push_cast; ring
  rw [e0, e1]
  have t1 := Summable.tsum_le_tsum hpos hs1 hgeo
  have t2 := Summable.tsum_le_tsum hneg hs3 hgeo
  have hr3 : 0 ≤ ∑' n : ℕ, r ^ (n + 1) := tsum_nonneg (fun n => pow_nonneg hr0 _)
  linarith

/-- The tail bound for |x| <= Q/2. -/
lemma theta_le {a Q x : ℝ} (ha : 0 < a) (hQ : 0 < Q) (h40 : 40 ≤ a * Q ^ 2) (hx : 2 * |x| ≤ Q) :
    theta a Q x ≤ Real.exp (-a * x ^ 2) + Real.exp (-a * (Q - |x|) ^ 2) + 4 * Real.exp (-40) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢; exact theta_le_of_nonneg ha hQ h40 h hx
  · rw [abs_of_nonpos h] at hx ⊢
    rw [← theta_neg]
    have := theta_le_of_nonneg ha hQ h40 (by linarith) hx
    simpa [neg_sq] using this

end Common.Projection
