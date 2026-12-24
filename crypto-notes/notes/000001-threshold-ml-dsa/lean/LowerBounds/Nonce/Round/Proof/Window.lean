import LowerBounds.Nonce.Round.Statement
import LowerBounds.Reductions.Proof.Shown
import Common.Tools.Norm
/-! # Sums of Gaussian weights over the box -/
set_option maxRecDepth 8000
noncomputable section
namespace LowerBounds.Nonce.Round
open Common LowerBounds.Reductions Classical Finset Real
open scoped ENNReal Nat

/-- The partial sums of the series for `exp (-u)` lie above and below it in turn. -/
theorem taylor (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ (-1) ^ k * (∑ j ∈ range (k + 1), (-u) ^ j / j.factorial - exp (-u)) := by
  induction k generalizing u with
  | zero => simpa using hu
  | succ k ih =>
    have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (-1) ^ (k + 1) * (∑ j ∈ range (k + 1 + 1), (-x) ^ j / j.factorial - exp (-x)))
        ((-1) ^ k * (∑ j ∈ range (k + 1), (-x) ^ j / j.factorial - exp (-x))) x := fun x => by
      have a : HasDerivAt (fun x : ℝ => ∑ j ∈ range (k + 1 + 1), (-x) ^ j / j !) (-∑ j ∈ range (k + 1), (-x) ^ j / j !) x := by
        have := HasDerivAt.fun_sum (u := range (k + 1 + 1)) fun j _ =>
          (((hasDerivAt_neg x).fun_pow j).div_const (j ! : ℝ))
        rw [sum_range_succ' (n := k + 1)] at this
        refine this.congr_deriv (Eq.symm ?_)
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, ← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
      exact ((a.sub (hasDerivAt_neg x).exp).const_mul ((-1) ^ (k + 1))).congr_deriv (by ring)
    have m := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) (fun x _ => (d x).continuousAt.continuousWithinAt)
      (fun x _ => (d x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(d x).deriv]; exact ih (interior_subset hx)) Set.self_mem_Ici hu hu
    simpa [sum_range_succ'] using m
theorem exp_neg_le (k : ℕ) {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ ∑ j ∈ range (2 * k + 1), (-u) ^ j / j ! := by
  have := taylor (2 * k) hu
  rwa [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg] at this

/-- A bound on the sum of `exp (-t (x/γ)²)` over `2 γ + 1` integers. -/
def A (t : ℝ) : ℝ := 1 + 2 * 524288 * ∑ j ∈ range 9, (-t) ^ j / (j ! * (2 * j + 1))

theorem centred_sum {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) (h : ℕ) :
    ∑ x ∈ Icc (-(h : ℤ)) h, g x = g 0 + 2 * ∑ j ∈ range h, g (0 + (j + 1 : ℕ)) := by
  induction h with
  | zero => simp
  | succ h ih =>
    have : Icc (-((h + 1 : ℕ) : ℤ)) (h + 1 : ℕ) = insert (-((h + 1 : ℕ) : ℤ)) (insert ((h + 1 : ℕ) : ℤ) (Icc (-(h : ℤ)) h)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [this, sum_insert (by simp only [mem_Icc, mem_insert]; omega), sum_insert (by simp only [mem_Icc]; omega), ih,
      sum_range_succ, Int.cast_neg, hg]
    simp only [Int.cast_natCast, zero_add]; ring

theorem window' {t : ℝ} (ht : 0 ≤ t) {h : ℕ} (h0 : 0 < h) (S : Finset ℤ) (hS : #S ≤ 2 * h + 1) (o : ℤ) :
    ∑ x ∈ S, exp (-(t * (((x : ℝ) - o) / h) ^ 2)) ≤ 1 + 2 * h * ∑ j ∈ range 9, (-t) ^ j / (j ! * (2 * j + 1)) := by
  have h1 : (0 : ℝ) < h := by exact_mod_cast h0
  set g : ℝ → ℝ := fun x => exp (-(t * (x / h) ^ 2)) with hg
  have anti : ∀ x y : ℝ, |x| ≤ |y| → g y ≤ g x := fun x y h => by
    refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ ht))
    rw [div_pow, div_pow]; exact div_le_div_of_nonneg_right (sq_le_sq.2 h) (by positivity)
  let S' := S.image (· - o)
  let W := Icc (-(h : ℤ)) h
  have e : ∑ x ∈ S, exp (-(t * (((x : ℝ) - o) / h) ^ 2)) = ∑ x ∈ S', g x := by
    rw [sum_image fun _ _ _ _ => sub_left_injective.eq_iff.1]; simp [hg]
  have c : #(S' \ W) ≤ #(W \ S') := card_sdiff_le_card_sdiff_iff.2 (card_image_le.trans (hS.trans (by
    simp only [W, Int.card_Icc]; omega)))
  have move : ∑ x ∈ S', g x ≤ ∑ x ∈ W, g x := by
    rw [← sum_inter_add_sum_sdiff S' W, ← sum_inter_add_sum_sdiff W S', inter_comm]
    refine add_le_add_right ((sum_le_card_nsmul _ _ (g h) fun x hx => anti _ _ ?_).trans
      ((nsmul_le_nsmul_left (exp_pos _).le c).trans (card_nsmul_le_sum _ _ _ fun x hx => anti _ _ ?_))) _
    · have := (mem_sdiff.1 hx).2
      simp only [W, mem_Icc] at this
      have : (h : ℤ) ≤ |x| := by rw [le_abs]; omega
      rw [abs_of_pos h1]; exact_mod_cast this
    · have := mem_Icc.1 (mem_sdiff.1 hx).1
      have : |x| ≤ (h : ℤ) := by rw [abs_le]; omega
      rw [abs_of_pos h1]; exact_mod_cast this
  have int := AntitoneOn.sum_le_integral (f := g) (x₀ := 0) (a := h) fun x hx y hy h =>
    anti _ _ (by rw [abs_of_nonneg hx.1, abs_of_nonneg hy.1]; exact h)
  have poly : ∫ x in (0 : ℝ)..0 + h, g x ≤ ∫ x in (0 : ℝ)..0 + h, ∑ j ∈ range 9, (-t / h ^ 2) ^ j / j ! * x ^ (2 * j) := by
    refine intervalIntegral.integral_mono_on (by positivity) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ => (exp_neg_le 4 (by positivity)).trans_eq ?_
    exact sum_congr rfl fun j _ => by rw [pow_mul, div_mul_eq_mul_div, ← mul_pow]; congr 2; ring
  rw [intervalIntegral.integral_finset_sum fun j _ => Continuous.intervalIntegrable (by fun_prop) _ _] at poly
  simp only [intervalIntegral.integral_const_mul, integral_pow] at poly
  rw [e, mul_assoc, mul_sum]
  refine move.trans ((centred_sum (fun x => by simp [hg, neg_div]) h).trans_le
    (add_le_add (by simp [hg]) (mul_le_mul_of_nonneg_left (int.trans (poly.trans_eq (sum_congr rfl fun j _ => ?_))) two_pos.le)))
  rw [zero_pow (by omega), div_pow, pow_succ _ (2 * j), pow_mul, zero_add]
  push_cast
  field_simp
  ring
theorem window {t : ℝ} (ht : 0 ≤ t) (S : Finset ℤ) (hS : #S ≤ 2 * 524288 + 1) (o : ℤ) :
    ∑ x ∈ S, exp (-(t * (((x : ℝ) - o) / 524288) ^ 2)) ≤ A t := by
  have := window' ht (h := 524288) (by norm_num) S hS o
  rwa [Nat.cast_ofNat] at this

theorem box_sum' {m : ℕ} (S : Finset ℤ) (hS : #S ≤ 2 * 524288 + 1) (μ : PMF (Fin m → ℤ)) (E : (Fin m → ℤ) → Prop)
    (o : Fin m → ℤ) {t K K' : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : ∀ y, E y → μ y ≠ 0 → (∀ i, y i ∈ S) ∧
      μ y ≤ .ofReal (K * exp (-(t * (∑ i, (y i - o i) ^ 2 : ℤ) / 524288 ^ 2)) + K')) :
    chance μ E ≤ .ofReal (K * A t ^ m + K' * #S ^ m) := by
  rw [chance_eq, mean, tsum_eq_sum (s := Fintype.piFinset fun _ => S) fun y hy => by
    by_contra ne
    exact hy (Fintype.mem_piFinset.2
      (h y (by_contra fun e => ne (by rw [ind_neg e, mul_zero])) (left_ne_zero_of_mul ne)).1)]
  refine (sum_le_sum (g := fun y => ENNReal.ofReal (K * exp (-(t * (∑ i, (y i - o i) ^ 2 : ℤ) / 524288 ^ 2)) + K'))
    fun y _ => ?_).trans ?_
  · by_cases e : E y ∧ μ y ≠ 0
    · rw [ind_pos e.1, mul_one]; exact (h y e.1 e.2).2
    · rcases not_and_or.1 e with e | e
      · rw [ind_neg e, mul_zero]; exact zero_le
      · rw [not_not.1 e, zero_mul]; exact zero_le
  rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm _ K']
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ hK) (le_of_eq ?_)
  · have e : ∀ y : Fin m → ℤ, exp (-(t * (∑ i, (y i - o i) ^ 2 : ℤ) / 524288 ^ 2)) =
        ∏ i, exp (-(t * (((y i : ℝ) - o i) / 524288) ^ 2)) := fun y => by
      rw [← exp_sum, sum_neg_distrib, ← mul_sum]; push_cast; simp only [div_pow, ← sum_div, mul_div_assoc]
    simp only [e]
    rw [← prod_univ_sum (f := fun i (x : ℤ) => exp (-(t * (((x : ℝ) - o i) / 524288) ^ 2)))]
    refine (prod_le_prod₀ (fun i _ => sum_nonneg fun _ _ => (exp_pos _).le) fun i _ => window ht S hS (o i)).trans_eq ?_
    rw [prod_const, card_univ, Fintype.card_fin]
  · rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]

/-- If the mass at each point of an event in the box is under a Gaussian weight, the event is rare. -/
theorem box_sum (μ : PMF (Vec 5 ℤ)) (E : Vec 5 ℤ → Prop) (o : Vec 5 ℤ) {t K K' : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    (h : ∀ y, E y → μ y ≠ 0 → (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) ∧
      μ y ≤ .ofReal (K * exp (-(t * sqDist o y / 524288 ^ 2)) + K')) :
    chance μ E ≤ .ofReal (K * A t ^ 1280 + K' * 1048576 ^ 1280) := by
  obtain ⟨S, h1, h2⟩ : ∃ S : Finset ℤ, #S = 1048576 ∧ ∀ x, x ∈ S ↔ -524287 ≤ x ∧ x ≤ 524288 :=
    ⟨Icc _ _, (Int.card_Icc _ _).trans rfl, fun _ => mem_Icc⟩
  have := box_sum' S (by omega) μ E o ht hK hK' fun y e ne => ⟨fun i => (h2 _).2 ((h y e ne).1 i), (h y e ne).2⟩
  rwa [h1, Nat.cast_ofNat] at this

theorem dist_near (o : Vec 5 ℤ) {y z : Vec 5 ℤ} (h : size (y - z) ≤ 196) :
    (sqDist o y : ℝ) ≤ 1251 / 1250 * sqDist o z + 1280 * (1251 * 196 ^ 2) := by
  have : ∀ i, ((y i : ℝ) - o i) ^ 2 ≤ 1251 / 1250 * ((z i : ℝ) - o i) ^ 2 + 1251 * 196 ^ 2 := fun i => by
    have a : |((y - z) i : ℝ)| ≤ 196 := by exact_mod_cast size_le_iff_abs.1 h i
    rw [Pi.sub_apply, Int.cast_sub] at a
    have b : ((y i : ℝ) - z i) ^ 2 ≤ 196 ^ 2 := sq_le_sq' (abs_le.1 a).1 (abs_le.1 a).2
    nlinarith [sq_nonneg (((z i : ℝ) - o i) - 1250 * ((y i : ℝ) - z i))]
  simp only [sqDist]; push_cast
  refine (sum_le_sum fun i _ => this i).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]; norm_num

theorem pow_small {x : ℝ} (a b m k : ℕ) (x0 : 0 ≤ x) (hb : 0 < b) (hx : x ≤ a / b) (h : a ^ m * 2 ^ k ≤ b ^ m) :
    ENNReal.ofReal (x ^ m) ≤ 1 / 2 ^ k := by
  have : x ^ m ≤ 1 / 2 ^ k := (pow_le_pow_left₀ x0 hx m).trans (by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]; exact_mod_cast h)
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le]; simp

end LowerBounds.Nonce.Round
