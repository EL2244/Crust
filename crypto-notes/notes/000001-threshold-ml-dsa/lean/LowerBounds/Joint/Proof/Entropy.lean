import LowerBounds.Joint.Statement.Nonce

/-! # Entropy from predictors

Any guess `Q` of the conditional distribution bounds the conditional entropy from above (Gibbs' inequality). A guess
that needs advice with at most `N` values costs `log₂ N` more. Two guesses are used: a Gaussian around a predicted
mean, and the uniform distribution on a predicted interval. -/

open Finset

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Real MeasureTheory

section Gibbs
variable {Ω T V Adv : Type*} [Fintype Ω] {w : Ω → ℝ}

/-- Gibbs' inequality. -/
theorem condEnt_le' (hw : ∀ ω, 0 ≤ w ω) (g : Ω → T) (f : Ω → V) (Q : T → V → ℝ) (Q0 : ∀ t v, 0 ≤ Q t v)
    (Q1 : ∀ t (S : Finset V), ∑ v ∈ S, Q t v ≤ 1) (Qp : ∀ ω, 0 < w ω → 0 < Q (g ω) (f ω)) :
    condEnt w g f ≤ ∑ ω, w ω * -logb 2 (Q (g ω) (f ω)) := by
  classical
  set a : T × V → ℝ := fun p => ∑ ω' ∈ univ.filter (fun ω' => g ω' = p.1 ∧ f ω' = p.2), w ω' with ha
  set b : T → ℝ := fun t => ∑ ω' ∈ univ.filter (fun ω' => g ω' = t), w ω' with hb
  have b0 : ∀ t, 0 ≤ b t := fun t => sum_nonneg fun ω _ => hw ω
  have l2 : 0 < log 2 := log_pos one_lt_two
  have e0 : condEnt w g f = ∑ ω, w ω * -logb 2 (a (g ω, f ω) / b (g ω)) := by
    unfold condEnt
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by simp only [ha, hb, mul_neg]
  have pt : ∀ ω, w ω * -logb 2 (a (g ω, f ω) / b (g ω)) ≤ w ω * -logb 2 (Q (g ω) (f ω)) +
      (w ω * (Q (g ω) (f ω) * b (g ω) / a (g ω, f ω)) - w ω) / log 2 := fun ω => by
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    have ap : 0 < a (g ω, f ω) := lt_of_lt_of_le h (single_le_sum (fun ω _ => hw ω) (by simp))
    have bp : 0 < b (g ω) := lt_of_lt_of_le h (single_le_sum (fun ω _ => hw ω) (by simp))
    have := log_le_sub_one_of_pos (div_pos (mul_pos (Qp ω h) bp) ap)
    rw [log_div (mul_pos (Qp ω h) bp).ne' ap.ne', log_mul (Qp ω h).ne' bp.ne'] at this
    simp only [logb, log_div ap.ne' bp.ne']
    rw [← sub_nonneg]
    have e : w ω * -(log (Q (g ω) (f ω)) / log 2) + (w ω * (Q (g ω) (f ω) * b (g ω) / a (g ω, f ω)) - w ω) / log 2 -
        w ω * -((log (a (g ω, f ω)) - log (b (g ω))) / log 2) = w ω / log 2 * (Q (g ω) (f ω) * b (g ω) / a (g ω, f ω) - 1 -
          (log (Q (g ω) (f ω)) + log (b (g ω)) - log (a (g ω, f ω)))) := by ring
    rw [e]; exact mul_nonneg (div_nonneg h.le l2.le) (by linarith)
  have tot : ∑ ω, w ω * (Q (g ω) (f ω) * b (g ω) / a (g ω, f ω)) ≤ ∑ ω, w ω := by
    rw [← sum_fiberwise_of_maps_to (t := univ.image g ×ˢ univ.image f) (g := fun ω => (g ω, f ω)) (by simp),
      ← sum_fiberwise_of_maps_to (t := univ.image g) (g := g) (f := w) (by simp), sum_product]
    refine sum_le_sum fun t _ => ?_
    refine le_trans (sum_le_sum (g := fun v => Q t v * b t) fun v _ => ?_) ?_
    · have e : ∑ ω ∈ univ.filter (fun ω => (g ω, f ω) = (t, v)), w ω * (Q (g ω) (f ω) * b (g ω) / a (g ω, f ω)) =
          a (t, v) * (Q t v * b t / a (t, v)) := by
        rw [ha, sum_mul]
        refine sum_congr (by ext; simp) fun ω hω => ?_
        obtain ⟨e1, e2⟩ := (mem_filter.1 hω).2
        simp only at e1 e2
        rw [e1, e2]
      rw [e]
      by_cases z : a (t, v) = 0
      · rw [z, zero_mul]; exact mul_nonneg (Q0 _ _) (b0 _)
      · rw [mul_div_cancel₀ _ z]
    · rw [← sum_mul]; exact mul_le_of_le_one_left (b0 t) (Q1 t _)
  rw [e0]
  refine (sum_le_sum fun ω _ => pt ω).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib]
  have := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 tot) l2.le
  linarith

theorem condEnt_le (hw : ∀ ω, 0 ≤ w ω) (g : Ω → T) (f : Ω → V) (Q : T → V → ℝ) (Q0 : ∀ t v, 0 ≤ Q t v)
    (Q1 : ∀ t (S : Finset V), ∑ v ∈ S, Q t v ≤ 1) (Qp : ∀ ω, 0 < Q (g ω) (f ω)) :
    condEnt w g f ≤ ∑ ω, w ω * -logb 2 (Q (g ω) (f ω)) := condEnt_le' hw g f Q Q0 Q1 fun ω _ => Qp ω

open Classical in
/-- A guess that reads advice with at most `N t` values for the view `t`. -/
theorem condEnt_le_advice (hw : ∀ ω, 0 ≤ w ω) (g : Ω → T) (f : Ω → V) (a : Ω → Adv) (N : T → ℝ) (N0 : ∀ t, 0 < N t)
    (hN : ∀ t, ∃ S : Finset Adv, (∀ ω, g ω = t → a ω ∈ S) ∧ (S.card : ℝ) ≤ N t) (Q : T → Adv → V → ℝ)
    (Q0 : ∀ t x v, 0 ≤ Q t x v) (Q1 : ∀ t x (S : Finset V), ∑ v ∈ S, Q t x v ≤ 1)
    (Qp : ∀ ω, 0 < Q (g ω) (a ω) (f ω)) :
    condEnt w g f ≤ ∑ ω, w ω * (logb 2 (N (g ω)) - logb 2 (Q (g ω) (a ω) (f ω))) := by
  have low : ∀ ω, Q (g ω) (a ω) (f ω) / N (g ω) ≤
      (∑ x ∈ (univ.filter fun ω' => g ω' = g ω).image a, Q (g ω) x (f ω)) / N (g ω) := fun ω =>
    div_le_div_of_nonneg_right (single_le_sum (f := fun x => Q (g ω) x (f ω)) (fun x _ => Q0 _ _ _)
      (mem_image_of_mem _ (by simp))) (N0 _).le
  refine (condEnt_le hw g f (fun t v => (∑ x ∈ (univ.filter fun ω => g ω = t).image a, Q t x v) / N t)
    (fun t v => div_nonneg (sum_nonneg fun _ _ => Q0 _ _ _) (N0 t).le) (fun t S => ?_)
    fun ω => lt_of_lt_of_le (div_pos (Qp ω) (N0 _)) (low ω)).trans (sum_le_sum fun ω _ => ?_)
  · rw [← sum_div, sum_comm, div_le_one (N0 t)]
    refine (sum_le_sum fun x _ => Q1 t x S).trans ?_
    obtain ⟨S', h1, h2⟩ := hN t
    rw [sum_const, nsmul_eq_mul, mul_one]
    refine le_trans (Nat.cast_le.2 (card_le_card fun x hx => ?_)) h2
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 hx
    exact h1 ω (mem_filter.1 hω).2
  · refine mul_le_mul_of_nonneg_left ?_ (hw ω)
    have := logb_le_logb_of_le (b := 2) one_lt_two (div_pos (Qp ω) (N0 _)) (low ω)
    rw [logb_div (Qp ω).ne' (N0 _).ne'] at this
    linarith
end Gibbs

/-- A product of guesses for the coordinates is a guess for the vector. -/
theorem prod_guess {n : ℕ} (r : Fin n → ℤ → ℝ) (r0 : ∀ k x, 0 ≤ r k x) (r1 : ∀ k (S : Finset ℤ), ∑ x ∈ S, r k x ≤ 1)
    (S : Finset (Fin n → ℤ)) : ∑ y ∈ S, ∏ k, r k (y k) ≤ 1 := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun k => S.image (· k))
    (fun y hy => Fintype.mem_piFinset.2 fun k => mem_image_of_mem _ hy) fun y _ _ => prod_nonneg fun k _ => r0 _ _) ?_
  rw [← prod_univ_sum]
  exact prod_le_one₀ (fun k _ => sum_nonneg fun x _ => r0 _ _) fun k _ => r1 k _

/-- The uniform guess on `[lo, lo + r]`. -/
noncomputable def boxGuess (lo r y : ℤ) : ℝ := if lo ≤ y ∧ y ≤ lo + r then 1 / (r + 1) else 0

theorem boxGuess_nonneg {r : ℤ} (hr : 0 ≤ r) (lo y : ℤ) : 0 ≤ boxGuess lo r y := by
  have : (0 : ℝ) ≤ r := by exact_mod_cast hr
  unfold boxGuess; split_ifs <;> positivity

theorem boxGuess_sum {r : ℤ} (hr : 0 ≤ r) (lo : ℤ) (S : Finset ℤ) : ∑ y ∈ S, boxGuess lo r y ≤ 1 := by
  have h : (0 : ℝ) ≤ r := by exact_mod_cast hr
  unfold boxGuess
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
  have : (S.filter fun y => lo ≤ y ∧ y ≤ lo + r).card ≤ (Icc lo (lo + r)).card :=
    card_le_card fun y hy => mem_Icc.2 (mem_filter.1 hy).2
  have e : ((Icc lo (lo + r)).card : ℤ) = r + 1 := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
  have : ((S.filter fun y => lo ≤ y ∧ y ≤ lo + r).card : ℤ) ≤ r + 1 := by rw [← e]; exact_mod_cast this
  exact_mod_cast this

/-- The Gaussian guess around `μ`, with the variance `1/12` of a unit cell paid in the exponent. -/
noncomputable def gaussGuess (v μ : ℝ) (y : ℤ) : ℝ := exp (-((y - μ) ^ 2 + 1 / 12) / (2 * v)) / √(2 * π * v)

theorem gaussGuess_pos {v : ℝ} (hv : 0 < v) (μ : ℝ) (y : ℤ) : 0 < gaussGuess v μ y :=
  div_pos (exp_pos _) (sqrt_pos.2 (by have := pi_pos; positivity))

theorem cell_le {v : ℝ} (μ y : ℝ) : exp (-((y - μ) ^ 2 + 1 / 12) / (2 * v)) ≤
    ∫ t in (y - 1 / 2)..(y + 1 / 2), exp (-(1 / (2 * v)) * (t - μ) ^ 2) := by
  set a := -((y - μ) ^ 2 + 1 / 12) / (2 * v) with ha
  have sq : ∫ t in (y - 1 / 2)..(y + 1 / 2), (t - μ) ^ 2 = (y - μ) ^ 2 + 1 / 12 := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ 2), integral_pow]; push_cast; ring
  have e : ∫ t in (y - 1 / 2)..(y + 1 / 2), (exp a * (1 - a) + exp a * -(1 / (2 * v)) * (t - μ) ^ 2) = exp a := by
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, sq, smul_eq_mul, ha]
    ring
  rw [← e]
  refine intervalIntegral.integral_mono_on (by linarith) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) fun t _ => ?_
  have := add_one_le_exp (-(1 / (2 * v)) * (t - μ) ^ 2 - a)
  rw [exp_sub, le_div_iff₀ (exp_pos a)] at this
  linarith

theorem gaussGuess_sum {v : ℝ} (hv : 0 < v) (μ : ℝ) (S : Finset ℤ) : ∑ y ∈ S, gaussGuess v μ y ≤ 1 := by
  have hb : 0 < 1 / (2 * v) := by positivity
  have hi : Integrable fun t : ℝ => exp (-(1 / (2 * v)) * (t - μ) ^ 2) :=
    (integrable_exp_neg_mul_sq hb).comp_sub_right μ
  have tot : ∫ t : ℝ, exp (-(1 / (2 * v)) * (t - μ) ^ 2) = √(2 * π * v) := by
    rw [integral_sub_right_eq_self (fun x => exp (-(1 / (2 * v)) * x ^ 2)) μ, integral_gaussian]
    congr 1; field_simp
  unfold gaussGuess
  rw [← sum_div, div_le_one (sqrt_pos.2 (by have := pi_pos; positivity)), ← tot]
  refine (sum_le_sum fun (y : ℤ) _ => cell_le (v := v) μ (y : ℝ)).trans ?_
  rw [sum_congr rfl fun (y : ℤ) _ => intervalIntegral.integral_of_le (by linarith : (y : ℝ) - 1 / 2 ≤ y + 1 / 2),
    ← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc) ?_ fun _ _ => hi.integrableOn]
  · exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => (exp_pos _).le)
  · intro x _ y _ hxy
    refine Set.disjoint_left.2 fun t h1 h2 => hxy ?_
    have a1 : (x : ℝ) - y < 1 := by linarith [h1.1, h2.2]
    have a2 : (y : ℝ) - x < 1 := by linarith [h1.2, h2.1]
    have b1 : x - y < 1 := by exact_mod_cast a1
    have b2 : y - x < 1 := by exact_mod_cast a2
    omega

theorem neg_logb_gaussGuess {v : ℝ} (hv : 0 < v) (μ : ℝ) (y : ℤ) : -logb 2 (gaussGuess v μ y) =
    logb 2 (2 * π * v) / 2 + ((y - μ) ^ 2 + 1 / 12) / (2 * v * log 2) := by
  have p : 0 < 2 * π * v := by have := pi_pos; positivity
  have l2 : 0 < log 2 := log_pos one_lt_two
  unfold gaussGuess logb
  rw [log_div (exp_pos _).ne' (sqrt_pos.2 p).ne', log_exp, log_sqrt p.le]
  field_simp; ring

end LowerBounds.Joint
