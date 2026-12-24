import LowerBounds.Leak.Statement
/-! # Means under a distribution, and the tail of a sum over attempts

If `exp φ` has mean at most 1 in each attempt, from each state, then the sum of `φ` over a run passes `t` with chance at
most `exp (-t)`. This is Markov's inequality for the product of the `exp φ`, whose mean stays at most 1. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
open scoped ENNReal NNReal
variable {α β C St : Type}

theorem mean_bind (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    mean (p.bind f) g = mean p fun a => mean (f a) g := by
  simp only [mean, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

theorem mean_pure (a : α) (g : α → ℝ≥0∞) : mean (PMF.pure a) g = g a := by
  unfold mean
  rw [tsum_eq_single a]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem mean_map (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) : mean (p.map f) g = mean p fun a => g (f a) := by
  rw [PMF.map, mean_bind]
  simp only [Function.comp, mean_pure]

theorem mean_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a ≤ g a) : mean p f ≤ mean p g := by
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · exact mul_le_mul_right (h a ha) _
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem mean_const (p : PMF α) (k : ℝ≥0∞) : mean p (fun _ => k) = k := by
  simp [mean, ENNReal.tsum_mul_right]

theorem mean_add (p : PMF α) (f g : α → ℝ≥0∞) : mean p (fun a => f a + g a) = mean p f + mean p g := by
  simp [mean, mul_add, ENNReal.tsum_add]

theorem mean_mul_left (p : PMF α) (k : ℝ≥0∞) (f : α → ℝ≥0∞) : mean p (fun a => k * f a) = k * mean p f := by
  simp only [mean, ← ENNReal.tsum_mul_left]; exact tsum_congr fun a => by ring

theorem mean_mul_right (p : PMF α) (k : ℝ≥0∞) (f : α → ℝ≥0∞) : mean p (fun a => f a * k) = mean p f * k := by
  simp only [mul_comm _ k, mean_mul_left]

theorem mean_sum {ι : Type} (p : PMF α) (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    mean p (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, mean p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [mean]
  | insert i s hi ih => simp only [sum_insert hi, mean_add, ih]

theorem mean_comm (p : PMF α) (p' : PMF β) (f : α → β → ℝ≥0∞) :
    mean p (fun a => mean p' (f a)) = mean p' fun b => mean p fun a => f a b := by
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

/-- Markov's inequality. -/
theorem prob_le_mean (p : PMF α) (E : Set α) (g : α → ℝ≥0∞) (h : ∀ a ∈ p.support, a ∈ E → 1 ≤ g a) :
    p.toOuterMeasure E ≤ mean p g := by
  rw [PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun a => ?_
  by_cases ha : a ∈ p.support
  · by_cases hE : a ∈ E
    · rw [Set.indicator_of_mem hE]; exact le_mul_of_one_le_right' (h a ha hE)
    · rw [Set.indicator_of_notMem hE]; exact zero_le
  · rw [PMF.mem_support_iff, not_not] at ha
    by_cases hE : a ∈ E <;> simp [hE, ha]

theorem prob_le_one (p : PMF α) (E : Set α) : p.toOuterMeasure E ≤ 1 :=
  (prob_le_mean p E (fun _ => 1) fun _ _ _ => le_rfl).trans (mean_const p 1).le

theorem run_zero (P : Signer St α C) (ν : PMF C) (st : St) : P.run ν 0 st = PMF.pure [] := rfl

theorem run_succ (P : Signer St α C) (ν : PMF C) (n : ℕ) (st : St) :
    P.run ν (n + 1) st = (P.draw st).bind fun p => ν.bind fun c =>
      (P.run ν n (P.learn p.2 c)).bind fun L => PMF.pure ((p.1, c) :: L) := rfl

theorem length_of_mem_run (P : Signer St α C) (ν : PMF C) :
    ∀ n st, ∀ L ∈ (P.run ν n st).support, L.length = n
  | 0, _, L, h => by
    have : L = [] := by simpa only [run_zero, PMF.mem_support_pure_iff] using h
    simp [this]
  | n + 1, st, L, h => by
    simp only [run_succ, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨p, -, c, -, L', hL, rfl⟩ := h
    simp [length_of_mem_run P ν n _ L' hL]

theorem mem_of_mem_run (P : Signer St α C) (ν : PMF C) :
    ∀ n st, ∀ L ∈ (P.run ν n st).support, ∀ x ∈ L, x.2 ∈ ν.support ∧ ∃ st st', (x.1, st') ∈ (P.draw st).support
  | 0, _, L, h => by
    have : L = [] := by simpa only [run_zero, PMF.mem_support_pure_iff] using h
    simp [this]
  | n + 1, st, L, h => by
    simp only [run_succ, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
    obtain ⟨p, hp, c, hc, L', hL, rfl⟩ := h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hc, st, p.2, hp⟩
    · exact mem_of_mem_run P ν n _ L' hL x hx

theorem mean_run_le (P : Signer St α C) (ν : PMF C) (f : α × C → ℝ≥0∞)
    (h : ∀ st, mean (P.draw st) (fun p => mean ν fun c => f (p.1, c)) ≤ 1) :
    ∀ n st, mean (P.run ν n st) (fun L => (L.map f).prod) ≤ 1
  | 0, _ => by simp [run_zero, mean_pure]
  | n + 1, st => by
    simp only [run_succ, mean_bind, mean_pure, List.map_cons, List.prod_cons, mean_mul_left]
    refine le_trans (mean_mono _ fun p _ => mean_mono _ fun c _ => ?_) (h st)
    exact mul_le_of_le_one_right' (mean_run_le P ν f h n _)

theorem prod_exp (φ : β → ℝ) : ∀ L : List β,
    (L.map fun x => ENNReal.ofReal (Real.exp (φ x))).prod = ENNReal.ofReal (Real.exp (L.map φ).sum)
  | [] => by simp
  | x :: L => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, prod_exp φ L, Real.exp_add]
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- The tail of a sum over attempts. -/
theorem tail (P : Signer St α C) (ν : PMF C) (φ : α × C → ℝ)
    (h : ∀ st, mean (P.draw st) (fun p => mean ν fun c => ENNReal.ofReal (Real.exp (φ (p.1, c)))) ≤ 1)
    (n : ℕ) (st : St) (t : ℝ) (E : Set (List (α × C))) (hE : ∀ L ∈ E, L.length = n → t ≤ (L.map φ).sum) :
    (P.run ν n st).toOuterMeasure E ≤ ENNReal.ofReal (Real.exp (-t)) := by
  refine (prob_le_mean _ E (fun L => ENNReal.ofReal (Real.exp (-t)) *
    (L.map fun x => ENNReal.ofReal (Real.exp (φ x))).prod) fun L hL hE' => ?_).trans ?_
  · rw [prod_exp, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    linarith [hE L hE' (length_of_mem_run P ν n st L hL)]
  · rw [mean_mul_left]
    exact mul_le_of_le_one_right' (mean_run_le P ν _ h n st)

/-- The union bound over coordinates and two sides. -/
theorem prob_union {ι : Type} [Fintype ι] (p : PMF α) (E : Set α) (F G : ι → Set α) (b : ℝ) (hb : 0 ≤ b)
    (hE : ∀ a ∈ p.support, a ∈ E → ∃ i, a ∈ F i ∨ a ∈ G i) (hF : ∀ i, p.toOuterMeasure (F i) ≤ ENNReal.ofReal b)
    (hG : ∀ i, p.toOuterMeasure (G i) ≤ ENNReal.ofReal b) :
    p.toOuterMeasure E ≤ ENNReal.ofReal (2 * Fintype.card ι * b) := by
  rw [← PMF.toOuterMeasure_apply_inter_support]
  have hsub : E ∩ p.support ⊆ ⋃ i, (F i ∪ G i) := fun a ha => by
    obtain ⟨i, hi⟩ := hE a ha.2 ha.1
    exact Set.mem_iUnion.2 ⟨i, hi⟩
  refine (MeasureTheory.measure_mono hsub).trans ((MeasureTheory.measure_iUnion_fintype_le _ _).trans ?_)
  refine (sum_le_sum fun i _ => (MeasureTheory.measure_union_le _ _).trans (add_le_add (hF i) (hG i))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- `exp x ≤ 1 + x + x²/(2 - m)` for `|x| ≤ m < 2`. -/
theorem exp_le_quad {x m : ℝ} (hx : |x| ≤ m) (hm : m < 2) : Real.exp x ≤ 1 + x + x ^ 2 / (2 - m) := by
  have h0 : 0 ≤ m := (abs_nonneg x).trans hx
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    refine (Real.exp_le_two_add_div_two_sub h (by linarith)).trans ?_
    have e : (2 + x) / (2 - x) = 1 + x + x ^ 2 / (2 - x) := by
      have : (2 - x) ≠ 0 := by linarith
      field_simp; ring
    rw [e]
    gcongr
  · have h1 := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h)
    have hp : 0 < 1 + -x + (-x) ^ 2 / 2 := by nlinarith [sq_nonneg x]
    have h2 : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
      rw [← neg_neg x, Real.exp_neg]
      refine (inv_anti₀ hp h1).trans ?_
      rw [inv_le_iff_one_le_mul₀ hp]; nlinarith [sq_nonneg (x ^ 2)]
    refine h2.trans ?_
    gcongr
    linarith

end LowerBounds.Leak
