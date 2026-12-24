import Quantum.Proof.RangeAvg
import Quantum.Proof.RangeDeg
/-! # Means of a function of low degree under product weights -/
noncomputable section
namespace Quantum.Weights
open Classical Finset Polynomial Range
variable {C Y : Type} [Fintype C] {V : C → Type} [∀ c, Fintype (V c)]

/-- The mean of P when cell c takes the value v with the weight w c v. -/
def ex (w : (c : C) → V c → ℝ) (P : ((c : C) → V c) → ℝ) : ℝ := ∑ u, (∏ c, w c (u c)) * P u
theorem sum_prod {w : (c : C) → V c → ℝ} (one : ∀ c, ∑ v, w c v = 1) : ∑ u : (c : C) → V c, ∏ c, w c (u c) = 1 := by
  rw [← Fintype.piFinset_univ, ← prod_univ_sum]; simp [one]
theorem ex_mem {w : (c : C) → V c → ℝ} (one : ∀ c, ∑ v, w c v = 1) (pos : ∀ c v, 0 ≤ w c v) {P : ((c : C) → V c) → ℝ}
    (h : ∀ u, P u ∈ Set.Icc (0 : ℝ) 1) : ex w P ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sum_nonneg fun u _ => mul_nonneg (prod_nonneg fun c _ => pos c _) (h u).1,
    (sum_le_sum fun u _ => mul_le_of_le_one_right (prod_nonneg fun c _ => pos c _) (h u).2).trans (sum_prod one).le⟩
theorem ex_add (w : (c : C) → V c → ℝ) (f g) : ex w (f + g) = ex w f + ex w g := by
  simp only [ex, Pi.add_apply, mul_add, sum_add_distrib]
theorem ex_smul (w : (c : C) → V c → ℝ) (a : ℝ) (f) : ex w (a • f) = a * ex w f := by
  simp only [ex, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]
/-- A function that reads T alone meets the weights on T alone. -/
theorem ex_junta [∀ c, Nonempty (V c)] {T : Finset C} {g : ((c : C) → V c) → ℝ}
    (hg : ∀ u u', (∀ c ∈ T, u c = u' c) → g u = g u') : ∃ g' : ((c : T) → V c) → ℝ, ∀ w : (c : C) → V c → ℝ,
      (∀ c, ∑ v, w c v = 1) → ex w g = ∑ a : (c : T) → V c, (∏ c : T, w c (a c)) * g' a := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ T) V
  refine ⟨fun a => g (e.symm (a, fun _ => Classical.arbitrary _)), fun w one => ?_⟩
  rw [ex, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr (by congr!) fun a _ => ?_
  have each (b : (c : {c // c ∉ T}) → V c) : (∏ c, w c (e.symm (a, b) c)) * g (e.symm (a, b)) =
      (∏ c : T, w c (a c)) * g (e.symm (a, fun _ => Classical.arbitrary _)) * ∏ c : {c // c ∉ T}, w c (b c) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ T), hg (e.symm (a, b)) (e.symm (a, fun _ => Classical.arbitrary _))
      fun c hc => by simp [e, hc], mul_right_comm]
    congr 2
    · exact prod_congr (by congr!) fun c _ => by simp [e, c.2]
    · exact funext fun c => by simp [e, c.2]
  simp only [each, ← mul_sum]
  have := sum_prod (V := fun c : {c // c ∉ T} => V c) (w := fun c => w c) fun c => one c
  rw [show (∑ b : (c : {c // c ∉ T}) → V c, ∏ c : {c // c ∉ T}, w c (b c)) = 1 by convert this, mul_one]
variable [∀ c, Nonempty (V c)] {D : ℕ} {P : ((c : C) → V c) → ℝ}
/-- Along a line of weights the mean is a polynomial. -/
theorem ex_poly (hP : Deg D P) (a b : (c : C) → V c → ℝ) (one : ∀ c, ∑ v, a c v = 1) (zero : ∀ c, ∑ v, b c v = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ D ∧ ∀ t, p.eval t = ex (fun c v => a c v + t * b c v) P := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    obtain ⟨g', e⟩ := ex_junta hg
    refine ⟨∑ u : (c : T) → V c, (∏ c : T, (Polynomial.C (a c (u c)) + X * Polynomial.C (b c (u c)))) * Polynomial.C (g' u),
      natDegree_sum_le_of_forall_le _ _ fun u _ => (natDegree_mul_C_le _ _).trans ((natDegree_prod_le _ _).trans ?_), fun t => ?_⟩
    · refine (sum_le_card_nsmul _ _ 1 fun c _ => ?_).trans (by simpa using hT)
      compute_degree
    · rw [e _ fun c => by rw [sum_add_distrib, ← mul_sum, one, zero]; simp]
      simp [eval_finsetSum, eval_prod, mul_comm t]
  | zero => exact ⟨0, by simp, fun t => by simp [ex]⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, d, e⟩ := hf
    obtain ⟨p', d', e'⟩ := hg
    exact ⟨p + p', (natDegree_add_le _ _).trans (max_le d d'), fun t => by rw [eval_add, e, e', ex_add]⟩
  | smul c f _ hf =>
    obtain ⟨p, d, e⟩ := hf
    exact ⟨Polynomial.C c * p, (natDegree_C_mul_le _ _).trans d, fun t => by rw [eval_mul, eval_C, e, ex_smul]⟩
/-- If the weights of each cell read one label, the mean keeps the degree as a function of the labels. -/
theorem ex_deg (hP : Deg D P) (m : C → Y) (w : (c : C) → Y → V c → ℝ) (one : ∀ c y, ∑ v, w c y v = 1) :
    Deg (V := fun _ : Y => Y) D fun L => ex (fun c => w c (L (m c))) P := by
  induction hP using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨T, hT, hg⟩ := hg
    obtain ⟨g', e⟩ := ex_junta hg
    refine Deg.of_junta (T.image m) (card_image_le.trans hT) fun L L' same => ?_
    rw [e _ fun c => one c _, e _ fun c => one c _]
    exact sum_congr rfl fun a _ => congrArg (· * _) (prod_congr rfl fun c _ => by rw [same _ (mem_image_of_mem m c.2)])
  | zero => simpa [ex] using Deg.zero D
  | add f g _ _ hf hg => simpa only [ex_add] using hf.add hg
  | smul c f _ hf => simpa only [ex_smul] using hf.smul c
omit [∀ c, Nonempty (V c)]
omit [Fintype C] in
theorem avg_prod_one [Fintype Y] [Nonempty Y] (s : Finset C) (f : C → Y → ℝ) (c₀ : C)
    (h : ∀ c ∈ s, c ≠ c₀ → ∀ y y', f c y = f c y') : (avg fun y => ∏ c ∈ s, f c y) = ∏ c ∈ s, avg (f c) := by
  have const (t : Finset C) (ht : ∀ c ∈ t, ∀ y y', f c y = f c y') (y : Y) : ∏ c ∈ t, f c y = ∏ c ∈ t, avg (f c) :=
    prod_congr rfl fun c hc => by rw [show f c = fun _ => f c y from funext fun y' => ht c hc y' y, avg_const]
  by_cases hc : c₀ ∈ s
  · have ht := const (s.erase c₀) fun c hc => h c (mem_of_mem_erase hc) (ne_of_mem_erase hc)
    simp only [← mul_prod_erase s _ hc, ht, mul_comm (f c₀ _), avg_smul]
    exact mul_comm _ _
  · simp only [const s fun c hc' => h c hc' fun e => hc (e ▸ hc'), avg_const]
/-- Independent uniform labels, each read by at most one cell, average cell by cell. -/
theorem avg_labels [Fintype Y] [Nonempty Y] (m : C → Y) (w : (c : C) → Y → V c → ℝ)
    (h : ∀ y, ∃ c₀ : Option C, ∀ c, m c = y → some c ≠ c₀ → ∀ y y', w c y = w c y') (P : ((c : C) → V c) → ℝ) :
    (avg fun L : Y → Y => ex (fun c => w c (L (m c))) P) = ex (fun c v => avg fun y => w c y v) P := by
  have each (u : (c : C) → V c) : (avg fun L : Y → Y => ∏ c, w c (L (m c)) (u c)) = ∏ c, avg fun y => w c y (u c) := by
    have fib (L : Y → Y) : ∏ c, w c (L (m c)) (u c) = ∏ y, ∏ c with m c = y, w c (L y) (u c) := by
      rw [← prod_fiberwise univ m]
      exact prod_congr rfl fun y _ => prod_congr rfl fun c hc => by rw [(mem_filter.1 hc).2]
    simp only [fib]
    rw [← prod_fiberwise univ m, avg, ← Fintype.piFinset_univ,
      ← prod_univ_sum (fun _ => univ) fun y v => ∏ c with m c = y, w c v (u c), Fintype.card_fun, Nat.cast_pow, ← card_univ (α := Y),
      ← prod_const, ← prod_div_distrib]
    refine prod_congr rfl fun y _ => ?_
    obtain ⟨c₀, hc⟩ := h y
    rcases c₀ with _ | c₀
    · rcases (univ.filter (m · = y)).eq_empty_or_nonempty with e | ⟨c₁, -⟩
      · simp [e]
      · exact avg_prod_one _ (fun c v => w c v (u c)) c₁ fun c m _ y y' => congrFun (hc c (mem_filter.1 m).2 (by simp) y y') _
    · exact avg_prod_one _ (fun c v => w c v (u c)) c₀ fun c m n y y' => congrFun (hc c (mem_filter.1 m).2 (by simpa) y y') _
  simp only [ex, ← each]
  simp only [avg, sum_div, sum_mul, div_mul_eq_mul_div]
  exact sum_comm
end Quantum.Weights
