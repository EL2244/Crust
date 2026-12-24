import RimeCapped.Proof.Early.Filter
/-! # Conditioning: splitting a draw by a function, twice, and through maps -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common
open scoped ENNReal
variable {β γ : Type} {p : PMF β} {E F : β → Prop}

/-- The chance of an event. -/
abbrev chanceOf (p : PMF β) (E : β → Prop) : ℝ≥0∞ := p.toOuterMeasure {x | E x}
theorem chanceOf_eq (p : PMF β) (E : β → Prop) : chanceOf p E = mean p fun x => ind (E x) := (mean_ind p E).symm
theorem chanceOf_ne_zero : chanceOf p E ≠ 0 ↔ ∃ x ∈ p.support, E x :=
  event_ne_zero_iff.trans ⟨fun ⟨x, a, b⟩ => ⟨x, b, a⟩, fun ⟨x, a, b⟩ => ⟨x, b, a⟩⟩
theorem chanceOf_map (p : PMF β) (f : β → γ) (T : γ → Prop) : chanceOf (p.map f) T = chanceOf p fun x => T (f x) := by
  rw [chanceOf_eq, chanceOf_eq, mean_map]
theorem map_apply_eq (p : PMF β) (f : β → γ) (v : γ) : p.map f v = chanceOf p (f · = v) := by
  rw [← mean_ind_eq, mean_map, chanceOf_eq]
theorem chance_mul_mean (p : PMF β) (E : β → Prop) (φ : β → ℝ≥0∞) :
    chanceOf p E * mean (given p E) φ = mean p fun x => ind (E x) * φ x :=
  (mul_mean_given p E φ).trans (mean_congr _ fun x _ => by by_cases h : E x <;> simp [ind, h])
theorem mem_given (h : chanceOf p E ≠ 0) {x : β} : x ∈ (given p E).support ↔ x ∈ p.support ∧ E x :=
  ⟨fun hx => ⟨support_given_subset hx, given_passes h hx⟩, fun hx => by
    rw [PMF.mem_support_iff, given_apply h, if_pos hx.2]
    exact mul_ne_zero hx.1 (ENNReal.inv_ne_zero.2 (event_ne_top _ _))⟩
/-- A law is the conditioned one if its means are those on the event, up to one factor. -/
theorem eq_given {p' : PMF β} {c : ℝ≥0∞} (h0 : c ≠ 0) (h1 : c ≠ ⊤) (h : ∀ φ, c * mean p' φ = mean p fun x => ind (E x) * φ x) :
    p' = given p E := Early.eq_of_mul_mean h0 h1 fun φ => (h φ).trans (chance_mul_mean p E φ).symm
theorem given_congr (h : ∀ x ∈ p.support, E x ↔ F x) : given p E = given p F := by
  have e : chanceOf p E = chanceOf p F := by rw [chanceOf_eq, chanceOf_eq]; exact mean_congr _ fun x hx => ind_congr (h x hx)
  by_cases z : chanceOf p E = 0
  · rw [given_of_null z, given_of_null (e.symm.trans z)]
  · exact eq_given z (event_ne_top _ _) fun φ => (chance_mul_mean p E φ).trans (mean_congr _ fun x hx => by rw [ind_congr (h x hx)])
/-- A draw is the value of f, and then a draw given this value. -/
theorem mean_split (p : PMF β) (f : β → γ) (φ : γ → β → ℝ≥0∞) :
    mean (p.map f) (fun v => mean (given p (f · = v)) (φ v)) = mean p fun x => φ (f x) x := by
  rw [mean]
  simp only [map_apply_eq, chance_mul_mean]
  simp only [mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun x => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f x) fun v hv => by rw [ind_neg (Ne.symm hv), zero_mul], ind_pos rfl, one_mul]
theorem bind_given_map {δ : Type} (p : PMF β) (f : β → γ) (g : γ → β → δ) :
    (p.map f).bind (fun v => (given p (f · = v)).map (g v)) = p.map fun x => g (f x) x := ext_mean fun φ => by
  simp only [mean_bind, mean_map (given ..), mean_split]
  rw [mean_map]
theorem given_given (h : chanceOf p (fun x => E x ∧ F x) ≠ 0) : given (given p E) F = given p fun x => E x ∧ F x := by
  obtain ⟨x, hx, a, b⟩ := chanceOf_ne_zero.1 h
  have hE : chanceOf p E ≠ 0 := chanceOf_ne_zero.2 ⟨x, hx, a⟩
  have hF : chanceOf (given p E) F ≠ 0 := chanceOf_ne_zero.2 ⟨x, (mem_given hE).2 ⟨hx, a⟩, b⟩
  refine eq_given (mul_ne_zero hE hF) (ENNReal.mul_ne_top (event_ne_top _ _) (event_ne_top _ _)) fun φ => ?_
  rw [mul_assoc, chance_mul_mean, chance_mul_mean]
  simp only [ind_and, mul_assoc]
/-- A second test that implies the first replaces it. -/
theorem given_given_of_imp (h : chanceOf p F ≠ 0) (i : ∀ x ∈ p.support, F x → E x) : given (given p E) F = given p F := by
  obtain ⟨x, hx, b⟩ := chanceOf_ne_zero.1 h
  rw [given_given (chanceOf_ne_zero.2 ⟨x, hx, i x hx b, b⟩)]
  exact given_congr fun y hy => ⟨fun a => a.2, fun a => ⟨i y hy a, a⟩⟩
theorem given_map (p : PMF β) (f : β → γ) (T : γ → Prop) : given (p.map f) T = (given p fun x => T (f x)).map f := by
  by_cases z : chanceOf p (fun x => T (f x)) = 0
  · rw [given_of_null z, given_of_null ((chanceOf_map p f T).trans z)]
  · exact (eq_given z (event_ne_top _ _) fun φ => by rw [mean_map, chance_mul_mean, mean_map]).symm
/-- A test that reads the first of two draws alone. -/
theorem given_bind (p : PMF β) (K : β → PMF γ) {T : γ → Prop} (h : ∀ x, ∀ v ∈ (K x).support, T v ↔ E x) :
    given (p.bind K) T = (given p E).bind K := by
  have e (φ : γ → ℝ≥0∞) : mean (p.bind K) (fun v => ind (T v) * φ v) = mean p fun x => ind (E x) * mean (K x) φ := by
    rw [mean_bind]
    exact congrArg _ (funext fun x => by rw [← mean_mul]; exact mean_congr _ fun v hv => by rw [ind_congr (h x v hv)])
  by_cases z : chanceOf p E = 0
  · rw [given_of_null z, given_of_null]
    have := e fun _ => 1
    simp only [mul_one, mean_const, ← chanceOf_eq] at this
    exact this.trans z
  · exact (eq_given z (event_ne_top _ _) fun φ => by rw [mean_bind, chance_mul_mean, e]).symm
/-- A function that the test fixes is constant on the conditioned law. -/
theorem map_given_const (h : chanceOf p E ≠ 0) {f : β → γ} {c : γ} (e : ∀ x ∈ p.support, E x → f x = c) : (given p E).map f = .pure c :=
  ext_mean fun φ => by
    rw [mean_map, mean_pure]
    exact (mean_congr _ fun x hx => by rw [e x ((mem_given h).1 hx).1 ((mem_given h).1 hx).2]).trans (mean_const _ _)
end RimeCapped.Reject
