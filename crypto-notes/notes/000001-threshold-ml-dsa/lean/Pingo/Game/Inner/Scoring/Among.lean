import Common.Tools.Law

/-! # Means over the points of a finite space that fit what was shown

A host may hold values unseen that a second host leaves undrawn. The state of the first is then uniform among the points that
fit the state of the second. A new answer splits these points into fibres, and fibres of one size give a uniform answer. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Common
open scoped ENNReal
variable {Ω V W : Type} [Fintype Ω] {P : Ω → Prop} {G G' : Ω → ℝ≥0∞}

/-- The mean of `G` over the points with `P`, and zero if there is none. -/
def among (P : Ω → Prop) (G : Ω → ℝ≥0∞) : ℝ≥0∞ := (∑ ω with P ω, G ω) / #{ω | P ω}

theorem among_congr (h : ∀ ω, P ω → G ω = G' ω) : among P G = among P G' := by
  rw [among, among, sum_congr rfl fun ω hω => h ω (mem_filter.1 hω).2]
theorem among_mean {β : Type} (p : PMF β) (G : β → Ω → ℝ≥0∞) :
    among P (fun ω => mean p (G · ω)) = mean p fun b => among P (G b) := by
  simp only [among, div_eq_mul_inv, mean_mul_const, mean_sum]
theorem among_const (h : ∃ ω, P ω) (c : ℝ≥0∞) : among P (fun _ => c) = c := by
  obtain ⟨ω, h⟩ := h
  have : #{ω | P ω} ≠ 0 := card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ ω, h⟩)
  rw [among, sum_const, nsmul_eq_mul, mul_comm, ENNReal.mul_div_cancel_right (by simpa using this) (by simp)]
theorem among_empty (h : ¬ ∃ ω, P ω) : among P G = 0 := by
  rw [among, filter_false_of_mem fun ω _ e => h ⟨ω, e⟩]; simp
theorem among_const_le (c : ℝ≥0∞) : among P (fun _ => c) ≤ c := by
  by_cases h : ∃ ω, P ω
  · exact (among_const h c).le
  · rw [among_empty h]; exact zero_le
theorem among_true [Nonempty Ω] : among (fun _ => True) G = mean (unif Ω) G := by simp [among, mean_unif]

/-- First the value of `g`, then the point in its fibre. -/
theorem among_split (g : Ω → W) (F : W → Ω → ℝ≥0∞) :
    among P (fun ω => F (g ω) ω) = among P fun a => among (fun ω => P ω ∧ g ω = g a) (F (g a)) := by
  rw [among, among]; congr 1
  simp only [among, div_eq_mul_inv, sum_mul]
  rw [sum_comm' (t' := {ω | P ω}) (s' := fun ω => {a | P a ∧ g a = g ω}) (by simp [eq_comm]; tauto)]
  refine sum_congr rfl fun ω hω => ?_
  have : #{a | P a ∧ g a = g ω} ≠ 0 := card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ ω, (mem_filter.1 hω).2, rfl⟩)
  rw [sum_congr rfl fun a ha => by rw [(mem_filter.1 ha).2.2], sum_const, nsmul_eq_mul, mul_left_comm,
    ENNReal.mul_inv_cancel (by simpa using this) (by simp), mul_one]
/-- Each fibre of `g` among the points with `P` maps one to one into each other fibre. -/
def EvenFibres (P : Ω → Prop) (g : Ω → V) : Prop :=
  ∀ v v', ∃ σ : Ω → Ω, Injective σ ∧ ∀ ω, P ω → g ω = v → P (σ ω) ∧ g (σ ω) = v'
theorem among_unif [Fintype V] [Nonempty V] {g : Ω → V} (m : EvenFibres P g) (h : ∃ ω, P ω) (G : V → ℝ≥0∞) :
    among P (fun ω => G (g ω)) = mean (unif V) G := by
  obtain ⟨a, h⟩ := h
  have le v v' : #{ω | P ω ∧ g ω = v} ≤ #{ω | P ω ∧ g ω = v'} := by
    obtain ⟨σ, i, s⟩ := m v v'
    exact card_le_card_of_injOn σ (fun ω hω => by simpa using s ω (by simpa using hω : P ω ∧ _).1 (by simpa using hω : P ω ∧ _).2)
      i.injOn
  have c v : #{ω ∈ ({ω | P ω} : Finset Ω) | g ω = v} = #{ω | P ω ∧ g ω = g a} := by
    rw [filter_filter]; exact le_antisymm (le ..) (le ..)
  have : #{ω | P ω ∧ g ω = g a} ≠ 0 := card_ne_zero_of_mem (mem_filter.2 ⟨mem_univ a, h, rfl⟩)
  rw [among, mean_unif, card_eq_sum_card_fiberwise (f := g) (t := univ) fun _ _ => mem_univ _,
    ← sum_fiberwise' _ g G]
  simp only [sum_const, c, nsmul_eq_mul, ← mul_sum, card_univ, smul_eq_mul, Nat.cast_mul]
  rw [mul_comm (Fintype.card V : ℝ≥0∞), ENNReal.mul_div_mul_left _ _ (by simpa using this) (by simp)]
/-- An answer `cut (g ω)` may be drawn first, from a uniform value in the place of `g ω`. -/
theorem among_fibres [Fintype V] [Nonempty V] {g : Ω → V} (m : EvenFibres P g) (cut : V → W) (F : W → Ω → ℝ≥0∞) :
    among P (fun ω => F (cut (g ω)) ω) = mean (unif V) fun v => among (fun ω => P ω ∧ cut (g ω) = cut v) (F (cut v)) := by
  by_cases h : ∃ ω, P ω
  · rw [among_split (fun ω => cut (g ω)) F]
    exact among_unif m h fun v => among (fun ω => P ω ∧ cut (g ω) = cut v) (F (cut v))
  · rw [among_empty h]
    exact ((mean_congr _ fun v _ => among_empty fun ⟨ω, e⟩ => h ⟨ω, e.1⟩).trans (mean_const _ _)).symm

/-- Two hosts, where the state of the first is `set t ω` for a uniform point that fits the state `t` of the second. -/
theorem run_among {Q α σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {m : (x : Q) → τ → PMF (R x × τ)}
    (P : τ → Ω → Prop) (set : τ → Ω → σ) {Inv : τ → Prop} (keep : ∀ x t, Inv t → ∀ r ∈ (m x t).support, Inv r.2)
    (step : ∀ x t, Inv t → ∀ F : R x × σ → ℝ≥0∞, among (P t) (fun ω => mean (h x (set t ω)) F) =
      mean (m x t) fun r => among (P r.2) fun ω => F (r.1, set r.2 ω))
    (φ : α × σ → ℝ≥0∞) (p : Prog Q R α) {t : τ} (ht : Inv t) :
    among (P t) (fun ω => mean (lawWith h p (set t ω)) φ) =
      mean (lawWith m p t) fun r => among (P r.2) fun ω => φ (r.1, set r.2 ω) := by
  induction p generalizing t with
  | ret a => simp only [lawWith, mean_pure]
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [among_mean l fun b ω => mean (lawWith h (k b) (set t ω)) φ]
    exact mean_congr _ fun b _ => ih b ht
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [step x t ht fun r => mean (lawWith h (k r.1) r.2) φ]
    exact mean_congr _ fun r hr => ih r.1 (keep x t ht r hr)
end Pingo.Game
