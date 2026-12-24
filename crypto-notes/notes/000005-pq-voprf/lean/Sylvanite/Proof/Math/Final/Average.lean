import Sylvanite.Proof.Math.Final.Core
import Sylvanite.Proof.Math.Oracle.Sim
/-! From statements under each fixed hash function to statements in a model that averages them. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final.Model
variable {Q : Type} {R : Q → Type} {M : Model Q R} {ok ok' : (∀ q, R q) → Prop} {α β γ : Type}

attribute [local instance] Average.prob

def Average.mono (A : M.Average ok) (h : ∀ H, ok H → ok' H) : M.Average ok' :=
  { A with hok := fun ω => h _ (A.hok ω) }

namespace Pointwise

theorem mono (h : M.Pointwise ok) (h' : ∀ H, ok H → ok' H) : M.Pointwise ok' :=
  h.map (·.mono h')

/-- The general form: a weighted sum of probabilities on the right. -/
theorem pr_le_sum (h : M.Pointwise ok) {ι : Type} (s : Finset ι) {B : ι → Type} {c : M.Prog α}
    {E : α → Prop} {d : ∀ i, M.Prog (B i)} {F : ∀ i, B i → Prop} {a : ι → ℝ≥0∞} {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ ∑ i ∈ s, a i * Pr ((M.at H e t).run (d i)) (F i) + ε) :
    Pr (M.run c) E ≤ ∑ i ∈ s, a i * Pr (M.run (d i)) (F i) + ε := by
  obtain ⟨A⟩ := h
  rw [A.avg]
  refine (lintegral_mono fun ω => hp _ (A.hok ω) _ (A.e ω) (A.t ω)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun i _ => (A.meas _ _).const_mul _]
  simp only [lintegral_const_mul _ (A.meas _ _), ← A.avg, le_refl]

theorem pr_le_const (h : M.Pointwise ok) {c : M.Prog α} {E : α → Prop} {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ ε) : Pr (M.run c) E ≤ ε := by
  obtain ⟨A⟩ := h
  rw [A.avg]
  refine (lintegral_mono fun ω => hp _ (A.hok ω) _ (A.e ω) (A.t ω)).trans ?_
  simp

theorem pr_le_mul (h : M.Pointwise ok) {c : M.Prog α} {E : α → Prop} {c' : M.Prog β}
    {E' : β → Prop} {a ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ a * Pr ((M.at H e t).run c') E' + ε) :
    Pr (M.run c) E ≤ a * Pr (M.run c') E' + ε := by
  simpa using h.pr_le_sum (ι := Unit) Finset.univ (B := fun _ => β) (d := fun _ => c')
    (F := fun _ => E') (a := fun _ => a) (ε := ε) (by simpa using hp)

theorem pr_le (h : M.Pointwise ok) {c : M.Prog α} {E : α → Prop} {c' : M.Prog β} {E' : β → Prop}
    {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ Pr ((M.at H e t).run c') E' + ε) :
    Pr (M.run c) E ≤ Pr (M.run c') E' + ε := by
  simpa using h.pr_le_mul (a := 1) (c := c) (E := E) (c' := c') (E' := E') (ε := ε)
    (by simpa using hp)

theorem pr_le_add (h : M.Pointwise ok) {c : M.Prog α} {E : α → Prop} {c' : M.Prog β}
    {E' : β → Prop} {c'' : M.Prog γ} {E'' : γ → Prop} {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E ≤ Pr ((M.at H e t).run c') E' + Pr ((M.at H e t).run c'') E'' + ε) :
    Pr (M.run c) E ≤ Pr (M.run c') E' + Pr (M.run c'') E'' + ε := by
  obtain ⟨A⟩ := h
  rw [A.avg, A.avg c', A.avg c'']
  refine (lintegral_mono fun ω => hp _ (A.hok ω) _ (A.e ω) (A.t ω)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_right _ (A.meas _ _)]

theorem pr_eq (h : M.Pointwise ok) {c : M.Prog α} {E : α → Prop} {c' : M.Prog β} {E' : β → Prop}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Pr ((M.at H e t).run c) E = Pr ((M.at H e t).run c') E') :
    Pr (M.run c) E = Pr (M.run c') E' := by
  obtain ⟨A⟩ := h
  rw [A.avg, A.avg c']
  exact lintegral_congr fun ω => hp _ (A.hok ω) _ _ _

theorem close (h : M.Pointwise ok) {c c' : M.Prog α} {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Close ε ((M.at H e t).run c) ((M.at H e t).run c')) : Close ε (M.run c) (M.run c') :=
  fun E => ⟨h.pr_le fun H hH τ e t => (hp H hH τ e t E).1,
    h.pr_le fun H hH τ e t => (hp H hH τ e t E).2⟩

theorem run_eq (h : M.Pointwise ok) {c c' : M.Prog α}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      (M.at H e t).run c = (M.at H e t).run c') : M.run c = M.run c' :=
  close_zero (h.close fun H hH τ e t E => by rw [hp H hH τ e t]; simp)

/-- Identical until bad, where `bad` is an event of a third program. -/
theorem close_bad_add (h : M.Pointwise ok) {c c' : M.Prog α} {c'' : M.Prog β} {bad : β → Prop}
    {ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Close (Pr ((M.at H e t).run c'') bad + ε) ((M.at H e t).run c) ((M.at H e t).run c')) :
    Close (Pr (M.run c'') bad + ε) (M.run c) (M.run c') := fun E =>
  ⟨(h.pr_le_add fun H hH τ e t => ((hp H hH τ e t E).1).trans_eq (add_assoc ..).symm).trans_eq
      (add_assoc ..),
    (h.pr_le_add fun H hH τ e t => ((hp H hH τ e t E).2).trans_eq (add_assoc ..).symm).trans_eq
      (add_assoc ..)⟩

theorem close_bad (h : M.Pointwise ok) {c c' : M.Prog α} {c'' : M.Prog β} {bad : β → Prop}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      Close (Pr ((M.at H e t).run c'') bad) ((M.at H e t).run c) ((M.at H e t).run c')) :
    Close (Pr (M.run c'') bad) (M.run c) (M.run c') := by
  simpa using h.close_bad_add (ε := 0) (c := c) (c' := c') (c'' := c'') (bad := bad)
    (by simpa using hp)

/-- The probability of `true`. -/
theorem true_le (h : M.Pointwise ok) {c c' : M.Prog Bool} {a ε : ℝ≥0∞}
    (hp : ∀ H, ok H → ∀ (τ : Type) (e : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ),
      (M.at H e t).run c true ≤ a * (M.at H e t).run c' true + ε) :
    M.run c true ≤ a * M.run c' true + ε := by
  simpa only [pr_true_eq] using h.pr_le_mul (c := c) (c' := c') (E := (· = true))
    (E' := (· = true)) (a := a) (ε := ε) (by simpa only [pr_true_eq] using hp)

end Pointwise

end Sylvanite.Final.Model
