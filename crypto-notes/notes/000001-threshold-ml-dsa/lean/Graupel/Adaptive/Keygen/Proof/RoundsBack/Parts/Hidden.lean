import Graupel.Adaptive.Keygen.Proof.RoundsBack.Parts.Plan
import Graupel.Adaptive.Keygen.Proof.NetBack.Early
/-! # A cell of a table may be drawn early, beside any host -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Part.Hidden
open Classical Function Common
open scoped ENNReal
variable {Q Q' K σ τ α : Type} {R : Q → Type} {R' : Q' → Type} (μ : PMF K) (blank : σ → Prop) (put : σ → K → σ)

/-- The value G does not change in the mean if the empty cell is drawn. -/
def Even (G : σ → ℝ≥0∞) : Prop := ∀ s, blank s → G s = mean μ fun v => G (put s v)
/-- The same holds before each answer of the host g. -/
def Early (g : (x : Q) → σ → PMF (R x × σ)) : Prop :=
  ∀ x (G : R x × σ → ℝ≥0∞), (∀ a, Even μ blank put fun s => G (a, s)) → Even μ blank put fun s => mean (g x s) G
variable {μ blank put} {g : (x : Q) → σ → PMF (R x × σ)}
theorem Early.law (e : Early μ blank put g) (p : Prog Q R α) (G : α × σ → ℝ≥0∞) (even : ∀ a, Even μ blank put fun s => G (a, s)) :
    Even μ blank put fun s => mean (lawWith g p s) G := by
  induction p with
  | ret a => exact fun s b => (mean_pure ..).trans ((even a s b).trans (congrArg _ (funext fun _ => (mean_pure ..).symm)))
  | draw q k ih =>
    intro s b
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun y => ih y s b)
  | ask x k ih =>
    intro s b
    simp only [lawWith, mean_bind]
    exact e x (fun r => mean (lawWith g (k r.1) r.2) G) ih s b
theorem Early.under (e : Early μ blank put g) (k : (x : Q') → τ → Prog Q R (R' x × τ)) :
    Early μ (fun s : τ × σ => blank s.2) (fun s v => (s.1, put s.2 v)) (under g k) := fun x G even s b => by
  simp only [Common.under, mean_map]
  exact e.law (k x s.1) (fun r => G (r.1.1, r.1.2, r.2)) (fun a t b => even a.1 (a.2, t) b) s.2 b
section
variable {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (H : (x : Q) → σ → PMF (R x × σ)) (c : Z)
theorem early_both : Early (ν c) (fun s : Tab V × σ => s.1 c = none) (fun s v => (update s.1 c (some v), s.2))
    (Keygen.Links.both (ro ν) H) := by
  rintro (y | x) G even ⟨Y, z⟩ b <;> simp only [Keygen.Links.both, mean_map]
  swap
  · rw [mean_comm]; exact congrArg _ (funext fun r => even r.1 (Y, r.2) b)
  by_cases q : y = c
  · subst q
    rw [ro_none ν b, mean_map]
    exact congrArg _ (funext fun v => by rw [ro_some ν (update_self ..), mean_pure])
  rcases u : Y y with _ | w
  · have u' (v) : update Y c (some v) y = none := (update_of_ne q ..).trans u
    simp only [ro_none ν u, ro_none ν (u' _), mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun w => (even w (update Y y (some w), z) ((update_of_ne (Ne.symm q) ..).trans b)).trans ?_)
    simp only [update_comm q]
  · have u' (v) : update Y c (some v) y = some w := (update_of_ne q ..).trans u
    simp only [ro_some ν u, ro_some ν (u' _), mean_pure]
    exact even w (Y, z) b
/-- What an answer does to the table. -/
theorem both_step (x) (s : Tab V × σ) : ∀ r ∈ (Keygen.Links.both (ro ν) H x s).support, ∀ z,
    r.2.1 z = s.1 z ∨ x = .inl z ∧ s.1 z = none := fun r m z => by
  rcases x with y | x <;> obtain ⟨u, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  swap
  · exact .inl rfl
  obtain ⟨e, e'⟩ := mem_ro ν m'
  by_cases q : z = y
  · subst q
    rcases a : s.1 z with _ | v
    exacts [.inr ⟨rfl, rfl⟩, .inl (by dsimp only; rw [e, update_self, e' v a])]
  · exact .inl (by dsimp only; rw [e, update_of_ne q])
/-- A weight on the table that is even at each cell does not rise. -/
theorem both_risk (w : Tab V → ℝ≥0∞) (even : ∀ c Y, Y c = none → mean (ν c) (fun v => w (update Y c (some v))) ≤ w Y) (x) (s : Tab V × σ) :
    mean (Keygen.Links.both (ro ν) H x s) (fun r => w r.2.1) ≤ w s.1 := by
  rcases x with y | x <;> simp only [Keygen.Links.both, mean_map]
  swap
  · exact (mean_const ..).le
  rcases u : s.1 y with _ | v
  · rw [ro_none ν u, mean_map]; exact even y _ u
  · rw [ro_some ν u, mean_pure]
end
theorem under_risk {w : σ → ℝ≥0∞} (step : ∀ x s, mean (g x s) (fun r => w r.2) ≤ w s) (k : (x : Q') → τ → Prog Q R (R' x × τ)) (x) (s : τ × σ) :
    mean (under g k x s) (fun r => w r.2.2) ≤ w s.2 := by
  rw [under, mean_map]; exact NetBack.mean_risk g w step _ _
theorem under_inv {I : σ → Prop} (step : ∀ x s, I s → ∀ r ∈ (g x s).support, I r.2) (k : (x : Q') → τ → Prog Q R (R' x × τ)) (x) (s : τ × σ)
    (i : I s.2) : ∀ r ∈ (under g k x s).support, I r.2.2 := fun r m => by
  obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
  exact lawWith_inv step _ i y m'
/-- Each point of the left law of a coupling with no loss has a partner. -/
theorem partner {β : Type} {Rel : α → β → Prop} {p : PMF α} {q : PMF β} (e : Coupled Rel 1 0 p q) {a} (m : a ∈ p.support) : ∃ b, Rel a b := by
  by_contra n
  have := e (fun x => ind (x = a)) (fun _ => 0) (fun _ => ind_le_one _) fun x y r => (ind_neg fun f : x = a => n ⟨y, f ▸ r⟩).le
  rw [mean_ind_eq, mean_const, mul_zero, add_zero] at this
  exact (PMF.mem_support_iff ..).1 m (le_antisymm this zero_le)
end Graupel.Adaptive.Keygen.RoundsBack.Part.Hidden
