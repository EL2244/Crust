import Common.Tools.Coupled
/-! # Two hosts that answer alike until the first is lost -/
noncomputable section
namespace Graupel.Keygen.Whole.Mirror
open Classical Function Common
open scoped ENNReal
variable {Q α β γ α' β' σ τ : Type} {R : Q → Type}

/-- Each value of the first law is related to every value. -/
theorem of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean p F = mean p' (fun _ => mean p F) := (mean_const _ _).symm
    _ ≤ mean p' F' := mean_mono p' fun b _ => mean_le p fun a ha => hF a b (h a ha b)
/-- A property of all values of the first law may be added to the relation. -/
theorem with_left {Rel : α → β → Prop} {I : α → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p')
    (h : ∀ a ∈ p.support, I a) : Coupled (fun a b => I a ∧ Rel a b) 1 0 p p' := fun F F' h1 hF => by
  refine le_trans (mean_mono p fun a ha => ?_) (c (fun a => if I a then F a else 0) F' (fun a => ?_) fun a b r => ?_)
  · rw [if_pos (h a ha)]
  · split_ifs; exacts [h1 a, zero_le_one]
  · split_ifs with i; exacts [hF a b ⟨i, r⟩, zero_le]
/-- One first draw for both sides. -/
theorem bind_same {Rel : α → β → Prop} (p : PMF γ) {f : γ → PMF α} {f' : γ → PMF β}
    (h : ∀ c ∈ p.support, Coupled Rel 1 0 (f c) (f' c)) : Coupled Rel 1 0 (p.bind f) (p.bind f') := by
  simpa using (with_left (Coupled.refl p) fun c hc => hc).bind (f := f) (f' := f') fun c c' e => e.2 ▸ h c e.1
theorem map_same {Rel : α → β → Prop} (p : PMF γ) {f : γ → α} {f' : γ → β}
    (h : ∀ c ∈ p.support, Rel (f c) (f' c)) : Coupled Rel 1 0 (p.map f) (p.map f') :=
  bind_same p fun c hc => Coupled.pure (h c hc)
/-- Let a lost state of the first host stay lost, and let related states give equal answers and related states unless the
first is lost. Then the same holds for whole runs. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Lost : σ → Prop} {Rel : σ → τ → Prop}
    (stays : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (step : ∀ x s t, Rel s t → Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih => exact bind_same l fun b _ => ih b hs
  | ask x k ih =>
    have := (step x s t hs).bind (Rel₂ := fun r r' => Lost r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2)
      (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        obtain e | ⟨e1, e2⟩ := e
        · exact of_left _ fun a ha _ => .inl (lawWith_inv stays _ e a ha)
        · rw [← e1]; exact ih r.1 e2
    simpa [lawWith] using this
end Graupel.Keygen.Whole.Mirror
