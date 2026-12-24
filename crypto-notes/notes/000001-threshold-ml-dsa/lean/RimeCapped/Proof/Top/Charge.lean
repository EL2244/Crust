import Common.Tools.Hybrid
import Common.Tools.Law
/-! # Rényi divergence of two hosts along a run, with the charge kept in the state -/
noncomputable section
namespace RimeCapped.Outer
open Classical Finset Function Common
open scoped ENNReal
variable {Q Q' α β γ σ τ : Type} {R : Q → Type} {R' : Q' → Type}
variable (g : (y : Q') → τ → PMF (R' y × τ)) (a : ℝ) (Inv : σ → Prop) (W : σ → ℝ≥0∞)

/-- The first program keeps the invariant, and the moment of the two programs, weighed by the charge that is left, is at most c. -/
def Priced (c : ℝ≥0∞) (p p' : Prog Q' R' (β × σ)) : Prop := ∀ t, (∀ r ∈ (lawWith g p t).support, Inv r.1.2) ∧
  renyiWith a (lawWith g p t) (lawWith g p' t) (fun r => W r.1.2) ≤ c
variable {g a Inv W} (ha : 1 < a)
include ha

theorem Priced.same {c : ℝ≥0∞} {p : Prog Q' R' (β × σ)} (h : Leaves (fun r => Inv r.2 ∧ W r.2 ≤ c) p) : Priced g a Inv W c p p :=
  fun t => ⟨fun r hr => (lawWith_leaves h t r hr).1,
    (renyiWith_self ha ..).le.trans (mean_le _ fun r hr => (lawWith_leaves h t r hr).2)⟩

theorem Priced.swap {c k : ℝ≥0∞} {l l' : PMF γ} {f : γ → Prog Q' R' (β × σ)} (hl : renyi a l l' ≤ k)
    (h : ∀ y ∈ l.support, Leaves (fun r => Inv r.2 ∧ W r.2 ≤ c) (f y)) :
    Priced g a Inv W (k * c) (sample l >>= f) (sample l' >>= f) := fun t => by
  rw [lawWith_sample_seq, lawWith_sample_seq]
  refine ⟨fun r hr => ?_, (renyiWith_bind ha ..).trans ?_⟩
  · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (lawWith_leaves (h y hy) t r hr).1
  · refine (renyiWith_mono_on ha _ _ (w' := fun _ => c) fun y hy => ((Priced.same ha (h y hy)) t).2).trans ?_
    rw [renyiWith_const]; gcongr

theorem Priced.serve {k k' : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : ∀ x s, Inv s → Priced g a Inv W (W s) (k x s) (k' x s))
    (p : Prog Q R α) : ∀ s, Inv s → Priced g a Inv W (W s) (p.serve k s) (p.serve k' s) := by
  induction p with
  | ret b => exact fun s hs => .same ha ⟨hs, le_rfl⟩
  | draw l f ih =>
    intro s hs t
    simp only [Prog.serve, lawWith_draw]
    refine ⟨fun r hr => ?_, (renyiWith_bind ha ..).trans ((renyiWith_self ha ..).le.trans (mean_le _ fun b _ => (ih b s hs t).2))⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b s hs t).1 r hr
  | ask x f ih =>
    intro s hs t
    simp only [Prog.serve, ← Prog.bind_eq, lawWith_seq]
    refine ⟨fun r hr => ?_, (renyiWith_bind ha ..).trans (le_trans (renyiWith_mono_on ha _ _ fun u hu => ?_) (h x s hs t).2)⟩
    · obtain ⟨u, hu, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      exact (ih _ _ ((h x s hs t).1 u hu) _).1 r hr
    · exact (ih _ _ ((h x s hs t).1 u hu) _).2

/-- With charges of at least 1, the runs with one last step have a moment of at most c. -/
theorem Priced.renyi_le {c : ℝ≥0∞} {p p' : Prog Q' R' (β × σ)} (h : Priced g a Inv W c p p') (hW : ∀ s, 1 ≤ W s)
    (f : β × σ → Prog Q' R' γ) (t : τ) : renyi a (lawWith g (p >>= f) t) (lawWith g (p' >>= f) t) ≤ c := by
  rw [lawWith_seq, lawWith_seq]
  refine (renyi_bind_left ha ..).trans ?_
  rw [renyi_eq_with]
  exact (renyiWith_mono_on ha _ _ fun r _ => hW _).trans (h t).2
end RimeCapped.Outer
