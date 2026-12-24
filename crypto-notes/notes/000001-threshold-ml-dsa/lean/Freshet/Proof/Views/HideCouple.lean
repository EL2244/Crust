import Freshet.Proof.Views.HideNamed
/-! # Two runs related until a bad state

Two hosts on different states, related call by call: from related states the answers agree and the states stay related,
unless the second host reaches a bad state, after which anything may happen but the state stays bad. Then the two runs
of any program are coupled in the same way (`coupled_run_bad`), so a test of the first run is at most a test of the
second that dominates it on related ends and is at least the first's on bad ends. Unlike
`Common.mean_lawWith_until_bad` the two hosts need not share a state, and unlike the copy in the core's proofs the
answers need not agree at a call that reaches the bad state. -/
noncomputable section
namespace Freshet.Views
open Common Classical
open scoped ENNReal

section
variable {Q α σ τ : Type} {R : Q → Type}

theorem mean_le_mean_of_forall {β γ : Type} (p : PMF β) (p' : PMF γ) {F : β → ℝ≥0∞} {F' : γ → ℝ≥0∞}
    (h : ∀ a ∈ p.support, ∀ b ∈ p'.support, F a ≤ F' b) : mean p F ≤ mean p' F' := by
  refine mean_le _ fun a ha => ?_
  calc F a = mean p' (fun _ => F a) := (mean_const _ _).symm
    _ ≤ mean p' F' := mean_mono _ fun b hb => h a ha b hb

/-- **Related until bad**, for whole runs. -/
theorem coupled_run_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : τ → Prop)
    (step : ∀ x s t, Rel s t → ¬ Bad t →
      Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r'.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : τ} (hst : Rel s t ∨ Bad t) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a =>
    intro F F' _ hF
    simp only [lawWith, mean_pure, one_mul, add_zero]
    rcases hst with hr | hb
    · exact hF _ _ (Or.inl ⟨rfl, hr⟩)
    · exact hF _ _ (Or.inr hb)
  | draw l k ih =>
    intro F F' h1 hF
    simp only [lawWith, mean_bind, one_mul, add_zero]
    exact mean_mono l fun b _ => by simpa using ih b hst F F' h1 hF
  | ask x k ih =>
    intro F F' h1 hF
    simp only [one_mul, add_zero]
    by_cases hb : Bad t
    · have bad_end : ∀ r ∈ (lawWith h' (.ask x k) t).support, Bad r.2 := lawWith_inv (Inv := Bad) stays _ hb
      exact mean_le_mean_of_forall _ _ fun a _ b hb' => hF a b (Or.inr (bad_end b hb'))
    · have hr : Rel s t := hst.resolve_right hb
      simp only [lawWith, mean_bind]
      have c := step x s t hr hb (fun r => mean (lawWith h (k r.1) r.2) F)
        (fun r' => mean (lawWith h' (k r'.1) r'.2) F') (fun r => mean_le_one _ fun r => h1 r) fun r r' hrr => by
          rcases hrr with ⟨e, c⟩ | c
          · have := ih r.1 (s := r.2) (t := r'.2) (Or.inl c) F F' h1 hF
            rw [e] at this ⊢; simpa using this
          · have bad_end : ∀ b ∈ (lawWith h' (k r'.1) r'.2).support, Bad b.2 := lawWith_inv (Inv := Bad) stays _ c
            exact mean_le_mean_of_forall _ _ fun a _ b hb' => hF a b (Or.inr (bad_end b hb'))
      simpa using c

/-- On every path under the host `h`, each call satisfies `WF` at the state where it is made. -/
def AllWF (h : (x : Q) → σ → PMF (R x × σ)) (WF : (x : Q) → σ → Prop) : Prog Q R α → σ → Prop
  | .ret _, _ => True
  | .draw l k, s => ∀ b ∈ l.support, AllWF h WF (k b) s
  | .ask x k, s => WF x s ∧ ∀ r ∈ (h x s).support, AllWF h WF (k r.1) r.2

/-- **Related until bad**, for runs whose calls are well formed under the first host. -/
theorem coupled_run_bad_wf {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : τ → Prop) (WF : (x : Q) → σ → Prop)
    (step : ∀ x s t, Rel s t → ¬ Bad t → WF x s →
      Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r'.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : τ}
    (hwf : AllWF h WF p s) (hst : Rel s t ∨ Bad t) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a =>
    intro F F' _ hF
    simp only [lawWith, mean_pure, one_mul, add_zero]
    rcases hst with hr | hb
    · exact hF _ _ (Or.inl ⟨rfl, hr⟩)
    · exact hF _ _ (Or.inr hb)
  | draw l k ih =>
    intro F F' h1 hF
    simp only [lawWith, mean_bind, one_mul, add_zero]
    refine mean_mono l fun b hb => ?_
    simpa using ih b (hwf b hb) hst F F' h1 hF
  | ask x k ih =>
    intro F F' h1 hF
    simp only [one_mul, add_zero]
    by_cases hb : Bad t
    · have bad_end : ∀ r ∈ (lawWith h' (.ask x k) t).support, Bad r.2 := lawWith_inv (Inv := Bad) stays _ hb
      exact mean_le_mean_of_forall _ _ fun a _ b hb' => hF a b (Or.inr (bad_end b hb'))
    · have hr : Rel s t := hst.resolve_right hb
      simp only [lawWith, mean_bind]
      have c := step x s t hr hb hwf.1 (fun r => if r ∈ (h x s).support then mean (lawWith h (k r.1) r.2) F else 0)
        (fun r' => mean (lawWith h' (k r'.1) r'.2) F') (fun r => by
          split_ifs
          · exact mean_le_one _ fun r => h1 r
          · exact zero_le_one) fun r r' hrr => by
          split_ifs with hmem
          · rcases hrr with ⟨e, c⟩ | c
            · have := ih r.1 (hwf.2 r hmem) (Or.inl c) F F' h1 hF
              rw [e] at this ⊢; simpa using this
            · have bad_end : ∀ b ∈ (lawWith h' (k r'.1) r'.2).support, Bad b.2 := lawWith_inv (Inv := Bad) stays _ c
              exact mean_le_mean_of_forall _ _ fun a _ b hb' => hF a b (Or.inr (bad_end b hb'))
          · exact zero_le
      refine le_trans (mean_mono _ fun r hr => ?_) (by simpa using c)
      rw [if_neg ((PMF.mem_support_iff _ _).1 hr)]
end
end Freshet.Views
