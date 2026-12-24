import Common.Tools.Coupled
import Common.Tools.OracleTable
/-! # Two hosts related until a bad state

A game and its simulation often agree call by call, up to a relation between their states, until the simulation meets
an event that it marks as bad. This file states that step for hosts on different states, in the form of
`Common.mean_lawWith_until_bad`. -/
noncomputable section
namespace Freshet.Tools
open Common Classical
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

/-- **Related until bad.** From related states, each call of the first host is coupled exactly to a call of the second that
gives the same answer and related states, or a bad state of the second; bad states stay bad. Then a test of the first run
is at most a test of the second run that dominates it on related states, plus the chance that the second run ends bad. -/
theorem mean_lawWith_rel_until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : τ → Prop)
    (step : ∀ x s t, Rel s t → ¬ Bad t →
      Coupled (fun r r' => r.1 = r'.1 ∧ (Rel r.2 r'.2 ∨ Bad r'.2)) 1 0 (h x s) (h' x t))
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (hF : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t))
    (p : Prog Q R α) {s : σ} {t : τ} (hst : Rel s t ∨ Bad t) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p t) fun r => F' r + ind (Bad r.2) := by
  induction p generalizing s t with
  | ret a =>
    simp only [lawWith, mean_pure]
    rcases hst with hr | hb
    · exact (hF a s t hr).trans le_self_add
    · exact (h1 _).trans ((ind_pos hb).symm.le.trans le_add_self)
  | draw l k ih =>
    simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b hst
  | ask x k ih =>
    by_cases hb : Bad t
    · have bad_end : ∀ r ∈ (lawWith h' (.ask x k) t).support, Bad r.2 := lawWith_inv (Inv := Bad) stays _ hb
      exact (mean_le_one _ fun r => h1 r).trans
        (le_mean _ fun r hr => (ind_pos (bad_end r hr)).symm.le.trans le_add_self)
    · have hr : Rel s t := hst.resolve_right hb
      simp only [lawWith, mean_bind]
      have c := step x s t hr hb (fun r => mean (lawWith h (k r.1) r.2) F)
        (fun r' => mean (lawWith h' (k r'.1) r'.2) fun r => F' r + ind (Bad r.2))
        (fun r => mean_le_one _ fun r => h1 r) fun r r' ⟨e, c⟩ => by
          have := ih r.1 (s := r.2) (t := r'.2) c; rw [e] at this ⊢; exact this
      simpa using c
end Freshet.Tools

namespace Freshet.Tools
open Common Classical
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

/-- **Related until bad, with the bad states on the first side.** From related states that are not bad, each call of the
first host is coupled exactly to one of the second that gives the same answer and related states, or a bad state of the
first; bad states stay bad. Then a test of the first run, counted only where it ends well, is at most a test of the second
run that dominates it on related states. -/
theorem mean_lawWith_rel_until_bad_left {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : σ → Prop)
    (step : ∀ x s t, Rel s t → ¬ Bad s →
      Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (hF : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t))
    (p : Prog Q R α) {s : σ} {t : τ} (hst : Rel s t ∨ Bad s) :
    mean (lawWith h p s) (fun r => F r * ind (¬ Bad r.2)) ≤ mean (lawWith h' p t) F' := by
  induction p generalizing s t with
  | ret a =>
    simp only [lawWith, mean_pure]
    by_cases hb : Bad s
    · simp [ind_neg (not_not.2 hb)]
    · rw [ind_pos hb, mul_one]; exact hF a s t (hst.resolve_right hb)
  | draw l k ih =>
    simp only [lawWith, mean_bind]; exact mean_mono l fun b _ => ih b hst
  | ask x k ih =>
    by_cases hb : Bad s
    · have bad_end : ∀ r ∈ (lawWith h (.ask x k) s).support, Bad r.2 := lawWith_inv (Inv := Bad) stays _ hb
      calc mean (lawWith h (.ask x k) s) (fun r => F r * ind (¬ Bad r.2))
          = mean (lawWith h (.ask x k) s) (fun _ => 0) := by
            unfold mean; congr 1; funext r
            by_cases hr : r ∈ (lawWith h (.ask x k) s).support
            · dsimp only; rw [ind_neg (not_not.2 (bad_end r hr)), mul_zero, mul_zero]
            · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr]; simp
        _ ≤ _ := by simp [mean_const]
    · have hr : Rel s t := hst.resolve_right hb
      simp only [lawWith, mean_bind]
      have c := step x s t hr hb (fun r => mean (lawWith h (k r.1) r.2) fun r => F r * ind (¬ Bad r.2))
        (fun r' => mean (lawWith h' (k r'.1) r'.2) F')
        (fun r => mean_le_one _ fun r => (mul_le_of_le_one_right' (ind_le_one _)).trans (h1 r)) fun r r' c => by
          rcases c with ⟨e, c⟩ | c
          · have := ih r.1 (s := r.2) (t := r'.2) (.inl c); rw [e] at this ⊢; exact this
          · have bad_end : ∀ r0 ∈ (lawWith h (k r.1) r.2).support, Bad r0.2 := lawWith_inv (Inv := Bad) stays _ c
            have h0 : mean (lawWith h (k r.1) r.2) (fun r => F r * ind (¬ Bad r.2)) = 0 := by
              unfold mean; refine ENNReal.tsum_eq_zero.2 fun r0 => ?_
              by_cases hr0 : r0 ∈ (lawWith h (k r.1) r.2).support
              · dsimp only; rw [ind_neg (not_not.2 (bad_end r0 hr0))]; simp
              · rw [PMF.apply_eq_zero_iff _ _ |>.2 hr0]; simp
            rw [h0]; exact bot_le
      simpa using c

/-- The same with the whole test: at most the second run's test plus the chance that the first run ends bad. -/
theorem mean_lawWith_rel_until_bad_left' {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    (Rel : σ → τ → Prop) (Bad : σ → Prop)
    (step : ∀ x s t, Rel s t → ¬ Bad s →
      Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (h1 : ∀ r, F r ≤ 1) (hF : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t))
    (p : Prog Q R α) {s : σ} {t : τ} (hst : Rel s t ∨ Bad s) :
    mean (lawWith h p s) F ≤ mean (lawWith h' p t) F' + mean (lawWith h p s) (fun r => ind (Bad r.2)) := by
  calc mean (lawWith h p s) F
      ≤ mean (lawWith h p s) (fun r => F r * ind (¬ Bad r.2)) + mean (lawWith h p s) (fun r => ind (Bad r.2)) := by
        rw [← mean_add]
        refine mean_mono _ fun r _ => ?_
        by_cases hb : Bad r.2
        · rw [ind_pos hb]; exact (h1 r).trans le_add_self
        · rw [ind_neg hb, ind_pos hb, mul_one, add_zero]
    _ ≤ _ := by gcongr; exact mean_lawWith_rel_until_bad_left Rel Bad step stays h1 hF p hst
end Freshet.Tools

namespace Freshet.Tools
open Common Classical
open scoped ENNReal

/-- A property of every result of the first law may join the relation. -/
theorem Coupled.and_left {α β : Type} {R : α → β → Prop} {k ε : ℝ≥0∞} {p : PMF α} {p' : PMF β} (c : Coupled R k ε p p')
    {P : α → Prop} (hP : ∀ a ∈ p.support, P a) : Coupled (fun a b => R a b ∧ P a) k ε p p' := by
  intro F F' h1 h
  have e : mean p F = mean p fun a => if P a then F a else 0 := by
    unfold mean; congr 1; funext a
    by_cases ha : a ∈ p.support
    · dsimp only; rw [if_pos (hP a ha)]
    · rw [PMF.apply_eq_zero_iff _ _ |>.2 ha]; simp
  rw [e]
  refine c _ F' (fun a => by split <;> simp [h1]) fun a b r => ?_
  split
  · rename_i hp; exact h a b ⟨r, hp⟩
  · exact bot_le

/-- A property of the first result that fails with chance at most `ε` may join an exact coupling's relation, at error `ε`. -/
theorem Coupled.and_left_err {α β : Type} {R : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled R 1 0 p p')
    {Q : α → Prop} {ε : ℝ≥0∞} (hQ : mean p (fun a => ind (¬ Q a)) ≤ ε) : Coupled (fun a b => R a b ∧ Q a) 1 ε p p' := by
  intro F F' h1 h
  have c' := c (fun a => if Q a then F a else 0) F' (fun a => by split <;> simp [h1]) fun a b r => by
    split
    · rename_i hq; exact h a b ⟨r, hq⟩
    · exact bot_le
  simp only [one_mul, add_zero] at c'
  calc mean p F ≤ mean p (fun a => (if Q a then F a else 0) + ind (¬ Q a)) := mean_mono _ fun a _ => by
        by_cases q : Q a
        · rw [if_pos q, ind_neg (not_not.2 q), add_zero]
        · rw [if_neg q, ind_pos q, zero_add]; exact h1 a
    _ = mean p (fun a => if Q a then F a else 0) + mean p (fun a => ind (¬ Q a)) := mean_add _ _ _
    _ ≤ 1 * mean p' F' + ε := by rw [one_mul]; gcongr
end Freshet.Tools
