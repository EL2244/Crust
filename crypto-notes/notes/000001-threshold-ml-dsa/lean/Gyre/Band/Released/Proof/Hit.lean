import Gyre.Band.Released.Proof.Run
import Gyre.Band.Released.Proof.Count
/-! # A forged signature of an unopened attempt is a guess -/
noncomputable section
namespace Gyre.Band.Released
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online hiding Shown Forger Starts attempt game
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {f : AnswersOf Shown} {τ : ℕ}

/-- The run ends with the signature of attempt `τ`, whose mask is shut. -/
def hit (τ : ℕ) : Last := fun o es => ind (∃ e ∈ es[τ]?, ¬ e.opened ∧ e.msg = o.1 ∧ e.sig = some o.2)

theorem openAt_other {i : ℕ} (hi : i ≠ τ) (es : List Entry) (e' : Entry) :
    openAt i (es.set τ e') = ((openAt i es).1, (openAt i es).2.set τ e') ∧ (openAt i es).2[τ]? = es[τ]? := by
  unfold openAt
  rw [List.getElem?_set_ne hi.symm]
  cases es[i]? with
  | none => exact ⟨rfl, rfl⟩
  | some e => exact ⟨congrArg _ (List.set_comm _ _ hi.symm), List.getElem?_set_ne hi⟩

theorem openAt_self {e : Entry} {es : List Entry} (he : es[τ]? = some e) :
    (openAt τ es).2[τ]? = some { e with opened := true } := by
  unfold openAt
  rw [he]
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 he).1

theorem hit_opened (p : Steps) (es : List Entry) (e : Entry) (he : es[τ]? = some e) (ho : e.opened) :
    value f (hit τ) p es = 0 := by
  induction p generalizing es e with
  | ret o => exact ind_neg fun ⟨x, hx, hn, _⟩ => hn (by rw [he] at hx; cases hx; exact ho)
  | draw p k ih => simp only [value, ih _ es e he ho, mean_const]
  | ask x k ih =>
    have lt := (List.getElem?_eq_some_iff.1 he).1
    rcases x with y | x | i; · exact y.elim
    · exact le_antisymm (mean_le _ fun r _ => (ih _ _ e ((List.getElem?_append_left lt).trans he) ho).le) zero_le
    · by_cases hi : i = τ
      · subst hi
        exact ih _ _ _ (openAt_self he) rfl
      · exact ih _ _ e ((openAt_other hi es e).2.trans he) ho

/-- After attempt `τ`, the run reads nothing more of it until its mask is asked for. -/
theorem hit_after {e : Entry} (e' : Entry) (p : Steps) (es : List Entry) (he : es[τ]? = some e) :
    value f (hit τ) p es ≤ value f (fun o _ => ind (e.sig = some o.2)) p (es.set τ e') := by
  induction p generalizing es with
  | ret o => exact ind_mono fun ⟨x, hx, _, _, hs⟩ => by rw [he] at hx; cases hx; exact hs
  | draw p k ih => exact mean_mono p fun b _ => ih b es he
  | ask x k ih =>
    have lt := (List.getElem?_eq_some_iff.1 he).1
    rcases x with y | x | i; · exact y.elim
    · simp only [value, List.length_set]
      refine mean_mono _ fun r _ => (ih _ _ ((List.getElem?_append_left lt).trans he)).trans_eq ?_
      rw [List.set_append_left _ _ lt]
    · by_cases hi : i = τ
      · subst hi
        exact (hit_opened _ _ _ (openAt_self he) rfl).le.trans zero_le
      · obtain ⟨e1, e2⟩ := openAt_other hi es e'
        simp only [value, e1]
        exact ih _ _ (e2.trans he)

/-- A run ends with one signature. -/
theorem tsum_value (p : Steps) (es : List Entry) : ∑' σ : Sig, value f (fun o _ => ind (some σ = some o.2)) p es ≤ 1 := by
  induction p generalizing es with
  | ret o =>
    simp only [value]
    rw [tsum_eq_single o.2 fun σ h => ind_neg fun e => h (Option.some.inj e)]
    exact ind_le_one _
  | draw p k ih => simp only [value]; rw [tsum_mean]; exact mean_le p fun b _ => ih b es
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · simp only [value]; rw [tsum_mean]; exact mean_le _ fun r _ => ih _ _
    · exact ih _ _

theorem hit_le {ε : ℝ≥0∞} (hf : ∀ j d m (g : Early → Sig → ℝ≥0∞), (∀ x, ∑' σ, g x σ ≤ 1) →
      mean (f j d m) (fun r => r.2.elim 0 (g (early r.1))) ≤ ε) (p : Steps) (es : List Entry) (hl : es.length ≤ τ) :
    value f (hit τ) p es ≤ ε := by
  induction p generalizing es with
  | ret o => exact (ind_neg fun ⟨x, hx, _⟩ => by rw [List.getElem?_eq_none hl] at hx; cases hx).le.trans zero_le
  | draw p k ih => exact mean_le p fun b _ => ih b es hl
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · by_cases e : es.length = τ
      · subst e
        let blank : Entry := ⟨[], (0, none, none), none, false⟩
        refine le_trans (mean_mono _ fun r _ => ?_) (hf _ x.1 x.2
          (fun y σ => value f (fun o _ => ind (some σ = some o.2)) (k y) (es ++ [blank])) fun y => tsum_value _ _)
        refine (hit_after blank _ _ List.getElem?_concat_length).trans ?_
        rw [show (es ++ [(⟨x.2, r.1, r.2, false⟩ : Entry)]).set es.length blank = es ++ [blank] by simp]
        obtain ⟨y, _ | σ⟩ := r
        · exact value_le (fun _ _ => (ind_neg (by simp)).le) _ _
        · exact le_rfl
      · exact mean_le _ fun r _ => ih _ _ (by simp; omega)
    · exact ih _ _ (by rwa [length_openAt])
end Gyre.Band.Released
