import Gyre.Online.Released.Proof.Run
import Gyre.Online.Proof.LawRound
import Common.Tools.Ring
/-! # A forged signature of an unopened attempt explains the planted sample -/
noncomputable section
namespace Gyre.Online.Released
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal
variable {f f' : Answers} {τ : ℕ}

/-- The run ends with the signature of attempt `τ`, whose mask is shut. -/
def hit (τ : ℕ) : Last := fun o es => ind (∃ e ∈ es[τ]?, ¬ e.opened ∧ e.msg = o.1 ∧ e.sig = some o.2)
/-- The test of the distinguisher. -/
def found (A : Mat) (b : Vec 6 Fq) (τ : ℕ) : Last := fun o es =>
  ind (∃ x ∈ es[τ]?, ¬ x.opened ∧ Near A b (implied x.shown.1 o.2.z))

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

/-- After attempt `τ`, the two runs show the same until its mask is asked for. -/
theorem hit_after {A : Mat} {b : Vec 6 Fq} (hf : ∀ j, τ < j → f' j = f j) {e e' : Entry} (ho : ¬ e'.opened)
    (hn : ∀ σ, e.sig = some σ → Near A b (implied e'.shown.1 σ.z)) (p : Steps) (es : List Entry) (he : es[τ]? = some e) :
    value f (hit τ) p es ≤ value f' (found A b τ) p (es.set τ e') := by
  induction p generalizing es with
  | ret o =>
    refine ind_mono fun ⟨x, hx, _, _, hs⟩ => ⟨e', ?_, ho, hn _ ?_⟩
    · simp [(List.getElem?_eq_some_iff.1 he).1]
    · rw [he] at hx; cases hx; exact hs
  | draw p k ih => exact mean_mono p fun b _ => ih b es he
  | ask x k ih =>
    have lt := (List.getElem?_eq_some_iff.1 he).1
    rcases x with y | x | i; · exact y.elim
    · simp only [value, List.length_set, hf _ lt]
      refine mean_mono _ fun r _ => (ih _ _ ((List.getElem?_append_left lt).trans he)).trans_eq ?_
      rw [List.set_append_left _ _ lt]
    · by_cases hi : i = τ
      · subst hi
        exact (hit_opened _ _ _ (openAt_self he) rfl).le.trans zero_le
      · obtain ⟨e1, e2⟩ := openAt_other hi es e'
        simp only [value, e1]
        exact ih _ _ (e2.trans he)

theorem near_own (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (v : View) {m : Pair} (hm : InRange m) :
    Near A (maskSample A m) (implied v (signature A t ct c v m.1).z) := by
  have e : implied v (signature A t ct c v m.1).z = modq m.1 := funext fun i => by simp [implied, signature, modq]
  rw [e]
  refine ⟨(size_centred_modq _).trans (size_le_iff.2 fun i => by have := hm.1 i; omega), ?_⟩
  have e2 : A.app (modq m.1) - maskSample A m = modq m.2 := by simp [maskSample, image, modq_neg]
  rw [e2]
  exact (size_centred_modq _).trans (size_le_iff.2 fun k => by have := hm.2 k; omega)

variable (H : Bytes → Out) (A : Mat) (s : Pair) (pk : PK)
/-- The real answers, and those with `b` planted in attempt `τ`. -/
def real : Answers := fun _ d m => law (attempt (fixedHash H) A s d (muOf H pk m))
def planted (τ : ℕ) (b : Vec 6 Fq) : Answers := fun j d m => if j = τ then
  (law (view (fixedHash H) A s b d (muOf H pk m))).map fun x => ((x.1, none), none) else real H A s pk j d m

theorem hit_le (p : Steps) (es : List Entry) (hl : es.length ≤ τ) : value (real H A s pk) (hit τ) p es ≤
    mean masks fun m => value (planted H A s pk τ (maskSample A m)) (found A (maskSample A m) τ) p es := by
  induction p generalizing es with
  | ret o => exact (ind_neg fun ⟨x, hx, _⟩ => by rw [List.getElem?_eq_none hl] at hx; cases hx).le.trans zero_le
  | draw p k ih => exact (mean_mono p fun b _ => ih b es hl).trans_eq (mean_comm _ _ _)
  | ask x k ih =>
    rcases x with y | x | i; · exact y.elim
    · by_cases e : es.length = τ
      · subst e
        simp only [value, real, planted, if_true, law_attempt, law_view, mean_bind, mean_map, mean_pure]
        refine mean_mono _ fun m hm => mean_mono _ fun xi _ => mean_mono _ fun u _ => ?_
        have v : (tryOut H A s x.1 (muOf H pk x.2) m xi u).1.1 = viewOf A s (maskSample A m) x.1 xi u
            (cOf H (muOf H pk x.2) (rounded x.1 (scaled A xi (maskSample A m) u) u)) := by
          unfold tryOut; dsimp only; split_ifs <;> rfl
        rw [← v]
        refine (hit_after (f := real H A s pk) (f' := planted H A s pk es.length (maskSample A m)) (A := A) (b := maskSample A m)
          (e' := ⟨x.2, ((tryOut H A s x.1 (muOf H pk x.2) m xi u).1.1, none), none, false⟩)
          (fun j hj => by funext d m; simp only [planted, if_neg hj.ne']) (by simp) (fun σ hσ => ?_) _ _
          List.getElem?_concat_length).trans_eq (by simp)
        rw [v]
        unfold tryOut at hσ
        dsimp only at hσ ⊢
        split_ifs at hσ
        obtain rfl := Option.some.inj hσ
        exact near_own A _ _ _ _ (inRange_of_mem hm)
      · simp only [value, planted, if_neg e]
        exact (mean_mono _ fun r _ => ih _ _ (by simp; omega)).trans_eq (mean_comm _ _ _)
    · exact ih _ _ (by rwa [length_openAt])

end Gyre.Online.Released
