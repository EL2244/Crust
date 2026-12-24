import Common.Threshold.Proof.Hierarchy
import Common.Threshold.Statement.Excuse
/-! # When a log excuses nothing

A key stays where it is while too few parties agree to move it, and a message that no party took part in is excused at
no level. These lemmas hold for each model whose committees bear fewer corrupt parties than their threshold. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (w : Log S)

/-- In a committee within the bound, if no party meets `P`, the corrupt parties are not enough. -/
theorem not_enough (hM : ∀ c B, M.tolerates c B → #B < c.T) {h : Holding τ} (hfit : M.Fit w h) {P : τ.Card → Prop}
    (hP : ∀ c, ¬ P c) : ¬ M.Enough w h P := by
  intro e
  have := hM _ _ hfit
  unfold Model.Enough at e
  simp only [hP, false_or] at e
  omega
/-- A message that no party took part in, under a holding within the bound, is excused at no level. -/
theorem not_trivial (hM : ∀ c B, M.tolerates c B → #B < c.T) {h : Holding τ} (hfit : M.Fit w h) {m : τ.Msg}
    {did : τ.Card → Request τ → Prop} (hd : ∀ c r, r.share = h → r.msg = m → ¬ did c r) (x : Bool) (level : Fin 5) :
    ¬ M.Trivial w did x h m level := by
  fin_cases level
  · rintro ⟨r, ⟨a, b⟩, c, -, d⟩; exact hd c r a b d
  · exact not_enough M w hM hfit fun c ⟨r, ⟨a, b⟩, d⟩ => hd c r a b d
  · rintro ⟨r, ⟨a, b⟩, e⟩; exact not_enough M w hM hfit (fun c => hd c r a b) e
  · rintro ⟨r, ⟨a, b⟩, e, -⟩; exact not_enough M w hM hfit (fun c => hd c r a b) e
  · rintro ⟨r, ⟨a, b⟩, e, -⟩; exact not_enough M w hM hfit (fun c => hd c r a b) e
/-- A key whose move is never agreed stays with its first committee. -/
theorem reach_eq {s : Bool} {h₀ h : Holding τ} (hA : ∀ new, ¬ M.Agreed w s h₀ new) (hr : M.Reach w s h₀ h) : h = h₀ := by
  induction hr with
  | first => rfl
  | next _ a ih => subst ih; exact absurd a (hA _)
theorem line_eq {s : Bool} {h₀ h : Holding τ} (hA : ∀ new, ¬ M.Agreed w s h₀ new) (hl : M.Line w s h₀ h) : h = h₀ :=
  reach_eq M w hA (Model.Line.reach M w hl)
/-- With no resharing of a holding within the bound, no move of it is agreed. -/
theorem not_agreed_of_fit (hM : ∀ c B, M.tolerates c B → #B < c.T) {h : Holding τ} (hfit : M.Fit w h)
    (hw : ∀ i run new aux, ¬ w.Started i run (.reshare h new aux)) (s : Bool) (new : Committee τ) : ¬ M.Agreed w s h new := by
  rintro ⟨aux, a⟩
  cases s with
  | false => obtain ⟨c, -, i, -, run, hr⟩ := a; exact hw _ _ _ _ hr
  | true => exact not_enough M w hM hfit (fun c ⟨i, _, run, hr⟩ => hw _ _ _ _ hr) a
/-- A key that was born, whose committee is within the bound and whose move is never agreed, is protected. -/
theorem protects_of {s : Bool} {h : Holding τ} (hb : w.Born h) (hfit : M.Fit w h) (hA : ∀ new, ¬ M.Agreed w s h new) :
    M.Protects w s h := ⟨hb, fun _ hr => reach_eq M w hA hr ▸ hfit⟩
/-- Under such a key, a message in which no party took part is new at each level and in each way of counting. -/
theorem new_of (hM : ∀ c B, M.tolerates c B → #B < c.T) {f : Forgery τ} {level : Fin 5} (hfit : M.Fit w f.origin)
    (hA : ∀ new, ¬ M.Agreed w (strictAt level) f.origin new) {did : τ.Card → Request τ → Prop}
    (hd : ∀ c r, r.share = f.origin → r.msg = f.msg → ¬ did c r) (x : Bool) : M.New w did x level f := fun _ hl =>
  line_eq M w hA hl ▸ not_trivial M w hM hfit hd x level

theorem key_stays : KeyStays := by
  intro τ O RO S M w h i strict hM hb hw hfit
  refine protects_of M _ ?_ hfit (not_agreed_of_fit M _ hM hfit (fun j run new aux ⟨o, n, hs⟩ => ?_) strict)
  · rcases hb with hb | ⟨c, hc, j, hj, run, aux, ⟨o, n, h1⟩, x, o', n', h2, h3⟩
    · exact Or.inl hb
    · exact Or.inr ⟨c, hc, j, hj, run, aux, ⟨o, n, List.mem_cons_of_mem _ h1⟩, x, o', n', List.mem_cons_of_mem _ h2, h3⟩
  · rcases List.mem_cons.mp hs with e | e
    · cases e
    · exact hw j run new aux ⟨o, n, e⟩

theorem one_consent_moves_nothing : OneConsentMovesNothing := by
  intro τ O RO S M w h i m s did x level hl one few hd
  have hs : strictAt level = true := by simp [strictAt, hl]
  have small : ∀ P : τ.Card → Prop, (∀ c ∈ h.com.parties, P c → c = S.card w.pub i) → ¬ M.Enough w h P := by
    intro P hP e
    have : #{c ∈ h.com.parties | P c ∨ ¬ M.Honest w h c} ≤ #{c ∈ h.com.parties | ¬ M.Honest w h c} + 1 := by
      refine le_trans (card_le_card (t := insert (S.card w.pub i) {c ∈ h.com.parties | ¬ M.Honest w h c}) fun c hc => ?_)
        (card_insert_le _ _)
      simp only [mem_filter, mem_insert] at hc ⊢
      exact hc.2.imp (hP c hc.1) fun d => ⟨hc.1, d⟩
    unfold Model.Enough at e
    omega
  have hA : ∀ new, ¬ M.Agreed w (strictAt level) h new := by
    rintro new ⟨aux, a⟩
    rw [hs] at a
    exact small _ (fun c hc ⟨j, hj, run, hr⟩ => by rw [← hj, one j run new aux hr (hj ▸ hc)]) a
  refine ⟨fun h' hr => reach_eq M w hA hr, fun h' hl' => ?_⟩
  rw [line_eq M w hA hl']
  fin_cases level
  · exact absurd rfl hl
  · exact small _ fun c _ ⟨r, ⟨a, b⟩, d⟩ => absurd d (hd c r a b)
  · rintro ⟨r, ⟨a, b⟩, e⟩; exact small _ (fun c _ d => absurd d (hd c r a b)) e
  · rintro ⟨r, ⟨a, b⟩, e, -⟩; exact small _ (fun c _ d => absurd d (hd c r a b)) e
  · rintro ⟨r, ⟨a, b⟩, e, -⟩; exact small _ (fun c _ d => absurd d (hd c r a b)) e

theorem corrupt_excuse_nothing : CorruptExcuseNothing := by
  intro τ O RO S f w h m did x level hd M hM hfit
  refine not_trivial M w (fun c B hB => ?_) hfit hd x level
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
  rcases hM with rfl | rfl | rfl <;> exact hB.1

theorem level_three_reads_tokens : LevelThreeReadsTokens := by
  intro τ O RO S M w h m
  refine ⟨fun hM hfit none ⟨r, ⟨a, b⟩, e, _, ex⟩ => ?_, fun he did x => ?_⟩
  · refine not_enough M w hM hfit (P := fun c => M.Honest w h c ∧ w.Answered c r) (fun c ⟨hc, d⟩ => ?_) ?_
    · exact none c r a b hc d ((ex rfl c hc d).2 rfl)
    · refine le_trans e (card_le_card fun c hc => ?_)
      simp only [mem_filter] at hc ⊢
      refine ⟨hc.1, ?_⟩
      by_cases hh : M.Honest w h c
      · exact hc.2.imp (fun d => ⟨hh, d⟩) id
      · exact Or.inr hh
  · have all : ∀ c r, w.Echoed c r := fun c r y hy => by simp [he] at hy
    constructor
    · rintro ⟨r, a, e, d, ex⟩
      exact ⟨r, a, e, fun c hc hh => d c hc hh (all c r), fun hx c hh an => ⟨(ex hx c hh an).1, fun t => (Bool.false_ne_true t).elim⟩⟩
    · rintro ⟨r, a, e, d, ex⟩
      exact ⟨r, a, e, fun c hc hh _ => d c hc hh, fun hx c hh an => ⟨(ex hx c hh an).1, fun _ => all c r⟩⟩
end Common.Threshold.Witness
