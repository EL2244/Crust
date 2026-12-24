import Rime.Estimates.Repair.Proof.KeyGeneration.Box
import Rime.Estimates.Repair.Proof.KeyGeneration.NameTool
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.NP
open Classical Function Shared.Games Shared.GamesRime _root_.Common
variable {G : Setting} {T : Signer G} {α β Z : Type} {V : Z → Type}
abbrev Route (T : Signer G) (V : Z → Type) := (z : Ora T ⊕ Cell G) → Prog Z V (Below T z)
variable {r r' : Route T V}
def Eqv (r r' : Route T V) (p p' : Act T α) : Prop := p.run.via r = p'.run.via r'
theorem eqv_bind {p p' : Act T α} {f f' : α → Act T β} (h : Eqv r r' p p') (h' : ∀ a, Eqv r r' (f a) (f' a)) :
    Eqv r r' (p >>= f) (p' >>= f') := by
  unfold Eqv at *
  simp only [OptionT.run_bind, Option.elimM, Hop.via_bind, h]
  congr 1; funext o; cases o with
  | none => rfl
  | some a => exact h' a
theorem eqv_pure (a : α) : Eqv r r' (pure a) (pure a) := rfl
theorem eqv_fail : Eqv r r' (failure : Act T α) failure := rfl
theorem eqv_got (o : Option α) : Eqv r r' (got o) (got o) := rfl
theorem eqv_must (c : Prop) : Eqv r r' (must c) (must c) := by unfold must; split <;> rfl
theorem eqv_map {p p' : Act T α} (f : α → β) (h : Eqv r r' p p') : Eqv r r' (f <$> p) (f <$> p') := by
  rw [← bind_pure_comp, ← bind_pure_comp]; exact eqv_bind h fun _ => rfl
theorem eqv_discard {p p' : Act T α} (h : Eqv r r' p p') : Eqv r r' (discard p) (discard p') := eqv_map _ h
theorem eqv_up {p p' : Low T α} (h : p.via r = p'.via r') : Eqv r r' (up p) (up p') := by
  unfold Eqv up; simp only [OptionT.run_lift, Hop.via_bind, h, Hop.via_pure]
theorem eqv_sample (q : PMF α) : Eqv r r' (up (sample q)) (up (sample q)) := eqv_up rfl
theorem eqv_mapM {ι : Type} (l : List ι) {f f' : ι → Act T α} (h : ∀ i, Eqv r r' (f i) (f' i)) : Eqv r r' (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.mapM_cons]; exact eqv_bind (h i) fun _ => eqv_bind ih fun _ => rfl
def Common : Ora T ⊕ Cell G → Prop
  | .inl (.h (.dealDigest ..)) | .inl (.h (.partyKey ..)) | .inl (.h (.piece ..)) | .inl (.h (.pieceKey ..)) | .inl (.h (.image ..))
  | .inl (.h (.pair ..)) | .inl (.a _) | .inl (.s _) | .inl (.f _) | .inr (.seed ..) | .inr (.draw ..) | .inr (.deal ..)
  | .inr (.kem _) | .inr (.enc ..) | .inr .si => True
  | .inl (.h (.coin _ j _)) => ¬ Honest j
  | _ => False
variable (C' : PieceSet G) (ld : Party G) {lv lv' : ℕ} (s : Box' T)
structure Twin (r r' : Route T V) (lv lv' : ℕ) : Prop where
  (lo : 4 ≤ lv) (hi : lv ≤ 7) (lo' : 4 ≤ lv') (hi' : lv' ≤ 7) (same : ∀ z, Common z → r z = r' z)
  (rho : ∀ V c, (read ld lv s (.rho V c)).via r = (read ld lv' s (.rho V c)).via r')
  (pair : ∀ a j V (i : Party G) l, Honest a → ¬ Honest i →
    Eqv r r' (pairOf lv { s with taken := l } a j V (number i)) (pairOf lv' { s with taken := l } a j V (number i)))
variable {C' ld s}
theorem eqv_base (h : ∀ z, Common z → r z = r' z) {z : Ora T} (c : Common (.inl z)) : Eqv r r' (up (base z)) (up (base z)) :=
  eqv_up ((via_call ..).trans ((h _ c).trans (via_call ..).symm))
theorem eqv_cell (h : ∀ z, Common z → r z = r' z) {z : Cell G} (c : Common (T := T) (.inr z)) : Eqv r r' (up (cell z)) (up (cell z)) :=
  eqv_up ((via_call ..).trans ((h _ c).trans (via_call ..).symm))
theorem eqv_starOf (s : Box' T) (a : Party G) : Eqv r r' (starOf s a) (starOf s a) :=
  eqv_bind (eqv_must _) fun _ => eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_discard (eqv_got _)) fun _ => rfl
theorem eqv_triesOf (h : ∀ z, Common z → r z = r' z) (k : Key) (sid : Dig) (l : List (Fin 64)) (u : List Dig) :
    Eqv r r' (triesOf C' k sid l u) (triesOf C' k sid l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih =>
    refine eqv_bind (eqv_base h trivial) fun _ => eqv_bind (eqv_must _) fun _ => ?_
    split
    · rfl
    · split
      · rfl
      · exact ih _
section
variable (lo : 4 ≤ lv) (lo' : 4 ≤ lv') (h : ∀ z, Common z → r z = r' z) (s : Box' T)
include lo lo' h
theorem eqv_drawOf (m V x) : Eqv r r' (drawOf lv s m V x) (drawOf lv' s m V x) := by
  simp only [drawOf, show 2 ≤ lv by omega, show 2 ≤ lv' by omega, if_true]
  exact eqv_bind (eqv_got _) fun _ => eqv_cell h trivial
theorem eqv_dealOf (m x) : Eqv r r' (dealOf lv s m x) (dealOf lv' s m x) := by
  simp only [dealOf, show 3 ≤ lv by omega, show 3 ≤ lv' by omega, if_true]
  exact eqv_bind (eqv_discard (eqv_got _)) fun _ => eqv_cell h trivial
theorem eqv_kemOf (m) : Eqv r r' (kemOf lv s m) (kemOf lv' s m) := by
  simp only [kemOf, show 3 ≤ lv by omega, show 3 ≤ lv' by omega, if_true]
  exact eqv_bind (eqv_got _) fun _ => eqv_map _ (eqv_cell h trivial)
theorem eqv_siOf (V) : Eqv r r' (siOf ld lv s V) (siOf ld lv' s V) := by
  simp only [siOf, show 3 ≤ lv by omega, show 3 ≤ lv' by omega, if_true]
  exact eqv_bind (eqv_starOf _ _) fun _ => eqv_cell h trivial
theorem eqv_seedsOf (l m rest) : Eqv r r' (seedsOf C' lv s l m rest) (seedsOf C' lv' s l m rest) :=
  eqv_mapM l fun C => by
    by_cases hc : C ∈ cover C' <;> simp only [hc, if_true, if_false]
    exacts [eqv_dealOf lo lo' h s .., eqv_pure _]
variable (hi : lv ≤ 7) (hi' : lv' ≤ 7)
include hi hi'
theorem eqv_hidAt (st : Stem G) (m rest) : Eqv r r' (hidAt C' lv s st m rest) (hidAt C' lv' s st m rest) := by
  simp only [hidAt, show ¬ 8 ≤ lv by omega, show ¬ 8 ≤ lv' by omega, false_and, if_false]
  refine eqv_bind (eqv_seedsOf lo lo' h s ..) fun x => eqv_up ?_
  cases st <;> exact (via_call ..).trans ((h _ (by exact trivial)).trans (via_call ..).symm)
theorem eqv_keyOf (a j) : Eqv r r' (keyOf C' lv s a j) (keyOf C' lv' s a j) :=
  eqv_bind (eqv_got _) fun _ => eqv_bind (eqv_got _) fun _ => eqv_hidAt lo lo' h s hi hi' ..
end
namespace Twin
variable (h : Twin ld s r r' lv lv')
include h
theorem key (a j) : Eqv r r' (keyOf C' lv s a j) (keyOf C' lv' s a j) := eqv_keyOf h.lo h.lo' h.same s h.hi h.hi' a j
theorem ownF (a u) : Eqv r r' (Keygen.ownF C' lv s a u) (Keygen.ownF C' lv' s a u) := by
  have := h.hi; have := h.hi'
  simp only [Keygen.ownF, show ¬ 10 ≤ lv by omega, show ¬ 10 ≤ lv' by omega, if_false]; exact eqv_map _ (h.key a a)
theorem bothF (a j u) : Eqv r r' (Keygen.bothF C' lv s a j u) (Keygen.bothF C' lv' s a j u) := by
  have := h.hi; have := h.hi'
  simp only [Keygen.bothF, show ¬ 10 ≤ lv by omega, show ¬ 10 ≤ lv' by omega, if_false]
  exact eqv_bind (eqv_must _) fun _ => eqv_map _ (h.key a j)
theorem serves (i k x) : (Keygen.serves C' lv s i k x).via r = (Keygen.serves C' lv' s i k x).via r' := by
  cases x with
  | h x => exact (via_call ..).trans ((h.same _ (by trivial)).trans (via_call ..).symm)
  | f y => exact (via_call ..).trans ((h.same _ (by trivial)).trans (via_call ..).symm)
  | own u => simp only [Keygen.serves, Hop.via_map]; exact congrArg _ (h.ownF ..)
  | pair j u =>
    simp only [Keygen.serves]; split
    · simp only [Hop.via_map]; exact congrArg _ (h.bothF ..)
    · rfl
theorem image (V j x) : (read ld lv s (.image V j x)).via r = (read ld lv' s (.image V j x)).via r' := by
  have := h.hi; have := h.hi'
  have e : (base (T := T) (.h (.image V j x))).via r = (base (.h (.image V j x))).via r' :=
    (via_call ..).trans ((h.same _ (by trivial)).trans (via_call ..).symm)
  simp only [read, readImage, show ¬ 9 ≤ lv by omega, show ¬ 9 ≤ lv' by omega, show ¬ 12 ≤ lv by omega, show ¬ 12 ≤ lv' by omega,
    false_and, if_false]
  split <;> exact e
theorem expand (x) : (ask ld lv s (.a x)).via r = (ask ld lv' s (.a x)).via r' := by
  have := h.hi; have := h.hi'
  simp only [ask, show ¬ 11 ≤ lv by omega, show ¬ 11 ≤ lv' by omega, false_and, if_false]
  exact (via_call ..).trans ((h.same _ (by trivial)).trans (via_call ..).symm)
end Twin
end Rime.Estimates.Repair.Still.Keygen.NP
