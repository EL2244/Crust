import Graupel.Adaptive.Keygen.Proof.RoundsBack.Plan
/-! # The pads carry the move and the offset: a game between the two runs -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Carry
open Classical Finset Function Common Common.Threshold
open Moulin.Engine (Crs Trapdoor)
open Graupel.Keygen.Whole (Padded Halves Public honest)
open Graupel.Keygen.Links (Tools)
open Net (Seat Base)
open Wire (Spare)
open Rounds (Joint)
open Back.Gather (Low inCell)
variable {T N : ℕ} (loads : Table → Prop) {E : Evaluator} {F : Primitives E} (P : Public) (d : Keygen.Whole.Drawn) (b : Halves) (o : Padded)
  (e : Spare) (y : Tapes)

/-- The later rounds, where h holds the move and the offset and nothing is handed on. -/
def holding {Λ : Tools} (h : Party) : (x : Wire.Call Λ T N F) → Stage Λ → Lower Λ T N F (x.Ans Λ T N F × Stage Λ)
  | .order i r, u => if i ∉ honest N u.desk.fallen then pure (none, u) else ordered N loads P d b o e y h u i r
  | .fall j, u => (fun r => (r.1, { r.2 with read := u.read })) <$> acting N loads P d b o e y (.fall j) { u with read := fun _ _ => none }
  | x, u => acting N loads P d b o e y x u
variable {J : Joint N} (h : Seat N) (s : Crs (Base N)) (π : Trapdoor (Base N))
/-- A party takes its rows before the move is set, or for a second time. -/
def Early (x : Calls T F J) (u : Stage J.late) : Prop := ∃ j z, x = .inl (.seat j z) ∧ (u.move = none ∨ (u.desk.seats j).round ≠ 21)
/-- The answers of deck over these rounds, with a flag for such a call. -/
def decked : (x : Calls T F J) → Deck J × Prop → Lower J.late T N F (x.Ans T F J × Deck J × Prop)
  | .inl x, ((t, g, f, l, u), a) => (fun r => (r.1, (t, g, f, l, r.2), a ∨ Early (.inl x) u)) <$> holding loads P d b o e y h.party x u
  | x, (v, a) => (fun r => (r.1, r.2, a)) <$> deck T loads F J P d b o e y s π (· = h) x v
def Deck.first (J : Joint N) : Deck J := (.init _, fun _ => none, fun _ => [], false, ⟨.start _, fun _ _ => none, none⟩)
def Given (p : ∀ T N (_ : Joint N) (_ : Table → Prop) (E : Evaluator) (F : Primitives E) (_ : Seat N) (U : Back.Under T N F), Public →
    Keygen.Whole.Drawn → Halves → Padded → Spare → Tapes → Low U → Crs (Base N) → Trapdoor (Base N) → Prop) : Prop :=
  ∀ T N J loads E F h U P d b o e y l s π, Retains U → Plays.Fit T N h.party → o.2.2.2 = 0 → U.fallen l.2 = ∅ →
    p T N J loads E F h U P d b o e y l s π
/-- The cell of h is this game, in which the move is set at the first pass. -/
def Links : Prop := Given fun T N J loads _ F h U P d b o e y l s π => ∀ A : Rounds.Adversary T J F,
  (mean (lawWith (under (sheets U) (owned h.party loads P d b o e y)) (native T J F h true s π A)
      (⟨.start _, fun _ _ => none, none⟩, fun _ => none, l)) fun r => inCell h.party U r.1 r.2.1.desk.fallen r.2.2.2.2) ≤
    mean (lawWith (under (sheets U) (decked loads P d b o e y h s π))
      ((A s).serve (fun x u => agreeing (near T F J s u.1.world) x u) (.start J, ∅)) ((Deck.first J, False), fun _ => none, l)) fun r =>
      ind (¬ r.2.1.2 ∧ ¬ r.2.1.1.2.2.2.1) * inCell h.party U r.1.1 r.2.1.1.2.2.2.2.desk.fallen r.2.2.2.2
/-- The move and the offset may go with the least honest party. -/
def Shifts : Prop := Given fun T N J loads _ F h U P d b o e y l s π => ∀ (α : Type) (Y : Prog (Calls T F J) (Calls.Ans T F J) (Forgery types × α)),
  (mean (lawWith (under (sheets U) (decked loads P d b o e y h s π)) Y ((Deck.first J, False), fun _ => none, l)) fun r =>
      ind (¬ r.2.1.2 ∧ ¬ r.2.1.1.2.2.2.1) * inCell h.party U r.1.1 r.2.1.1.2.2.2.2.desk.fallen r.2.2.2.2) ≤
    mean (lawWith (under (sheets U) (deck T loads F J P d b o e y s π (· = h))) Y (Deck.first J, fun _ => none, l)) fun r =>
      ind (¬ r.2.1.2.2.2.1) * inCell h.party U r.1.1 r.2.1.2.2.2.2.desk.fallen r.2.2.2.2
theorem carries_of (links : Links) (shifts : Shifts) : Carries := fun T N J loads E F h U P d b o e y l s π A keep fit zero start =>
  (links T N J loads E F h U P d b o e y l s π keep fit zero start A).trans
    ((shifts T N J loads E F h U P d b o e y l s π keep fit zero start _ _).trans_eq (Eq.symm (mean_lawWith_serve ..)))
end Graupel.Adaptive.Keygen.RoundsBack.Carry
