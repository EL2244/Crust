import Rime.Estimates.Repair.Proof.KeyGeneration.EndCode
import Rime.Estimates.Repair.Proof.LongDigest.Spec
import Rime.Estimates.Repair.Proof.OverTerms
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Keygen
open Classical Finset Function Shared.Games Common
export Rime.Estimates.Repair.Still.Keygen (answerOf base ask kemSide KemLow PrfLow End Listing)
variable {G : Setting} {T : Signer G} [M : Caps]
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (Moves.toStill T).comp (Still.Keygen.toDealt T C' ld r)
abbrev Aside (T : Signer G) : Moves.Spot G ⊕ Empty ⊕ Ora T ⊕ Cell G → Type := Two Moves.Spot.Ans (Still.Keygen.Aside T)
variable (ld : Party G)
def readsOf (d : Data G) (x : Call T) :
    Prog (Dealt.Call T ⊕ Moves.Spot G ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Aside T)) x.Reply :=
  (Moves.refused x).via (readsBoth (fun d : Data G => Still.Keygen.readsOf (T := T) ld d) d)
def callsBy {Q : Type} {R : Q → Type} (f : (z : Ora T) → Low T z.Ans) (x : Call T) :
    Prog (Q ⊕ Moves.Spot G ⊕ Empty ⊕ Ora T ⊕ Cell G) (Two R (Aside T)) x.Reply :=
  (Moves.refused x).via (readsBoth (fun _ : Unit => Still.Keygen.callsBy (Q := Q) (R := R) f) ())
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (·.2.2.1.data) (readsOf ld) (max · (width G)) ∧
  ∃ Inv, (∀ s, Inv s → s.2.2.1.data.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (work G w * (work G w + width G + 1)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
def KemShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w →
  let L := (Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (toKem T c C' ld))
  L.Reads Call.isOra o' (fun _ => ()) (fun _ => callsBy base) (fun _ => 1) ∧
  L.Steps Call.isOra (Sum.elim o' fun _ => true) (fun _ => True) (work G w * (work G w + 2))
def PrfShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w →
  let L := (Moves.toStill T).comp ((Still.Keygen.upper C' ld T r).comp (toPrf T c C' ld))
  L.Reads Call.isOra o' (·.2.2.data) (fun d => callsBy (ask ld 10 (d.box T))) (fun _ => 1) ∧
  ∃ Inv, (∀ s, Inv s → s.2.2.data.Fits ld) ∧ L.Steps Call.isOra (Sum.elim o' fun _ => true) Inv (work G w * (work G w + 2))

namespace Shell
def refused (x : Call T) := (Moves.refused x).via (readsBoth (fun _ : Unit => Still.Keygen.Shell.refused) ())
def EufShape : Prop := ∀ (G : Setting) (T : Signer G) C' ld w, Fit T C' ld w →
  (toEuf T).Reads Call.isOra (fun _ => false) (fun _ => ()) (fun _ => refused) (fun _ => 1) ∧
  (toEuf T).Steps Call.isOra (Sum.elim (fun _ => false) fun _ => true) (fun _ => True) (work G w) ∧
  (toEuf T).Steps Call.isOra (onBelow fun _ => true) (fun _ => True) 1
end Shell

namespace Cd
export Rime.Estimates.Repair.Still.Keygen.Cd (glue Point Place Masks Masks.Ans Masks.law Spot Spot.Ans Opened Look digest bottom Forms toll Closes data Flat Xors XorsMet XorsFail)
abbrev toDealt (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) := (Moves.toStill T).comp (Still.Keygen.Cd.toDealt T C' ld r)
abbrev Aside (T : Signer G) : Moves.Spot G ⊕ Empty ⊕ Spot G ⊕ Ora T ⊕ Cell G → Type :=
  Two Moves.Spot.Ans (Still.Keygen.Cd.Aside T)
def readsOf (d : Opened G × Data G) (x : Call T) :
    Prog (Dealt.Call T ⊕ Moves.Spot G ⊕ Empty ⊕ Spot G ⊕ Ora T ⊕ Cell G) (Two Dealt.Call.Reply (Aside T)) x.Reply :=
  (Moves.refused x).via (readsBoth (fun d : Opened G × Data G => Still.Keygen.Cd.readsOf (T := T) ld d) d)
def Profiled : Prop := ∀ G (T : Signer G) C' ld w r, Fit T C' ld w → let L := toDealt T C' ld r
  L.Reads Call.isOra Dealt.Call.isOra (data C' ld ·.2.2) (readsOf ld) (max · 2) ∧
  ∃ Inv, (∀ s, Inv s → (data C' ld s.2.2).2.Fits ld) ∧
    L.Steps Call.isOra (Sum.elim Dealt.Call.isOra fun _ => true) Inv (3 * work G w * (work G w + 2)) ∧
    L.Steps Call.isOra (onBelow Dealt.Call.isOra) Inv (w + 1) ∧ L.Steps Call.isOra (onBelow (!Dealt.Call.isOra ·)) Inv 1
def Sorts : Prop := ∀ G (T : Signer G) ld j, 2 ≤ j → ∀ (Γ : Type) [AddCommGroup Γ] (code : (β : Type) → β → Γ), Xors Γ code →
  ∃ side : (z : _) → Aside T z → Γ,
    ((∀ x : Call T, x.isOra → Injective (code x.Reply)) → ∀ z, Injective (code (Aside T z)) → Injective (side z)) ∧
    Sorted Call.isOra Dealt.Call.isOra (fun x => code x.Reply) (fun y => code y.Reply) side (readsOf (T := T) ld) j
end Cd

def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end Rime.Estimates.Repair.Keygen

namespace Rime.Estimates.Repair.Keygen.«Sort»
open Function Shared.Games Common
variable {G : Setting} {T : Signer G} {Γ : Type}
def sideCode (code : (β : Type) → β → Γ) : (z : _) → Aside T z → Γ :=
  codes (fun z => code (Moves.Spot.Ans z)) (Still.Keygen.Sort.sideCode code)
end Rime.Estimates.Repair.Keygen.«Sort»
