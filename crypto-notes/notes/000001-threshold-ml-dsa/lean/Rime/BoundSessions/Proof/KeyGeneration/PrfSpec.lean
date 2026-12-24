import Rime.BoundSessions.Proof.KeyGeneration.EndSpec
import Rime.BoundSessions.Proof.KeyGeneration.KemSpec
import Rime.Proof.KeyGeneration.PrfSpec
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Box' Fit HiddenKey triesBy triesWith work)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G}
abbrev PrfLow (T : Signer G) := Prog (HiddenKey G × Use ⊕ Ora T ⊕ Cell G) (Two (fun c : HiddenKey G × Use => c.2.Ans) (Below T))
def toRandom : (z : Ora T ⊕ Cell G) → PrfLow T (Below T z)
  | .inr (.own a u) => if h : Honest a then call (Sum.inl (Sum.inl ⟨a, h⟩, u)) else call (Sum.inr (Sum.inr (Cell.own a u)))
  | .inr (.both a j u) => if h : Honest a ∧ Honest j ∧ G.pairs ∧ a < j then
      call (Sum.inl (Sum.inr (Sum.inl ⟨(⟨a, h.1⟩, ⟨j, h.2.1⟩), h.2.2⟩), u)) else call (Sum.inr (Sum.inr (Cell.both a j u)))
  | z => call (Sum.inr z)
variable (C' : PieceSet G) (ld : Party G)
def prfAnswer : (x : Op T) → Box' T → PrfLow T (x.Reply × Box' T)
  | .tries, s => triesWith ld (fun _ sid => triesBy (G := G) (fun r => kemSide (base (.h (.piece sid C' r))))
      (fun x => call (Sum.inl (Sum.inr (Sum.inr ()), Use.piece x))) (List.finRange 64) []) s
  | x, s => (answer C' ld 10 x s).via toRandom
def toPrf (T : Signer G) (c : Win) (C' : PieceSet G) (ld : Party G) : ToPrf T where
  σ := Box' T
  Z := Ora T ⊕ Cell G
  V := Below T
  ν := laws Ora.law Cell.law
  first _ := kemSide (boxFirst T)
  host := prfAnswer C' ld
  last o s := kemSide (boxLast c o s)
def PrfShape : Prop := ∀ G (T : Signer G) c C' ld w r o', Fit T C' ld w → let L := (upper C' ld T r).comp (toPrf T c C' ld)
  L.Reads Call.isOra o' (·.2.data) (fun d => callsBy (ask C' ld 10 (d.box T))) (fun _ => 1) ∧
  ∃ Inv, (∀ s, Inv s → s.2.data.Fits ld) ∧ L.Steps Call.isOra (Sum.elim o' fun _ => true) Inv (work G w * (work G w + 2))
end Rime.BoundSessions.Keygen
