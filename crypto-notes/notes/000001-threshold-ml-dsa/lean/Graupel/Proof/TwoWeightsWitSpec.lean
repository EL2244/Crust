import Graupel.Proof.TwoWeightsSpec
import Graupel.Proof.WeightsWitSpec
namespace Graupel.Proof.Two.Weights
export Graupel.Proof.Weights (Setup game mass)
end Graupel.Proof.Two.Weights
namespace Graupel.Proof.Two.Weights.Wit
export Graupel.Proof.Weights.Wit (Fails coin earlier early entry guess reads share twice)
end Graupel.Proof.Two.Weights.Wit
noncomputable section
namespace Graupel.Proof.Two.Weights.Wit
open Classical Function Common
open Common (Game)
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)

abbrev sized (e : ℝ) : Setup :=
  { Value := Drawn, O := Bytes, VO := fun _ => Dig, νO := fun _ => unif Dig, cap := 2 ^ 22, eps := e }
abbrev text : Setup := sized eps
abbrev thin : Setup := sized (1 / Fintype.card Drawn)
variable {S : Setup}

def Tight : Prop := ∃ A : Set text.Value, share A ≤ eps ∧ eps < share A + 1 / Fintype.card Drawn ∧ eps / 2 < share A
def Earlier : Prop := ∀ d d', d ≠ d' → (game text).chance (earlier d d') = 1 / Fintype.card Drawn
def Guess : Prop := ∀ d u, Law.Calls Weights.Call.isOra (guess (S := thin) d u ()) 1 ∧
  Law.Calls Weights.Call.isTest (guess (S := thin) d u ()) 1 ∧ (game thin).chance (guess d u) = mass ∧ (1 + 1) * thin.eps < mass
def Controls : Prop := ∀ d, Fails .reads text (reads d) 0 1 ∧ Fails .early text (early d) 1 1 ∧
  Fails .entry text (entry d) 1 1 ∧ Fails .digest coin (twice d) 0 1
def Witnesses : Prop := Tight ∧ Earlier ∧ Guess ∧ Controls ∧ 0 < eps
end Graupel.Proof.Two.Weights.Wit
