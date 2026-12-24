import Sylvanite.Proof.Impl.BridgeHolderDefs
import Sylvanite.Proof.Impl.Ind.ShippedModel
/-! The records that the client writes. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Impl Impl.Hold

/-- The record holds this period and count. -/
structure Holds (b : List U8) (p c : ℕ) : Prop where
  text : b = [] ∧ p = 0 ∧ c = 0 ∨ b = text p c
  small : p < 2 ^ 64 ∧ c < 2 ^ 64

end Sylvanite.Ind.Shipped
