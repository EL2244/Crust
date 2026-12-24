import Rust.Std.Bytes
import MoulinMajority.Model.Field
open MoulinMajority
/-! # Words that hold values of the protocol -/
noncomputable section
namespace Refine.Moulin
open Rust Aeneas Aeneas.Std

/-- The list has exactly n words, and they are the least residues of the first n values mod P of x. -/
def HoldsP (l : List U64) (n : ℕ) (x : Vals) : Prop := nats l = (List.range n).map fun i => (x i).1.val
/-- The same for the values mod q. -/
def HoldsQ (l : List U32) (n : ℕ) (x : Vals) : Prop := nats l = (List.range n).map fun i => (x i).2.val
end Refine.Moulin
