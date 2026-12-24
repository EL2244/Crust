import Common.Laws
import Rust.Std.Bytes
import MoulinHelped.Proof.Game.Field.Small
open MoulinMajority
/-! # Words that hold values of the protocol -/
noncomputable section
namespace Refine.Helped
open Rust Aeneas Aeneas.Std

/-- The words hold the first n values mod P of x. -/
def HoldsP (l : List U64) (n : ℕ) (x : Vals) : Prop := nats l = (List.range n).map fun i => (x i).1.val
/-- The words hold the first n values mod q of x. -/
def HoldsQ (l : List U32) (n : ℕ) (x : Vals) : Prop := nats l = (List.range n).map fun i => (x i).2.val
end Refine.Helped
