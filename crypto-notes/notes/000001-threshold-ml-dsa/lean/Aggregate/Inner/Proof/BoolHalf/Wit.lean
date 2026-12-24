import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Outer.Statement.FieldInstances

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Fields

namespace Aggregate.Iop.Inner.BoolProof

noncomputable instance boolWitFintype : Fintype E4 :=
  have : Finite E4 := Nat.finite_of_card_ne_zero (by rw [card_E4]; positivity)
  Fintype.ofFinite _

end Aggregate.Iop.Inner.BoolProof
