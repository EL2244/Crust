import Aggregate.Circuit.Statement.Fidelity.Value
import Aggregate.Outer.Proof.Scheme.Wit
import Refine.Aggregate.Statement.Values
import Rust.AggregateVerify.Funs.PinsFields
import Rust.AggregateVerify.Funs.PinsTwoLayer
open aggregate_verify.pins.two_layer

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod

def crateKey (b : Cls) : KeyLists.Dig7 :=
  ((TWO_LAYER.val.find? fun p => byte p.class = b).map fun p => fn p.pin.key).getD 0

theorem crateKey_ok : ∀ p ∈ TWO_LAYER.val, wds p.pin.key.val = List.ofFn (crateKey (byte p.class)) := by
  unfold crateKey TWO_LAYER
  decide +kernel

noncomputable def keyed : Fixed Nw := { toy Nw with key := crateKey }

end Refine.Aggregate
