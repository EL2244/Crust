import Refine.Aggregate.Proof.Load.MathKind

namespace Refine.Aggregate.Packed.Mod

open Aggregate.Iop.Fidelity

theorem kindOfWords_pinned : ∀ x ∈ pinned, kindOfWords (paramWords x.2.kind) = x.2.kind := by
  decide +kernel

theorem packedTest_iff {cls : Nat} {head packed exported : List UInt8} : packedTest cls head packed exported = true ↔
    prefixTest cls head = true ∧ ∃ L, Tie.read exported = some L ∧ dec packed = ofPlain L := by
  unfold packedTest
  cases Tie.read exported <;> simp

end Refine.Aggregate.Packed.Mod
