import PackedAdder.Proof.Adder
import PackedAdder.Proof.Gate
import PackedAdder.Proof.Count

/-! # The packed adder on transfers: the theorems -/

namespace PackedAdder.Main

open PackedAdder

theorem treesMeetO : TreesMeetO := PackedAdder.treesMeetO
theorem adds : Adds := PackedAdder.adds
theorem oneSigner : OneSigner := PackedAdder.oneSigner
theorem oneComponent : OneComponent := PackedAdder.oneComponent
theorem sameComponents : SameComponents := PackedAdder.sameComponents
theorem maskBits : MaskBits := PackedAdder.maskBits
theorem maskCoset : MaskCoset := PackedAdder.maskCoset
theorem padsReach : PadsReach := PackedAdder.padsReach
theorem tupleCount : TupleCount := PackedAdder.tupleCount
theorem gateCount : GateCount := PackedAdder.gateCount
theorem newMasks : NewMasks := PackedAdder.newMasks
theorem countUnderO : CountUnderO := PackedAdder.countUnderO

end PackedAdder.Main
