import LowerBounds.Generic.Outside.Proof.Join
/-! # The claims on outside evaluators for the whole signer under threshold FHE

The witnesses and controls are in `Witness/`. -/
namespace LowerBounds.Generic.Outside.Main

theorem same_answer : SameAnswer := sameAnswer
theorem lifting : Lifting := lifting_holds
theorem true_bytes : TrueBytes := trueBytes
theorem tags : Tags := tags_holds
theorem with_signatures : WithSignatures := withSignatures
theorem with_tags : WithTags := withTags_holds
theorem at_standard : AtStandard := atStandard
theorem at_87 : At87 := at87
theorem names : Names := Outside.names

end LowerBounds.Generic.Outside.Main
