import Bridge.Proof.Controls
import Bridge.Witness
/-! The claims of Bridge/Statement and Bridge/Game, with witnesses and controls. -/
namespace Bridge.Check

theorem sameHashes : SameHashes := Bridge.sameHashes
theorem sameVerify : SameVerify := Bridge.sameVerify
theorem standard : Standard := Bridge.standard
theorem sameChances : SameChances := Bridge.sameChances
theorem contained : Contained := Bridge.contained
theorem onProgram : OnProgram := Bridge.onProgram
theorem counted : Counted := Bridge.counted
theorem judged : Judged := Bridge.judged Bridge.sameVerify

#print axioms Bridge.Check.sameHashes
#print axioms Bridge.Check.sameVerify
#print axioms Bridge.Check.standard
#print axioms Bridge.Check.sameChances
#print axioms Bridge.Check.contained
#print axioms Bridge.Check.onProgram
#print axioms Bridge.Check.counted
#print axioms Bridge.Check.judged
#print axioms Bridge.bounded
#print axioms Bridge.boundsMatter
#print axioms Bridge.Toy.premises
#print axioms Bridge.Toy.reached
#print axioms Bridge.Toy.excused
#print axioms Bridge.Toy.misnamed
#print axioms Bridge.Toy.moved
#print axioms Bridge.Toy.admits

end Bridge.Check
