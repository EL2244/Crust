import Graupel.Outside.Proof.Lifting
import Graupel.Outside.Proof.Join
import Graupel.Outside.Proof.Signatures
import Graupel.Outside.Proof.TagsGuess
import Graupel.Outside.Proof.CountTags
import Graupel.Outside.Proof.Phases
/-! # The top theorems on outside evaluators for Graupel -/
namespace Graupel.Outside.Main
theorem lifting : Lifting := Outside.lifting
theorem true_bytes : TrueBytes := trueBytes
theorem signatures : Signatures := Outside.signatures
theorem tags : Tags := Outside.tags
theorem tag_calls : TagCalls := tagCalls
theorem with_signatures : WithSignatures := withSignatures_of lifting true_bytes signatures
theorem with_tags : WithTags := withTags_of lifting true_bytes tags
theorem same_shares : SameShares := sameShares
theorem cycles : Phases.Cycles := Phases.cycles
theorem uniform : Phases.Uniform := Phases.uniform
theorem votes : Phases.Votes := Phases.votes
theorem on_calls : OnCalls := onCalls
end Graupel.Outside.Main
