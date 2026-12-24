import Fips204.ReadsOn.Proof.Problems
import Fips204.ReadsOn.Proof.Standard
import Fips204.ReadsOn.Proof.Hosted
/-! # The theorems -/
namespace ReadsOn.Main
theorem lifts : Lifts := ReadsOn.lifts
theorem liftsHosted : LiftsHosted := fun _ _ _ _ _ E H _ _ => within_hosted E H
theorem liftsGames : LiftsGames := ReadsOn.liftsGames
theorem onward : Onward := ReadsOn.onward_spec
theorem standard : Standard := ReadsOn.standard
theorem verifier : Verifier := ReadsOn.verifier
theorem plain : Plain := ReadsOn.plain
theorem instances : Instances := ReadsOn.instances
theorem problems : Problems := ReadsOn.problems
theorem nests : Nests := ReadsOn.nests
theorem aside : Aside := ReadsOn.aside_until
theorem marks : Marks := ⟨fun _ _ => and_iff_right rfl, fun _ _ _ _ _ => and_iff_right rfl⟩
end ReadsOn.Main
