import Ml87.Fips204.ReadsOn.Proof.Problems
import Ml87.Fips204.ReadsOn.Proof.Standard
import Ml87.Fips204.ReadsOn.Proof.Games
-- A copy of `Fips204.ReadsOn.Main` at the constants of ML-DSA-87.
/-! # The theorems -/
namespace Ml87.ReadsOn.Main
open _root_.ReadsOn Fips204.LongBall
theorem lifts : Lifts := _root_.ReadsOn.lifts
theorem liftsGames : LiftsGames := _root_.ReadsOn.liftsGames
theorem onward : Onward := _root_.ReadsOn.onward_spec
theorem standard : Standard := _root_.ReadsOn.standard
theorem instances : Instances := _root_.ReadsOn.instances
theorem problems : Problems := _root_.ReadsOn.problems
theorem nests : Nests := _root_.ReadsOn.nests
theorem marks : Marks := ⟨fun _ _ => and_iff_right rfl, fun _ _ _ _ _ => and_iff_right rfl⟩
theorem sameChallenge : SameChallenge := Fips204.LongBall.sameChallenge
theorem seldom : Seldom := short_mass
theorem gain : Gain := Fips204.LongBall.gain
end Ml87.ReadsOn.Main
