import Ml87.Glaze.Game.Witness.Untested
import Ml87.Glaze.Game.Proof.Untested.ForgeJoin
import Ml87.Glaze.Game.Proof.Untested.ForgeCalls
import Ml87.Glaze.Game.Main
-- A copy of `Glaze.Game.Witness.Forging` at the constants of ML-DSA-87.
/-! # Glaze: the controls on scores and on single use forge -/
namespace Glaze.Game.Untested
open Proof

theorem keySigns : KeySigns := Proof.keySigns
theorem forged : Forged := forged_of keySigns keyShown
theorem reuseForged : ReuseForged := reuseForged_of keySigns reuseShows
theorem forgedInNumbers : ForgedInNumbers := forgedInNumbers_of steersOften differs forged reuseForged
theorem forgersCheap : ForgersCheap := Proof.forgersCheap
theorem keySecret : KeySecret := keySecret_of toKeyOnly

end Glaze.Game.Untested
