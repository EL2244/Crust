import Glaze.Game.Witness.Untested
import Glaze.Game.Proof.Untested.ForgeJoin
import Glaze.Game.Proof.Untested.ForgeCalls
import Glaze.Game.Main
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
