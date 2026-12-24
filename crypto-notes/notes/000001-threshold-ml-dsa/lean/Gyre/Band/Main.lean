import Gyre.Band.Proof.Top
import Gyre.Band.Proof.LawCount
import Gyre.Band.Proof.Stops
import Common.Regularity.Proof.WindowsTop
import Common.Regularity.Main
/-! # Gyre with wide masks: the theorems -/
namespace Gyre.Band

theorem unforgeable : Unforgeable := unforgeable_of oneMass
theorem asksOnce' : Asks := asksOnce
theorem signs' : Signs := signs
theorem oneLaw' : OneLaw := oneLaw
theorem small : Small := small_of near Common.Regularity.Windows.meanEta Common.Regularity.Main.meanFine
theorem stops : Stops := stopsSeldom
end Gyre.Band
