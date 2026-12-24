import Gyre.Online.Proof.Top
import Gyre.Online.Proof.Step
import Gyre.Online.Proof.LawCount
import Gyre.Online.Proof.LawView
import Gyre.Online.Proof.Inside
import Gyre.Online.Proof.RateLoop
import Gyre.Online.Proof.RateGap
import Gyre.Online.Proof.RateAsk
import Gyre.Online.Proof.RateAsks
import Gyre.Online.Proof.RateCount
import Gyre.Online.Proof.RateFail
/-! # Gyre's online game: the theorems -/
namespace Gyre.Online

theorem unforgeable : Unforgeable :=
  unforgeable_of (step oneMass passMass firstLaw asksLaw gapHolds ratio kappaRange uniformView failStep failNear) widens
    inside Common.Regularity.Main.meanFine.1
theorem asksOnce' : Asks := asksOnce
theorem signs' : Signs := signs
theorem oneLaw' : OneLaw := oneLaw
theorem small' : Small := small
end Gyre.Online
