import NunatakCores.Proof.Local.Order
import NunatakCores.Proof.Local.Pass
import NunatakCores.Proof.Local.Rare
import NunatakCores.Proof.Store.Top
import NunatakCores.Proof.Detach.Top
import NunatakCores.Proof.Fresh.Points
import NunatakCores.Proof.Fresh.Step
import NunatakCores.Proof.Late.Host
import NunatakCores.Proof.Swap.Top
import NunatakCores.Proof.Costs
import NunatakCores.Proof.Join
import NunatakCores.Proof.Numbers
import NunatakCores.Proof.Many
import NunatakCores.Proof.Honest
/-! # Nunatak on cores: the theorems -/
namespace NunatakCores.Main

theorem rounding : Rounding := NunatakCores.rounding
theorem behind : Behind := NunatakCores.behind
theorem commitment : Commitment := NunatakCores.commitment
theorem oneLaw : OneLaw := NunatakCores.oneLaw
theorem uniformViews : UniformViews := NunatakCores.uniformViews
theorem freshPoints : FreshPoints := Fresh.freshPoints
theorem rare : Rare := NunatakCores.rare
theorem ditherShown : DitherShown := NunatakCores.ditherShown
theorem widens : Widens := NunatakCores.widens
theorem signs : Signs := NunatakCores.signs
theorem releaseSigns : ReleaseSigns := NunatakCores.releaseSigns
theorem honestError : HonestError := NunatakCores.honestError
theorem honestSigns : HonestSigns := NunatakCores.honestSigns
theorem detached : Detached := detachedClaim uniformViews (stepBlind rounding)
theorem unforgeable : Unforgeable :=
  NunatakCores.unforgeable (detachPhase behind uniformViews (stepRedraw rounding) (stepBlind rounding)) (stepLate rounding behind)
    (stepFresh freshPoints) (stepSwap oneLaw uniformViews rare)
theorem inNumbers : InNumbers := NunatakCores.inNumbers unforgeable
theorem ownInstance : OwnInstance := NunatakCores.ownInstance widens
theorem costs : Costs := NunatakCores.costs
theorem oneReader : OneReader := NunatakCores.oneReader
theorem signersUnforgeable : SignersUnforgeable := NunatakCores.signersUnforgeable oneReader unforgeable

end NunatakCores.Main
