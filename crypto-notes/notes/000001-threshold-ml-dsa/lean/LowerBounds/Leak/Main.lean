import LowerBounds.Leak.Proof.Numbers
import LowerBounds.Leak.Proof.Affine
import LowerBounds.Leak.Proof.MeanSquare
import LowerBounds.Leak.Proof.Standard
import LowerBounds.Leak.Proof.Reuse
import LowerBounds.Leak.Proof.Bits
import LowerBounds.Leak.Proof.ReuseGauss.Numbers
/-! # The top theorems on leakage -/
namespace LowerBounds.Leak.Main

theorem averaging : Averaging := LowerBounds.Leak.averaging
theorem insiders : Insiders := LowerBounds.Leak.insiders
theorem anyNonce : AnyNonce := LowerBounds.Leak.anyNonce
theorem wholeKey : WholeKey := LowerBounds.Leak.wholeKey
theorem observer65 : Observer65 := LowerBounds.Leak.observer65
theorem insiders65 : Insiders65 := LowerBounds.Leak.insiders65
theorem stock65 : Stock65 := LowerBounds.Leak.stock65
theorem anyNonce65 : AnyNonce65 := LowerBounds.Leak.anyNonce65
theorem shortWitness : ShortWitness := LowerBounds.Leak.shortWitness
theorem oneResponse : OneResponse := LowerBounds.Leak.oneResponse
theorem oneNonce : OneNonce := LowerBounds.Leak.oneNonce
theorem oneSecret : OneSecret := LowerBounds.Leak.oneSecret
theorem refresh : Refresh := LowerBounds.Leak.refresh
theorem meanSquare : MeanSquare := LowerBounds.Leak.meanSquare
theorem standardChallenges : StandardChallenges := LowerBounds.Leak.standardChallenges
theorem hints : Hints := LowerBounds.Leak.hints
theorem hints65 : Hints65 := LowerBounds.Leak.hints65
theorem seenKey : SeenKey := LowerBounds.Leak.seenKey_holds
theorem secondEquation : SecondEquation := LowerBounds.Leak.secondEquation
theorem hidden65 : Hidden65 := LowerBounds.Leak.hidden65
theorem publicHint : PublicHint := LowerBounds.Leak.publicHint
theorem reusedNonce : ReusedNonce := LowerBounds.Leak.reusedNonce
theorem reuseLeaks : ReuseLeaks := LowerBounds.Leak.reuseLeaks
theorem reuse : Reuse := LowerBounds.Leak.reuse
theorem reuseBoxes : ReuseBoxes := LowerBounds.Leak.reuseBoxes

theorem reusePair : Gauss.Pair := Gauss.pair_holds
theorem reuseShows : Gauss.Shows := Gauss.shows_holds
theorem reuseAlone : Gauss.Alone := Gauss.alone_holds
theorem reuseLaw : Gauss.Law := Gauss.law_holds
theorem leastSquares : Gauss.LeastSquares := Gauss.leastSquares_holds
theorem reuseCount : Gauss.Count := Gauss.count_holds
theorem reuseCountScalar : Gauss.CountScalar := Gauss.countScalar_holds
theorem reuseCount65 : Gauss.Count65 := Gauss.count65_holds

end LowerBounds.Leak.Main
