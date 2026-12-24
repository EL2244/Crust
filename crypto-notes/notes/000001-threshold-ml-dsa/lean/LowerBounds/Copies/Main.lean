import LowerBounds.Copies.Statement
import LowerBounds.Copies.Proof.Budget
import LowerBounds.Copies.Proof.Weighted
import LowerBounds.Copies.Proof.FilteredWeighted
import LowerBounds.Copies.Proof.FilteredRecode
import LowerBounds.Copies.Proof.OracleBudget
import LowerBounds.Copies.Proof.Twin
import LowerBounds.Copies.Proof.Sched
import LowerBounds.Copies.Proof.Rejection
import LowerBounds.Copies.Proof.Rules
import LowerBounds.Copies.Proof.Roots
import LowerBounds.Copies.Proof.Stages
import LowerBounds.Copies.Proof.RobustSessions
import LowerBounds.Copies.Proof.RobustTwin
import LowerBounds.Copies.Proof.Sizes
import LowerBounds.Copies.Proof.Uniform
import LowerBounds.Copies.Proof.Packing
import LowerBounds.Copies.Proof.Guess
import LowerBounds.Copies.Proof.Paths
import LowerBounds.Copies.Proof.PathsAsked
import LowerBounds.Copies.Proof.BurnedFree
import LowerBounds.Copies.Proof.BurnedSharp
import LowerBounds.Copies.Proof.BurnedRestart
import LowerBounds.Copies.Proof.Secret
import LowerBounds.Copies.Proof.Collapse
/-! # The top theorems on counting and copies -/
namespace LowerBounds.Copies.Main

theorem merging : Merging := LowerBounds.Copies.merging
theorem independent : Independent := LowerBounds.Copies.independent
theorem meanIsCeiling : MeanIsCeiling := LowerBounds.Copies.meanIsCeiling
theorem recovery : Recovery := LowerBounds.Copies.recovery
theorem sureBudget : SureBudget := LowerBounds.Copies.sureBudget
theorem meanBudget : MeanBudget := LowerBounds.Copies.meanBudget
theorem copiesPool : CopiesPool := LowerBounds.Copies.copiesPool
theorem shareAt17Of25 : ShareAt17Of25 := LowerBounds.Copies.shareAt17Of25
theorem weightedRecovery : WeightedRecovery := LowerBounds.Copies.weightedRecovery
theorem weightedSure : WeightedSure := LowerBounds.Copies.weightedSure
theorem weightedMean : WeightedMean := LowerBounds.Copies.weightedMean_budget
theorem groupShares : GroupShares := LowerBounds.Copies.groupShares
theorem filteredIsCeiling : FilteredIsCeiling := LowerBounds.Copies.filteredIsCeiling
theorem filteredWeightedSure : FilteredWeightedSure := LowerBounds.Copies.filteredWeightedSure
theorem respectsFilters : RespectsFilters := LowerBounds.Copies.respectsFilters
theorem recoding : Recoding := LowerBounds.Copies.recoding
theorem refusingAt17Of25 : RefusingAt17Of25 := LowerBounds.Copies.refusingAt17Of25
theorem refusingAtAnyRate : RefusingAtAnyRate := LowerBounds.Copies.refusingAtAnyRate
theorem oracleRecovery : OracleRecovery := LowerBounds.Copies.oracleRecovery
theorem oracleSure : OracleSure := LowerBounds.Copies.oracleSure
theorem oracleMean : OracleMean := LowerBounds.Copies.oracleMean
theorem nonceInt : NonceInt := LowerBounds.Copies.nonceInt
theorem nonceShort : NonceShort := LowerBounds.Copies.nonceShort
theorem nonceShare : NonceShare := LowerBounds.Copies.nonceShare
theorem twin : Twin := LowerBounds.Copies.twin
theorem allQuorums : AllQuorums := LowerBounds.Copies.allQuorums
theorem collapse : Collapse := LowerBounds.Copies.collapse
theorem clocked : Clocked := LowerBounds.Copies.clocked
theorem unclockedUpper : UnclockedUpper := LowerBounds.Copies.unclockedUpper
theorem unclockedLower : UnclockedLower := LowerBounds.Copies.unclockedLower
theorem withRejection : WithRejection := LowerBounds.Copies.withRejection
theorem named : Named := LowerBounds.Copies.named
theorem marks : Marks := LowerBounds.Copies.marks
theorem windows : Windows := LowerBounds.Copies.windows
theorem pieces : Pieces := LowerBounds.Copies.pieces
theorem majority : Majority := LowerBounds.Copies.majority
theorem longSessions : LongSessions := LowerBounds.Copies.longSessions
theorem oneRoundSessions : OneRoundSessions := LowerBounds.Copies.oneRoundSessions
theorem twoSets : TwoSets := LowerBounds.Copies.twoSets
theorem restarts : Restarts := LowerBounds.Copies.restarts
theorem fewRoots : FewRoots := LowerBounds.Copies.fewRoots
theorem unclockedLinear : UnclockedLinear := LowerBounds.Copies.unclockedLinear
theorem sizeRules : SizeRules := LowerBounds.Copies.sizeRules
theorem uniformSets : UniformSets := LowerBounds.Copies.uniformSets
theorem partWeight : PartWeight := LowerBounds.Copies.partWeight
theorem squareNeedsPoints : SquareNeedsPoints := LowerBounds.Copies.squareNeedsPoints
theorem silenceLimitsPacking : SilenceLimitsPacking := LowerBounds.Copies.silenceLimitsPacking
theorem belowThreeF : BelowThreeF := LowerBounds.Copies.belowThreeF
theorem oneKey : OneKey := LowerBounds.Copies.oneKey
theorem signsAfresh : SignsAfresh := LowerBounds.Copies.signsAfresh
theorem honestAsks : HonestAsks := LowerBounds.Copies.honestAsks
theorem tieForced : TieForced := LowerBounds.Copies.tieForced
theorem twinsGiveKey : TwinsGiveKey := LowerBounds.Copies.twinsGiveKey
theorem majorityForced : MajorityForced := LowerBounds.Copies.majorityForced
theorem openRounds : Burned.OpenRounds := Burned.openRounds
theorem burnedAverage : Burned.Average := Burned.average
theorem burnedNoClock : Burned.NoClock := Burned.noClock
theorem burnedSharp : Burned.Sharp := Burned.sharp
theorem burnedClose : Burned.Close := Burned.close
theorem burnedAllFree : Burned.AllFree := Burned.allFree
theorem burnedTimely : Burned.Timely := Burned.timely
theorem stranded : Burned.Stranded := Burned.stranded
theorem productNeedsPoints : ProductNeedsPoints := LowerBounds.Copies.productNeedsPoints
theorem disjointSets : Secret.DisjointSets := Secret.disjointSets
theorem secretBounded : Secret.BoundedDelays := Secret.boundedDelays
theorem secretUnbounded : Secret.UnboundedDelays := Secret.unboundedDelays
theorem secretAtBLS : Secret.AtBLS := Secret.atBLS
theorem collapses : Collapse.Collapses := Collapse.collapses
theorem blockCount : Collapse.BlockCount := Collapse.blockCount

end LowerBounds.Copies.Main
