import Ogive.Statement.Rows
import Ogive.Statement.Vectors
import Ogive.Statement.Widths
import Ogive.Statement.Adaptive
import Ogive.Proof.Attempt.Steps
import Ogive.Proof.Tables
import Ogive.Proof.Shared.Approvals
import Ogive.Proof.Shared.HostsThree
import Ogive.Proof.Shared.HostsPairs
import Ogive.Proof.Core.Calls
import Ogive.Proof.Rows.All
import Ogive.Proof.Rows.VectorsRound
import Ogive.Proof.Adaptive.ThreeAll
import Ogive.Proof.Adaptive.PairsAll
import Ogive.Proof.Shared.OneList
import Ogive.Proof.Pairs.Top
import Ogive.Proof.Three.Top
import Ogive.Proof.Circuit.All
/-! # The top theorems on Ogive -/
namespace Ogive.Main
/-- Lemma 1 (c): a challenge input is new. -/
theorem freshInputs : FreshInputs := Ogive.freshInputs
/-- The dither with a normal pad. -/
theorem dithers : Dithers := Ogive.dithers
/-- Verdict bits. -/
theorem verdicts : Verdicts := Ogive.verdicts
/-- The word of a stage. -/
theorem words : Words := Ogive.words
/-- Lemma 5: draws on a grid. -/
theorem gridDraws : GridDraws := Ogive.gridDraws
/-- Lemma 4: one attempt of three signers. -/
theorem oneAttempt : Three.OneAttempt := Three.oneAttempt
/-- The core of three signers. -/
theorem threeCore : Three.CoreStep := Three.coreStep
/-- The core of two pairs. -/
theorem pairsCore : Pairs.CoreStep := Pairs.coreStep
/-- Blocks, coin and what a list shows, among three signers. -/
theorem threeFront : Three.FrontStep := Three.frontStep
/-- Blocks, coin and what shows, among two pairs. -/
theorem pairsFront : Pairs.FrontStep := Pairs.frontStep
/-- Approvals among three signers. -/
theorem threeApprovals : Three.Approvals := Three.approvals
/-- Approvals among two pairs. -/
theorem pairsApprovals : Pairs.Approvals := Pairs.approvals
/-- Approvals on one list. -/
theorem oneList : OneList := Ogive.oneList
/-- Calls of the reductions for three signers. -/
theorem threeHosts : Three.Hosts := fun Γ => ⟨Three.hosts_front Γ, Three.hosts_core Γ⟩
/-- Calls of the reductions for two pairs. -/
theorem pairsHosts : Pairs.Hosts := fun slots Γ => ⟨Pairs.hosts_front slots Γ, Pairs.hosts_core slots Γ⟩
/-- The constants of the score. -/
theorem constants : Constants := Ints.constants
/-- Lemma 1 on the integers. -/
theorem program : Program := Ints.program
/-- The number of a kit. -/
theorem excess : Excess := Ints.excess
/-- Lemma 2 on the integers. -/
theorem scored : Scored := Ints.scored
/-- The grids. -/
theorem grids : Grids := Ints.grids
/-- Lemma 3 on the integers. -/
theorem drawn : Drawn := Ints.drawn
/-- Pads and the shift. -/
theorem padded : Padded := Ints.padded
/-- Test vectors. -/
theorem vectors : Vectors := Ints.vectors
/-- The samplers of three signers. -/
theorem sampled : Three.Sampled := Ints.sampled
/-- The loss of two pairs. -/
theorem losses : Pairs.Losses := Ints.losses
/-- The rows meet the conditions of Theorem 1. -/
theorem rowsFit : Three.RowsFit := Ints.rowsFit
/-- Bits lost. -/
theorem bitsLost : Three.BitsLost := Ints.bitsLost
/-- A vector of Noise. -/
theorem noiseVector : NoiseVector := Ints.noiseVector
/-- Vectors of Count. -/
theorem countVectors : CountVectors := Ints.countVectors
/-- Vectors of Round. -/
theorem roundVectors : RoundVectors := Ints.roundVectors
/-- Nonces are inputs of Lemma 1. -/
theorem inside : Inside := Ints.inside
/-- The words of Round. -/
theorem widths : Widths := Ints.widths
/-- Vectors of ties. -/
theorem tieVectors : TieVectors := Ints.tieVectors
/-- The loss at a level. -/
theorem atLevel : Three.AtLevel := Ints.atLevel
/-- Stock pieces, three signers. -/
theorem threeStock : Three.Stock := Ints.three_stock
/-- Stock pieces, two pairs. -/
theorem pairsStock : Pairs.Stock := Ints.pairs_stock
/-- The guess, three signers. -/
theorem threeGuess : Three.Adaptive.Guess := Three.Adaptive.guesses
/-- The cost of the guess, three signers. -/
theorem threeCosts : Three.Adaptive.Costs := Three.Adaptive.costs
/-- The adaptive game covers the static one, three signers. -/
theorem threeCovers : Three.Adaptive.Covers := Three.Adaptive.covers
/-- The guess, two pairs. -/
theorem pairsGuess : Pairs.Adaptive.Guess := Pairs.Adaptive.guesses
/-- The cost of the guess, two pairs. -/
theorem pairsCosts : Pairs.Adaptive.Costs := Pairs.Adaptive.costs
/-- The adaptive game covers the static one, two pairs. -/
theorem pairsCovers : Pairs.Adaptive.Covers := Pairs.Adaptive.covers
/-- Theorem 1. -/
theorem threeUnforgeable : Three.Unforgeable := Three.unforgeable_of threeFront threeCore threeHosts
/-- Theorem 1 in numbers. -/
theorem threeInNumbers : Three.InNumbers := Ints.three_inNumbers threeUnforgeable
/-- Theorem 1 for adaptive corruption. -/
theorem threeAdaptive : Three.Adaptive.Unforgeable := Three.Adaptive.unforgeable threeUnforgeable
/-- The same in numbers. -/
theorem threeAdaptiveInNumbers : Three.Adaptive.InNumbers := Three.Adaptive.inNumbers threeInNumbers
/-- Theorem 2. -/
theorem pairsUnforgeable : Pairs.Unforgeable := Pairs.unforgeable_of pairsFront pairsCore pairsHosts
/-- Theorem 2 in numbers. -/
theorem pairsInNumbers : Pairs.InNumbers := Ints.pairs_inNumbers pairsUnforgeable
/-- Theorem 2 for adaptive corruption. -/
theorem pairsAdaptive : Pairs.Adaptive.Unforgeable := Pairs.Adaptive.unforgeable pairsUnforgeable
/-- The same in numbers. -/
theorem pairsAdaptiveInNumbers : Pairs.Adaptive.InNumbers := Pairs.Adaptive.inNumbers pairsInNumbers
/-- The shapes of the circuit. -/
theorem kitShapes : Wires.Shapes := Wires.shapes
/-- Gates and layers. -/
theorem kitCounts : Wires.Counts := Wires.counts
/-- The circuit on plain bits. -/
theorem kitComputes : Wires.Computes := Wires.computes
/-- Pieces sum to values. -/
theorem kitSums : Wires.Sums := Wires.sums
/-- Lemma 2 (c) on runs. -/
theorem kitRuns : Wires.Runs := Wires.runs
/-- A faithful run. -/
theorem kitSpreads : Wires.Spreads := Wires.spreads
/-- A control: the values η. -/
theorem kitNeeds : Wires.Needs := Wires.needs
/-- Lemma 2 (d) for the layers. -/
theorem kitHides : Wires.Hides := Wires.hides
/-- The kits of the ideal pool. -/
theorem kitModels : Wires.Models := Wires.models
/-- Runs exist. -/
theorem kitSolvable : Wires.Solvable := Wires.solvable
/-- Honest play is a lie. -/
theorem kitPlays : Wires.Plays := Wires.plays
/-- A control: a lie that moves E. -/
theorem kitMoves : Wires.Moves := Wires.moves
end Ogive.Main
