import ExactSeeds.Proof.ValuesExact
import ExactSeeds.Proof.ValuesCounts
import ExactSeeds.Proof.MiddleLeaks
import ExactSeeds.Proof.MiddlePass
import ExactSeeds.Proof.Delta
import ExactSeeds.Proof.Wide
import ExactSeeds.Proof.Kept
import ExactSeeds.Proof.GameAsks
import ExactSeeds.Proof.GameSizes
import ExactSeeds.Proof.GuessLaw
import ExactSeeds.Proof.DetachRun
import ExactSeeds.Proof.Sorting
import ExactSeeds.Proof.One
import ExactSeeds.Proof.Detach
import ExactSeeds.Proof.GameFresh
import ExactSeeds.Proof.GameTop
import ExactSeeds.Proof.Guess
import ExactSeeds.Proof.LinesBits
import ExactSeeds.Proof.LinesColumns
import ExactSeeds.Proof.LinesFold
import ExactSeeds.Proof.LinesHidden
import ExactSeeds.Proof.LinesNonce
import ExactSeeds.Proof.LinesFillNonce
import ExactSeeds.Proof.LinesRoundSteps
import ExactSeeds.Proof.LinesRound
import ExactSeeds.Proof.LinesDigit
import ExactSeeds.Proof.LinesSlot
import ExactSeeds.Proof.LinesFillKey
import ExactSeeds.Proof.LinesRankCodes
import ExactSeeds.Proof.RulesMarks
import ExactSeeds.Proof.KeysCalls
import ExactSeeds.Proof.Rules
import ExactSeeds.Proof.KeysReduce
import ExactSeeds.Proof.Keys
import ExactSeeds.Proof.Runs
import ExactSeeds.Proof.Reduce
import ExactSeeds.Proof.LinesLeaders
import ExactSeeds.Proof.LinesShort
import ExactSeeds.Proof.LinesRankSmall
import ExactSeeds.Proof.LinesRankCycle
import ExactSeeds.Proof.RulesApprovals
import ExactSeeds.Proof.RulesHashes
import ExactSeeds.Proof.BatchForms
import ExactSeeds.Proof.BatchHands
import ExactSeeds.Proof.BatchPlain
import ExactSeeds.Proof.BatchLaw
import ExactSeeds.Proof.BatchDealt
import ExactSeeds.Proof.BatchRounds
import ExactSeeds.Proof.Further
import ExactSeeds.Proof.FurtherSizes
import ExactSeeds.Proof.FurtherWritten
import ExactSeeds.Proof.FurtherTie
import ExactSeeds.Proof.FurtherJoint
import ExactSeeds.Proof.Whole
import ExactSeeds.Proof.Redraw
import ExactSeeds.Proof.DealingsLeaders
import ExactSeeds.Proof.DealingsDraw
import ExactSeeds.Proof.DealingsCodes
import ExactSeeds.Proof.KeyBatchPlain
import ExactSeeds.Proof.KeyBatchLaw
import ExactSeeds.Proof.KeyBatchEnough
import ExactSeeds.Proof.RoundsViews
import ExactSeeds.Proof.RedrawKeys
import ExactSeeds.Proof.RealDealers
/-! # The claims on the standard's tests on seeds -/
namespace ExactSeeds

theorem low_test : LowTest := Proof.lowTest
theorem nonce_test : NonceTest := Proof.nonceTest
theorem hint_rule : HintRule := Proof.hintRule
theorem count_rule : CountRule := Proof.countRule
theorem zone : Zone := Proof.zone
theorem passing : Passing := Proof.passing
theorem split : Split := Proof.split
theorem exact : Exact := Proof.exact
theorem design_delta : DesignDelta := Proof.designDelta
theorem middle_leaks : MiddleLeaks := Proof.middleLeaks
theorem middle_low : MiddleLow := Proof.middleLow
theorem middle_nonce : MiddleNonce := Proof.middleNonce
theorem mean_wide : MeanWide := Proof.meanWide
theorem mean_kept : MeanKept := Proof.meanKept
theorem online_asks : Online.Asks := Proof.asks
theorem online_hashes : Online.Hashes := Proof.hashes
theorem distribution : Online.Distribution := Proof.distribution
theorem carried : Online.Carried := Proof.carried
theorem sizes : Online.Sizes := Proof.sizes_of Proof.designDelta Proof.meanWide Proof.meanKept
theorem sort_symmetric : Sorter.Symmetric := Proof.symmetric
theorem sort_block : Sorter.Block := Proof.block
theorem sort_capped : Sorter.Capped := Proof.capped
theorem sort_sorted : Sorter.Sorted := Proof.sorted
theorem sort_overflow : Sorter.Overflow := Proof.overflow
theorem sort_trim : Sorter.Trim := Proof.trimmed
theorem sort_kinds : Sorter.Kinds := Proof.kinds
theorem sort_filled : Sorter.Filled := Proof.filled
theorem sort_design : Sorter.Design := Proof.designLayouts
theorem online_unforgeable : Online.Unforgeable := Proof.unforgeable_of Proof.detach (Proof.fresh_of Proof.oneMessage)
theorem online_strong : Online.StrongUnforgeable := 
  Proof.strongUnforgeable_of Proof.detach (Proof.fresh_of Proof.oneMessage) Proof.guessAmong
theorem full_adder : Lines.FullAdder := Proof.fullAdder
theorem ripple : Lines.Ripple := Proof.ripple
theorem many_operands : Lines.ManyOperands := Proof.manyOperands
theorem rows : Lines.Rows := Proof.rows
theorem hidden_lines : Lines.HiddenLines := Proof.hiddenLines
theorem leaders : Lines.Leaders := Proof.leaders
theorem absorb : Lines.Absorb := Proof.absorb
theorem difference : Lines.Difference := Proof.difference
theorem no_difference : Lines.NoDifference := Proof.noDifference
theorem two_names : Lines.TwoNames := Proof.twoNames
theorem fold_bits : Lines.FoldBits := Proof.foldBits
theorem open_top : Lines.OpenTop := Proof.openTop
theorem one_ripple : Lines.OneRipple := Proof.oneRipple
theorem nonce_law : Lines.NonceLaw := Proof.nonceLaw
theorem rounding_steps : Lines.RoundingSteps := Proof.roundingSteps
theorem rounding : Lines.Rounding := Proof.rounding
theorem rounding_one : Lines.RoundingOne := Proof.roundingOne
theorem digit : Lines.Digit := Proof.digit
theorem digit_law : Lines.DigitLaw := Proof.digitLaw
theorem powers : Lines.Powers := Proof.powers
theorem link : Lines.Link := Proof.link
theorem slot_mask : Lines.SlotMask := Proof.slotMask
theorem tables : Lines.Tables := Proof.tables
theorem mark_form : Lines.MarkForm := Proof.markForm
theorem gate_sum : Lines.GateSum := Proof.gateSum
theorem key_digits : Lines.KeyDigits := Proof.keyDigits
theorem key_law : Lines.KeyLaw := Proof.keyLaw
theorem rank_nine : Lines.Rank9 := Proof.rank9
theorem rank_seventeen : Lines.Rank17 := Proof.rank17
theorem sort_marks : Sorter.SlotMarks := Proof.slotMarks
theorem marks : Protocol.Marks := Proof.marks
theorem bounded : Protocol.Bounded := Proof.bounded
theorem approved : Protocol.Approved := Proof.approved
theorem keys_reduce : Keys.Reduces := Proof.keysReduces
theorem keys_asks : Keys.Asks := Proof.keysAsks
theorem completes_signs : Completes.Signs := Proof.signs
theorem completes_one : Completes.OneAttempt := Proof.oneAttempt
theorem completes_loop : Completes.StockLoop := Proof.stockLoop
theorem completes_carried : Completes.Carried := Proof.runCarried
theorem completes_accepted : Completes.Accepted := Proof.accepted
theorem completes_can_sign : Completes.CanSign := Proof.canSign
theorem reduces : Protocol.Reduces := Proof.reduces
theorem unforgeable : Protocol.Unforgeable := Proof.protocolUnforgeable_of reduces online_unforgeable online_strong
theorem keys_unforgeable : Keys.Unforgeable := Proof.keysUnforgeable_of reduces online_unforgeable online_strong
theorem gate_hidden : Lines.GateHidden := Proof.gateHidden
theorem shortfall : Lines.Shortfall := Proof.shortfall
theorem rank_thirteen : Lines.Rank13 := Proof.rank13
theorem rank_twenty_five : Lines.Rank25 := Proof.rank25
theorem approvals_one_key : Approvals.OneKey := Proof.oneKey
theorem approvals_many_keys : Approvals.ManyKeys := Proof.manyKeys
theorem keys_approved : Approvals.Approved := Proof.keysApproved
theorem approvals_unforgeable : Approvals.Unforgeable := Proof.approvalsUnforgeable_of keys_unforgeable
theorem hashes_online : Approvals.HashesOnline := Proof.hashesOnline
theorem hashes_guess : Approvals.HashesGuess := Proof.hashesGuess
theorem keys_hashes : Approvals.Hashes := Proof.keysHashes
theorem batch_forms : Batch.Forms := Proof.forms
theorem batch_hands : Batch.Hands := Proof.hands
theorem batch_opens : Batch.Opens := Proof.opens
theorem batch_law : Batch.BatchLaw := Proof.batchLaw
theorem batch_spoil : Batch.Spoil := Proof.spoil
theorem batch_dealt : Batch.Dealt := Proof.dealt
theorem batch_simulated : Batch.Simulated := Proof.simulated
theorem batch_unforgeable : Batch.Unforgeable := Proof.batchUnforgeable_of unforgeable
theorem tie : Further.Tie := Proof.tie
theorem joint : Further.Joint := Proof.joint
theorem joint_size : Further.JointSize := Proof.jointSize
theorem usual : Further.Usual := Proof.usual
theorem often : Further.Often := Proof.often
theorem close : Further.Close := Proof.close
theorem standard_key : Further.StandardKey := Proof.standardKey
theorem as_written : Further.AsWritten := Proof.asWritten
theorem strong_sizes : Further.StrongSizes := Proof.strongSizes
theorem eight_at_once : Further.EightAtOnce := Proof.eightAtOnce
theorem factor_range : Further.FactorRange := Proof.factorRange
theorem whole : Further.Whole := Proof.whole
theorem at_design : Further.AtDesign := Proof.atDesign
theorem in_rounds : Further.InRounds := Proof.inRounds
theorem batch_written : Batch.Written := Proof.written
theorem batch_programs : Batch.Programs := Proof.programs
theorem batch_inverses : Batch.Inverses := Proof.inverses
theorem gates_dealt : Batch.GatesDealt := Proof.gatesDealt
theorem codes_dealt : Batch.CodesDealt := Proof.codesDealt
theorem leaders_dealt : Batch.LeadersDealt := Proof.leadersDealt
theorem true_targets : Batch.TrueTargets := Proof.trueTargets
theorem real_dealers : Batch.RealDealers := Proof.realDealers
theorem key_hands : KeyBatch.Hands := Proof.keyHands
theorem key_opens : KeyBatch.Opens := Proof.keyOpens
theorem key_batch_law : KeyBatch.Law := Proof.keyBatchLaw
theorem key_spoil : KeyBatch.Spoil := Proof.keySpoil
theorem key_enough : KeyBatch.Enough := Proof.keyEnough
theorem rounds_views : Batch.Views := Proof.views
theorem rounds_keys_views : Batch.KeysViews := Proof.keysViews
theorem rounds_games : Batch.GamesSimulated := Proof.gamesSimulated
theorem rounds_approved : Batch.Approved := Proof.roundsApproved
theorem rounds_few_votes : Batch.FewVotes := Proof.fewVotes_of approvals_one_key approvals_many_keys
theorem rounds_keys_unforgeable : Batch.KeysUnforgeable := Proof.roundsKeysUnforgeable_of keys_unforgeable approvals_unforgeable
theorem rounds_whole : Batch.Whole := Proof.roundsWhole_of whole
theorem rounds_at_design : Batch.AtDesign := Proof.roundsAtDesign_of at_design
theorem rounds_calls : Batch.SimulatorCalls := Proof.simulatorCalls
theorem rounds_hashes : Batch.Hashes := Proof.roundsHashes_of keys_hashes
theorem rounds_output : Batch.Output := Proof.roundsOutput
theorem rounds_counts : Batch.Counts := Proof.roundsCounts
theorem rounds_goes_on : Batch.GoesOn := Proof.goesOn
theorem rounds_signs : Batch.Signs := Proof.roundsSigns_of completes_loop
theorem rounds_carried : Batch.Carried := Proof.roundsCarried_of completes_one completes_carried
theorem rounds_accepted : Batch.Accepted := Proof.roundsAccepted_of completes_accepted rounds_carried
theorem rounds_can_sign : Batch.CanSign := Proof.roundsCanSign_of completes_can_sign
theorem written_simulated : Batch.WrittenSimulated := Proof.writtenSimulated
theorem written_unforgeable : Batch.WrittenUnforgeable := Proof.writtenUnforgeable_of unforgeable
theorem written_keys : Batch.WrittenKeys := Proof.writtenKeys
theorem codes_realize : Batch.CodesRealize := Proof.codesRealize_of written_unforgeable
theorem leaders_realize : Batch.LeadersRealize := Proof.leadersRealize_of written_unforgeable
end ExactSeeds
