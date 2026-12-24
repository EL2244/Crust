import Common.OracleGames.Proof.Chains
import Common.OracleGames.Proof.ReprogramMore
import Common.OracleGames.Proof.ReprogramTop
import Common.OracleGames.Witness.Hide
import Common.OracleGames.Witness.Search
import Common.OracleGames.Witness.Collide
import Common.OracleGames.Witness.SmallRange
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Overlay
import Common.OracleGames.Witness.Nest
import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.RulePass
import Common.OracleGames.Witness.Rule
import Common.OracleGames.Proof.AlikeRule
import Common.OracleGames.Witness.Dense
import Common.OracleGames.Witness.Whole
import Common.OracleGames.Proof.DenseCalls
import Common.OracleGames.Witness.RuleControls
import Common.OracleGames.Proof.HashChainTop
import Common.OracleGames.Proof.ClosedChainTop
import Common.OracleGames.Proof.HidePlainTop
import Common.Hops.Proof.ReprogramMany
import Common.OracleGames.Witness.HashChainRelay
import Common.OracleGames.Witness.ClosedChainTop
/-! # The claims on games, hosts and machines, with their witnesses and controls -/
namespace Common
theorem games : Reprogram.Counted ∧ Reprogram.CountedMean ∧ Reprogram.MassesLe ∧ Reprogram.Forgets ∧ Reprogram.Whole ∧ Hide.Counted ∧ Search.Counted ∧
    Collide.Counted ∧ SmallRange.Counted ∧ Counted ∧ Relayed ∧ Moved ∧ Averaged ∧ Relabelled ∧ Overlaid ∧ Older ∧ Chains ∧
    Dense ∧ Shadows ∧ Drawn ∧ DrawnShadow ∧ Served ∧ Nested ∧ Law.Served ∧ Law.Nested :=
  ⟨Reprogram.counted, Reprogram.countedMean, Reprogram.massesLe, Reprogram.forgets, Reprogram.whole, Hide.counted, Search.counted, Collide.counted,
    SmallRange.counted, counted, relayed, moved, averaged, relabelled, overlaid, older, chains, dense, shadows, drawn, drawnShadow,
    hosts⟩
theorem more_games : ReprogramMany.Counted ∧ HashChain.Counted ∧ HashChain.Closed.Counted ∧ HashChain.Closed.Narrower ∧
    Ahead.Bridged ∧ Ahead.BridgedOn :=
  ⟨ReprogramMany.counted, HashChain.counted, HashChain.Closed.counted, HashChain.Closed.narrower, Ahead.bridged, Ahead.bridged_stems⟩
theorem games_witnesses : Reprogram.Witness ∧ Reprogram.Controls ∧ Reprogram.FormControls ∧ Hide.Wit.Witness ∧ Hide.Wit.Shows ∧
    Hide.Wit.Controls ∧ Search.Witness ∧ Search.Controls ∧ Collide.Witness ∧ Collide.Controls ∧ SmallRange.Witness ∧
    SmallRange.Control ∧ RuleWitness ∧ RuleControls ∧ AskControls ∧ FitsControls ∧
    NeedsOneToOne ∧ NeedsLaws ∧ AveragedLives ∧ NeedsRoom ∧ ReadsPresent ∧
    NeedsStill ∧ DrawnLives ∧ AlikeLives ∧ NotAlike ∧ ServedWitness ∧ HostControls ∧ Law.ServedWitness ∧ Law.HostControls :=
  ⟨Reprogram.witness, Reprogram.controls, Reprogram.formControls, Hide.Wit.witness, Hide.Wit.shows, Hide.Wit.controls, Search.witness,
    Search.controls, Collide.witness, Collide.controls, SmallRange.witness, SmallRange.control, ruleWitness, ruleControls,
    askControls, fitsControls,
    needsOneToOne, needsLaws, averagedLives, needsRoom, readsPresent, needsStill, drawnLives,
    alikeLives, notAlike, hosts_witnesses⟩
open HashChain in
theorem chain_witnesses : (Wit.Witness ∧ Wit.NeedsNames ∧ Wit.NeedsShares ∧ Wit.NeedsParts ∧ Wit.Relays ∧ Wit.NeedsQuiet) ∧
    Closed.Wit.Witness ∧ Closed.Wit.NeedsClosed ∧ Closed.Wit.NeedsNames := ⟨Wit.all_hold, Closed.Wit.all_hold⟩
end Common
