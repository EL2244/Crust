import RobustTables.Statement
import RobustTables.Proof.Ahead.Whole
import RobustTables.Proof.Ahead.Bare
import RobustTables.Proof.Ahead.Pairs
import RobustTables.Proof.Ahead.Joins
import RobustTables.Proof.After
import RobustTables.Proof.Ends
import RobustTables.Proof.CountsEvents
import RobustTables.Proof.CountsMisses
import RobustTables.Proof.CountsSpends
import RobustTables.Proof.Chosen
import RobustTables.Proof.Lattices
import RobustTables.Proof.GoOn
import RobustTables.Proof.Luck
import RobustTables.Proof.Sound.Whole
import RobustTables.Proof.Sworn
import RobustTables.Proof.Blame
import RobustTables.Proof.Run
import RobustTables.Proof.Run.Numbers
import RobustTables.Proof.RunPasses
import RobustTables.Proof.Both
import RobustTables.Proof.Passes
import RobustTables.Proof.Passes.Signs
import RobustTables.Proof.Rate
import RobustTables.Proof.Verified

/-! # Robust Frazil: the theorems -/
namespace RobustTables.Main

theorem aheadStep : AheadStep := RobustTables.aheadStep
theorem afterStep : AfterStep := RobustTables.afterStep
theorem noiseStep : NoiseStep := RobustTables.noiseStep
theorem lowerStep : LowerStep := RobustTables.lowerStep
theorem bareStep : BareStep := RobustTables.bareStep
theorem reduces : Reduces := reduces_of aheadStep afterStep noiseStep lowerStep bareStep
theorem unforgeable : Unforgeable := unforgeable_of aheadStep afterStep noiseStep lowerStep bareStep
theorem inNumbers : InNumbers := inNumbers_of aheadStep afterStep noiseStep lowerStep bareStep
theorem toLattices : ToLattices := toLattices_of reduces
theorem keysShut : KeysShut := keysShut_of aheadStep afterStep
theorem pairsShut : PairsShut := RobustTables.pairsShut
theorem events : Events := RobustTables.events
theorem misses : Misses := RobustTables.misses
theorem spends : Spends := RobustTables.spends
theorem chosen : Chosen := RobustTables.chosen
theorem progress : Progress := RobustTables.progress
theorem fewFoul : FewFoul := RobustTables.fewFoul
theorem servesOn : ServesOn := RobustTables.servesOn
theorem batchesGoOn : BatchesGoOn := RobustTables.batchesGoOn
theorem cleanForms : CleanForms := RobustTables.cleanForms
theorem testedPass : TestedPass := RobustTables.testedPass
theorem testedPassDrawn : TestedPassDrawn := RobustTables.testedPassDrawn
theorem stockLeft : StockLeft := RobustTables.stockLeft
theorem listedAttempts : ListedAttempts := RobustTables.listedAttempts
theorem listedSigned : ListedSigned := RobustTables.listedSigned
theorem fewBlank : FewBlank := RobustTables.fewBlank
theorem skippedFew : SkippedFew := RobustTables.skippedFew
theorem verifiedOften : VerifiedOften := RobustTables.verifiedOften
theorem lowMissSmall : LowMissSmall := RobustTables.lowMissSmall
theorem lowMissRare : LowMissRare := RobustTables.lowMissRare
theorem rowsExact : RowsExact := RobustTables.rowsExact
theorem swornSim : SwornSim := RobustTables.swornSim
theorem swornStep : SwornStep := RobustTables.swornStep
theorem swornNumbers : SwornNumbers := RobustTables.swornNumbers
theorem swornSigns : SwornSigns := RobustTables.swornSigns
theorem swornLattices : SwornLattices := swornLattices_of swornStep toLattices
theorem swornProgress : SwornProgress := RobustTables.swornProgress
theorem runStep : RunStep := RobustTables.runStep
theorem runReduces : RunReduces := runReduces_of runStep
theorem runToLattices : RunToLattices := runToLattices_of runStep toLattices
theorem runPasses : RunPasses := RobustTables.runPasses
theorem runNumbers : RunNumbers := runNumbers_of runStep inNumbers
theorem runRows : RunRows := RobustTables.runRows
theorem runCleared : RunCleared := RobustTables.runCleared
theorem runAdmitted : RunAdmitted := RobustTables.runAdmitted
theorem bothSim : BothSim := RobustTables.bothSim
theorem bothStep : BothStep := RobustTables.bothStep
theorem bothReduces : BothReduces := RobustTables.bothReduces
theorem bothSigns : BothSigns := RobustTables.bothSigns
theorem bothNumbers : BothNumbers := RobustTables.bothNumbers
theorem bothLattices : BothLattices := Both.bothLattices_of bothReduces runToLattices
theorem swornFoul : SwornFoul := RobustTables.swornFoul
theorem bothProgress : BothProgress := RobustTables.bothProgress
theorem bothFoul : BothFoul := RobustTables.bothFoul
theorem lookedSigns : LookedSigns := RobustTables.lookedSigns

end RobustTables.Main
