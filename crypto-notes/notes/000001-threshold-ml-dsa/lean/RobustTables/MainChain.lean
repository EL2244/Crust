import RobustTables.MainBatches
import RobustTables.Proof.Chain.Shown
import RobustTables.Proof.Chain.Calls
import RobustTables.Proof.Chain.Numbers
import RobustTables.Proof.Chain.Joined
import RobustTables.Proof.Chain.Leaves
import RobustTables.Proof.Chain.Over
import RobustTables.Proof.Chain.Over.Own

/-! # Robust Frazil with batches and the run for u on messages: the theorems -/
namespace RobustTables.MainChain
open Chain

theorem shownStep : ShownStep := RobustTables.shownStep
theorem ownForms : OwnForms := Chain.ownForms
theorem lateLeaves : LateLeaves := Chain.lateLeaves
theorem toRuns : ToRuns := Chain.toRuns
theorem overRuns : OverRuns := Chain.overRuns
theorem translatorCalls : TranslatorCalls := Chain.translatorCalls
theorem onChain : OnChain := onChain_of lateLeaves toRuns overRuns translatorCalls shownStep Main.inNumbers Main.toLattices
theorem chainNumbers : ChainNumbers := Chain.chainNumbers

end RobustTables.MainChain
