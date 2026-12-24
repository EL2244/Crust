import Refine.ChainLocked.Witness.Locks
import Refine.ChainLocked.Witness.Forms
import Refine.ChainLocked.Witness.Card
/-! # The crate chain-locked: runs that reach a locked block and each form of certificate -/
namespace Refine.ChainLocked.Witness

theorem locksOne : LocksOne := Refine.ChainLocked.locksOne
theorem scopeMet : ScopeMet := Refine.ChainLocked.scopeMet
theorem cardPasses : CardPasses := Refine.ChainLocked.cardPasses
theorem formsAll : FormsAll := Refine.ChainLocked.formsAll

end Refine.ChainLocked.Witness
