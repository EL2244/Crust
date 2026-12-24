import Stateless.Steps.Proof.Adder.Order
import Stateless.Steps.Proof.Adder.Fixed
import Stateless.Steps.Proof.Adder.Computes
import Stateless.Steps.Proof.Completes
import Stateless.Steps.Proof.Signs
import Stateless.Steps.Proof.Realizes.All
import Stateless.Steps.Proof.Realizes.Asks
import Stateless.Steps.Proof.Plan
import Stateless.Steps.Proof.Cap
import Stateless.Steps.Proof.Reach.Top
import Stateless.Main
/-! # Steps 1 to 5 of the stateless signer: the theorems -/
namespace Stateless.Steps

theorem ordered' : Ordered := ordered
theorem computes' : Computes := computes
theorem dealerFixed' : DealerFixed := dealerFixed
theorem openerFixed' : OpenerFixed := openerFixed
theorem counts' : Counts := counts
theorem completes' : Completes := completes
theorem honestRunSigns' : HonestRunSigns := honestRunSigns
theorem realizes' : Realizes := realizes
theorem asksFew' : AsksFew := asksFew
theorem staysInReach' : StaysInReach := Reach.staysInReach_of Ops.sameCode Ops.onFixed asksFew
theorem unique65' : Unique65 := unique65_of realizes asksFew Stateless.sessionsUnique65'
theorem uniqueTail65' : UniqueTail65 := uniqueTail65_of unique65'
theorem uniqueReach65' : UniqueReach65 := uniqueReach65_of unique65' staysInReach'
theorem uniqueLabels65' : UniqueLabels65 := uniqueLabels65_of unique65'
theorem uniqueAll65' : UniqueAll65 := uniqueAll65_of realizes asksFew Stateless.sessionsUniqueAll65'
end Stateless.Steps
