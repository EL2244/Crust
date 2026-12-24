import LowerBounds.Reject.AnyLaw.Proof.Envelope
import LowerBounds.Reject.AnyLaw.Proof.Plain
import LowerBounds.Reject.AnyLaw.Proof.Checked
import LowerBounds.Reject.AnyLaw.Proof.Free
/-! # Local nonces of any density: the theorems -/
namespace LowerBounds.Reject.AnyLaw

/-- Numbers near one number in Hellinger distance have a mean near their weighted mean. -/
theorem weightedMean : WeightedMean := weightedMean_holds

/-- The weight on the lowest values reaches the envelope, measurably. -/
theorem reached : Reached := reached_holds

/-- Weights that also read coins give the same envelope. -/
theorem coins : Coins := coins_holds

/-- The envelope of a product lies under the product of the envelopes. -/
theorem products : Products := products_holds

/-- A plain protocol with a key-free proof passes at most about as often as the product of the envelopes allows. -/
theorem plainTests : PlainTests := plain_of weightedMean_holds reached_holds

/-- Any test on checked inputs passes at most about as often as the joint envelope allows. -/
theorem checkedInputs : CheckedInputs := checked_of weightedMean_holds reached_holds

/-- Under free inputs the masses of the envelopes multiply. -/
theorem freeInputs : FreeInputs := free_of weightedMean_holds reached_holds

end LowerBounds.Reject.AnyLaw
