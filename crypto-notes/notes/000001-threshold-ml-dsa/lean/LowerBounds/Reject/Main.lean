import LowerBounds.Reject.Proof.Local
import LowerBounds.Reject.Proof.Chain
import LowerBounds.Reject.Proof.BoxBounds
import LowerBounds.Reject.Proof.Free
import LowerBounds.Reject.Proof.Mean
import LowerBounds.Reject.Proof.Blame
import LowerBounds.Reject.Proof.Quantile
import LowerBounds.Reject.Proof.BoxAny
/-! # Local nonces and the rejection test: the theorems -/
namespace LowerBounds.Reject

/-- Under exact key-free simulation no test whose passes meet a public check passes more often than local tests followed by that check, which
reach the mass of the product of the lower envelopes on it. -/
theorem localIsBest : LocalIsBest := localIsBest_holds

/-- With no check on the responses, the bound is the product of the masses of the envelopes. -/
theorem ceilingProduct : CeilingProduct := ceilingProduct_holds

/-- For a box of half-width a >= 49 eta and key parts of size eta, the envelope keeps the fraction 1 - 49 eta / a of each of
the 1,280 coefficients. -/
theorem boxEnvelope : BoxEnvelope := boxEnvelope_holds

/-- For box pieces and key parts of sizes eta_j, the bound with the verifier's check is the factor of one coefficient to the power 1,280. -/
theorem boxExact : BoxExact := boxExact_holds

/-- For one party with a uniform s1, FIPS 204's test on z is exactly key-free and passes with chance (1048183/1048576)^1280,
and no exactly key-free test on its nonce passes with chance over (1048184/1048576)^1280. -/
theorem fipsIsBest : FipsIsBest := fipsIsBest_holds

/-- If the box half-widths, each less the shift 196, sum to at most 524,091, an exactly key-free test on independent
key parts of stock size passes with chance at most exp(-250,880 T^2 / (524,091 + 196 T)), about exp(-0.48 T^2) for
small T. -/
theorem boxSquare : BoxSquare := boxSquare_holds

/-- For any box widths, T <= 1000 and key parts of size at least eta0 <= 4, an exactly key-free test whose passes
verify passes with chance at most exp(-min(eta0 T^1.5 / 16, 17.5)). -/
theorem boxAnyWidths : BoxAnyWidths := boxAnyWidths_holds

/-- With an error and free inputs, bounds for one party multiply over the parties. -/
theorem freeInputs : FreeInputs := freeInputs_holds

/-- The L1 distance is an error measure, and a level that key parts of mass pi stay under gives a bound for
one party. -/
theorem quantile : Quantile := quantile_holds

/-- A box obeys that bound with the shift that key parts of mass pi reach in place of the largest shift. -/
theorem boxQuantile : BoxQuantile := boxQuantile_holds

/-- The same step on bare numbers. -/
theorem chain : Chain := chain_holds

/-- A test that passes with chance p moves the mean of some party's piece by at most the root of V (1/p - 1) over T. -/
theorem meanShift : MeanShift := meanShift_holds

/-- If the refusal chances in a set B of parties sum to one or more, the rest of B can stall signing after seeing the
flag of its one honest party, and a rule that reads only the flags and names someone with chance delta names an honest
party, in some world, with chance at least delta over the size of B. -/
theorem refusalsDoNotName : RefusalsDoNotName := refusalsDoNotName_holds

/-- Flags with the honest pass rates and no attempt in which all pass exist only if the refusal chances sum to one or
more. -/
theorem blockingNeedsRates : BlockingNeedsRates := blockingNeedsRates_holds

end LowerBounds.Reject
