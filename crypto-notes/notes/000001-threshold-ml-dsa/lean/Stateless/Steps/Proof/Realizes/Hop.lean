import Stateless.Steps.Proof.Realizes.HopProof
import Stateless.Steps.Proof.Realizes.HopOne
import Stateless.Steps.Proof.Realizes.HopTwo
/-! # The ideal answers are those of `ahead` until the run is dead -/
namespace Stateless.Steps.Ops
theorem idealizes : Idealizes := Hop.idealizes_of Hop.twoTied Hop.oneTied
end Stateless.Steps.Ops
