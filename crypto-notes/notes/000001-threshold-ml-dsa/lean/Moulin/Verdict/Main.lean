import Moulin.Proof.Rejection.Split
/-! # The verdict theorem -/
namespace Moulin
theorem verdict : Verdict.Claim := Verdict.Bridge.claim
theorem split_exists : ∀ ρ ∈ [Row.small, Row.large], Nonempty (Verdict.Split ρ 2) := Verdict.Bridge.split_exists
end Moulin
