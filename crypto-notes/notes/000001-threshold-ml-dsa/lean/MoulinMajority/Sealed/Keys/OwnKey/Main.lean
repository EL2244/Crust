import MoulinMajority.Sealed.Keys.OwnKey.Proof
/-! # The theorems on approvals under one public key -/
namespace MoulinMajority.Sealed.Keys.OwnKey
theorem between : Between := Keys.between
theorem unforgeable : UnforgeableHere := unforgeableHere
theorem unforgeable_quantum : UnforgeableHereQuantum := unforgeableHereQuantum
theorem tearing_is_risk : TearingIsRisk := fun _ _ => Keys.tearing_is_risk
theorem borne : BorneHere := borneHere
theorem floors : FloorsHere := fun G h c M a b => ⟨floor93 G h c M a b, empty253 G h c M a b⟩
end MoulinMajority.Sealed.Keys.OwnKey
