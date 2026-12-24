import MoulinMajority.Sealed.OnBytes.Chosen.RealKem.OwnKey.Proof
/-! # The theorems on approvals under one public key, with a KEM that all can run -/
namespace MoulinMajority.Sealed.OnBytes.Chosen.RealKem.OwnKey
theorem unforgeable : UnforgeableHere := unforgeableHere
theorem unforgeable_quantum : UnforgeableHereQuantum := unforgeableHereQuantum
theorem unforgeable_under : UnforgeableHereUnder := unforgeableHereUnder
theorem stricter : Stricter := RealKem.stricter
theorem borne : BorneHere := borneHere
theorem short_test : ShortTest := shortTest
end MoulinMajority.Sealed.OnBytes.Chosen.RealKem.OwnKey
