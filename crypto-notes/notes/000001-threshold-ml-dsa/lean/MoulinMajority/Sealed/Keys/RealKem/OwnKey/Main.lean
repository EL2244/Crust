import MoulinMajority.Sealed.Keys.RealKem.OwnKey.Proof
/-! # The theorems on approvals under one public key, with a KEM that all can run -/
namespace MoulinMajority.Sealed.Keys.RealKem.OwnKey
theorem unforgeable : UnforgeableHere := unforgeableHere
theorem unforgeable_quantum : UnforgeableHereQuantum := unforgeableHereQuantum
theorem stricter : Stricter := RealKem.stricter
theorem borne : BorneHere := borneHere
theorem short_test : ShortTest := shortTest
theorem won : WonHere := wonHere
end MoulinMajority.Sealed.Keys.RealKem.OwnKey
