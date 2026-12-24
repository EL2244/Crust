import Refine.MoulinMajorityFull.Proof.SpongeKnownOut
namespace Refine.MoulinMajorityFull.Keccak.Known
theorem long_0 : ∀ s, long (Tables.entryBytes (0, 0, s)) = true := by decide +kernel
theorem long_1 : ∀ s, long (Tables.entryBytes (0, 1, s)) = true := by decide +kernel
end Refine.MoulinMajorityFull.Keccak.Known
