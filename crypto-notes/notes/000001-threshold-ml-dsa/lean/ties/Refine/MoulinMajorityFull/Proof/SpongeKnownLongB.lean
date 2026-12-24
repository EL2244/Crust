import Refine.MoulinMajorityFull.Proof.SpongeKnownOut
namespace Refine.MoulinMajorityFull.Keccak.Known
theorem long_2 : ∀ s, long (Tables.entryBytes (0, 2, s)) = true := by decide +kernel
theorem long_3 : ∀ s, long (Tables.entryBytes (0, 3, s)) = true := by decide +kernel
end Refine.MoulinMajorityFull.Keccak.Known
