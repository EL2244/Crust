import Refine.MoulinMajorityFull.Proof.SpongeKnownOut
namespace Refine.MoulinMajorityFull.Keccak.Known
theorem long_4 : ∀ s, long (Tables.entryBytes (0, 4, s)) = true := by decide +kernel
theorem long_5 : ∀ s, long (Tables.entryBytes (0, 5, s)) = true := by decide +kernel
end Refine.MoulinMajorityFull.Keccak.Known
