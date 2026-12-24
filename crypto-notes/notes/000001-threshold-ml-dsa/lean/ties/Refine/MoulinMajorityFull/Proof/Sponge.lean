import Refine.MoulinMajorityFull.Proof.SpongeFour
namespace Refine.MoulinMajorityFull.Keccak
theorem sponged : Sponged := fun X => ⟨digests X, streams X, lanes_hold X⟩
end Refine.MoulinMajorityFull.Keccak
