import MoulinMajority.Sealed.OnBytes.Forks.Proof
/-! # The theorem on forked signers in the sealed game on bytes -/
namespace MoulinMajority.Sealed.OnBytes
theorem bytes_forks_borne : BytesBorne := fun _ _ _ e hG few => ⟨fun _ A => forked_le e hG few _ A, fun A => forked_le e hG few _ A⟩
end MoulinMajority.Sealed.OnBytes
