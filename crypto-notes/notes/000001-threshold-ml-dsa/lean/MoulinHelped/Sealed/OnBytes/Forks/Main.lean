import MoulinHelped.Sealed.OnBytes.Forks.Proof
/-! # The theorem on forked signers in the sealed game on bytes -/
namespace MoulinHelped.Sealed.OnBytes
theorem bytes_forks_borne : BytesBorne := fun _ _ _ e hG few => ⟨fun _ A => forked_le e hG few _ A, fun A => forked_le e hG few _ A⟩
theorem bytes_few_forks : BytesFew := fun _ _ _ hG => ⟨fun _ A => few_reach hG _ A, fun A => few_reach hG _ A⟩
end MoulinHelped.Sealed.OnBytes
