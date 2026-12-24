import Refine.Rime.Proof.Host
/-! # The calls of host.rs and the frames of link.rs -/
namespace Rime.Tie
/-- Frames of replies, the request for two signers that notes silence, and the calls on expected values. -/
theorem hosts [Form] : Host.Frames ∧ Host.Notes ∧ Host.Expects ∧ Host.Places := ⟨Host.frames, Host.notes, Host.expects, Host.places⟩
end Rime.Tie
