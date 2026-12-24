import MoulinMajority.Sessions.Refused.Quantum.Statement
import MoulinMajority.Sessions.Refused.Proof
/-! # The quantum bound behind the swap -/
noncomputable section
namespace MoulinMajority.Sessions.Refused.Quantum.Proof
open Common Common.Threshold Common.Threshold.Refused
theorem unforgeable : Unforgeable := fun G V Y D =>
  ⟨fun A => ((swap_plain _ _ _ _ (model D)).2 _ _ 4).1 _ (.head _) A, fun n₀ M₀ S₀ M n d h A a b c e u m =>
    ⟨⟨swap_caps u, swap_sends_quantum u m⟩, by
      have k := Sessions.unforgeable_quantum G V Y D n₀ M₀ S₀ M n d h _ a b c e (swap_caps u) (swap_sends_quantum u m)
      have s : stricter D A.shadow = forgery D (A.inside (plain D).swap).shadow := swap_quantum (Refused.Proof.deaf G V Y D) u _ _ _
      rw [s]; exact k⟩⟩
end MoulinMajority.Sessions.Refused.Quantum.Proof
