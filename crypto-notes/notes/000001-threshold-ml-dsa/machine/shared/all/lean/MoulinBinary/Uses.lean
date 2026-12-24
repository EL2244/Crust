import MoulinBinary.Time
/-! What the definitions on calling programs give. -/
namespace Threshold.Processor.Control
open Lang
/-- The calling program of Served makes the same calls. -/
theorem served_events {ε : Type} {B : Binary ε} {code : ε → Proc} (h : Served B code) (H : Caller ε) (p : ε → List Nat → Prop)
    (hp : ∀ e ins, p e (ins.map (·.length)) → (∀ b ∈ ins, ∀ x ∈ b, x < 256) → (H.call B code e ins).Ready (H.start e ins) ins) :
    ∃ H' : Caller ε, H'.Ok B code ∧ ∀ e ins, p e (ins.map (·.length)) → H'.events B code e ins = H.events B code e ins := by
  obtain ⟨H', ok, same⟩ := h H p hp
  exact ⟨H', ok, fun e ins q => by rw [Caller.events, Caller.events, (same e ins q).1, (same e ins q).2]⟩
end Threshold.Processor.Control
