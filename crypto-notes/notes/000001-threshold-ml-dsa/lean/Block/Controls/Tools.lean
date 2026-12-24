import Block.Controls.Main
/-! # The games on real messages speak of something

The claims on real messages hold for each PRF and hash of digests. Here is one pair, of constant functions. It is no secure pair. -/
noncomputable section
namespace Block.Controls.Wire
open Common Moulin Block.Wire

/-- A constant hash and a constant PRF. -/
def constant [MoulinTracked.Signer.Kit] : Functions := ⟨fun _ => 0, fun _ _ => 0⟩
/-- **Under this pair the game can be won.** -/
def Named : Prop := AnyKit fun [_] [_] => ∀ msg, 0 < wireForgery constant caps {1, 3} (forger constant msg)
theorem named : Named := fun msg => wire_forges constant msg
end Block.Controls.Wire
