import Block.Active.Proof.Played.Top
/-! # The witnesses for blocks on real messages under an active network -/
namespace Block.Active

theorem active_passes : Played.Passes := Played.passes
theorem active_meets : Played.Meets := Played.meets
end Block.Active
