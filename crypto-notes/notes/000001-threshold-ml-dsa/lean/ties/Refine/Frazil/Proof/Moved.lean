import Refine.Frazil.Proof.Moved.Draw
/-! # The claim on the move -/
namespace Refine.Frazil

theorem moves_holds : Moves := fun _ aes R _ hp => ⟨fun k rid hk hs =>
  Moved.draw_spec (σ := ofMove aes k (Rust.bytes rid.val)) R ⟨R.words, hk, hp, hs⟩ rid rfl,
  fun _ x o hk hs hx hn ho => Moved.take_from_spec ⟨R.words, hk, hp, hs⟩ x o hx hn ho⟩

end Refine.Frazil
