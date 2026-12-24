import Graupel.Adaptive.Keygen.Proof.Wire.Guards.Falls
/-! # From the game over three parts to the game over the tables: all calls but orders keep the relation -/
namespace Graupel.Adaptive.Keygen.Wire.Guard
theorem others : Others := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ whole => ⟨keeps_move whole, keeps_stream whole, keeps_hash whole,
  keeps_fall whole, keeps_look whole, keeps_seat whole, keeps_name whole⟩
end Graupel.Adaptive.Keygen.Wire.Guard
