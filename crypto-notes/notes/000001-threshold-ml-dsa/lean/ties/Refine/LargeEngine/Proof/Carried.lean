import Refine.LargeEngine.Proof.Carried.Carry
import Refine.LargeEngine.Proof.Carried.Seats
namespace Refine.LargeEngine.Proof
open Places Refine.SeedEngine
theorem carried_holds : Carried := ⟨fun W => have : Fact Words64 := ⟨W⟩; ⟨image_spec, seat_spec⟩,
  fun B _ _ ne aimAt => ⟨fun x y g h a s into => carry_spec B ne aimAt x y g h a s into, fun nq => seats_spec B ne nq aimAt⟩⟩
end Refine.LargeEngine.Proof
