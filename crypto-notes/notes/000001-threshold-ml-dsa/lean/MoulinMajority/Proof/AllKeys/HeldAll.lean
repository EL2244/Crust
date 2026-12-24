import MoulinMajority.Proof.AllKeys.HeldJoin
open MoulinMajority.OnBytes
namespace MoulinMajority.AllKeys
open MoulinMajority.OnBytes (fine_mixed fine_counted mixed_under counted_under)
theorem held_of (bound : Bound) (pooled : Pooled) (level : ℕ) : Combined level := fun _ _ _ _ ok caps =>
  ⟨fun A q d h c hq hd hh hs _ _ => Pool.whole_le bound pooled ok caps (Mix.claim _ _ _ _ _ A q d h c) hs
      (fine_mixed (s := 0) hq hd hh (Nat.zero_le _)) fun s t l => by
        rw [mixed_under, mixed_under, add_assoc]; exact ⟨fine_mixed hq hd hh l, slight_mixed (by omega) (by omega)⟩,
    fun A h c hh hs _ _ => Pool.whole_le bound pooled ok caps ((Common.Hop.tools.meets _ _ _ _ _).1 A h c) hs
      (fine_counted (s := 0) hh (Nat.zero_le _)) fun s t l => by
        rw [counted_under, counted_under, add_assoc]; exact ⟨fine_counted hh l, slight_counted (by omega)⟩⟩
end MoulinMajority.AllKeys
