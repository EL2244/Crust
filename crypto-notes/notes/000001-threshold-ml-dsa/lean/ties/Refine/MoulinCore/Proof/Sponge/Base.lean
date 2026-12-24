import Refine.MoulinCore.Proof.Sponge.Four
namespace Refine.MoulinCore.Keccak
open Fips204.Keccak

/-- The hash functions of the crate meet their models. -/
theorem sponged : Sponged where
  bodies X Y := ⟨digests X, streams X, lanes_hold X Y⟩
  encoded p := by
    induction p with
    | nil => rfl
    | cons s p ih => rw [List.flatMap_cons, ← ih, encodeString_eq, ← encoded_append]; rfl
  met := ⟨fun y => Rust.ofFn_fix 64 _ (by simp [sha3]), fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
end Refine.MoulinCore.Keccak
