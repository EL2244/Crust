import Gyre.Party.Bridge.Proof.Encodes
/-! # The premises of the claim on bytes can hold together -/
noncomputable section
namespace Gyre.Party.Bridge.Witness
open Common Gyre.Engine Classical Finset

/-- 17 of 25 with eight corrupt parties, and the rows of the code. -/
def large : Setup := ⟨25, 17, 8, 2 ^ 20, 2 ^ 30, {j | j.val < 8},
  fun B m => B.elim ((2944 + 11544) ⌈/⌉ (17 - 8)) fun B => (2944 + B * gyre.len) ⌈/⌉ (m - 8)⟩
/-- Fixed functions with the sizes of the code. -/
def sized : Fixed := ⟨fun _ => zeros kemBytes, fun _ => True, fun _ _ => some (zeros kemBytes, zeros 32), fun _ _ => some (zeros 32),
  fun _ => (zeros 2592, []), fun _ _ _ => zeros sigBytes, fun _ _ _ => True⟩
theorem coded : Coded large := ⟨fun _ => rfl, fun _ _ => rfl, fun B hB m lo _ => by
  have lo : 17 ≤ m := lo
  refine ⟨show (2944 + 11544) ⌈/⌉ (17 - 8) ≤ 2 ^ 20 by decide, ?_⟩
  show (2944 + B * 137077) ⌈/⌉ (m - 8) ≤ 2 ^ 20
  rw [ceilDiv_le_iff_le_mul (by omega)]
  have : 9 * 2 ^ 20 ≤ (m - 8) * 2 ^ 20 := Nat.mul_le_mul_right _ (by omega)
  omega⟩
/-- At `2 ^ 128` calls of the hash, `2 ^ 40` other moves and deliveries of `2 ^ 60` times nine bytes in `2 ^ 44` frames, for each adversary within these counts. -/
theorem premises (𝒜 : Party.Adversary) (h : Bounded 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44)) :
    ∃ enc₀, Premises large sized enc₀ 𝒜 (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := by
  obtain ⟨e, he⟩ := encodes large sized
  refine ⟨e, he, ⟨by decide, by decide, by decide, by decide⟩, coded, by decide, by decide, ?_, h, by norm_num, ?_, ?_, le_rfl⟩
  · exact ⟨fun _ => ⟨List.length_replicate, trivial⟩, fun _ _ _ _ => ⟨_, rfl, List.length_replicate, List.length_replicate⟩,
      fun _ _ _ _ => ⟨_, rfl, List.length_replicate⟩, fun _ => List.length_replicate, fun _ _ _ _ => List.length_replicate⟩
  · show 2 ^ 128 + 256 * (25 + 2) ^ 2 * (2 ^ 60 + 2 ^ 40) ≤ 2 ^ 250; norm_num
  · show (25 + 140) * (2 ^ 44 + 2 ^ 40) ≤ 2 ^ 250; norm_num
/-- An adversary within these counts: it asks for a link key, delivers a message and gives up. -/
def idle : Party.Adversary := fun _ => .ask (.link 9 []) fun _ => .ask (.deliver 0 [1]) fun _ => .ret ([], [], ⟨[], 0, fun _ => false⟩)
theorem bounded : Bounded idle (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) := fun _ => by simp [idle, Prog.Calls, Frames, parsed]
theorem met : ∃ enc₀, Premises large sized enc₀ idle (2 ^ 128) (2 ^ 40) (2 ^ 60) (2 ^ 44) 6 := premises idle bounded
end Gyre.Party.Bridge.Witness
