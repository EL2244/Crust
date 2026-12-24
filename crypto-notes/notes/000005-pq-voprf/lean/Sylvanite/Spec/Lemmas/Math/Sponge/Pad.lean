import Sylvanite.Spec.Sponge.Shake
import Sylvanite.Spec.Lemmas.Math.Hash
/-! The padding of SHAKE256 on blocks: its length and its inverse. -/
namespace Sylvanite.Shake
open Fips202 Hash

theorem blocks_length (r n : ℕ) (p : List Byte) : (blocks r n p).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [blocks, List.length_cons, ih]

theorem flatten_blocks (r n : ℕ) (p : List Byte) : (blocks r n p).flatten = p.take (n * r) := by
  induction n generalizing p with
  | zero => simp [blocks]
  | succ n ih => rw [blocks, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, List.take_add]

/-- One block for each 136 bytes, and one more. -/
theorem length_pad (m : List Byte) : (pad m).length = m.length / 136 + 1 := by
  simp only [pad, List.length_map, blocks_length]
  rw [Fips202.length_pad _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

theorem pad_ne (m : List Byte) : pad m ≠ [] := fun e => by
  simpa [e] using length_pad m

theorem bytes_pad (m : List Byte) :
    ((pad m).flatMap fun b => bytes (List.ofFn b)) = Fips202.pad 136 0x1f m := by
  have hl := Fips202.length_pad 136 (by decide) 0x1f m
  simp only [pad]
  generalize Fips202.pad 136 0x1f m = p at hl
  have hn : p.length / 136 * 136 = p.length := by omega
  rw [List.flatMap_map, List.flatMap_def, List.map_congr_left (g := id), List.map_id,
    flatten_blocks, hn, List.take_length]
  intro b hb
  have := length_blocks hn.le b hb
  exact (bytes_wordAt 17 b (by omega)).trans (List.take_of_length_le (by omega))

theorem strip_pad (m : List Byte) : strip (Fips202.pad 136 0x1f m) = m := by
  simp only [Fips202.pad, strip]
  split
  · rw [if_pos (by rw [List.getLast?_concat]; rfl), List.dropLast_concat]
  · rw [if_neg (by rw [List.getLast?_concat]; decide), List.dropLast_concat]
    generalize 136 - m.length % 136 - 2 = k
    induction k with
    | zero =>
      rw [List.replicate_zero, List.append_nil, List.rdropWhile_concat_neg _ _ _ (by decide),
        List.dropLast_concat]
    | succ k ih =>
      rwa [List.replicate_succ', ← List.append_assoc, List.rdropWhile_concat_pos _ _ _ (by decide)]

theorem unpad_iff (p : List Block) (m : List Byte) : unpad p = some m ↔ pad m = p := by
  simp only [unpad]
  constructor
  · intro h
    split at h
    · next e => exact Option.some.inj h ▸ e
    · cases h
  · rintro rfl
    rw [bytes_pad, strip_pad, if_pos rfl]

end Sylvanite.Shake
