import MoulinMajority.Proof.ByteEncode
import MoulinMajority.Witness.PackedOnBytes.ReachZPlan
noncomputable section
namespace MoulinMajority.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Byte

def seatAt (b : Fin 256) : Sit := Fin.ofNat 5 b.val

theorem encode_end (p : Bytes) (l : List Bytes) : encode l <:+ encode (p :: l) := by
  rw [encode_cons]
  exact List.suffix_append _ _
theorem third_byte (c : Fin 256) (l : List Bytes) : (encode (List.ofFn (fun _ : Fin 64 => c) :: l)).getD 3 0 = c := by
  rw [encode_cons, List.length_ofFn, show lenBytes 64 = 2 by decide +kernel, show (le 2 (8 * 64)).reverse = [2, 0] by decide +kernel,
    List.ofFn_succ]
  rfl
theorem read_const (c : Fin 256) : Stream.read (fun _ => c) 0 64 = List.replicate 64 c := by
  refine List.eq_replicate_iff.2 ⟨by simp [Stream.read], fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have := List.mem_range.1 hi
  exact dif_pos (by omega)
theorem draw_places : ∀ (j : Sit) (c : Fin 4), let y := encode [List.replicate 64 (Fin.ofNat 256 j.val), text "wide", le 2 c]
    seatAt (y.getD 3 0) = j ∧ Fin.ofNat 4 (y.getD 75 0).val = c := by decide +kernel

end MoulinMajority.ByteMove.PkWit.R5
