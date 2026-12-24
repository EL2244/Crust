import Calls.Pack
import Model.PF.FilterB
/-! Lengths of packed values, and unpacking inverts packing. -/
namespace Threshold.Orc
open Threshold.Spec Sig.Encode
open E2E (Y Key bytesOf ofFin rhoBytes tab)
open E2E.PF (bytesOf_length bytesOf_inj)

theorem length_bits (c n : Nat) (f : Nat → Nat) : ((List.range n).flatMap fun i => intToBits (f i) c).length = n * c := by
  rw [length_flatMap_const _ _ c (fun i => length_intToBits _ _), List.length_range]
theorem length_pack (c n : Nat) (f : Nat → Nat) : (pack c n f).length = (n * c + 7) / 8 := by
  rw [OnLists.pack_eq]; unfold bitsToBytes
  rw [List.length_map, length_chunks, length_bits]
theorem unpack_pack {c n m : Nat} (h : n * c = 8 * m) (f : Nat → Nat) {i : Nat} (hi : i < n) :
    simpleBitUnpack c (pack c n f) i = f i % 2 ^ c := by
  rw [OnLists.pack_eq]; unfold simpleBitUnpack
  rw [bytesToBits_bitsToBytes m _ (by rw [length_bits, h]) (bits_flatMap _ _ _)]
  have := block_of_flatMap (List.range n) (fun i => intToBits (f i) c) c (fun i => length_intToBits _ _) [] i
    (by simpa using hi)
  rw [List.append_nil, List.getElem_range] at this
  rw [this, bitsToInt_intToBits]
end Threshold.Orc
