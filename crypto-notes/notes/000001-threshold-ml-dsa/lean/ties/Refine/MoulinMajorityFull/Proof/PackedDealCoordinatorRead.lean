import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.PackedShapeSizes
import Moulin.Proof.Chain.GateInst
open _root_.Rust MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority MoulinMajority.Packed

theorem flatten_piece {β : Type} (L : List (List β)) {v : ℕ} (hv : v < L.length) :
    ((L.flatten.drop ((L.take v).map List.length).sum).take (L[v]).length) = L[v] := by
  have hs : L = L.take v ++ [L[v]] ++ L.drop (v + 1) := by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hv, List.take_append_drop]
  have e1 : L.flatten = (L.take v).flatten ++ L[v] ++ (L.drop (v + 1)).flatten := by
    conv_lhs => rw [hs]
    simp only [List.flatten_append, List.flatten_singleton]
  have e2 : ((L.take v).map List.length).sum = (L.take v).flatten.length := (List.length_flatten).symm
  rw [e1, e2, List.append_assoc, List.drop_left, List.take_left]

theorem read_pack_p (y : Slice U8) (n : ℕ) (z : Vals) (hy : bytes y.val = MoulinMajority.pack [(false, n)] z)
    (fits : 8 * y.val.length + 64 ≤ Usize.max) :
    wire.read_values field.Fp.Insts.Moulin_majority_fullFieldScalar y ⦃ r => (∀ a ∈ r.val, FpOk a) ∧
      r.val.map fpOf = (List.range n).map fun e => (z e).1 ⦄ := by
  have hl : y.val.length = Form.size [(false, n)] := by rw [← bytes_length, hy]; exact Byte.pack_length _ _
  refine spec_mono (Bits.read_values_spec fpLaws (b := field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS) rfl
    (by rw [Bits.bits_p]; omega) (by rw [Bits.bits_p]; omega) y fits) fun r ⟨hg, he⟩ => ⟨hg, ?_⟩
  have hw : field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS.val = MoulinMajority.width false := by rw [Bits.bits_p]; rfl
  change r.val.map fpOf = _ at he
  rw [he, hw, hl, Bits.count_of_size, hy, Bits.taken_pack]
  simp [Bits.wordsOf]

theorem read_pack_q (y : Slice U8) (n : ℕ) (z : Vals) (hy : bytes y.val = MoulinMajority.pack [(true, n)] z)
    (fits : 8 * y.val.length + 64 ≤ Usize.max) :
    wire.read_values field.Fq.Insts.Moulin_majority_fullFieldScalar y ⦃ r => (∀ a ∈ r.val, FqOk a) ∧
      r.val.map fqOf = (List.range n).map fun e => (z e).2 ⦄ := by
  have hl : y.val.length = Form.size [(true, n)] := by rw [← bytes_length, hy]; exact Byte.pack_length _ _
  refine spec_mono (Bits.read_values_spec fqLaws (b := field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS) rfl
    (by rw [Bits.bits_q]; omega) (by rw [Bits.bits_q]; omega) y fits) fun r ⟨hg, he⟩ => ⟨hg, ?_⟩
  have hw : field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS.val = MoulinMajority.width true := by rw [Bits.bits_q]; rfl
  change r.val.map fqOf = _ at he
  rw [he, hw, hl, Bits.count_of_size, hy, Bits.taken_pack]
  simp [Bits.wordsOf]
end Refine.MoulinMajorityFull.Packed
