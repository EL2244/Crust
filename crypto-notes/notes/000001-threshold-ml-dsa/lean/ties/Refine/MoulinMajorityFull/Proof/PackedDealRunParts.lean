import Refine.MoulinMajorityFull.Proof.FieldFp
import Refine.MoulinMajorityFull.Proof.FieldFq
import Refine.MoulinMajorityFull.Proof.PackedDealFits
import Refine.MoulinMajorityFull.Proof.PackedDealForms
import Refine.MoulinMajorityFull.Proof.WireBitsPack
import Refine.MoulinMajorityFull.Proof.WireField
import MoulinMajority.Proof.Packed.LinkBPlaced
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Packed

def partOf {G : Setup} (t : MoulinMajority.Task G) (j : Party G) (y : Bool → Vals) (v : Bool × Bool × ℕ) : Bytes :=
  MoulinMajority.pack [(v.2.1, (gotAt t j 2 v).length)] fun e => y v.1 ((gotAt t j 2 v).getD e 0)

theorem given_two {G : Setup} (t : MoulinMajority.Task G) (j : Party G) (y : Bool → Vals) : (Byte.givenParts t j 2 y).flatten =
    partOf t j y (false, false, (count t false).1) ++ partOf t j y (true, false, (count t true).1) ++
      partOf t j y (true, true, (count t true).2) := by
  simp [Byte.givenParts, vectors_two, partOf, List.append_assoc]

theorem partOf_length {G : Setup} (t : MoulinMajority.Task G) (j : Party G) (y : Bool → Vals) (v : Bool × Bool × ℕ) :
    (partOf t j y v).length = Form.size [(v.2.1, (gotAt t j 2 v).length)] := Byte.pack_length _ _

theorem read_part (h : Bool) (n : ℕ) (F : Vals) :
    Bits.taken (MoulinMajority.width h) (8 * (MoulinMajority.pack [(h, n)] F).length / MoulinMajority.width h) (MoulinMajority.pack [(h, n)] F) = Bits.wordsOf h n F := by
  rw [Byte.pack_length, Bits.count_of_size, Bits.taken_pack]

open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full in
theorem pk_fp_bits : field.Scalar.BITS field.Fp.Insts.Moulin_majority_fullFieldScalar = ok 44#u32 := by
  show ok field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS = ok 44#u32
  unfold field.Fp.Insts.Moulin_majority_fullFieldScalar.BITS; rfl
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full in
theorem pk_fq_bits : field.Scalar.BITS field.Fq.Insts.Moulin_majority_fullFieldScalar = ok 23#u32 := by
  show ok field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS = ok 23#u32
  unfold field.Fq.Insts.Moulin_majority_fullFieldScalar.BITS; rfl

theorem wordsOf_cast_fst (n : ℕ) (F : Vals) :
    (Bits.wordsOf false n F).map (Nat.cast : ℕ → ZMod Moulin.P) = (List.range n).map fun e => (F e).1 := by
  simp [Bits.wordsOf, Function.comp_def]
theorem wordsOf_cast_snd (n : ℕ) (F : Vals) :
    (Bits.wordsOf true n F).map (Nat.cast : ℕ → ZMod q) = (List.range n).map fun e => (F e).2 := by
  simp [Bits.wordsOf, Function.comp_def]

theorem size_le_bound (h : Bool) (n : ℕ) (hn : n ≤ 2 ^ 26) : 8 * Form.size [(h, n)] ≤ 44 * 2 ^ 26 + 8 := by
  rw [Bits.size_one]; cases h <;> simp [MoulinMajority.width] <;> omega

open Aeneas Aeneas.Std moulin_majority_full in
theorem sums_forms {G : Setup} {t : MoulinMajority.Task G} (ht : Ok t) (j : Party G) {form : alloc.vec.Vec wire.Vector}
    (hform : VecsAre form (Field.pieceAt t j (.packed 2)).1) :
    ∃ f0 f1 f2, form.val = [f0, f1, f2] ∧
      VecIs f0 (false, (gotAt t j 2 (false, false, (count t false).1)).length) ∧
      VecIs f1 (false, (gotAt t j 2 (true, false, (count t true).1)).length) ∧
      VecIs f2 (true, (gotAt t j 2 (true, true, (count t true).2)).length) ∧
      (gotAt t j 2 (false, false, (count t false).1)).length ≤ 2 ^ 26 ∧
      (gotAt t j 2 (true, false, (count t true).1)).length ≤ 2 ^ 26 ∧
      (gotAt t j 2 (true, true, (count t true).2)).length ≤ 2 ^ 26 := by
  have hcn := counts_le ht
  rw [VecsAre, pieceAt_two] at hform
  generalize form.val = L at hform ⊢
  rcases hform with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, hnil⟩⟩⟩
  cases hnil
  exact ⟨_, _, _, rfl, a0, a1, a2, (List.length_filter_le _ _).trans (by simp; exact hcn.1),
    (List.length_filter_le _ _).trans (by simp; exact hcn.2.1), (List.length_filter_le _ _).trans (by simp; exact hcn.2.2.1)⟩
end Refine.MoulinMajorityFull.Packed
