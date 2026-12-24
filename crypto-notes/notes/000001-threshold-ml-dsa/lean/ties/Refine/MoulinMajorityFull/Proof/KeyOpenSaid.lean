import Refine.MoulinMajorityFull.Proof.FipsBase
import Refine.MoulinMajorityFull.Proof.KeyRunMade
import Refine.MoulinMajorityFull.Proof.MovedEntry
import Refine.MoulinMajorityFull.Proof.MovedSpec
open Common Rust Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Finset

theorem residues_of {F : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) (l : List F) (n : ℕ) (f : ℕ → ZMod m)
    (hl : l.length = n) (hf : ∀ k < n, valAt L.val l k = f k) :
    Bits.residues L l = (List.range n).map fun k => (f k).val := by
  apply List.ext_getElem
  · simp [Bits.residues, hl]
  · intro k k1 k2
    have hk : k < l.length := by simpa [Bits.residues] using k1
    have := hf k (by omega)
    rw [valAt_getElem _ _ hk] at this
    simp [Bits.residues, this]

theorem said_spec (symbols : open.Symbols field.Fp) (made : key.Made) (o : MoulinMajority.OutputShares) (hm : MadeIs made o)
    (weights : alloc.vec.Vec (Array I16 1280#usize)) (hw : weights.val.length = 21) (E : Bytes)
    (hsym : open.Symbols.entry field.Fp.Insts.Moulin_majority_fullOpenOpens symbols ⦃ v => bytes v.val = E ⦄) (hE : E.length ≤ 2 ^ 20) :
    key.said symbols made weights ⦃ r => bytes r.val = E ++ Bits.wrote 44 ((List.range 2).map fun k => ((o .testBits k).1).val) ++
      Bits.wrote 44 ((List.range 21).map fun l =>
        (∑ i ∈ range 1280, (weightAt weights l i : Fp) * (o .key i).1 + (o .tieMask l).1).val) ++
      Bits.wrote 23 ((List.range 21).map fun l =>
        (∑ i ∈ range 1280, (weightAt weights l i : Fq) * (o .tieMask i).2 + (o .tieMask (1280 + l)).2).val) ⦄ := by
  obtain ⟨tl, tok, tv, -, -, -, bl, bok, bv, ml, mok, mv, -, -, -, ql, qok, qv⟩ := hm
  unfold key.said
  simp only [secret.Secret.Insts.CoreOpsDerefDeref.deref, secret.Secret.new, bind_tc_ok]
  have dv {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  step with rows_spec fpLaws weights (alloc.vec.Vec.deref made.tied) (alloc.vec.Vec.deref made.mb)
    (by rw [dv, tl]; omega) (by rw [dv]; exact tok) (by rw [dv]; exact mok) as ⟨y, y1, y2, y3⟩
  step with Fips.len_l_spec as ⟨ll, hll⟩
  step as ⟨s3, hs3⟩
  step with rows_spec fqLaws weights (alloc.vec.Vec.deref made.mq) s3 (by rw [dv, ql]; omega) (by rw [dv]; exact qok)
    (by rw [hs3]; exact fun a ha => qok a (List.mem_of_mem_drop ha)) as ⟨yq, z1, z2, z3⟩
  step with hsym as ⟨e0, he0⟩
  step with Bits.write_values_spec fpLaws fp_bits (by decide) (alloc.vec.Vec.deref made.bits) (by rw [dv]; exact bok)
    (by rw [dv, bl]; scalar_tac) as ⟨w1, hw1⟩
  have l0 : e0.val.length = E.length := by rw [← bytes_length, he0]
  have l1 : w1.val.length = (44 * 2 + 7) / 8 := by
    rw [← bytes_length, hw1, Bits.wrote_length, Bits.residues_length, dv, bl]
  step with Code.secret_extend_spec e0 (alloc.vec.Vec.deref w1) (by rw [dv, l0, l1]; scalar_tac) as ⟨a1, ha1⟩
  have yl : y.val.length = 21 := by rw [y1, hw, dv, ml]; rfl
  have yql : yq.val.length = 21 := by rw [z1, hw, hs3]; simp [ql, hll]
  step with Bits.write_values_spec fpLaws fp_bits (by decide) (alloc.vec.Vec.deref y) (by rw [dv]; exact y2)
    (by rw [dv, yl]; scalar_tac) as ⟨w2, hw2⟩
  have l2 : w2.val.length = (44 * 21 + 7) / 8 := by
    rw [← bytes_length, hw2, Bits.wrote_length, Bits.residues_length, dv, yl]
  step with Code.secret_extend_spec a1 (alloc.vec.Vec.deref w2) (by rw [dv, ha1, List.length_append, l0, dv, l1, l2]; scalar_tac)
    as ⟨a2, ha2⟩
  step with Bits.write_values_spec fqLaws fq_bits' (by decide) (alloc.vec.Vec.deref yq) (by rw [dv]; exact z2)
    (by rw [dv, yql]; scalar_tac) as ⟨w3, hw3⟩
  have l3 : w3.val.length = (23 * 21 + 7) / 8 := by
    rw [← bytes_length, hw3, Bits.wrote_length, Bits.residues_length, dv, yql]
  step with Code.secret_extend_spec a2 (alloc.vec.Vec.deref w3)
    (by rw [dv, ha2, List.length_append, ha1, List.length_append, l0, dv, l1, dv, l2, l3]; scalar_tac) as ⟨a3, ha3⟩
  simp only [secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut, core.mem.take,
    alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
  refine (spec_ok _).2 ?_
  simp only [dv, fpLaws_val, fqLaws_val] at hw1 hw2 hw3 y3 z3 ha1 ha2 ha3 ⊢
  rw [ha3, bytes_append, ha2, bytes_append, ha1, bytes_append, he0, hw1, hw2, hw3]
  rw [residues_of fpLaws made.bits.val 2 (fun k => (o .testBits k).1) bl bv,
    residues_of fpLaws y.val 21 (fun l => ∑ i ∈ range 1280, (weightAt weights l i : Fp) * (o .key i).1 + (o .tieMask l).1)
      yl (fun l hl => by
      show valAt fpOf y.val l = _
      rw [y3 l (by omega), mv l hl]
      refine congrArg (· + (o .tieMask l).1) (Finset.sum_congr rfl fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [tv i (by omega), if_pos (by omega)]),
    residues_of fqLaws yq.val 21
      (fun l => ∑ i ∈ range 1280, (weightAt weights l i : Fq) * (o .tieMask i).2 + (o .tieMask (1280 + l)).2) yql (fun l hl => by
      show valAt fqOf yq.val l = _
      rw [z3 l (by omega)]
      have e3 : valAt fqOf s3.val l = (o .tieMask (1280 + l)).2 := by
        have := qv (1280 + l) (by omega)
        rw [hs3, hll]
        simpa [valAt, List.getD_eq_getElem?_getD, List.getElem?_drop] using this
      rw [e3]
      refine congrArg (· + (o .tieMask (1280 + l)).2) (Finset.sum_congr rfl fun i hi => ?_)
      have hi' := Finset.mem_range.1 hi
      rw [qv i (by omega)])]

end Refine.MoulinMajorityFull
