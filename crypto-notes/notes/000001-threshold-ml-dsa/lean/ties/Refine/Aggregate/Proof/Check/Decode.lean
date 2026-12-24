import Refine.Aggregate.Proof.Check.Bits
import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Messages.PairList
open Aggregate.Reader aggregate_verify.bytes

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

@[step] theorem acc_and_proof_spec (words : Slice U8) (nv : Usize) (h8 : 8 ∣ words.length) (hn : nv.val ≤ 2 ^ 20) :
    acc_and_proof words 1#usize nv ⦃ r => ExactK r (8 * (nv.val + 1) ≤ words.length) (∃ z, · = .Proof z) fun x =>
      wds x.1.val = (wordsOf (bytes words.val)).take (nv.val + 1) ∧
        wds x.2.val = (wordsOf (bytes words.val)).drop (nv.val + 1) ⦄ := by
  unfold acc_and_proof
  have h8' : 8 ∣ words.val.length := h8
  have hW : (wordsOf (bytes words.val)).length = words.length / 8 := by
    rw [length_wordsOf]; simp [bytes]; omega
  step as ⟨w, hw⟩
  have hwl : w.val.length = words.length / 8 := by
    have := congrArg List.length hw
    simp only [wds, List.length_map, List.length_take, hW] at this
    omega
  step as ⟨i, hi⟩
  step as ⟨na, hna⟩
  split
  · rename_i hlt
    refine (WP.spec_ok _).2 ⟨fun h => ?_, _, rfl⟩
    have : w.len.val = w.val.length := by simp
    scalar_tac
  · rename_i hlt
    have hd : (alloc.vec.Vec.deref w).val = w.val := Slice.from_val _ _
    step with core.slice.Slice.split_at.spec as ⟨a, b, ha1, hb1, ha, hb⟩
    step as ⟨va, hva⟩
    step as ⟨vb, hvb⟩
    have e : wds w.val = wordsOf (bytes words.val) := by rw [hw, List.take_of_length_le hW.le]
    have en : na.val = nv.val + 1 := by omega
    have ea : va.val = a.val := by rw [hva]; rfl
    have eb : vb.val = b.val := by rw [hvb]; rfl
    have hl : w.len.val = w.val.length := by simp
    refine ⟨?_, ?_, ?_⟩
    · have hge : ¬ w.len.val < na.val := fun x => hlt ((UScalar.lt_equiv _ _).2 x)
      have hwl' : w.val.length = words.val.length / 8 := hwl
      show _ ≤ words.val.length
      omega
    · show wds va.val = _
      rw [ea, ha, hd, en, ← e, wds, wds, List.map_take]
    · show wds vb.val = _
      rw [eb, hb, hd, en, ← e, wds, wds, List.map_drop]

end Refine.Aggregate.Check
