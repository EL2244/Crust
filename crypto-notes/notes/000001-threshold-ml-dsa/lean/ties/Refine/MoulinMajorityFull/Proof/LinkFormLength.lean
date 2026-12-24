import Refine.MoulinMajorityFull.Proof.LandedMath
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Funs.Link
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

def chunkStep (x : link.Link) (mode : U64) (fields : Slice wire.Field) (cr : Quorum) (k : Usize) : Result Usize := do
  let untagged ← if mode = link.REPLAYS then do let f ← Slice.index_usize fields k; wire.Field.tags_in f cr x.place
    else ok 0#usize
  let f ← Slice.index_usize fields k
  let v ← wire.Field.sent_in f cr x.place
  let i3 ← wire.len (alloc.vec.Vec.deref v)
  i3 - untagged

theorem form_loop0_sum (x : link.Link) (mode : U64) (fields : Slice wire.Field) (cr : Quorum) (len : List ℕ)
    (hl : len.length = fields.val.length) (hsum : len.sum ≤ Usize.max)
    (hk : ∀ k : Usize, (hk : k.val < fields.val.length) → chunkStep x mode fields cr k ⦃ r => r.val = len[k.val]'(hl ▸ hk) ⦄) :
    link.Link.form_loop0 x mode fields cr 0#usize 0#usize ⦃ r => r.val = len.sum ⦄ := by
  unfold link.Link.form_loop0
  refine loop.spec_decr_nat (fun s => fields.val.length - s.2.val)
    (fun s => s.2.val ≤ fields.val.length ∧ s.1.val = (len.take s.2.val).sum) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro ⟨length, i⟩ ⟨a1, a2⟩
  unfold link.Link.form_loop0.body
  dsimp only at *
  by_cases hi : i.val < fields.val.length
  · have hi' : i < Slice.len fields := by scalar_tac
    have es : (len.take (i.val + 1)).sum = (len.take i.val).sum + len[i.val]'(hl ▸ hi) := by
      rw [List.take_succ_eq_append_getElem (hl ▸ hi), List.sum_append]; simp
    have le : (len.take (i.val + 1)).sum ≤ len.sum := by
      conv_rhs => rw [← List.take_append_drop (i.val + 1) len]
      rw [List.sum_append]; omega
    rw [if_pos hi']
    have e : ∀ q : Usize → Result (ControlFlow (Usize × Usize) Usize), (chunkStep x mode fields cr i >>= q) = (do
        let untagged ← if mode = link.REPLAYS then do
            let f ← Slice.index_usize fields i; wire.Field.tags_in f cr x.place
          else ok 0#usize
        let f ← Slice.index_usize fields i
        let v ← wire.Field.sent_in f cr x.place
        let i3 ← wire.len (alloc.vec.Vec.deref v)
        let i4 ← i3 - untagged
        q i4) := by
      intro q; simp only [chunkStep, bind_assoc]
    rw [← e]
    refine spec_bind (hk i hi) fun c hc => ?_
    have hc' : length.val + c.val ≤ Usize.max := by rw [a2, hc, ← es]; exact le.trans hsum
    step*
  · have hi' : ¬ i < Slice.len fields := by scalar_tac
    rw [if_neg hi']
    simp only [spec_ok]
    have : i.val = fields.val.length := by omega
    rw [a2, this, ← hl, List.take_length]
end Refine.MoulinMajorityFull
