import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.MovedBase
import Refine.MoulinMajorityFull.Proof.StreamHash
open Common _root_.Rust Moulin.Engine MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset moulin_majority_full

theorem span16 {σ β : Type} (body : core.ops.range.Range U16 × σ → Result (ControlFlow (core.ops.range.Range U16 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (a b : U16) (s : σ) (hab : a.val ≤ b.val) (h0 : I a.val s)
    (hs : ∀ (i : U16) it it' s, i.val < b.val →
      core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (some i, it') → I i.val s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I (i.val + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepU16 it = ok (none, it') → I b.val s →
      body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨a, b⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.1.start.val)
    (fun x => x.1.end = b ∧ x.1.start.val ≤ b.val ∧ I x.1.start.val x.2) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro ⟨it, s⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U16_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' s ‹_› e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨e2, by dsimp only; omega, e1 ▸ h⟩, by dsimp only; omega⟩
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' s e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

theorem weights_inner_spec (bytes : Array U8 1280#usize) (vector : Array I16 1280#usize) :
    moved.weights_loop0_loop0 ⟨0#usize, 1280#usize⟩ bytes vector ⦃ r => ∀ i < 1280,
      (r.val.getD i 0#i16).val = ((bytes.val.getD i 0#u8).val : ℤ) - 128 ⦄ := by
  unfold moved.weights_loop0_loop0
  refine Turns.span_loop _ (fun k (v : Array I16 1280#usize) => ∀ i < k,
    (v.val.getD i 0#i16).val = ((bytes.val.getD i 0#u8).val : ℤ) - 128) _ _ _ vector (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e ih
    unfold moved.weights_loop0_loop0.body
    simp only [e, bind_tc_ok]
    have hi' : i.val < 1280 := by simpa using hi
    step as ⟨x, hx⟩
    simp only [lift, bind_tc_ok]
    have hcv : (UScalar.hcast .I16 x).val = x.val := by
      have : x.val < 256 := x.hBounds
      rw [UScalar.hcast_val_eq]
      exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    step as ⟨y, hy⟩
    step as ⟨a, ha⟩
    refine ⟨a, rfl, fun j hj => ?_⟩
    rw [ha]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · rw [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD]
      exact ih j hj
    · rw [Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set_self (by simp; omega), Option.getD_some, hy,
        hcv, hx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  · intro it it' v e ih
    unfold moved.weights_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ih⟩

variable [X : MoulinMajority.Rust.Ext]

def tieRow (rid : Array U8 64#usize) (b : alloc.vec.Vec U8) (l : ℕ) : MoulinMajority.Stream := X.gOf "tie" [Rust.bytes rid.val, Rust.bytes b.val, MoulinMajority.le 2 l]

theorem weights_outer_spec (rid : Array U8 64#usize) (b : alloc.vec.Vec U8) (w : alloc.vec.Vec (Array I16 1280#usize))
    (hw : w.val.length = 0) :
    moved.weights_loop0 ⟨0#u16, 21#u16⟩ rid b w ⦃ r => r.val.length = 21 ∧ ∀ l < 21, ∀ i < 1280,
      weightAt r l i = ((nth (tieRow rid b l) i).val : ℤ) - 128 ⦄ := by
  unfold moved.weights_loop0
  refine span16 _ (fun k (v : alloc.vec.Vec (Array I16 1280#usize)) => v.val.length = k ∧ ∀ l < k, ∀ i < 1280,
    weightAt v l i = ((nth (tieRow rid b l) i).val : ℤ) - 128) _ _ _ w (by simp) ⟨by simpa using hw, by simp⟩ ?_ ?_
  · intro l it it' v hl e ⟨h1, h2⟩
    unfold moved.weights_loop0.body
    simp only [e, bind_tc_ok]
    simp only [lift, bind_tc_ok, show moved.BASE = 1280#usize by unfold moved.BASE; rfl]
    have hs3 : parts (Array.make 3#usize [rid.to_slice, b.deref, (core.num.U16.to_le_bytes l).to_slice]
        (by simp)).to_slice.val = [Rust.bytes rid.val, Rust.bytes b.val, MoulinMajority.le 2 l.val] := by
      simp [parts, Array.make, alloc.vec.Vec.deref]
      simp only [core.num.U16.to_le_bytes]
      simpa using Code.toLE_vb 2 l.bv
    step with g_spec (spells_toStr "tie" (by decide +kernel)) as ⟨s4, h4⟩
    rw [hs3] at h4
    step with ReadsAt.bytes h4.at 1280#usize (by norm_num) as ⟨bytes, s5, hb1, _⟩
    step with weights_inner_spec bytes (Array.repeat 1280#usize 0#i16) as ⟨vec, hv⟩
    step as ⟨w1, hw1⟩
    refine ⟨w1, rfl, by simp [hw1, h1], fun k hk i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have e : weightAt w1 k i = weightAt v k i := by
        simp only [weightAt, hw1, List.getD_eq_getElem?_getD, List.getElem?_append_left (show k < v.val.length by omega)]
      rw [e]; exact h2 k hk i hi
    · have e : weightAt w1 l.val i = ((vec.val.getD i 0#i16).val) := by
        simp only [weightAt, hw1, List.getD_eq_getElem?_getD, List.getElem?_append_right (show v.val.length ≤ l.val by omega),
          h1, Nat.sub_self, List.getElem?_singleton, if_pos, Option.getD_some]
      have hbi := congrArg (fun L : Bytes => ((L.getD i 0).val : ℤ)) hb1
      rw [e, hv i hi, tieRow]
      have lb : i < bytes.val.length := by rw [bytes.property]; exact hi
      simp [Rust.bytes, Rust.byte, Stream.read, List.getD_eq_getElem?_getD, hi] at hbi
      simp only [Rust.bytes]
      simp only [List.getD_eq_getElem?_getD] at *
      rw [List.getElem?_eq_getElem lb, Option.getD_some]
      omega
  · intro it it' v e ih
    unfold moved.weights_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ih⟩

end Refine.MoulinMajorityFull
