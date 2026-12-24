import Rust.Proof.Steps

/-! The functions of frodo::buf meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

@[step] theorem frodo.buf.Heap.new_spec (len : Std.Usize) (h1 : len.val ≤ 0x100000) :
    fastfrodo.frodo.buf.Heap.new len ⦃ r =>
      Seq.len (Heap.view r) = len.val ⦄ := by
  unfold fastfrodo.frodo.buf.Heap.new
  simp only [global_simps]
  step*
  simp [Heap.view, held, *]
  omega

omit [Unspecified] in
theorem frodo.buf.Heap.span_spec (self : fastfrodo.frodo.buf.Heap)  :
    fastfrodo.frodo.buf.Heap.span self ⦃ head len =>
      len.val = self.v.val.length - 40 ∧ head.val + len.val ≤ self.v.val.length ∧ (head.val = 32 ∨ len.val = 0) ⦄ := by
  unfold fastfrodo.frodo.buf.Heap.span
  have e : self.v.slice.val.length = self.v.val.length := rfl
  simp only [global_simps, alloc.vec.Vec.as_slice, bind_tc_ok]
  step*

omit [Unspecified] in
theorem held_eq {self : fastfrodo.frodo.buf.Heap} {head len : Nat} (h1 : len = self.v.val.length - 40)
    (h2 : head = 32 ∨ len = 0) : (self.v.val.drop head).take len = held self := by
  rcases h2 with rfl | rfl <;> simp [held, ← h1]

omit [Unspecified] in
theorem held_spec (self : fastfrodo.frodo.buf.Heap)  :
    fastfrodo.frodo.buf.Heap.bytes self ⦃ r => r.val = held self ⦄ := by
  unfold fastfrodo.frodo.buf.Heap.bytes
  step with frodo.buf.Heap.span_spec as ⟨head, len, h1, h2, h3⟩
  have e : self.v.slice.val = self.v.val := rfl
  simp only [alloc.vec.Vec.as_slice, bind_tc_ok]
  step as ⟨_, rest, _, _, _, a⟩
  step as ⟨r, _, _, _, b, _⟩
  rw [b, a, e, held_eq h1 h3]

@[step] theorem frodo.buf.Heap.bytes_spec (self : fastfrodo.frodo.buf.Heap)  :
    fastfrodo.frodo.buf.Heap.bytes self ⦃ r =>
      (by8 r.val) = Heap.view self ⦄ :=
  WP.spec_mono (held_spec self) fun r h => by rw [h, Heap.view]

@[step] theorem frodo.buf.Heap.bytes_mut_spec (self : fastfrodo.frodo.buf.Heap)  :
    fastfrodo.frodo.buf.Heap.bytes_mut self ⦃ r back =>
      (by8 r.val) = Heap.view self ∧
      (∀ r' : (Aeneas.Std.Slice Std.U8), Seq.len (by8 r'.val) = Seq.len (by8 r.val) → (by8 r'.val) = Heap.view (back r')) ⦄ := by
  unfold fastfrodo.frodo.buf.Heap.bytes_mut
  step with frodo.buf.Heap.span_spec as ⟨head, len, h1, h2, h3⟩
  step as ⟨s, back, e, hb⟩
  have l : s.length = self.v.val.length := congrArg List.length e
  step as ⟨front, rest, back1, a1, a2, _, a4, a5⟩
  have m : len.val ≤ rest.length := by omega
  step as ⟨r, tail, back2, b1, b2, b3, _, b5⟩
  refine ⟨by rw [b3, a4, e, held_eq h1 h3, Heap.view], fun r' hr => ?_⟩
  have hl : r'.val.length = len.val := by simpa [b1] using hr
  obtain ⟨c1, c2⟩ := b5 r' tail hl b2
  obtain ⟨d1, d2⟩ := a5 front _ a1 (c2.trans a2)
  have hv : (back (back1 (front, back2 (r', tail)))).val.length = self.v.val.length := by rw [hb]; exact d2.trans l
  rw [Heap.view, ← held_eq (head := head.val) (len := len.val) (by rw [hv, h1]) h3, hb, d1, c1, List.drop_left' a1,
    List.take_left' hl]

@[step] theorem frodo.buf.Lanes.zeroed_spec (N : Std.Usize)  :
    fastfrodo.frodo.buf.Lanes.zeroed N ⦃ r =>
      (N.val = 25 → (by64 r.a.val) = zero_lanes) ⦄ := by
  simp only [fastfrodo.frodo.buf.Lanes.zeroed, WP.spec_ok, Aeneas.Std.Array.repeat_val, by64_replicate]
  intro h
  rw [h]; rfl

@[step] theorem frodo.buf.aligned_spec [Outside] (v : Aeneas.Std.Slice Std.U8)
    (h1 : 63 ≤ Seq.len (by8 v.val)) :
    fastfrodo.frodo.buf.aligned v ⦃ r back =>
      (Seq.len (by8 r.val) : Int) = (Seq.len (by8 v.val) : Int) - 63 ⦄ := by
  unfold fastfrodo.frodo.buf.aligned
  simp only [len_by8, global_simps] at *
  step*
  all_goals scalar_tac

end FrodoAsm.Verus.Kem
