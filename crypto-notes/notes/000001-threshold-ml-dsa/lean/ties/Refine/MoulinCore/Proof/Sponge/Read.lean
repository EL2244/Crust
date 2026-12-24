import Refine.MoulinCore.Proof.Sponge.Claim
import Refine.MoulinCore.Proof.Sponge.Squeeze
import Refine.MoulinCore.Proof.Stream.Base
namespace Refine.MoulinCore.Keccak
open Refine.Moulin
open Rust
open moulin_core (Xof encoded laneInput wordOfFour)
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core_hash
variable {s : hash.Stream} {t : Xof}

theorem Flows.le (h : Flows s t) : s.at.val ≤ s.held.val.length := h.2.le
theorem Flows.room (h : Flows s t) : 8 ≤ s.held.val.length := h.2.room
theorem refill_flows (h : Flows s t) (e : s.at.val = s.held.val.length) :
    hash.Stream.refill s ⦃ s' => s'.at.val = 0 ∧ Flows s' t ⦄ := by
  have ht : coming s.sponge = t := (ahead_end ..).symm.trans (e ▸ h.2.eq)
  refine spec_mono (refill_code h.1) fun s' ⟨f, a, _, b, c⟩ => ⟨a, f, a.trans_le (Nat.zero_le _), ?_, ?_⟩
  · exact h.room.trans_eq (length_of_first c).symm
  · show ahead s'.held.val s'.at.val (coming s'.sponge) = t
    rw [a, b, ahead_block _ c, ht]
theorem Flows.skip (h : Flows s t) {i : Usize} {n : ℕ} (hi : i.val = s.at.val + n) (hn : i.val ≤ s.held.val.length) :
    Flows { s with «at» := i } (t.past n) := ⟨h.1, h.2.skip hi hn⟩
theorem Flows.held (h : Flows s t) {n : ℕ} (hn : s.at.val + n ≤ s.held.val.length) :
    Rust.bytes (s.held.val.slice s.at.val (s.at.val + n)) = Xof.first t n := h.2.held hn

theorem part_flows (h : Flows s t) (out : Slice U8) (d : Usize) (hd : d.val < out.val.length) :
    hash.Stream.part s out d ⦃ r => 0 < r.1.val ∧ d.val + r.1.val ≤ out.val.length ∧ r.2.2.val.length = out.val.length ∧
      Flows r.2.1 (t.past r.1.val) ∧ Rust.bytes (r.2.2.val.take (d.val + r.1.val)) = Rust.bytes (out.val.take d.val) ++ Xof.first t r.1.val ⦄ := by
  unfold hash.Stream.part
  simp only [own_deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun s' => s'.at.val < s'.held.val.length ∧ Flows s' t) ?_ ?_
  · split
    · rename_i e
      refine spec_mono (refill_flows h (by rw [e]; simp)) fun s' h' => ⟨by have := h'.2.room; omega, h'.2⟩
    · rename_i e
      have : s.at.val ≠ s.held.val.length := fun e' => e (UScalar.eq_of_val_eq (by simpa using e'))
      exact (spec_ok _).2 ⟨by have := h.le; omega, h⟩
  rintro s ⟨lt, h⟩
  have := out.property
  have := s.held.property
  step as ⟨wanted, hw⟩
  step as ⟨left, hl⟩
  refine spec_bind (Pₘ := fun c => 0 < c.val ∧ c.val ≤ wanted.val ∧ c.val ≤ left.val) ?_ ?_
  · split <;> rw [spec_ok] <;> scalar_tac
  rintro c ⟨c0, c1, c2⟩
  simp only [Slice.len_val, alloc.vec.Vec.len_val, Slice.length, alloc.vec.Vec.length] at hw hl
  step as ⟨i3, h3⟩
  step as ⟨o, back, o1, o2, o3⟩
  step as ⟨i4, h4⟩
  step as ⟨s1, e1, e2⟩
  have : o.length = s1.length := by rw [o2, e2]; omega
  step as ⟨s2, e3⟩
  step as ⟨i5, h5⟩
  have hs : s2.val.length = c.val := by rw [e3]; scalar_tac
  refine ⟨c0, by omega, by simp [o3], h.skip h5 (by omega), ?_⟩
  rw [o3, ← h.held (n := c.val) (by omega), ← Rust.bytes_append, ← h4, ← e1, ← e3]
  simp only [Slice.setSlice!_val, List.setSlice!]
  rw [show min s2.val.length (out.val.length - d.val) = s2.val.length by omega, List.take_length,
    List.take_left' (by simp; omega)]

theorem fill_flows (h : Flows s t) (out : Slice U8) :
    hash.Stream.fill s out ⦃ r => Rust.bytes r.2.val = Xof.first t out.val.length ∧ Flows r.1 (t.past out.val.length) ⦄ := by
  unfold hash.Stream.fill hash.Stream.read hash.Stream.read_loop
  refine loop.spec_decr_nat (fun x => out.val.length - x.2.2.val) (fun x => x.2.2.val ≤ out.val.length ∧
    x.2.1.val.length = out.val.length ∧ Flows x.1 (t.past x.2.2.val) ∧ Rust.bytes (x.2.1.val.take x.2.2.val) = Xof.first t x.2.2.val)
    _ _ _ ?_ ⟨Nat.zero_le _, rfl, by simpa using h, by simp⟩
  rintro ⟨s, o, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold hash.Stream.read_loop.body
  dsimp only
  split
  · refine spec_bind (part_flows h3 o d (by scalar_tac)) ?_
    rintro ⟨c, s', o'⟩ ⟨c0, c1, c2, c3, c4⟩
    dsimp only at c0 c1 c2 c3 c4
    have := o.property
    step as ⟨d', hd⟩
    refine ⟨by omega, by omega, ?_, ?_, by omega⟩
    · rw [hd, ← past_past]; exact c3
    · rw [hd, c4, h4, first_add]
  · have e : d.val = out.val.length := by scalar_tac
    rw [spec_ok]
    rw [e, ← h2, List.take_length, h2] at h4
    exact ⟨h4, e ▸ h3⟩

theorem bytes_flows (N : Usize) (h : Flows s t) :
    hash.Stream.bytes N s ⦃ r => Rust.bytes r.1.val = Xof.first t N.val ∧ Flows r.2 (t.past N.val) ⦄ := by
  unfold hash.Stream.bytes
  simp only [own_deref, bind_tc_ok]
  have := h.le
  have := s.held.property
  step as ⟨i, hi⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi
  split
  · have : N.val ≤ i.val := by scalar_tac
    step as ⟨o, back, o1, o2⟩
    step as ⟨i2, h2⟩
    step as ⟨s1, e1, e2⟩
    have hl : s1.val.length = N.val := e2.trans (by omega)
    have : o.length = s1.length := (congrArg List.length o1).trans ((Array.length_eq _).trans hl.symm)
    step as ⟨s2, e3⟩
    step as ⟨i3, h3⟩
    refine ⟨?_, h.skip h3 (by omega)⟩
    rw [o2, Array.from_slice_val _ _ (e3 ▸ hl), e3, e1, h2, h.held (by omega)]
  · step as ⟨o, back, o1, o2⟩
    have hl : o.val.length = N.val := by rw [o1]; exact Array.length_eq _
    refine spec_bind (fill_flows h o) ?_
    rintro ⟨s', o'⟩ ⟨c1, c2⟩
    rw [hl] at c1 c2
    simp only [Std.uncurry_apply_pair, spec_ok]
    exact ⟨by rw [o2, Array.from_slice_val _ _ (length_of_first c1), c1], c2⟩
end Refine.MoulinCore.Keccak
