import Refine.MoulinMajorityFull.Proof.HashSpec
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.Std.DefaultsSpec
open Rust
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full

variable {s : hash.Stream} {t : Xof}

@[simp] theorem secret_deref {T : Type} (W : secret.Wipe T) (x : T) :
    secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
@[simp] theorem secret_deref_mut {T : Type} (W : secret.Wipe T) (x : T) :
    secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
@[simp] theorem secret_new {T : Type} (W : secret.Wipe T) (x : T) : secret.Secret.new W x = ok x := rfl

theorem refill_spec (h : StreamIs s t) (e : s.at.val = s.held.val.length) :
    hash.Stream.refill s ⦃ s' => s'.at.val = 0 ∧ StreamIs s' t ⦄ := by
  unfold hash.Stream.refill
  rw [spec_ok]
  have ht : s.sponge.out = t := (ahead_end ..).symm.trans (e ▸ h.eq)
  refine ⟨rfl, Nat.zero_le _, h.room.trans_eq (by simp [Xof.first]), ?_⟩
  exact (ahead_block _ (by simp)).trans ht

theorem StreamIs.skip (h : StreamIs s t) {i : Usize} {n : ℕ} (hi : i.val = s.at.val + n) (hn : i.val ≤ s.held.val.length) :
    StreamIs { s with «at» := i } (t.past n) := ⟨hn, h.room, h.eq ▸ hi ▸ (ahead_past ..).symm⟩
theorem StreamIs.held (h : StreamIs s t) {n : ℕ} (hn : s.at.val + n ≤ s.held.val.length) :
    bytes (s.held.val.slice s.at.val (s.at.val + n)) = Xof.first t n := h.eq ▸ first_ahead _ _ hn

theorem part_spec (h : StreamIs s t) (out : Slice U8) (d : Usize) (hd : d.val < out.val.length) :
    hash.Stream.part s out d ⦃ r => 0 < r.1.val ∧ d.val + r.1.val ≤ out.val.length ∧ r.2.2.val.length = out.val.length ∧
      StreamIs r.2.1 (t.past r.1.val) ∧ bytes (r.2.2.val.take (d.val + r.1.val)) = bytes (out.val.take d.val) ++ Xof.first t r.1.val ⦄ := by
  unfold hash.Stream.part
  simp only [secret_deref, bind_tc_ok]
  refine spec_bind (Pₘ := fun s' => s'.at.val < s'.held.val.length ∧ StreamIs s' t) ?_ ?_
  · split
    · rename_i e
      refine spec_mono (refill_spec h (by rw [e]; simp)) fun s' h' => ⟨by have := h'.2.room; omega, h'.2⟩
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
  rw [o3, ← h.held (n := c.val) (by omega), ← bytes_append, ← h4, ← e1, ← e3]
  simp only [Slice.setSlice!_val, List.setSlice!]
  rw [show min s2.val.length (out.val.length - d.val) = s2.val.length by omega, List.take_length,
    List.take_left' (by simp; omega)]

@[step] theorem fill_spec (h : StreamIs s t) (out : Slice U8) :
    hash.Stream.fill s out ⦃ r => bytes r.2.val = Xof.first t out.val.length ∧ StreamIs r.1 (t.past out.val.length) ⦄ := by
  unfold hash.Stream.fill hash.Stream.read hash.Stream.read_loop
  refine loop.spec_decr_nat (fun x => out.val.length - x.2.2.val) (fun x => x.2.2.val ≤ out.val.length ∧
    x.2.1.val.length = out.val.length ∧ StreamIs x.1 (t.past x.2.2.val) ∧ bytes (x.2.1.val.take x.2.2.val) = Xof.first t x.2.2.val)
    _ _ _ ?_ ⟨Nat.zero_le _, rfl, by simpa using h, by simp⟩
  rintro ⟨s, o, d⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  unfold hash.Stream.read_loop.body
  dsimp only
  split
  · refine spec_bind (part_spec h3 o d (by scalar_tac)) ?_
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

@[step] theorem bytes_spec (N : Usize) (h : StreamIs s t) :
    hash.Stream.bytes N s ⦃ r => bytes r.1.val = Xof.first t N.val ∧ StreamIs r.2 (t.past N.val) ⦄ := by
  unfold hash.Stream.bytes
  simp only [secret_deref, bind_tc_ok]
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
    refine spec_bind (fill_spec h o) ?_
    rintro ⟨s', o'⟩ ⟨c1, c2⟩
    rw [hl] at c1 c2
    simp only [Std.uncurry_apply_pair, spec_ok]
    exact ⟨by rw [o2, Array.from_slice_val _ _ (length_of_first c1), c1], c2⟩

end Refine.MoulinMajorityFull
