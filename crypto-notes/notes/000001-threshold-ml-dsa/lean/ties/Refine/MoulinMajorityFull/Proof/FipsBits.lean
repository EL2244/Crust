import Refine.MoulinMajorityFull.Proof.FipsBitsMath
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Bits
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Common (Bytes)

theorem black_box_eq {T : Type} (x : T) : core.hint.black_box x = ok x := rfl
theorem len_spec (v : wire.Vector) (h : v.count.val * v.bits.val ≤ Usize.max) :
    v.len ⦃ r => r.val = (v.count.val * v.bits.val + 7) / 8 ⦄ := by
  unfold wire.Vector.len
  step as ⟨i, hi⟩
  have e : i.val = v.bits.val := by scalar_tac
  step*
theorem put_spec (out : alloc.vec.Vec U8) (w : U64) (n : U32) (hn : n.val ≤ 8) (h : out.val.length + n.val ≤ Usize.max) :
    wire.put out w n ⦃ r => bytes r.val = bytes out.val ++ MoulinMajority.le n.val w.val ⦄ := by
  unfold wire.put wire.put_loop
  refine loop.spec_decr_nat (fun x => n.val - x.2.val) (fun x => x.2.val ≤ n.val ∧
    bytes x.1.val = bytes out.val ++ MoulinMajority.le x.2.val w.val) _ _ _ ?_ ⟨by simp, by simp [MoulinMajority.le]⟩
  rintro ⟨o, k⟩ ⟨a1, a2⟩
  have hl : o.val.length = out.val.length + k.val := by simpa using congrArg List.length a2
  unfold wire.put_loop.body
  dsimp only at *
  step*
  refine ⟨by scalar_tac, ?_, by scalar_tac⟩
  · simp only [*, le_succ, bytes_append, List.append_assoc, bytes_cons, bytes_nil, List.append_cancel_left_eq, List.cons.injEq, and_true]
    apply Fin.ext
    simp [*, Nat.shiftRight_eq_div_pow]

def WriterIs (P : ℕ) (o : Bytes) (n : ℕ) (w : wire.Writer) (out : alloc.vec.Vec U8) : Prop :=
  w.over.val = 0 ∧ ∃ W, w.held.val < 64 ∧ w.held.val + 64 * W = n ∧ bytes out.val = o ++ MoulinMajority.le (8 * W) P ∧
    w.pending.val = win P (64 * W) w.held.val
variable {P n : ℕ} {o : Bytes} {w : wire.Writer} {out : alloc.vec.Vec U8}
theorem writer_new (P : ℕ) (out : alloc.vec.Vec U8) : wire.Writer.new ⦃ w => WriterIs P (bytes out.val) 0 w out ⦄ :=
  (spec_ok _).2 ⟨rfl, 0, by simp, by simp, by simp [MoulinMajority.le], by simp⟩
theorem push_spec (h : WriterIs P o n w out) (x : U64) (b : U32) (hb : b.val ≤ 64) (hx : x.val = win P n b.val)
    (room : o.length + (n + b.val) / 8 ≤ Usize.max) : w.push out x b ⦃ r => WriterIs P o (n + b.val) r.1 r.2 ⦄ := by
  obtain ⟨a2, W, a3, a4, a5, a6⟩ := h
  have hl : out.val.length = o.length + 8 * W := by simpa using congrArg List.length a5
  unfold wire.Writer.push
  step as ⟨z, hz⟩
  have ez : z.val = win P (64 * W + w.held.val) b.val := by rw [Nat.add_comm, a4, ← hx]; scalar_tac
  have lz : z.val < 2 ^ b.val := ez ▸ win_lt ..
  step as ⟨u, hu, _⟩
  step as ⟨ov', ho, _⟩
  step as ⟨z', hz'⟩
  obtain rfl : z' = z := hz'.trans hz.symm
  step as ⟨s, hs, _⟩
  step as ⟨p', hp, _⟩
  step as ⟨held', hh⟩
  have es : s.val = z'.val <<< w.held.val := by
    rw [hs, Nat.mod_eq_of_lt]
    rw [Nat.shiftLeft_eq]
    calc z'.val * 2 ^ w.held.val < 2 ^ b.val * 2 ^ w.held.val := Nat.mul_lt_mul_of_pos_right lz (by positivity)
      _ ≤ 2 ^ 128 := by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
      _ = U128.size := by simp [U128.size, U128.numBits]
  have ep : p'.val = win P (64 * W) held'.val := by rw [hp, UScalar.val_or, a6, es, ez, win_or, hh]
  have eo : ov'.val = 0 := by
    rw [ho, UScalar.val_or, a2, hu, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt lz]; rfl
  split
  · rename_i hge'
    have hge : 64 ≤ held'.val := hge'
    step as ⟨c, hc⟩
    step with put_spec as ⟨o', ho'⟩
    step as ⟨p2, hp2, _⟩
    step as ⟨h2, hh2⟩
    refine ⟨eo, W + 1, by dsimp only; omega, by dsimp only; omega, ?_, ?_⟩
    · have : c.val = win P (64 * W) 64 := by rw [← win_mod P _ hge, ← ep, hc]; simp
      rw [ho', a5, this, Nat.mul_succ, le_add, List.append_assoc]
      rw [le_win _ _ le_rfl, show 8 * (8 * W) = 64 * W by omega]
    · dsimp only
      rw [hp2, Nat.shiftRight_eq_div_pow, ep, hh2, Nat.mul_succ]; exact win_div _ _ hge
  · rename_i hge'
    exact (spec_ok _).2 ⟨eo, W, not_le.1 (show ¬ 64 ≤ held'.val from hge'), by dsimp only; omega, a5, ep⟩
theorem end_spec (h : WriterIs P o n w out) (hp : P < 2 ^ n) (count : Usize) (v : wire.Vector) (hc : count.val = v.count.val)
    (fits : v.count.val * v.bits.val ≤ Usize.max) (room : o.length + (n + 7) / 8 ≤ Usize.max) :
    w.end out count v ⦃ r => bytes r.val = o ++ MoulinMajority.le ((n + 7) / 8) P ⦄ := by
  obtain ⟨a2, W, a3, a4, a5, a6⟩ := h
  have hl : out.val.length = o.length + 8 * W := by simpa using congrArg List.length a5
  unfold wire.Writer.end
  step as ⟨c, ec⟩
  step as ⟨j, hj⟩
  step with put_spec as ⟨o', ho⟩
  simp only [black_box_eq, bind_tc_ok]
  step
  step as ⟨b, eb⟩
  have eb' : b.val = v.bits.val := by scalar_tac
  rw [← eb'] at fits
  step*
  rw [← a4, Nat.add_comm] at hp
  have : c.val = P / 2 ^ (8 * (8 * W)) := by
    rw [show 8 * (8 * W) = 64 * W by omega, ← win_of_lt hp, ← a6, ec]
    have := (a6 ▸ win_lt .. : w.pending.val < 2 ^ w.held.val).trans_le (Nat.pow_le_pow_right two_pos a3.le)
    simpa using this
  rw [ho, a5, this, List.append_assoc, ← le_add]
  congr 2
  omega

theorem write_words_spec (v : wire.Vector) (out : alloc.vec.Vec U8) (x : Slice U64) (hb : v.bits.val ≤ 64)
    (hn : x.val.length = v.count.val) (hx : ∀ y ∈ nats x.val, y < 2 ^ v.bits.val) (fits : v.count.val * v.bits.val ≤ Usize.max)
    (room : out.val.length + (v.count.val * v.bits.val + 7) / 8 ≤ Usize.max) :
    v.write_words out x ⦃ r => bytes r.val = bytes out.val ++ wrote v.bits.val (nats x.val) ⦄ := by
  unfold wire.Vector.write_words
  set P := packed v.bits.val (nats x.val)
  refine spec_bind (writer_new P out) fun w hw => spec_bind (len_spec v fits) fun m hm => ?_
  rw [alloc.vec.Vec.reserve, if_pos (hm ▸ room), bind_tc_ok]
  rw [Nat.mul_comm, ← hn, ← bytes_length out.val] at room
  refine spec_bind (Pₘ := fun r => r.1 = v ∧ WriterIs P (bytes out.val) (v.bits.val * x.val.length) r.2.2 r.2.1) ?_ ?_
  · unfold wire.Vector.write_words_loop
    refine loop.spec_decr_nat (fun s => x.val.length - s.2.2.val) (fun s => s.2.2.val ≤ x.val.length ∧
      WriterIs P (bytes out.val) (v.bits.val * s.2.2.val) s.2.1 s.1) _ _ _ ?_ ⟨by simp, hw⟩
    rintro ⟨o, w, i⟩ ⟨a1, a2⟩
    unfold wire.Vector.write_words_loop.body
    dsimp only at *
    by_cases hi : i < x.len
    · have hi' : i.val < x.val.length := hi
      have hm : v.bits.val * (i.val + 1) ≤ v.bits.val * x.val.length := Nat.mul_le_mul_left _ hi'
      rw [Nat.mul_succ] at hm
      rw [if_pos hi]
      step as ⟨y, hy⟩
      refine spec_bind (push_spec a2 y v.bits hb ?_ (by omega)) ?_
      · rw [win_packed hx, hy]; simp [nats, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      · rintro ⟨w', o'⟩ h
        step as ⟨i', e⟩
        exact ⟨by omega, by rw [e, Nat.mul_succ]; exact h, by omega⟩
    · have e : i.val = x.val.length := by scalar_tac
      simp only [hi, if_false, spec_ok]
      exact ⟨trivial, e ▸ a2⟩
  · rintro ⟨v', o, w⟩ ⟨rfl, h⟩
    exact spec_mono (end_spec h (nats_length x.val ▸ packed_lt hx) _ _ hn fits room) fun r hr => by rw [hr, wrote, nats_length]
end Refine.MoulinMajorityFull.Bits
