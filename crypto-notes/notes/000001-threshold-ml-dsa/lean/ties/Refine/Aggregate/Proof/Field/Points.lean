import Refine.Aggregate.Proof.Field.Lane
import Refine.Aggregate.Proof.Field.MathPoints
import Rust.AggregateVerify.Funs.InnerHash
import Rust.AggregateVerify.Funs.OuterEmbed
import Rust.AggregateVerify.Funs.OuterParams
import Rust.AggregateVerify.Funs.OuterPoints
open Aggregate.Iop.Fields aggregate_verify.inner_hash aggregate_verify.outer.params aggregate_verify.outer.points

namespace Refine.Aggregate.Field
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Refine.Aggregate.Math.Field aggregate_verify
open Aggregate.Iop.Fields (K E2 E4 word)
open Aggregate.Circuit (xK)

@[step] theorem trailing_zeros_spec (x : U64) (h : x.val ≠ 0) :
    core.num.U64.trailing_zeros x ⦃ r => r.val = core.num.lowBit 64 x.val ∧ r.val < 64 ⦄ := by
  rw [core.num.U64.trailing_zeros_eq]
  have hl := lowBit_lt h x.hBounds
  have e : (BitVec.ofNat 32 (core.num.lowBit 64 x.val)).toNat = core.num.lowBit 64 x.val := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact (spec_ok _).2 ⟨e, e.trans_lt hl⟩

@[step] theorem mask_spec (bits : U32) (h : bits.val < 64) : mask bits ⦃ r => r.val = maskN bits.val ⦄ := by
  have h1 := one_le_shift h
  unfold mask
  rw [if_neg (by scalar_tac)]
  step as ⟨i, hi⟩
  rw [size64] at hi
  step as ⟨j, hj⟩
  rw [maskN, if_neg (by omega), hj, hi]

@[step] theorem CANTOR_loop_spec (b : Array U64 64#usize) (i : Usize) (hi : i.val < 64)
    (h : ∀ j, i.val ≤ j → j < 64 → toK b.val[j]! = cb j) :
    CANTOR_loop b i ⦃ r => ∀ j < 64, toK r.val[j]! = cb j ⦄ := by
  unfold CANTOR_loop
  refine loop.spec_decr_nat (fun x => x.2.val)
    (fun x => x.2.val < 64 ∧ ∀ j, x.2.val ≤ j → j < 64 → toK x.1.val[j]! = cb j) _ _ _ ?_ ⟨hi, h⟩
  rintro ⟨b, i⟩ ⟨hi, h⟩
  dsimp only at hi h ⊢
  unfold CANTOR_loop.body
  step*
  refine ⟨by omega, fun j h1 h2 => ?_, by omega⟩
  have hl : b.val.length = 64 := by simp
  have hb : toK b.val[i.val] = cb i.val := by rw [← h _ le_rfl hi, getElem!_pos]
  rw [a_post, Array.set_val_eq]
  by_cases e : j = i5.val
  · have : i6 = i3 ^^^ i4 := UScalar.eq_of_val_eq i6_post
    rw [e, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, this, toK_xor, i3_post, i1_post, i2_post,
      i4_post, hb, i5_post, cb_step i5_post1 hi]
  · rw [← h j (by omega) h2]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

theorem eq_of_cb {b : Array U64 64#usize} (h : ∀ j < 64, toK b.val[j]! = cb j) {j : ℕ} (hj : j < 64)
    {hl : j < b.val.length} {x : U64} (hx : x = b.val[j]) {c : ℕ} (hc : cb j = word c) (h64 : c < 2 ^ 64) :
    x.val = c := by
  rw [← word_inj x.hBounds h64, ← hc, ← h j hj, hx, getElem!_pos b.val j hl, toK]

theorem castU32_val (x : U32) : (UScalar.cast .Usize x).val = x.val := by
  have hx := x.hBounds
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)

theorem eighths_val (n : ℕ) (h : n < EIGHTHS.val.length) :
    EIGHTHS.val[n].val = [256, 234, 215, 197, 181, 165, 152, 139].getD n 0 := by
  have e : EIGHTHS.val = [256#u64, 234#u64, 215#u64, 197#u64, 181#u64, 165#u64, 152#u64, 139#u64] := by
    unfold EIGHTHS; exact Array.make_val _ _ _
  have h8 : n < 8 := by simpa using h
  simp only [e]
  interval_cases n <;> rfl

@[step] theorem CANTOR_spec :
    CANTOR ⦃ b => ∀ i < 64, toK b.val[i]! = cb i ⦄ := by
  obtain ⟨c0, c1, c2, c3, c8⟩ := cb_words
  unfold CANTOR
  step*
  · intro j h1 h2
    obtain rfl : j = 63 := by scalar_tac
    have e : a.val[63]! = 11367992523182059956#u64 := by rw [a_post]; simp
    rw [e, cb_top, toK]; rfl
  · have := eq_of_cb b1_post (by norm_num) i_post c0 (by norm_num)
    exact UScalar.eq_of_val_eq this
  · have := eq_of_cb b1_post (by norm_num) i1_post c1 (by norm_num)
    exact UScalar.eq_of_val_eq this
  · have := eq_of_cb b1_post (by norm_num) i2_post c2 (by norm_num)
    exact UScalar.eq_of_val_eq this
  · have := eq_of_cb b1_post (by norm_num) i3_post c3 (by norm_num)
    exact UScalar.eq_of_val_eq this
  · have := eq_of_cb b1_post (by norm_num) i4_post c8 (by norm_num)
    exact UScalar.eq_of_val_eq this

theorem omega_loop_spec (x r : U64) :
    omega_loop x r ⦃ s => toK s = toK r + cm x.val ⦄ := by
  unfold omega_loop
  refine loop.spec_decr_nat (fun y => y.1.val) (fun y => toK y.2 + cm y.1.val = toK r + cm x.val)
    (fun s => toK s = toK r + cm x.val) _ _ ?_ (by dsimp only)
  rintro ⟨y, s⟩ h
  dsimp only at h ⊢
  unfold omega_loop.body
  step*
  · have h0 : y.val ≠ 0 := by omega
    have hx : x1.val = y.val &&& (y.val - 1) := by rw [x1_post, UScalar.val_and, i3_post]
    have hi : i1.val = core.num.lowBit 64 y.val := by rw [i1_post, castU32_val, i_post]
    have h2 : toK i2 = cb (core.num.lowBit 64 y.val) := by
      rw [← a_post _ (lowBit_lt h0 y.hBounds), ← hi, i2_post, getElem!_pos]
    have hr : r1 = s ^^^ i2 := UScalar.eq_of_val_eq r1_post
    refine ⟨?_, hx ▸ clear_lt h0⟩
    rw [← h, cm_lowBit h0 y.hBounds, hr, toK_xor, h2, hx, add_assoc]
  · have h0 : y.val = 0 := by scalar_tac
    rw [← h, h0, cm_zero, add_zero]

@[step] theorem omega_spec (x : U64) :
    omega x ⦃ r => toK r = cm x.val ⦄ := by
  unfold omega
  exact spec_mono (omega_loop_spec x 0#u64) fun r h => by rw [h, toK]; simp

@[step] theorem passes_spec (w : U64) (grind : U32) :
    inner_hash.passes w grind ⦃ r => r = true ↔ Aggregate.Iop.passes grind.val w.val ⦄ := by
  rw [show Aggregate.Iop.passes grind.val w.val = passesN w.val grind.val from propext (passesN_iff _ _).symm]
  unfold inner_hash.passes passesN
  step as ⟨g, hg⟩
  have hg' : g.val = grind.val &&& 63 := hg
  have hlt : g.val < 64 := by rw [hg', and_63]; omega
  step as ⟨i, hi⟩
  step as ⟨e, he⟩
  have he' : e.val = grind.val >>> 6 := by rw [he, castU32_val, hi]
  step as ⟨m, hm⟩
  step as ⟨x, hx⟩
  rw [← hg', ← he', ← hm, ← UScalar.val_and, ← hx]
  split_ifs with h1 h2 h3
  · simp [h1, h2]
  · step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨t, ht⟩
    have hz' : z.val = w.val >>> g.val &&& 255 := by rw [hz, UScalar.val_and, hy]; rfl
    have h8 : e.val < 8 := by scalar_tac
    have ht' : t.val = [256, 234, 215, 197, 181, 165, 152, 139].getD e.val 0 := by
      rw [ht, eighths_val]
    rw [← hz', ← ht']
    have : e.val ≠ 0 := by scalar_tac
    simp [h1, h8, this]
  · have a1 : e.val ≠ 0 := by scalar_tac
    have a2 : ¬ e.val < 8 := by scalar_tac
    simp [a1, a2]
  · have : x.val ≠ 0 := by scalar_tac
    simp [this]

@[step] theorem pow_grind_spec (deg : U32) :
    pow_grind deg ⦃ r => r.val = powG deg.val ⦄ := by
  have hs : (core.num.U32.saturating_sub deg 1#u32).val = deg.val - 1 := by
    have : deg.val < 2 ^ 32 := deg.hBounds
    show (BitVec.ofNat 32 (max 0 (deg.val - 1))).toNat = _
    rw [BitVec.toNat_ofNat, Nat.zero_max]; exact Nat.mod_eq_of_lt (by omega)
  have hz : ∀ x : U32, (core.num.U32.leading_zeros x).val = leadingN 32 x.val := fun x => by
    have := leadingN_le 32 x.val
    have e : BitVec.leadingZeros x.bv = leadingN 32 x.val := by
      unfold BitVec.leadingZeros leadingN
      congr 1
      exact propext ⟨fun h => congrArg BitVec.toNat h, fun h => BitVec.eq_of_toNat_eq h⟩
    show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hb : core.num.U32.BITS.val = 32 := by simp [core.num.U32.BITS]
  have hp : POW_BITS.val = 14 := by unfold POW_BITS; rfl
  have hl := leadingN_le 32 (deg.val - 1)
  unfold pow_grind
  simp only [Std.lift, bind_tc_ok]
  have h1 := hz (core.num.U32.saturating_sub deg 1#u32)
  rw [hs] at h1
  step as ⟨i, hi⟩
  step as ⟨r, hr⟩
  rw [← powGrindN_eq deg.hBounds, powGrindN, hr, hi, h1, hp]; rfl

@[step] theorem nonce_width_spec (grind : U32) :
    nonce_width grind ⦃ r => r.val = nonceWidthN grind.val ⦄ := by
  unfold nonce_width nonceWidthN
  step as ⟨i, hi⟩
  split_ifs with h1 h2 h2 <;> simp only [bind_tc_ok] <;> step*

end Refine.Aggregate.Field

namespace Aggregate.Reader
export Refine.Aggregate.Field (CANTOR_spec omega_spec passes_spec pow_grind_spec nonce_width_spec)
end Aggregate.Reader
