import Rust.Proof.Code.Codec
import Rust.Proof.Code.Hash
import Rust.Proof.Code.Params
import Rust.Proof.Code.Window
import Rust.Proof.Math.Tail
import Rust.Proof.Math.Params

/-! The functions of frodo::tail meet their Verus contracts. -/

set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

@[step] theorem frodo.tail.plan_spec (rate : Std.Usize) (left_ : Std.Usize) (packed : Std.Usize)
    (h1 : rate.val = 136 ∨ rate.val = 168)
    (h2 : 0 < left_.val ∧ left_.val ≤ 65536)
    (h3 : mod (left_.val : Int) (rate.val : Int) = 0)
    (h4 : packed.val ≤ 65536) :
    fastfrodo.frodo.tail.plan rate left_ packed ⦃ r =>
      (0 < r.1.val ∧ r.1.val ≤ left_.val) ∧
      mod (r.1.val : Int) (rate.val : Int) = 0 ∧
      (r.2 = true → r.1.val ≤ packed.val) ⦄ := by
  unfold fastfrodo.frodo.tail.plan
  have ha : fastfrodo.frodo.tail.AHEAD.val = 8 := by unfold fastfrodo.frodo.tail.AHEAD; rfl
  step as ⟨i, a1, a2, a3⟩
  have := a3 h4
  rw [mod_ne (by omega)] at h3 a2
  step as ⟨ready, hr⟩ by (rcases h1 with h | h <;> rw [h] <;> scalar_tac)
  have hw : (if ready = 0#usize then fastfrodo.frodo.tail.AHEAD * rate else ok ready) ⦃ w =>
      (ready.val = 0 ∧ w.val = 8 * rate.val) ∨ (ready.val ≠ 0 ∧ w.val = ready.val) ⦄ := by
    split
    · step as ⟨w, hw⟩ by (rw [ha]; scalar_tac)
      left; rw [hw, ha]; scalar_tac
    · simp only [WP.spec_ok]; right; scalar_tac
  step with hw as ⟨w, e⟩
  have hb : (ready != 0#usize) = true → ready.val ≠ 0 := by simp
  have hv : (if left_ < w then ok left_ else ok w) ⦃ v => v.val = min left_.val w.val ⦄ := by
    split <;> simp only [WP.spec_ok] <;> scalar_tac
  step with hv as ⟨v, ev⟩
  rw [mod_ne (by omega)]
  by_cases hz : (ready != 0#usize) = true
  · have := hb hz
    simp only [hz, forall_const]
    rcases h1 with h | h <;> rw [h] at h3 a2 hr e ⊢ <;> omega
  · simp only [hz, Bool.false_eq_true, false_imp_iff, and_true]
    rcases h1 with h | h <;> rw [h] at h3 a2 hr e ⊢ <;> omega

@[step] theorem frodo.tail.step_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (b : Aeneas.Std.Array Std.U64 25#usize) (rest : Aeneas.Std.Slice Std.U8) (written : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize) (message : Aeneas.Std.Slice Std.U8) (read : Std.Usize) (filled : Std.Usize) (start : Seq u64) (done_ : Int)
    (hc1 : Engine.chosen engine)
    (h1 : 0 ≤ done_ ∧ done_ ≤ (written.val : Int) ∧ written.val < Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h2 : mod ((Seq.len (by8 rest.val) : Int) - done_) (rate (vParamSet set) : Int) = 0)
    (h3 : read.val ≤ filled.val ∧ filled.val ≤ Seq.len (by8 message.val) ∧ Seq.len (by8 message.val) ≤ 65536)
    (h4 : has_given start (rate (vParamSet set)) ((written.val : Int) - done_) (by64 b.val))
    (h5 : has_taken zero_lanes (rate (vParamSet set)) (by8 message.val) (read.val : Int) (by64 a.val)) :
    fastfrodo.frodo.tail.step engine set b rest written a message read filled ⦃ r b' rest' a' =>
      (written.val < r.1.val ∧ r.1.val ≤ Seq.len (by8 rest.val)) ∧
      r.2.val ≤ filled.val ∧
      (by8 rest'.val) = Seq.add (Seq.add (Seq.take (by8 rest.val) (written.val : Int)) (Seq.subrange (squeezed start (rate (vParamSet set)) (asNat ((Seq.len (by8 rest.val) : Int) - done_))) ((written.val : Int) - done_) ((r.1.val : Int) - done_))) (Seq.skip (by8 rest.val) (r.1.val : Int)) ∧
      has_given start (rate (vParamSet set)) ((r.1.val : Int) - done_) (by64 b'.val) ∧
      has_taken zero_lanes (rate (vParamSet set)) (by8 message.val) (r.2.val : Int) (by64 a'.val) ⦄ := by
  unfold fastfrodo.frodo.tail.step
  obtain ⟨-, -, p3, -⟩ := set_facts (vParamSet set)
  step as ⟨rt, hrt⟩
  rw [← hrt] at p3 h2 h4 h5 ⊢
  have hg := (lemma_given _ _ _ _ h4).1
  step as ⟨i1, hi1, _⟩ by ar
  step as ⟨i2, hi2, _⟩
  have hm : mod (i1.val : Int) (rt.val : Int) = 0 := by
    have := lemma_whole_difference _ _ (rt.val : Int) (by omega) h2 hg
    rwa [show (Seq.len (by8 rest.val) : Int) - done_ - (written.val - done_) = i1.val by ar] at this
  step with frodo.tail.plan_spec rt i1 i2 p3 (by ar) hm (by omega) as ⟨len, absorbing, q1, q2, q3, q4⟩
  have hw0 := asNat_cast ((written.val : Int) - done_) (by omega)
  have ht0 := asNat_cast ((Seq.len (by8 rest.val) : Int) - done_) (by omega)
  have more := lemma_given_more start rt.val (asNat (written.val - done_)) (by64 b.val) len.val
    (asNat (Seq.len (by8 rest.val) - done_)) p3 (by rw [hw0]; exact h4) q3 (by rw [ht0]; exact h2) (by ar)
  push_cast at more
  rw [hw0, show (written.val : Int) - done_ + len.val = written.val + len.val - done_ by omega] at more
  step with split8_mut as ⟨s0, out, back, a1, a2, a3, a4, a5⟩ by ar
  step with split8_mut as ⟨out1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  have lo : Seq.len (by8 out1.val) = len.val := by ar
  have hA : (if absorbing = true then do
        let (_, input) ← core.slice.Slice.split_at message read
        let (input1, _) ← core.slice.Slice.split_at input len
        let (a2, b2, out3) ← fastfrodo.frodo.hash.absorb_and_squeeze engine rt a input1 b out1
        ok (b2, a2, out3, len)
      else do
        let (b2, out3) ← fastfrodo.frodo.hash.squeeze engine b rt out1
        ok (b2, a, out3, 0#usize)) ⦃ b1 a1 out2 absorbed =>
      out2.length = len.val ∧ by8 out2.val = squeezed (by64 b.val) rt.val len.val ∧
      by64 b1.val = iter_p (by64 b.val) (asNat (div len.val rt.val)) ∧ read.val + absorbed.val ≤ filled.val ∧
      has_taken zero_lanes rt.val (by8 message.val) (read.val + absorbed.val) (by64 a1.val) ⦄ := by
    split
    · have := q4 ‹_›
      step with split8 as ⟨x0, input, c1, c2, c3, c4⟩ by ar
      step with split8 as ⟨input1, x1, d1, d2, d3, d4⟩ by ar
      have hr := read8 (by ar) c4 d3
      have li : Seq.len (by8 input1.val) = len.val := by ar
      have tk := lemma_taken_more zero_lanes rt.val (by8 message.val) read.val (by64 a.val) len.val p3 h5 q3 (by omega)
      step with frodo.hash.absorb_and_squeeze_spec engine rt a input1 b out1 hc1 p3 (by rw [li]; exact q3) (by ar)
        (by omega) as ⟨a2, b2, out3, k0, k1, k2, k3⟩
      rw [lo] at k1 k2 k3
      exact ⟨by ar, k2, k3, by omega, by rw [k0, hr]; exact tk⟩
    · step with frodo.hash.squeeze_spec engine b rt out1 hc1 p3 (by rw [lo]; exact q3) (by ar) as ⟨b2, out3, k1, k2, k3⟩
      rw [lo] at k1 k2 k3
      exact ⟨by ar, k2, k3, by scalar_tac, by simpa using h5⟩
  step with hA as ⟨b1, a1', out2, absorbed, k1, k2, k3, k4, k5⟩
  step as ⟨i3, hi3⟩ by ar
  step as ⟨i4, hi4⟩ by ar
  obtain ⟨e, l⟩ := hb out2 k1
  rw [hi3, hi4]; push_cast
  exact ⟨by ar, by ar, by ar, by rw [e, k2, more.2], by rw [k3]; exact more.1, k5⟩

@[step] theorem frodo.tail.width_spec (set : fastfrodo.frodo.params.ParamSet) (groups : Std.Usize)
    (h1 : groups.val ≤ 1344) :
    fastfrodo.frodo.tail.width set groups ⦃ r =>
      (r.val : Int) = packed_width (params (vParamSet set)) (groups.val : Int) ⦄ := by
  unfold fastfrodo.frodo.tail.width
  obtain ⟨l, _, _⟩ := set
  cases l <;> step as ⟨r, hr⟩ <;> simp [packed_width, params, column, vParamSet, vLevel, hr]

@[step] theorem frodo.tail.pack_part_spec (set : fastfrodo.frodo.params.ParamSet) (message : Aeneas.Std.Slice Std.U8) (offset : Std.Usize) (words : Aeneas.Std.Slice Std.U8) (from_ : Std.Usize) (to_ : Std.Usize)
    (h1 : from_.val < to_.val ∧ to_.val ≤ (params (vParamSet set)).n)
    (h2 : from_.val % 8 = 0)
    (h3 : to_.val % 8 = 0)
    (h4 : offset.val ≤ 16)
    (h5 : (Seq.len (by8 message.val) : Int) = (offset.val : Int) + packed_width (params (vParamSet set)) ((params (vParamSet set)).n : Int))
    (h6 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 words.val))
    (h7 : packed_upto (params (vParamSet set)) (by8 words.val) (by8 message.val) (offset.val : Int) (from_.val : Int)) :
    fastfrodo.frodo.tail.pack_part set message offset words from_ to_ ⦃ message' =>
      Seq.len (by8 message'.val) = Seq.len (by8 message.val) ∧
      Seq.take (by8 message'.val) ((offset.val : Int) + packed_width (params (vParamSet set)) (from_.val : Int)) = Seq.take (by8 message.val) ((offset.val : Int) + packed_width (params (vParamSet set)) (from_.val : Int)) ∧
      packed_upto (params (vParamSet set)) (by8 words.val) (by8 message'.val) (offset.val : Int) (to_.val : Int) ⦄ := by
  unfold fastfrodo.frodo.tail.pack_part
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := set_facts (vParamSet set)
  have hn : (params (vParamSet set)).n ≤ 1344 := by unfold valid_n at p1; omega
  step as ⟨i, hi⟩
  step with split8 as ⟨x0, part, a1, a2, a3, a4⟩ by ar
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  step with split8 as ⟨part1, x1, b1, b2, b3, b4⟩ by ar
  have hr := read8 (by ar) a4 b3
  step as ⟨i3, hi3⟩
  have w3 : (i3.val : Int) ≤ 16 * from_.val := by rw [hi3, packed_width]; split <;> omega
  step as ⟨i4, hi4⟩
  have w5 : packed_width (params (vParamSet set)) to_.val = i3.val + packed_width (params (vParamSet set)) i1.val ∧
      packed_width (params (vParamSet set)) to_.val ≤ packed_width (params (vParamSet set)) (params (vParamSet set)).n ∧
      0 ≤ packed_width (params (vParamSet set)) i1.val := by
    rw [hi3]; unfold packed_width; split <;> omega
  step with split8_mut as ⟨s0, out, back, c1, c2, c3, c4, c5⟩ by ar
  step as ⟨i5, hi5⟩
  step with split8_mut as ⟨out1, s1, back1, d1, d2, d3, d4, d5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) c1 c2 c3 c4 c5 d1 d2 d3 d4 d5
  have hp := (lemma_part_len (params (vParamSet set)) 8 i1.val p2 rfl).1
  step with frodo.codec.pack_spec set out1 part1 8 i1.val (by ar) (by ar)
    (by rw [← hi5] at hp; rw [len_by8, show out1.val.length = i5.val from d1]; exact_mod_cast hp) as ⟨out2, k1, k2, k3⟩
  obtain ⟨e, l⟩ := hb out2 (by ar)
  have e4 : (i4.val : Int) = offset.val + packed_width (params (vParamSet set)) from_.val := by omega
  have e5 : (i4.val : Int) + i5.val = offset.val + packed_width (params (vParamSet set)) to_.val := by omega
  have e1 : (i1.val : Int) = to_.val - from_.val := by omega
  rw [e5, e4] at e
  refine ⟨by ar, by rw [e]; exact take_splice _ _ _ (by omega) (by omega) (by omega), ?_⟩
  refine lemma_packed_more _ _ (by8 message.val) _ _ from_.val _ (by8 out2.val) p2 (by omega) (by omega) (by omega)
    (by rw [← e1]; ar) (by omega) e h7 ?_
  rw [hr, show (i.val : Int) + i2.val = 16 * to_.val by omega, show (i.val : Int) = 16 * from_.val by omega,
    show ((8 * i1.val : Nat) : Int) = 8 * (to_.val - from_.val) by omega] at k3
  exact k3

@[step] theorem frodo.tail.add_noise_spec (rest : Aeneas.Std.Slice Std.U8) (product : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (from_ : Std.Usize) (to_ : Std.Usize) (set : ParamSet) (raw : Seq u8) (written : Int)
    (h1 : from_.val < to_.val ∧ to_.val ≤ (params set).n)
    (h2 : from_.val % 8 = 0)
    (h3 : to_.val % 8 = 0)
    (h4 : is_table set (by8 cdf.val))
    (h5 : Seq.len (by8 product.val) = 16 * (params set).n)
    (h6 : 16 * (params set).n ≤ Seq.len raw)
    (h7 : Seq.len raw = Seq.len (by8 rest.val))
    (h8 : 16 * (to_.val : Int) ≤ written ∧ written ≤ (Seq.len raw : Int))
    (h9 : tiles_agree (by8 rest.val) raw (16 * (from_.val : Int)) written)
    (h10 : sums_below (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params set).n : Int)))) (by8 product.val) (by8 rest.val) (8 * (from_.val : Int))) :
    fastfrodo.frodo.tail.add_noise rest product cdf from_ to_ ⦃ rest' =>
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      Seq.take (by8 rest'.val) (16 * (from_.val : Int)) = Seq.take (by8 rest.val) (16 * (from_.val : Int)) ∧
      tiles_agree (by8 rest'.val) raw (16 * (to_.val : Int)) written ∧
      sums_below (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params set).n : Int)))) (by8 product.val) (by8 rest'.val) (8 * (to_.val : Int)) ⦄ := by
  unfold fastfrodo.frodo.tail.add_noise
  obtain ⟨p1, -⟩ := set_facts set
  have hn : (params set).n ≤ 1344 := by unfold valid_n at p1; omega
  step as ⟨i, hi⟩
  step with split8_mut as ⟨s0, part, back, a1, a2, a3, a4, a5⟩ by ar
  step as ⟨i1, hi1, _⟩
  step as ⟨i2, hi2⟩
  step with split8_mut as ⟨part1, s1, back1, b1, b2, b3, b4, b5⟩ by ar
  obtain ⟨hw, hb⟩ := win8 (by ar) a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  step with split8 as ⟨x0, term, c1, c2, c3, c4⟩ by ar
  step as ⟨i3, hi3⟩
  step with split8 as ⟨term1, x1, d1, d2, d3, d4⟩ by ar
  have hr := read8 (by ar) c4 d3
  have e2 : (i.val : Int) + i2.val = 16 * to_.val := by omega
  have e3 : (i.val : Int) + i3.val = 16 * to_.val := by omega
  have e0 : (i.val : Int) = 16 * from_.val := by omega
  rw [e2, e0] at hw hb; rw [e3, e0] at hr
  have hpart := lemma_agree_part (by8 rest.val) raw _ written (16 * to_.val) (by omega) (by omega) (by omega) h9
  have hfront : Seq.subrange raw (16 * from_.val) (16 * to_.val) =
      Seq.subrange (Seq.take raw (16 * (params set).n)) (16 * from_.val) (16 * to_.val) :=
    (sub_take _ (by omega) (by omega) (by omega) (by omega)).symm
  step with Contracts.sample part1 cdf ⟨by ar, by ar, h4.2.2⟩ as ⟨part2, k⟩
  obtain ⟨k1, k2⟩ := k
  step with frodo.codec.add_words_spec part2 term1 (by ar) (by ar) (by ar) as ⟨part3, m1, m2⟩
  obtain ⟨e, l⟩ := hb part3 (by ar)
  have hl3 : (Seq.len (by8 part3.val) : Int) = 16 * to_.val - 16 * from_.val := by ar
  have ht := take_splice (by8 rest.val) (by8 part3.val) (Seq.skip (by8 rest.val) (16 * to_.val))
    (i := 16 * from_.val) (j := 16 * from_.val) (by omega) (by omega) (by omega)
  rw [← e] at ht
  have hl : Seq.len (by8 (back (s0, back1 (part3, s1))).val) = Seq.len (by8 rest.val) := by ar
  refine ⟨hl, ht, ?_, ?_⟩
  · have := lemma_agree_skip (by8 rest.val) (by8 (back (s0, back1 (part3, s1))).val) raw _ written (by8 part3.val) (by omega) (by omega) h9
      (by rw [hl3, show 16 * (from_.val : Int) + (16 * to_.val - 16 * from_.val) = 16 * to_.val by omega]; exact e)
    rwa [hl3, show 16 * (from_.val : Int) + (16 * to_.val - 16 * from_.val) = 16 * to_.val by omega] at this
  · refine lemma_sums_more _ _ _ _ from_.val to_.val (by8 part2.val) (by omega) (by rw [len_take _ (by omega) (by omega)]; omega) (by omega) (by omega)
      (lemma_sums_same _ _ (by8 rest.val) _ _ (by omega) (by omega) ht h10) (by rw [← hfront, ← hpart, ← hw]; exact k2) ?_
    have : Seq.subrange (by8 (back (s0, back1 (part3, s1))).val) (16 * from_.val) (16 * to_.val) = by8 part3.val := by
      rw [e]; exact mid_splice _ _ _ (by omega) (by omega) (by omega)
    rw [this, ← hr]
    exact fun j hj => m2 j hj.1 (by ar)

/-- The invariant of the loop of `finish`. -/
def TailInv (set : ParamSet) (offset dn len : Nat) (m0 product e raw : Seq u8) (b0 : Seq u64) (message : Seq u8)
    (b : Seq u64) (rest : Seq u8) (a : Seq u64) (written groups read : Nat) : Prop :=
  Seq.len message = Seq.len m0 ∧ Seq.take message offset = Seq.take m0 offset ∧ Seq.len rest = len ∧
  dn ≤ written ∧ written ≤ len ∧ groups ≤ (params set).n ∧ groups % 8 = 0 ∧ 16 * groups ≤ written ∧
  (read : Int) ≤ offset + packed_width (params set) groups ∧ has_given b0 (rate set) ((written : Int) - dn) b ∧
  has_taken zero_lanes (rate set) message read a ∧ tiles_agree rest raw (16 * (groups : Int)) written ∧
  sums_below e product rest (8 * (groups : Int)) ∧ packed_upto (params set) rest message offset groups

theorem frodo.tail.finish_turn (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet)
    (offset : Usize) (product : Aeneas.Std.Slice U8) (cdf : Aeneas.Std.Array U8 24#usize) (n : Usize)
    (message : Aeneas.Std.Slice U8) (b : Aeneas.Std.Array U64 25#usize) (rest : Aeneas.Std.Slice U8)
    (a : Aeneas.Std.Array U64 25#usize) (written groups read : Usize) (dn len : Nat) (m0 front : Seq u8) (b0 : Seq u64)
    (hc : Engine.chosen engine) (hn : n.val = (params (vParamSet set)).n) (h1 : offset.val ≤ 16)
    (h2 : (Seq.len m0 : Int) = offset.val + packed_width (params (vParamSet set)) n.val)
    (h3 : Seq.len (by8 product.val) = 16 * n.val) (h4 : is_table (vParamSet set) (by8 cdf.val))
    (h5 : 16 * n.val ≤ len ∧ len ≤ 65536) (h6 : Seq.len front = dn)
    (h7 : mod ((len : Int) - dn) (rate (vParamSet set)) = 0) (raw : Seq u8)
    (hraw : raw = Seq.add front (squeezed b0 (rate (vParamSet set)) (asNat ((len : Int) - dn))))
    (inv : TailInv (vParamSet set) offset.val dn len m0 (by8 product.val)
      (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) raw b0 (by8 message.val)
      (by64 b.val) (by8 rest.val) (by64 a.val) written.val groups.val read.val)
    (more : written.val < len ∨ groups.val < n.val) :
    (do
      let i1 ← written / 128#usize
      let whole ← i1 * 8#usize
      let «to» ← if whole < n then ok whole else ok n
      if groups < «to» then
        let rest1 ← fastfrodo.frodo.tail.add_noise rest product cdf groups «to»
        let message1 ← fastfrodo.frodo.tail.pack_part set message offset rest1 groups «to»
        ok (ControlFlow.cont (message1, b, rest1, a, written, «to», read))
      else
        let i2 ← fastfrodo.frodo.tail.width set groups
        let filled ← offset + i2
        let ((written1, read1), b1, rest1, a1) ←
          fastfrodo.frodo.tail.step engine set b rest written a message read filled
        ok (ControlFlow.cont (message, b1, rest1, a1, written1, groups, read1)) :
      Result (ControlFlow _ (Usize × Aeneas.Std.Slice U8 × Aeneas.Std.Array U64 25#usize × Aeneas.Std.Slice U8 ×
        Aeneas.Std.Array U64 25#usize))) ⦃ r => ∃ m' b' rest' a' w' g' rd', r = .cont (m', b', rest', a', w', g', rd') ∧
      TailInv (vParamSet set) offset.val dn len m0 (by8 product.val)
        (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) raw b0 (by8 m'.val)
        (by64 b'.val) (by8 rest'.val) (by64 a'.val) w'.val g'.val rd'.val ∧
      len - w'.val + (n.val - g'.val) < len - written.val + (n.val - groups.val) ⦄ := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14⟩ := inv
  obtain ⟨p1, p2, p3, -⟩ := set_facts (vParamSet set)
  have hn8 : n.val % 8 = 0 ∧ n.val ≤ 1344 := by unfold valid_n at p1; omega
  have ht0 := asNat_cast ((len : Int) - dn) (by omega)
  have hlo := lemma_squeezed_len b0 (rate (vParamSet set)) (asNat ((len : Int) - dn))
  have hlr : Seq.len raw = len := by rw [hraw, Seq.len_add]; omega
  have hw : 0 ≤ packed_width (params (vParamSet set)) groups.val ∧ packed_width (params (vParamSet set)) groups.val ≤
      packed_width (params (vParamSet set)) n.val ∧ packed_width (params (vParamSet set)) n.val ≤ 16 * n.val := by
    unfold packed_width; split <;> omega
  step as ⟨j1, e1⟩
  step as ⟨whole, e2⟩
  have hv : (if whole < n then ok whole else ok n) ⦃ v => v.val = min whole.val n.val ⦄ := by
    split <;> simp only [WP.spec_ok] <;> scalar_tac
  step with hv as ⟨upto, e3⟩
  split
  · have hlt : groups.val < upto.val := by scalar_tac
    step with frodo.tail.add_noise_spec rest product cdf groups upto (vParamSet set) raw written.val (by omega) i7
      (by omega) h4 (by omega) (by omega) (by omega) (by omega) i12 i13 as ⟨rest1, c1, c2, c3, c4⟩
    have pw := lemma_packed_words _ _ (by8 rest1.val) _ _ _ (by omega) (by omega) c2 i14
    step with frodo.tail.pack_part_spec set message offset rest1 groups upto (by omega) i7 (by omega) h1
      (by rw [← hn]; omega) (by omega) pw as ⟨message1, d1, d2, d3⟩
    refine ⟨_, _, _, _, _, _, _, rfl, ⟨by omega, ?_, by omega, i4, i5, by omega, by omega, by omega, ?_, i10, ?_, c3, c4, d3⟩,
      by omega⟩
    · rw [← i2, ← take_take (by8 message1.val) (i := offset.val + packed_width (params (vParamSet set)) groups.val)
        (by omega) (by omega) (by omega), d2, take_take _ (by omega) (by omega) (by omega)]
    · refine i9.trans ?_
      unfold packed_width; split <;> omega
    · exact lemma_taken_same _ _ _ _ _ _ _ i11 ⟨i9, by omega⟩ d1 d2
  · have hge : upto.val ≤ groups.val := by scalar_tac
    have hlt : written.val < len := by omega
    step as ⟨j2, e4⟩
    step as ⟨filled, e5⟩ by ar
    step with frodo.tail.step_spec engine set b rest written a message read filled b0 dn hc (by omega) (i3 ▸ h7)
      (by omega) i10 i11 as ⟨next, b1, rest1, a1, c1, c1', c2, c3, c4, c5⟩
    obtain ⟨written1, read1⟩ := next
    dsimp only at c1 c1' c2 c3 c4 c5 ⊢
    refine (WP.spec_ok _).mpr ?_
    rw [i3] at c1' c3
    rw [← sub_add front _ (d := dn) (by omega) (by omega) (by omega) (by omega), ← hraw] at c3
    have hb := len_sub raw (i := written.val) (j := written1.val) (by omega) (by omega) (by omega)
    have hj : (written1.val : Int) = written.val + Seq.len (Seq.subrange raw written.val written1.val) := by omega
    have ag := lemma_agree_next (by8 rest.val) (by8 rest1.val) raw _ written.val
      (Seq.subrange raw written.val written1.val) (by omega) (by omega) (by omega) i12 (by rw [← hj]) (by rw [← hj]; exact c3)
    rw [← hj] at ag
    have hl : Seq.len (by8 rest1.val) = len := by rw [c3, len_splice _ _ (by omega) (by omega) hj, i3]
    have ht : Seq.take (by8 rest1.val) (16 * groups.val) = Seq.take (by8 rest.val) (16 * groups.val) := by
      rw [c3]; exact take_splice _ _ _ (by omega) (by omega) (by omega)
    exact ⟨_, _, _, _, _, _, _, rfl, ⟨i1, i2, hl, by omega, c1', i6, i7, by omega, by omega, c4, c5, ag,
      lemma_sums_same _ _ _ _ _ (by omega) (by omega) ht i13,
      lemma_packed_words _ _ _ _ _ _ (by omega) (by omega) ht i14⟩, by omega⟩

@[step] theorem frodo.tail.finish_spec (engine : fastfrodo.frodo.hash.Engine) (set : fastfrodo.frodo.params.ParamSet) (message : Aeneas.Std.Slice Std.U8) (offset : Std.Usize) (product : Aeneas.Std.Slice Std.U8) (cdf : Aeneas.Std.Array Std.U8 24#usize) (b : Aeneas.Std.Array Std.U64 25#usize) (rest : Aeneas.Std.Slice Std.U8) (done_ : Std.Usize) (a : Aeneas.Std.Array Std.U64 25#usize)
    (hc1 : Engine.chosen engine)
    (h1 : offset.val ≤ 16)
    (h2 : (Seq.len (by8 message.val) : Int) = (offset.val : Int) + (packed_len (params (vParamSet set)) : Int))
    (h3 : Seq.len (by8 product.val) = 16 * (params (vParamSet set)).n)
    (h4 : is_table (vParamSet set) (by8 cdf.val))
    (h5 : 16 * (params (vParamSet set)).n ≤ Seq.len (by8 rest.val) ∧ Seq.len (by8 rest.val) ≤ 65536)
    (h6 : done_.val ≤ Seq.len (by8 rest.val))
    (h7 : mod ((Seq.len (by8 rest.val) : Int) - (done_.val : Int)) (rate (vParamSet set) : Int) = 0)
    (h8 : (by64 a.val) = zero_lanes) :
    fastfrodo.frodo.tail.finish engine set message offset product cdf b rest done_ a ⦃ r message' b' rest' a' =>
      Seq.len (by8 message'.val) = Seq.len (by8 message.val) ∧
      Seq.len (by8 rest'.val) = Seq.len (by8 rest.val) ∧
      Seq.take (by8 message'.val) (offset.val : Int) = Seq.take (by8 message.val) (offset.val : Int) ∧
      (
      let raw : Seq u8 := Seq.add (Seq.take (by8 rest.val) (done_.val : Int)) (squeezed (by64 b.val) (rate (vParamSet set)) (asNat ((Seq.len (by8 rest.val) : Int) - (done_.val : Int))))
      let wide : Int := 16 * ((params (vParamSet set)).n : Int)
      sums_below (samples_of (by8 cdf.val) (Seq.take raw wide)) (by8 product.val) (Seq.take (by8 rest'.val) wide) (8 * ((params (vParamSet set)).n : Int)) ∧ packed_upto (params (vParamSet set)) (Seq.take (by8 rest'.val) wide) (by8 message'.val) (offset.val : Int) ((params (vParamSet set)).n : Int) ∧ Seq.skip (by8 rest'.val) wide = Seq.skip raw wide) ∧
      r.val ≤ Seq.len (by8 message'.val) ∧
      mod (r.val : Int) (rate (vParamSet set) : Int) = 0 ∧
      (by64 a'.val) = absorb_blocks zero_lanes (Seq.take (by8 message'.val) (r.val : Int)) (rate (vParamSet set)) ⦄ := by
  unfold fastfrodo.frodo.tail.finish fastfrodo.frodo.tail.finish_loop
  obtain ⟨p1, p2, p3, p4, p5, -⟩ := set_facts (vParamSet set)
  step as ⟨n, hn⟩
  have hf := len_take (by8 rest.val) (i := done_.val) (by omega) (by omega)
  generalize hraw : Seq.add (Seq.take (by8 rest.val) (done_.val : Int)) (squeezed (by64 b.val) (rate (vParamSet set))
    (asNat ((Seq.len (by8 rest.val) : Int) - (done_.val : Int)))) = raw
  have ht0 := asNat_cast ((Seq.len (by8 rest.val) : Int) - done_.val) (by omega)
  have hlr : Seq.len raw = Seq.len (by8 rest.val) := by rw [← hraw, Seq.len_add, lemma_squeezed_len]; omega
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, _, w, g, _) => Seq.len (by8 rest.val) - w.val + (n.val - g.val))
    (inv := fun (m, b', r, a', w, g, rd) => TailInv (vParamSet set) offset.val done_.val (Seq.len (by8 rest.val))
      (by8 message.val) (by8 product.val) (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int))))
      raw (by64 b.val) (by8 m.val) (by64 b'.val) (by8 r.val) (by64 a'.val) w.val g.val rd.val)
  · rintro ⟨m, b', r, a', w, g, rd⟩ inv
    have turn := frodo.tail.finish_turn engine set offset product cdf n m b' r a' w g rd done_.val _ _
      (Seq.take (by8 rest.val) done_.val) _ hc1 hn h1 (by rw [hn]; omega) (by omega) h4 (by omega) (by omega) h7 raw
      hraw.symm inv
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14⟩ := inv
    unfold fastfrodo.frodo.tail.finish_loop.body
    dsimp only
    split
    · refine WP.spec_mono (turn (.inl (by ar))) ?_
      rintro _ ⟨_, _, _, _, _, _, _, rfl, x⟩; exact x
    split
    · refine WP.spec_mono (turn (.inr (by scalar_tac))) ?_
      rintro _ ⟨_, _, _, _, _, _, _, rfl, x⟩; exact x
    have hw : w.val = Seq.len (by8 rest.val) := by ar
    have hg : g.val = (params (vParamSet set)).n := by scalar_tac
    rw [hg] at i8 i12 i13 i14
    have tk := lemma_taken _ _ _ _ _ i11
    have hl := len_take (by8 r.val) (i := 16 * (params (vParamSet set)).n) (by omega) (by omega)
    have ht := take_take (by8 r.val) (i := 16 * (params (vParamSet set)).n) (j := 16 * (params (vParamSet set)).n)
      (by omega) (by omega) (by omega)
    simp only [WP.spec_ok]
    refine ⟨i1, i3, i2, lemma_sums_same _ _ _ _ _ (by omega) (by omega) ht i13,
      lemma_packed_words _ _ _ _ _ _ (by omega) (by omega) ht i14, ?_, by omega, tk.2.1, tk.2.2⟩
    rw [skip_eq_sub, skip_eq_sub, i3, hlr, ← hw]
    exact lemma_agree_part _ _ _ _ _ (by omega) (by omega) (by omega) i12
  · have st := lemma_tail_start (params (vParamSet set))
      (samples_of (by8 cdf.val) (Seq.take raw (16 * ((params (vParamSet set)).n : Int)))) (by8 product.val) (by8 rest.val)
      (by8 message.val) offset.val
    refine ⟨rfl, rfl, rfl, le_rfl, h6, by simp, rfl, by simp, by simp [packed_width], ?_,
      h8 ▸ lemma_taken_start _ _ _ p3, hraw ▸ lemma_agree_front _ _ _ (by omega), st.1, st.2⟩
    rw [Int.sub_self]; exact lemma_given_start _ _ p3

end FrodoAsm.Verus.Kem
