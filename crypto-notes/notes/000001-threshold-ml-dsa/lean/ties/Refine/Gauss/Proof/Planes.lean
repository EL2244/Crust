import Refine.Gauss.Proof.Turn
/-! # Transposition: from blocks to planes, and from columns to coefficients -/
set_option linter.unusedSimpArgs false
namespace Refine.Gauss
open Aeneas Aeneas.Std Result Aeneas.Std.WP gauss Finset Rust Rime.Lemmas.Sampler

theorem transpose_spec (a : Array U64 64#usize) : sampler.transpose a
    ⦃ r => ∀ i < 64, ∀ j < 64, (r.val[i]!).val.testBit j = (a.val[j]!).val.testBit i ⦄ := transpose_cells a

/-! ## From blocks to planes -/
theorem from_le_bit (a : Array U8 8#usize) (c : ℕ) (hc : c < 64) :
    (core.num.U64.from_le_bytes a).val.testBit c = (a.val[c / 8]!).val.testBit (c % 8) := by
  have hl : (a.val.map U8.bv).length = 8 := by simp
  have h := BitVec.fromLEBytes_getElem (a.val.map U8.bv) c (by omega)
  rw [List.getElem_map] at h
  rw [getElem!_pos a.val (c / 8) (by simp; omega)]
  exact h
theorem word_spec (b : Array U8 136#usize) (p : Usize) (h : p.val + 7 < 136) :
    sampler.word b p ⦃ r => ∀ c < 64, r.val.testBit c = (b.val[p.val + c / 8]!).val.testBit (c % 8) ⦄ := by
  unfold sampler.word
  step with at_spec as ⟨x0, e0⟩
  step as ⟨i1, h1⟩
  step with at_spec as ⟨x1, e1⟩
  step as ⟨i2, h2⟩
  step with at_spec as ⟨x2, e2⟩
  step as ⟨i3, h3⟩
  step with at_spec as ⟨x3, e3⟩
  step as ⟨i4, h4⟩
  step with at_spec as ⟨x4, e4⟩
  step as ⟨i5, h5⟩
  step with at_spec as ⟨x5, e5⟩
  step as ⟨i6, h6⟩
  step with at_spec as ⟨x6, e6⟩
  step as ⟨i7, h7⟩
  step with at_spec as ⟨x7, e7⟩
  intro c hc
  rw [from_le_bit _ c hc, Array.make_val]
  have : c / 8 < 8 := by omega
  generalize c / 8 = d at this
  rw [h1] at e1; rw [h2] at e2; rw [h3] at e3; rw [h4] at e4; rw [h5] at e5; rw [h6] at e6; rw [h7] at e7
  subst e0 e1 e2 e3 e4 e5 e6 e7
  interval_cases d <;> rfl
theorem bit_blocks (per : ℕ) (s : List Block) (i k c : ℕ) (hi : i < 64) (hk : k < 17 * per) (hc : c < 64) :
    bit per s i (64 * k + c) = ((s[per * i + k / 17]!).val[8 * (k % 17) + c / 8]!).val.testBit (c % 8) := by
  unfold bit
  rw [decide_eq_true ⟨hi, by omega⟩, Bool.true_and, show (64 * k + c) / 1088 = k / 17 by omega,
    show (64 * k + c) / 8 % 136 = 8 * (k % 17) + c / 8 by omega, show (64 * k + c) % 8 = c % 8 by omega]
theorem words_spec (blocks : Slice Block) (per k : Usize) (a : Array U64 64#usize) (hp : per.val ≤ 7)
    (h : blocks.val.length = 64 * per.val) (hk : k.val < 17 * per.val) : sampler.words blocks per k a
      ⦃ r => ∀ i < 64, ∀ c < 64, (r.val[i]!).val.testBit c = bit per.val blocks.val i (64 * k.val + c) ⦄ := by
  unfold sampler.words
  step as ⟨block, hb⟩
  step as ⟨i0, h0⟩
  step as ⟨p, hp⟩
  unfold sampler.words_loop
  refine range_loop _ 64 (fun n r => ∀ i < n, ∀ c < 64,
    (r.val[i]!).val.testBit c = bit per.val blocks.val i (64 * k.val + c)) _ _ a rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e inv
    have hm : per.val * (i.val + 1) ≤ per.val * 64 := Nat.mul_le_mul_left _ hi
    rw [Nat.mul_succ] at hm
    simp only [sampler.words_loop.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨b, eb⟩
    refine spec_bind (word_spec b p (by omega)) fun w hw => ?_
    step with put_spec as ⟨a2, ha2⟩
    refine ⟨_, rfl, fun n hn c hc => ?_⟩
    rw [ha2]
    split_ifs with e1
    · subst e1
      rw [hw c hc, bit_blocks _ _ _ _ _ hi hk hc, eb, ← getElem!_pos blocks.val i2.val, h2, h1, hb, hp, h0]
    · exact inv n (by omega) c hc
  · rintro it s e inv
    simp only [sampler.words_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, inv⟩
theorem put_planes (a : Array U64 64#usize) (k : Usize) (planes : Planes) (hk : k.val < 119) : sampler.put a k planes
    ⦃ r => ∀ p, r.val[p]! = if p / 64 = k.val then a.val[p % 64]! else planes.val[p]! ⦄ := by
  unfold sampler.put sampler.put_loop
  refine range_loop _ 64 (fun n r => ∀ p, r.val[p]! =
    if p / 64 = k.val ∧ p % 64 < n then a.val[p % 64]! else planes.val[p]!) _ _ planes rfl (by simp) (by simp) ?_ ?_
  · rintro j it it' s hj e inv
    simp only [sampler.put_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨x, hx⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with put_spec as ⟨a1, ha1⟩
    refine ⟨_, rfl, fun p => ?_⟩
    rw [ha1]
    by_cases e1 : p = i2.val
    · rw [if_pos e1, if_pos (by omega), hx, show p % 64 = j.val by omega]
    · rw [if_neg e1, inv p]; exact if_congr (by omega) rfl rfl
  · rintro it s e inv
    simp only [sampler.put_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun p => (inv p).trans (if_congr (by omega) rfl rfl)⟩
theorem lay_spec (blocks : Slice Block) (per : Usize) (planes : Planes) (hp : per.val ≤ 7)
    (h : blocks.val.length = 64 * per.val) (h0 : ∀ p : ℕ, (planes.val[p]!).val = 0) :
    sampler.lay blocks per planes ⦃ r => plane r = bit per.val blocks.val ⦄ := by
  unfold sampler.lay
  step as ⟨n, hn⟩
  refine spec_bind (Pₘ := fun r => (∀ p < 64 * (17 * per.val), ∀ i < 64, plane r.1 i p = bit per.val blocks.val i p) ∧
    ∀ p, 64 * (17 * per.val) ≤ p → (r.1.val[p]!).val = 0) ?_ ?_
  · unfold sampler.lay_loop
    refine range_loop _ (17 * per.val) (fun k r => (∀ p < 64 * k, ∀ i < 64, plane r.1 i p = bit per.val blocks.val i p) ∧
      ∀ p, 64 * k ≤ p → (r.1.val[p]!).val = 0) _ _ (planes, _) hn (by simp) ⟨by simp, fun p _ => h0 p⟩ ?_ ?_
    · rintro k it it' ⟨s, a⟩ hk e inv
      simp only [sampler.lay_loop.body, e, bind_tc_ok]
      refine spec_bind (words_spec blocks per k a hp h hk) fun a1 h1 => spec_bind (transpose_spec a1) fun a2 h2 => ?_
      refine spec_bind (put_planes a2 k s (by omega)) fun s1 h3 => ?_
      rw [spec_ok]
      refine ⟨_, rfl, fun p hp i hi => ?_, fun p hp => by
        dsimp only; rw [h3, if_neg (by omega)]; exact inv.2 p (by omega)⟩
      have := inv.1 p
      unfold plane at this ⊢
      dsimp only at this ⊢
      rw [h3]
      split_ifs with e1
      · rw [h2 _ (by omega) i hi, h1 i hi _ (by omega), show 64 * k.val + p % 64 = p by omega]
      · exact this (by omega) i hi
    · rintro it ⟨s, a⟩ e inv
      simp only [sampler.lay_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, inv⟩
  · rintro ⟨s, a⟩ hs
    refine spec_bind (wipe_words a) fun _ _ => ?_
    rw [spec_ok]
    funext i p
    by_cases e : i < 64 ∧ p < 1088 * per.val
    · exact hs.1 p (by omega) i e.1
    · unfold plane bit
      rw [decide_eq_false e, Bool.false_and]
      by_cases hi : i < 64
      · rw [hs.2 p (by omega)]; exact Nat.zero_testBit _
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (s.val[p]!).bv.isLt (Nat.pow_le_pow_right (by decide) (by simpa using hi)))

/-! ## From columns to coefficients -/
theorem column_spec (y : Number) (l : Usize) (a : Array U64 64#usize) (hl : l.val < 4) : sampler.column y l a
    ⦃ r => ∀ b < 64, r.val[b]! = if b < 24 then (y.val[b]!).val[l.val]! else 0#u64 ⦄ := by
  unfold sampler.column
  refine spec_bind (Pₘ := fun r => ∀ b < 24, r.val[b]! = (y.val[b]!).val[l.val]!) ?_ fun a1 h1 => ?_
  · unfold sampler.column_loop0
    refine range_loop _ 24 (fun n r => ∀ b < n, r.val[b]! = (y.val[b]!).val[l.val]!) _ _ a rfl (by simp) (by simp) ?_ ?_
    · rintro b it it' s hb e inv
      simp only [sampler.column_loop0.body, e, bind_tc_ok]
      step with at_spec as ⟨x, hx⟩
      step with at_spec as ⟨w, hw⟩
      step with put_spec as ⟨a2, ha2⟩
      refine ⟨_, rfl, fun n hn => ?_⟩
      rw [ha2]
      split_ifs with e1
      · rw [hw, hx, e1]
      · exact inv n (by omega)
    · rintro it s e inv
      simp only [sampler.column_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, inv⟩
  · unfold sampler.column_loop1
    refine range_loop _ 64 (fun n r => 24 ≤ n ∧ ∀ b < n, r.val[b]! = if b < 24 then (y.val[b]!).val[l.val]! else 0#u64)
      _ _ a1 rfl (by simp) ⟨le_rfl, fun b hb => (h1 b hb).trans (if_pos hb).symm⟩ ?_ ?_
    · rintro b it it' s hb e ⟨lo, inv⟩
      simp only [sampler.column_loop1.body, e, bind_tc_ok]
      step with put_spec as ⟨a2, ha2⟩
      refine ⟨_, rfl, by omega, fun n hn => ?_⟩
      rw [ha2]
      by_cases e1 : n = b.val
      · rw [if_pos e1, if_neg (by omega)]
      · rw [if_neg e1]; exact inv n (by omega)
    · rintro it s e inv
      simp only [sampler.column_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, inv.2⟩
theorem store_spec (a : Array U64 64#usize) (l : Usize) (out : Poly) (hl : l.val < 4)
    (ha : ∀ i < 64, (a.val[i]!).val < 2 ^ 24) : sampler.store a l out ⦃ r => ∀ p,
      (r.val[p]!).val = if p / 64 = l.val then ((a.val[p % 64]!).val : ℤ) - 2 ^ 23 else (out.val[p]!).val ⦄ := by
  unfold sampler.store sampler.store_loop
  refine range_loop _ 64 (fun n r => ∀ p, (r.val[p]!).val = if p / 64 = l.val ∧ p % 64 < n then
    ((a.val[p % 64]!).val : ℤ) - 2 ^ 23 else (out.val[p]!).val) _ _ out rfl (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi e inv
    simp only [sampler.store_loop.body, e, bind_tc_ok]
    step with at_spec as ⟨x, hx⟩
    have hs := ha _ hi
    rw [← hx] at hs
    refine spec_bind (UScalar.hcast_inBounds_spec .I32 x (by scalar_tac)) fun i2 h2 => ?_
    step as ⟨i3, h3, _⟩
    have h3 : i3.val = 2 ^ 23 := by rw [h3]; simp [I32.size, I32.numBits]; decide
    simp only [Std.lift, bind_tc_ok]
    have h4 : (core.num.I32.wrapping_sub i2 i3).val = i2.val - i3.val := by
      rw [core.num.I32.wrapping_sub_val_eq, Int.bmod_eq_of_le] <;> simp [I32.size, I32.numBits] <;> omega
    generalize core.num.I32.wrapping_sub i2 i3 = i4 at h4 ⊢
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step with put_spec as ⟨a1, ha1⟩
    refine ⟨_, rfl, fun p => ?_⟩
    rw [ha1]
    by_cases e1 : p = i6.val
    · rw [if_pos e1, if_pos (by omega), h4, h2, h3, hx, show p % 64 = i.val by omega]
    · rw [if_neg e1, inv p]; exact if_congr (by omega) rfl rfl
  · rintro it s e inv
    simp only [sampler.store_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun p => (inv p).trans (if_congr (by omega) rfl rfl)⟩
theorem write_spec (y : Number) (out : Poly) :
    sampler.write y out ⦃ r => ∀ z : Col, (r.val[64 * z.1.val + z.2.val]!).val = (col y z : ℤ) - 2 ^ 23 ⦄ := by
  unfold sampler.write
  refine spec_bind (Pₘ := fun r => ∀ z : Col, z.1.val < 4 →
    (r.1.val[64 * z.1.val + z.2.val]!).val = (col y z : ℤ) - 2 ^ 23) ?_ ?_
  · unfold sampler.write_loop
    refine range_loop _ 4 (fun n r => ∀ z : Col, z.1.val < n →
      (r.1.val[64 * z.1.val + z.2.val]!).val = (col y z : ℤ) - 2 ^ 23) _ _ (out, _) rfl (Nat.zero_le _)
      (fun z h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · rintro l it it' ⟨o, a⟩ hl e inv
      simp only [sampler.write_loop.body, e, bind_tc_ok]
      refine spec_bind (column_spec y l a hl) fun a1 h1 => spec_bind (transpose_spec a1) fun a2 h2 => ?_
      have key : ∀ i : Fin 64, (a2.val[i.val]!).val = col y (⟨l.val, hl⟩, i) := fun i => by
        refine Nat.eq_of_testBit_eq fun b => ?_
        unfold col
        rw [testBit_num]
        by_cases hb : b < 64
        · rw [h2 _ i.isLt b hb, h1 b hb]
          by_cases h24 : b < 24
          · rw [if_pos h24, decide_eq_true (show b < (24#usize).val from h24)]; rfl
          · rw [if_neg h24, decide_eq_false (show ¬ b < (24#usize).val from h24)]; exact Nat.zero_testBit _
        · rw [decide_eq_false (show ¬ b < (24#usize).val from fun h => hb (lt_trans h (by decide)))]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (a2.val[i.val]!).bv.isLt (Nat.pow_le_pow_right (by decide) (by simpa using hb)))
      refine spec_bind (store_spec a2 l o hl fun i hi => (key ⟨i, hi⟩).symm ▸ num_lt _ _) fun o1 h3 => ?_
      rw [spec_ok]
      refine ⟨_, rfl, ?_⟩
      rintro ⟨⟨m, hm⟩, i⟩ hn
      have hi := i.isLt
      dsimp only at hn ⊢
      rw [h3]
      split_ifs with e1
      · obtain rfl : m = l.val := by omega
        rw [show (64 * l.val + i.val) % 64 = i.val by omega, key]
      · exact inv (⟨m, hm⟩, i) (by dsimp only; omega)
    · rintro it ⟨o, a⟩ e inv
      simp only [sampler.write_loop.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, inv⟩
  · rintro ⟨o, a⟩ ho
    refine spec_bind (wipe_words a) fun _ _ => ?_
    rw [spec_ok]
    exact fun z => ho z z.1.isLt
end Refine.Gauss
