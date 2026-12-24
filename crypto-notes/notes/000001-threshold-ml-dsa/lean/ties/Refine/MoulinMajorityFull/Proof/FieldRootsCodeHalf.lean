import Refine.MoulinMajorityFull.Proof.FieldFp
namespace Refine.MoulinMajorityFull.Roots
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

def lane (w : Array U64 8#usize) (i : ℕ) : U64 := w.val.getD i 0#u64

theorem roots_lane_eq (w : Array U64 8#usize) (l : ℕ) (h : l < w.val.length) : w.val[l]'h = lane w l := by
  simp [lane, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

theorem roots_lane_set (w : Array U64 8#usize) (l : Usize) (f : U64) (i : ℕ) (hl : l.val < 8) :
    lane (w.set l f) i = if i = l.val then f else lane w i := by
  have : l.val < w.val.length := by simp [w.property]; exact hl
  simp only [lane, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = l.val
  · subst h; simp [hl]
  · simp [h, Ne.symm h]

def turned (odd : Bool) (x w0 : Array U64 8#usize) (i : ℕ) : Moulin.Fp :=
  fpOf (lane w0 i) ^ 2 * (if odd then fpOf (lane x i) else 1)

theorem roots_half_inner_spec (xs w0 : Array U64 8#usize) (odd : Bool) (w : Array U64 8#usize) (l : Usize)
    (hxs : ∀ i < 8, FpOk (lane xs i)) (hl : l.val ≤ 8)
    (hw : ∀ i < 8, FpOk (lane w i) ∧ fpOf (lane w i) = if i < l.val then turned odd xs w0 i else fpOf (lane w0 i)) :
    field.half_powers_loop0_loop0 xs w odd l ⦃ r => ∀ i < 8, FpOk (lane r i) ∧ fpOf (lane r i) = turned odd xs w0 i ⦄ := by
  unfold field.half_powers_loop0_loop0
  apply loop.spec_decr_nat (measure := fun p : Array U64 8#usize × Usize => 8 - p.2.val)
    (inv := fun p : Array U64 8#usize × Usize => p.2.val ≤ 8 ∧ ∀ i < 8, FpOk (lane p.1 i) ∧
      fpOf (lane p.1 i) = if i < p.2.val then turned odd xs w0 i else fpOf (lane w0 i))
  · rintro ⟨w, l⟩ ⟨hl, hw⟩
    simp only at hl hw ⊢
    unfold field.half_powers_loop0_loop0.body
    split
    · have hl8 : l.val < 8 := by scalar_tac
      split
      · step*
        all_goals try (subst_vars; rw [roots_lane_eq]; first | exact (hw _ hl8).1 | exact hxs _ hl8)
        subst_vars
        refine ⟨by omega, fun i hi => ?_, by omega⟩
        rw [roots_lane_set _ _ _ _ hl8, l1_post]
        split_ifs with h1 h2 h2
        · subst h1; refine ⟨f_post, ?_⟩
          rw [f_post1, x_post1]; simp only [roots_lane_eq]; rw [(hw _ hl8).2, if_neg (lt_irrefl _)]
          simp only [turned, if_true]; ring
        · omega
        · exact ⟨(hw i hi).1, by rw [(hw i hi).2, if_pos (by omega)]⟩
        · exact ⟨(hw i hi).1, by rw [(hw i hi).2, if_neg (by omega)]⟩
      · step*
        all_goals try (subst_vars; rw [roots_lane_eq]; exact (hw _ hl8).1)
        subst_vars
        refine ⟨by omega, fun i hi => ?_, by omega⟩
        rw [roots_lane_set _ _ _ _ hl8, l1_post]
        split_ifs with h1 h2 h2
        · subst h1; refine ⟨f_post, ?_⟩
          rw [f_post1]; simp only [roots_lane_eq]; rw [(hw _ hl8).2, if_neg (lt_irrefl _)]
          simp [turned, ‹¬odd = true›]; ring
        · omega
        · exact ⟨(hw i hi).1, by rw [(hw i hi).2, if_pos (by omega)]⟩
        · exact ⟨(hw i hi).1, by rw [(hw i hi).2, if_neg (by omega)]⟩
    · step*
  · exact ⟨hl, hw⟩

theorem roots_half_outer_spec (xs w : Array U64 8#usize) (bit : U32) (hxs : ∀ i < 8, FpOk (lane xs i))
    (hb : bit.val ≤ 25) (hw : ∀ i < 8, FpOk (lane w i) ∧ fpOf (lane w i) = fpOf (lane xs i) ^ (62853127 >>> bit.val)) :
    field.half_powers_loop0 xs w bit ⦃ r => ∀ i < 8, FpOk (lane r i) ∧ fpOf (lane r i) = fpOf (lane xs i) ^ 62853127 ⦄ := by
  unfold field.half_powers_loop0
  apply loop.spec_decr_nat (measure := fun p : Array U64 8#usize × U32 => p.2.val)
    (inv := fun p : Array U64 8#usize × U32 => p.2.val ≤ 25 ∧ ∀ i < 8, FpOk (lane p.1 i) ∧
      fpOf (lane p.1 i) = fpOf (lane xs i) ^ (62853127 >>> p.2.val))
  · rintro ⟨w, bit⟩ ⟨hb, hw⟩
    simp only at hb hw ⊢
    unfold field.half_powers_loop0.body field.HALF field.ODD
    split
    · step*
      step with roots_half_inner_spec xs w (decide (i2 = 1#u64)) w 0#usize hxs (by simp)
        (fun k hk => ⟨(hw k hk).1, by simp⟩) as ⟨w1, hw1⟩
      have hb1 : bit.val = bit1.val + 1 := by omega
      have hi1 : i1.val = 62853127 >>> bit1.val := by rw [i1_post, i_post, x_post]
      have hi2 : i2.val = 62853127 >>> bit1.val &&& 1 := by rw [i2_post, UScalar.val_and, hi1]; rfl
      have hs := shift_step 62853127 bit1.val
      rw [← hb1] at hs
      refine ⟨by omega, fun k hk => ⟨(hw1 k hk).1, ?_⟩, by omega⟩
      rw [(hw1 k hk).2, turned, (hw k hk).2, ← pow_mul]
      by_cases hd : i2 = 1#u64
      · have h1 : i2.val = 1 := by rw [hd]; rfl
        simp only [hd, decide_true, if_true]
        rw [hs, ← hi2, h1, pow_succ]; ring_nf
      · have h0 : i2.val = 0 := by
          have : i2.val ≤ 1 := by rw [hi2]; exact Nat.and_le_right
          have : i2.val ≠ 1 := fun h => hd (UScalar.eq_of_val_eq (by rw [h]; rfl))
          omega
        simp only [hd, decide_false, Bool.false_eq_true, if_false, mul_one]
        rw [hs, ← hi2, h0]; ring_nf
    · step*
  · exact ⟨hb, hw⟩

@[step] theorem roots_half_powers_spec (xs : Array U64 8#usize) (hxs : ∀ i < 8, FpOk (lane xs i)) :
    field.half_powers xs ⦃ r => ∀ i < 8, FpOk (lane r i) ∧ fpOf (lane r i) = fpOf (lane xs i) ^ 62853127 ⦄ := by
  unfold field.half_powers field.HALF_TOP
  refine roots_half_outer_spec xs xs 25#u32 hxs (by simp) (fun i hi => ⟨hxs i hi, ?_⟩)
  rw [show (62853127 >>> (25#u32).val) = 1 by decide, pow_one]
end Refine.MoulinMajorityFull.Roots
