import Refine.Aggregate.Proof.Check.Abs
import Refine.Aggregate.Proof.Check.MathEntry
import Refine.Aggregate.Proof.Messages.Loop
import Rust.AggregateVerify.Funs.Bytes
open Refine.Aggregate.Messages aggregate_verify.bytes

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

theorem bits_u64s_getD (l : List U64) (i : ℕ) (h : i < l.length) : (u64s l).getD i 0 = l[i].val := by
  simp [u64s, List.getD_eq_getElem?_getD, h]

@[step] theorem ones_spec (words : Slice U64) (h : words.length ≤ 2 ^ 20) :
    ones words ⦃ r => r.val = popTo 64 (u64s words.val) words.length ⦄ := by
  unfold ones ones_loop
  refine range_loop _ _ (fun k (s : Usize) => k ≤ words.length ∧ s.val = popTo 64 (u64s words.val) k) _ ?_ ?_ _ _
    ⟨by simp, by simp [popTo]⟩
  · rintro i it it' s hi ⟨_, hs⟩ e
    simp only [ones_loop.body, e, bind_tc_ok]
    have hi' : i.val < words.val.length := by simpa using hi
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have hc' : c.val = pop 64 x.val := hc
    have h64 : c.val ≤ 64 := hc' ▸ pop_le 64 x.val
    have hle := popTo_le 64 (u64s words.val) i.val
    step as ⟨c1, hc1⟩
    step as ⟨s1, hs1⟩
    refine .inl ⟨_, rfl, by scalar_tac, ?_⟩
    rw [hs1, hs, popTo_succ, bits_u64s_getD _ _ hi', ← hx, ← hc']
    simp [hc1]
  · rintro it it' s k hk ⟨h1, hs⟩ e
    simp only [ones_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, ?_⟩
    have : k = words.length := by simp at hk; scalar_tac
    rw [hs, this]

theorem bits_u8s_getD (l : List U8) (i : ℕ) (h : i < l.length) : (u8s l).getD i 0 = l[i].val := by
  simp [u8s, List.getD_eq_getElem?_getD, h]

theorem bits_u64s_set (l : List U64) (j : ℕ) (v : U64) : u64s (l.set j v) = (u64s l).set j v.val := by
  simp [u64s, List.map_set]

theorem bits_sat_sub_val (x y : Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have hx : x.val < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
  have : max 0 (x.bv.toNat - y.bv.toNat) = x.bv.toNat - y.bv.toNat := by omega
  rw [this]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hx)

theorem bits_u8_not_val (k : U8) : (~~~k).val = 255 - k.val := by
  have h1 : (~~~k).val = (~~~k.bv).toNat := rfl
  have h2 : k.val = k.bv.toNat := rfl
  rw [h1, h2, BitVec.toNat_not]

theorem bits_byte_shift_mod (x : U8) {k : ℕ} (hk : k ≤ 56) : (x.val <<< k) % U64.size = x.val <<< k := by
  apply Nat.mod_eq_of_lt
  have hx : x.val < 2 ^ 8 := by scalar_tac
  rw [Nat.shiftLeft_eq]
  calc x.val * 2 ^ k < 2 ^ 8 * 2 ^ k := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ ≤ 2 ^ 8 * 2 ^ 56 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
    _ = U64.size := by simp [U64.size, U64.numBits]

def SpreadAt (map : Slice U8) (n words : Usize) (k : ℕ) (v : alloc.vec.Vec U64) : Prop :=
  k ≤ map.length ∧ v.length = words.val ∧ u64s v.val = mapWords (u8s map.val) words.val k ∧ Kept (u8s map.val) n.val k

theorem spread_spec (map : Slice U8) (n words : Usize) (hm : map.length ≤ 2 ^ 20) :
    spread map n words ⦃ r => match r with
      | .Ok v => v.length = words.val ∧ u64s v.val = mapWords (u8s map.val) words.val map.length ∧
          Kept (u8s map.val) n.val map.length
      | .Err e => ¬ Kept (u8s map.val) n.val map.length ∧ e = .Bitmap ⦄ := by
  unfold spread spread_loop
  step as ⟨out, hout, hlen⟩
  refine range_loop _ _ (SpreadAt map n words) _ ?_ ?_ _ _
    ⟨by simp, hlen, by simp [hout, u64s, mapWords_zero], fun i hi => by simp at hi⟩
  · rintro i it it' v hi ⟨_, hl, hv, hk⟩ e
    simp only [spread_loop.body, e, bind_tc_ok]
    have hi' : i.val < map.val.length := by simpa using hi
    step as ⟨x, hx⟩
    step as ⟨lo, hlo⟩
    step as ⟨i1, hi1⟩
    refine WP.spec_bind (Pₘ := fun kp : U8 => kp.val = keep n.val (8 * i.val)) ?_ fun kp hkp => ?_
    · split
      · refine (WP.spec_ok _).2 ?_
        simp only [keep]
        rw [if_pos (by scalar_tac)]
        rfl
      · simp only [lift, bind_tc_ok]
        have hs := bits_sat_sub_val n lo
        have hlt : n.val - lo.val < 8 := by scalar_tac
        step as ⟨t, ht⟩
        have ht' : t.val = 2 ^ (n.val - lo.val) := by
          rw [ht, hs, Nat.one_shiftLeft]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hlt) (by simp [U16.size, U16.numBits]))
        have hc : (UScalar.cast .U8 t).val = 2 ^ (n.val - lo.val) := by
          rw [UScalar.cast_val_eq, ht']
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) hlt) (by simp [UScalarTy.numBits]))
        step as ⟨kp, hkp⟩
        · rw [hc]; exact Nat.one_le_two_pow
        rw [hkp, hc, keep, if_neg (by scalar_tac), hlo]
    · have hnot : (x &&& ~~~kp).val = (u8s map.val).getD i.val 0 &&& (255 - keep n.val (8 * i.val)) := by
        rw [UScalar.val_and, bits_u8_not_val, hkp, bits_u8s_getD _ _ hi', hx]
      simp only [lift, bind_tc_ok]
      split
      · rename_i hne
        refine (WP.spec_ok _).2 (.inr ⟨_, rfl, fun hall => ?_, rfl⟩)
        have h0 := hall i.val hi'
        rw [← hnot] at h0
        simp only [bne_iff_ne, ne_eq] at hne
        exact hne (by scalar_tac)
      · rename_i heq
        have hz : (x &&& ~~~kp).val = 0 := by simp only [bne_iff_ne, ne_eq, not_not] at heq; rw [heq]; rfl
        have hk1 : Kept (u8s map.val) n.val (i.val + 1) := (kept_succ _ _ _).2 ⟨hk, by rw [← hnot, hz]⟩
        step as ⟨i4, hi4⟩
        split
        · rename_i hw
          step as ⟨i5, hi5⟩
          step as ⟨i6, hi6⟩
          step as ⟨i7, hi7⟩
          step as ⟨i8, hi8⟩
          step as ⟨i9, back, hi9, hback⟩
          refine .inl ⟨_, rfl, by scalar_tac, ?_, ?_, hk1⟩
          · rw [hback, alloc.vec.Vec.set_length]; exact hl
          · have hj : i8.val < v.val.length := by have := hl; scalar_tac
            have e7 : i7.val = (u8s map.val).getD i.val 0 <<< (8 * (i.val % 8)) := by
              rw [hi7, core.convert.num.FromU64U8.from_val_eq, hi6, hi5, bits_byte_shift_mod x (by omega), bits_u8s_getD _ _ hi', hx]
            have e9 : i9.val = (u64s v.val).getD (i.val / 8) 0 := by
              rw [← hi8, bits_u64s_getD _ _ hj, hi9]
            rw [hback, alloc.vec.Vec.set_val_eq, bits_u64s_set, mapWords_succ, ← hv, orByte, orAt, hi8, UScalar.val_or, e7, e9]
        · rename_i hw
          refine (WP.spec_ok _).2 (.inl ⟨_, rfl, by scalar_tac, hl, ?_, hk1⟩)
          rw [mapWords_succ, hv, orByte, orAt_of_le]
          simp only [length_mapWords]
          scalar_tac
  · rintro it it' v k hk ⟨h0, hl, hv, hkp⟩ e
    simp only [spread_loop.body, e, bind_tc_ok]
    have : k = map.length := by simp at hk; scalar_tac
    subst this
    exact (WP.spec_ok _).2 ⟨_, rfl, hl, hv, hkp⟩

@[step] theorem bits_spec (map : Slice U8) (n words : Usize) (hm : map.length ≤ 2 ^ 20) (hw : words.val ≤ 2 ^ 20)
    (hn : n.val ≤ 64 * words.val) : bits map n words ⦃ r =>
      ExactK r ((∀ o ∈ bitSet 8 (u8s map.val), o < n.val) ∧ (bitSet 8 (u8s map.val)).Nonempty) (· = .Bitmap) fun x =>
        x.1.length = words.val ∧ bitSet 64 (u64s x.1.val) = bitSet 8 (u8s map.val) ∧
          x.2.val = #(bitSet 8 (u8s map.val)) ⦄ := by
  have hb : Below 8 (u8s map.val) := fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy
    scalar_tac
  unfold bits
  refine WP.spec_bind (spread_spec map n words hm) fun r hr => ?_
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    exact (WP.spec_ok _).2 ⟨fun h => hr.1 (by simpa [u8s] using (kept_iff _ _).2 h.1), hr.2⟩
  | Ok v =>
    obtain ⟨hl, hv, hk⟩ := hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    have hkept : Kept (u8s map.val) n.val (u8s map.val).length := by
      rw [show (u8s map.val).length = map.length by simp [u8s]]; exact hk
    have hd : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
    have hvl : v.val.length = words.val := hl
    step with ones_spec as ⟨s1, hs1⟩
    have hc : s1.val = #(bitSet 8 (u8s map.val)) := by
      rw [hs1]
      show popTo 64 (u64s (alloc.vec.Vec.deref v).val) (alloc.vec.Vec.deref v).val.length = _
      rw [hd, hv, hvl]
      rw [show map.length = (u8s map.val).length by simp [u8s]]
      exact count_mapWords hb hn hkept
    split
    · rename_i h0
      refine (WP.spec_ok _).2 ⟨?_, rfl⟩
      rintro ⟨_, ⟨o, ho⟩⟩
      have : #(bitSet 8 (u8s map.val)) = 0 := by rw [← hc, h0]; rfl
      exact (Finset.card_eq_zero.1 this ▸ ho : o ∈ (∅ : Finset ℕ)) |> (Finset.notMem_empty _)
    · rename_i h0
      simp only [WP.spec_ok, ExactK]
      refine ⟨⟨(kept_iff _ _).1 hkept, Finset.card_ne_zero.1 ?_⟩, hl, ?_, hc⟩
      · rw [← hc]; intro h; exact h0 (by scalar_tac)
      · rw [hv, show map.length = (u8s map.val).length by simp [u8s]]
        exact bitSet_mapWords hb hn hkept

end Refine.Aggregate.Check
