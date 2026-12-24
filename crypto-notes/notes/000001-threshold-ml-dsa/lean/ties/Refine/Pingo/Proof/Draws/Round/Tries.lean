import Refine.Pingo.Proof.Draws.Round.Table
import Refine.Pingo.Proof.Draws.Round.Keep
/-! # The sums, a value and four tries -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Rn
open Refine.Glaze.Normal (mass)
open Rust.Scalar Sq

theorem top_lt : mass 448 < 2 ^ 128 := by unfold mass glaze.tables.ROUND; decide +kernel
theorem succ_eq (j : ℕ) : mass (j + 1) = mass j + (nats glaze.tables.ROUND.val)[(((j + 1 : ℕ) : ℤ) - 224).natAbs]! :=
  Finset.sum_range_succ _ _
theorem first_eq : mass 0 = (nats glaze.tables.ROUND.val)[224]! := by simp [mass]
attribute [local irreducible] Refine.Glaze.Normal.mass tab
theorem round_get (y : Usize) (h : y.val < 225) : Array.index_usize glaze.tables.ROUND y ⦃ v => v.val = (nats glaze.tables.ROUND.val)[y.val]! ⦄ :=
  spec_mono (get_spec _ y h) fun v e => by
    have l : glaze.tables.ROUND.val.length = 225 := glaze.tables.ROUND.property
    rw [e, nats, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by simpa using by omega), List.getElem_map]
theorem new_spec : round.Rounder.new ⦃ IsRounder ⦄ := by
  unfold round.Rounder.new
  simp only [lift, bind_tc_ok]
  have l : glaze.tables.ROUND.to_slice.len.val = 225 := by simp
  have top := top_lt
  have one : round.Rounder.new_loop0 ⟨1#usize, glaze.tables.ROUND.to_slice.len⟩ 0#u128 ⦃ r => r.val = mass 223 ⦄ := by
    unfold round.Rounder.new_loop0
    refine index_loop _ (fun k (s : U128) => 1 ≤ k ∧ s.val + (if k < 225 then mass (224 - k) else 0) = mass 223) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' s hi e ⟨h0, h⟩
      rw [l] at hi
      simp only [round.Rounder.new_loop0.body, e, bind_tc_ok]
      step with round_get i hi as ⟨v, hv⟩
      have k : mass (224 - i.val) = (if i.val + 1 < 225 then mass (224 - (i.val + 1)) else 0) + v.val := by
        split
        · rw [show 224 - i.val = 224 - (i.val + 1) + 1 by omega, succ_eq, hv]; congr 2; omega
        · rw [show 224 - i.val = 0 by omega, hv, show i.val = 224 by omega, first_eq, Nat.zero_add]
      have := mono (show 223 ≤ 448 by omega)
      rw [if_pos hi] at h
      step as ⟨s1, e1⟩
      exact ⟨_, rfl, by omega, by omega⟩
    · rintro it it' s e ⟨_, h⟩
      simp only [round.Rounder.new_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, by simpa [l] using h⟩
  step with one as ⟨b, hb⟩
  have two : round.Rounder.new_loop1 ⟨0#usize, round.PLACES⟩ (Array.repeat 212#usize 0#i64) (Array.repeat 212#usize 0#i64) b ⦃ h w s =>
      s.val = mass 435 ∧ ∀ i < 212, (h.val[i]!).val = (mass (224 + i) / 2 ^ 64 : ℕ) - 2 ^ 63 ∧
        (w.val[i]!).val = (mass (224 + i) % 2 ^ 64 : ℕ) - 2 ^ 63 ⦄ := by
    unfold round.Rounder.new_loop1
    refine index_loop _ (fun k (x : Std.Array I64 212#usize × Std.Array I64 212#usize × U128) => x.2.2.val = mass (223 + k) ∧ ∀ i < k,
      (x.1.val[i]!).val = (mass (224 + i) / 2 ^ 64 : ℕ) - 2 ^ 63 ∧ (x.2.1.val[i]!).val = (mass (224 + i) % 2 ^ 64 : ℕ) - 2 ^ 63)
      _ _ _ _ (by simp) ⟨hb, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_ ?_
    · rintro i it it' ⟨h, w, s⟩ hi e ⟨h1, h2⟩
      rw [PLACES_val] at hi
      simp only [round.Rounder.new_loop1.body, e, bind_tc_ok, TOP_eq, lift]
      dsimp only at h1 h2
      step with round_get i (by omega) as ⟨v, hv⟩
      have k : mass (224 + i.val) = s.val + v.val := by
        rw [show 224 + i.val = 223 + i.val + 1 by omega, succ_eq, hv, h1]; congr 2; omega
      have := mono (show 224 + i.val ≤ 448 by omega)
      step as ⟨s1, e1⟩
      step as ⟨t, et⟩
      step with upd_spec h i _ hi as ⟨a, ea⟩
      step with upd_spec w i _ hi as ⟨a1, ea1⟩
      refine ⟨_, rfl, by dsimp only; rw [e1, ← k]; congr 1; omega, fun j hj => ?_⟩
      dsimp only
      rw [ea, ea1, set_get _ _ _ _ hi, set_get _ _ _ _ hi]
      split
      · next c =>
        subst c
        rw [flip, flip, UScalar.cast_val_eq, UScalar.cast_val_eq, et, e1, ← k, Nat.shiftRight_eq_div_pow]
        exact ⟨by congr 2; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega), rfl⟩
      · exact h2 j (by omega)
    · rintro it it' ⟨h, w, s⟩ e hh
      simp only [round.Rounder.new_loop1.body, e, bind_tc_ok]
      rw [PLACES_val] at hh
      exact ⟨_, rfl, hh⟩
  step with two as ⟨h, w, s, h1, h2⟩
  exact ⟨hb, h1.trans mass_all, h2⟩

theorem pick64 {m : U64} {c : Prop} [Decidable c] (h : Mask m c) (x y : U64) : x ^^^ (m &&& (x ^^^ y)) = if c then y else x := by
  rw [← h.swap_left x y]; congr 1; exact UScalar.eq_of_val_eq (Nat.and_comm _ _)
theorem value_spec {x} (hx : IsRounder x) (u : U128) : round.Rounder.value x u ⦃ y m => |y.val| ≤ 212 ∧
    Mask m (tab u.val).isSome ∧ ∀ t ∈ tab u.val, y.val = t ⦄ := by
  obtain ⟨h1, h2, h3⟩ := hx
  have top := top_lt
  have pos := mass_pos.trans_le (mono (show 223 ≤ 448 by omega))
  have bu : u.val < 2 ^ 128 := u.hBounds
  unfold round.Rounder.value
  have o := (Glaze.Fx.osub u x.below).2
  generalize core.num.U128.overflowing_sub u x.below = p at o ⊢
  obtain ⟨_, b⟩ := p
  simp only [lift, bind_tc_ok, TOP_eq, uncurry_apply_pair]
  dsimp only at o
  step as ⟨i1, e1⟩
  step as ⟨mn, em⟩
  have mk : Mask mn (u.val < mass 223) := by
    refine Mask.of_val ?_
    rw [em, e1, Glaze.Fx.fromBool64, ← h1]
    by_cases c : b = true
    · rw [if_pos c, if_pos (o.1 c)]; rfl
    · rw [if_neg c, if_neg (mt o.2 c)]; rfl
  step as ⟨i2, e2⟩
  generalize hm : core.num.U128.wrapping_sub i2 u = mr
  have vm : u.val < mass 223 → mr.val = mass 448 - 1 - u.val := fun c => by
    have := mono (show 223 ≤ 448 by omega)
    rw [← hm, core.num.U128.wrapping_sub_val_eq, size_eq, e2, h2]; show (_ + (2 ^ 128 - _)) % 2 ^ 128 = _; omega
  step as ⟨i3, e3⟩
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  rw [show i5 = i3 from UScalar.eq_of_val_eq (e5.trans e3.symm), pick64 mk, pick64 mk]
  set v := if u.val < mass 223 then mass 448 - 1 - u.val else u.val with hv
  generalize hh : UScalar.hcast .I64 ((if u.val < mass 223 then UScalar.cast .U64 i7 else UScalar.cast .U64 i3 : U64) ^^^ 9223372036854775808#u64) = hi
  generalize hl : UScalar.hcast .I64 ((if u.val < mass 223 then UScalar.cast .U64 mr else UScalar.cast .U64 u : U64) ^^^ 9223372036854775808#u64) = lo
  have bv : v < 2 ^ 128 := by rw [hv]; split <;> omega
  have vh : hi.val = (v / 2 ^ 64 : ℕ) - 2 ^ 63 := by
    rw [← hh, flip, hv, sub_left_inj, Nat.cast_inj]
    split
    · next c => rw [UScalar.cast_val_eq, e7, vm c, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
    · rw [UScalar.cast_val_eq, e3, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 64; omega)
  have vl : lo.val = (v % 2 ^ 64 : ℕ) - 2 ^ 63 := by
    rw [← hl, flip, hv, sub_left_inj, Nat.cast_inj]
    split
    · next c => rw [UScalar.cast_val_eq, vm c]; rfl
    · rw [UScalar.cast_val_eq]; rfl
  have count : round.Rounder.value_loop ⟨0#usize, round.PLACES⟩ x.high x.low hi lo 0#i64 ⦃ a => a.val + under u.val = 212 ⦄ := by
    unfold round.Rounder.value_loop
    refine index_loop _ (fun k (a : I64) => a.val + ((List.range k).countP fun i => mass (224 + i) ≤ v : ℕ) = k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' a hi' e h
      rw [PLACES_val] at hi'
      simp only [round.Rounder.value_loop.body, e, bind_tc_ok, lift]
      step with get_spec x.high i hi' as ⟨s, es⟩
      step with get_spec x.high i hi' as ⟨s', es'⟩
      step with get_spec x.low i hi' as ⟨t, et⟩
      refine ⟨_, rfl, ?_⟩
      obtain ⟨g1, g2⟩ := h3 i.val hi'
      rw [← es] at g1; rw [← et] at g2
      have le := List.countP_le_length (p := fun i => decide (mass (224 + i) ≤ v)) (l := List.range i.val)
      rw [List.length_range] at le
      have c : (decide (hi < s) || decide (hi = s') && decide (lo < t)) = decide (v < mass (224 + i.val)) := by
        rw [es', ← es, Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, IScalar.lt_equiv, IScalar.eq_equiv, vh, vl, g1, g2]
        omega
      rw [c, core.num.I64.wrapping_add_val_eq, List.range_succ, List.countP_append, List.countP_singleton]
      by_cases d : v < mass (224 + i.val)
      · simp only [d, decide_true, IScalar.cast_fromBool, if_true, not_le.2 d, decide_false]
        show Int.bmod (a.val + 1) (2 ^ 64) + _ = _
        rw [b64 (by omega) (by omega)]; push_cast; omega
      · simp only [d, decide_false, IScalar.cast_fromBool, not_lt.1 d, decide_true]
        show Int.bmod (a.val + 0) (2 ^ 64) + _ = _
        rw [b64 (by omega) (by omega)]; push_cast; omega
    · intro it it' a e h
      simp only [round.Rounder.value_loop.body, e, bind_tc_ok]
      rw [PLACES_val] at h
      exact ⟨_, rfl, h⟩
  step with count as ⟨a, ha⟩
  obtain ⟨t1, t2⟩ := tab_eq u.val bu
  have n : core.num.I64.wrapping_neg a ⦃ r => r.val = -a.val ⦄ := by
    simp only [core.num.I64.wrapping_neg, spec_ok]
    show (-a.bv).toInt = _
    rw [BitVec.toInt_neg]; exact b64 (by show _ ≤ -a.val; omega) (by show -a.val < _; omega)
  step with n as ⟨i20, e20⟩
  step with sign64 i20 as ⟨i21, e21⟩
  step as ⟨ins, ei⟩
  generalize hy : core.num.I64.wrapping_sub (UScalar.hcast .I64 round.PLACES) a = y
  have vy : y.val = under u.val := by
    rw [← hy, core.num.I64.wrapping_sub_val_eq, UScalar.hcast_val_eq, PLACES_val]
    show Int.bmod (Int.bmod (212 : ℕ) (2 ^ 64) - _) (2 ^ 64) = _
    rw [b64 (x := (212 : ℕ)) (by omega) (by omega), b64 (by omega) (by omega)]; omega
  have vr : (core.num.I64.wrapping_sub (y ^^^ UScalar.hcast .I64 mn) (UScalar.hcast .I64 mn)).val =
      if u.val < mass 223 then -(under u.val : ℤ) else under u.val := by
    have m := mk.val
    split at m
    · next c =>
      have : mn = 18446744073709551615#u64 := UScalar.eq_of_val_eq m
      rw [if_pos c, this, ← vy]
      show ((y.bv ^^^ BitVec.allOnes 64) - BitVec.allOnes 64).toInt = -y.bv.toInt
      rw [BitVec.xor_allOnes, ← BitVec.neg_one_eq_allOnes, BitVec.sub_neg, ← BitVec.neg_eq_not_add, BitVec.toInt_neg]
      exact b64 (by show _ ≤ -y.val; omega) (by show -y.val < _; omega)
    · next c =>
      have : mn = 0#u64 := UScalar.eq_of_val_eq m
      rw [if_neg c, this, ← vy]
      show ((y.bv ^^^ 0#64) - 0#64).toInt = y.bv.toInt
      simp
  refine ⟨by rw [vr, abs_le]; split <;> omega, ?_, fun t ht => ?_⟩
  · rw [ei]
    refine (mask_of_sign e21 .U64).congr ?_
    rw [t2, e20]; split
    · exact iff_of_true (by omega) rfl
    · exact iff_of_false (by omega) (by simp)
  · rw [t2] at ht; split at ht
    · rw [vr]; exact Option.some.inj ht
    · cases ht
end Rn

end Refine.Pingo
