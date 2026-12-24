import Refine.GlazeJoined.Proof.Nonce.Limbs
/-! # Products of wide elements -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get!)
open Glaze.Nonce (Wide wideOf wide_val wide_ext wide wideMass wide_get wide_le)

theorem WIDE96 : glaze.ring.WIDE.val = 96 := by simp [glaze.ring.WIDE]
theorem abs128 (x s : I128) (h : s.val = if x.val < 0 then -1 else 0) :
    ((IScalar.hcast .U128 (core.num.I128.wrapping_sub (x ^^^ s) s)).val : ℤ) = |x.val| := by
  have := bnd x
  rw [hcastU, core.num.I128.wrapping_sub_val_eq, sign_xor h, h]
  refine (show _ % ((2 ^ 128 : ℕ) : ℤ) = _ from Int.bmod_emod).trans ?_
  split_ifs with c
  · rw [abs_of_neg c]; push_cast; omega
  · rw [abs_of_nonneg (by omega)]; push_cast; omega
theorem flip128 (x s : U128) {c : Prop} [Decidable c] (h : Mask s c) : u128 (core.num.U128.wrapping_sub (x ^^^ s) s) = if c then -u128 x else u128 x := by
  have := lt128 x
  rw [u128_sub, u128, u128, h.xor_val, h.val]
  split_ifs
  · rw [Nat.cast_sub (by simp only [UScalarTy.numBits]; omega), u128]; ring
  · simp [u128]
theorem signed_term (a b : ℤ) (F : Prop) [Decidable F] (hF : b ≠ 0 → (F ↔ b < 0)) (Q : ℤ) (hQ : Q = (|a| * |b| + 2 ^ 95) / 2 ^ 96) :
    (if ¬ (a < 0 ↔ F) then -Q else Q) = rounded (b * a) 96 := by
  have z : a * b = 0 → Q = 0 := fun e => by rw [hQ, ← abs_mul, e]; decide
  rw [rounded, mul_comm b, abs_mul, show 96 - 1 = 95 from rfl, ← hQ, ← signed a b Q z]
  by_cases c : b = 0
  · rw [z (by rw [c, mul_zero])]; simp
  · exact if_congr (by rw [hF c]) rfl rfl

/-- Sizes and signs of both factors. -/
def Apart (a b : Wide) (size : Std.Array U128 256#usize) (sign : Ints) (other : Std.Array U128 512#usize) (turned : Std.Array I64 512#usize) : Prop := ∀ i < 256,
  ((size.val[i]!).val : ℤ) = |(a.val[i]!).val| ∧ (sign.val[i]!).val = (if (a.val[i]!).val < 0 then -1 else 0) ∧
  ((other.val[i]!).val : ℤ) = |(b.val[i]!).val| ∧ ((other.val[256 + i]!).val : ℤ) = |(b.val[i]!).val| ∧
  (turned.val[i]!).val = (if ¬ (b.val[i]!).val < 0 then -1 else 0) ∧ (turned.val[256 + i]!).val = if (b.val[i]!).val < 0 then -1 else 0
theorem apart_spec (a b : Wide) : nonce.mul_wide_loop0 ⟨0#usize, glaze.ring.N⟩ a b (Array.repeat 256#usize 0#u128) (Array.repeat 256#usize 0#i64)
    (Array.repeat 512#usize 0#u128) (Array.repeat 512#usize 0#i64) ⦃ size sign other turned => Apart a b size sign other turned ⦄ := by
  have hN := N_val
  unfold nonce.mul_wide_loop0
  refine index_loop _ (fun k (s : Std.Array U128 256#usize × Ints × Std.Array U128 512#usize × Std.Array I64 512#usize) => ∀ i < k,
      ((s.1.val[i]!).val : ℤ) = |(a.val[i]!).val| ∧ (s.2.1.val[i]!).val = (if (a.val[i]!).val < 0 then -1 else 0) ∧
      ((s.2.2.1.val[i]!).val : ℤ) = |(b.val[i]!).val| ∧ ((s.2.2.1.val[256 + i]!).val : ℤ) = |(b.val[i]!).val| ∧
      (s.2.2.2.val[i]!).val = (if ¬ (b.val[i]!).val < 0 then -1 else 0) ∧ (s.2.2.2.val[256 + i]!).val = if (b.val[i]!).val < 0 then -1 else 0)
    _ _ _ _ (by simp) (fun i hi => absurd hi (Nat.not_lt_zero _)) ?_ ?_
  · rintro i it it' ⟨s1, s2, s3, s4⟩ hi e h
    have hi : i.val < 256 := hN ▸ hi
    simp only [nonce.mul_wide_loop0.body, e, bind_tc_ok, lift]
    step with read_spec a i hi as ⟨x, ex⟩
    step with minus_spec as ⟨s, es⟩
    step with read_spec b i hi as ⟨y, ey⟩
    step with minus_spec as ⟨t, et⟩
    step with read_spec a i hi as ⟨x', ex'⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step with read_spec b i hi as ⟨y', ey'⟩
    step as ⟨o1, f1⟩
    step as ⟨j, ej⟩
    step as ⟨a3, e3⟩
    step as ⟨o2, f2⟩
    step as ⟨j', ej'⟩
    step as ⟨a4, e4⟩
    rw [← ex] at ex'; rw [← ey] at ey'; subst ex' ey'
    have nt : (~~~t).val = if ¬ y'.val < 0 then -1 else 0 := by
      refine (congrArg (fun z => (~~~z).toInt) (bv_of_sign et)).trans ?_
      by_cases c : y'.val < 0 <;> simp [c]
    refine ⟨_, rfl, fun k hk => ?_⟩
    dsimp only at h ⊢
    rw [e1, e2, e3, e4, f1, f2, set_get s1 i _ k hi, set_get s2 i _ k hi, set2 _ _ _ _ _ (by omega) (by omega), set2 _ _ _ _ _ (by omega) (by omega),
      set2 _ _ _ _ _ (by omega) (by omega), set2 _ _ _ _ _ (by omega) (by omega)]
    by_cases c : k = i.val
    · subst c
      simp only [if_true, if_neg (show ¬ i.val = j.val by omega), if_pos (show 256 + i.val = j.val by omega), if_neg (show ¬ i.val = j'.val by omega),
        if_pos (show 256 + i.val = j'.val by omega)]
      rw [← ex, ← ey, down64 s (by rw [es]; split <;> norm_num), down64 t (by rw [et]; split <;> norm_num), down64 _ (by rw [nt]; split <;> norm_num)]
      exact ⟨abs128 _ _ es, es, abs128 _ _ et, abs128 _ _ et, nt, et⟩
    · simp only [if_neg c, if_neg (show ¬ k = j.val by omega), if_neg (show ¬ 256 + k = j.val by omega), if_neg (show ¬ k = j'.val by omega),
        if_neg (show ¬ 256 + k = j'.val by omega), if_neg (show ¬ 256 + k = i.val by omega)]
      exact h k (by omega)
  · rintro it it' ⟨s1, s2, s3, s4⟩ e h
    simp only [nonce.mul_wide_loop0.body, e, bind_tc_ok]
    rw [hN] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem joined_term (hi lo : ℕ) (c : Bool) (hl : lo < 2 ^ 128) (h : c = true ↔ 2 ^ 128 ≤ lo + 2 ^ 95) :
    (lo + 2 ^ 95) % 2 ^ 128 / 2 ^ 96 + (hi + if c = true then 1 else 0) % 2 ^ 96 * 2 ^ 32 = (hi * 2 ^ 128 + lo + 2 ^ 95) / 2 ^ 96 % 2 ^ 128 := by
  by_cases e : c = true
  · have := h.1 e; rw [if_pos e]; omega
  · have := mt h.2 e; rw [if_neg e]; omega
theorem entry_spec {a b size sign other turned} (h : Apart a b size sign other turned) (j : Usize) (hj : j.val < 256) :
    nonce.mul_wide_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ size sign other turned j 0#u128 ⦃ s => u128 s = ((wide (wideOf a) (wideOf b))[j.val]! : ℤ) ⦄ := by
  have hN := N_val; have hW := WIDE96
  unfold nonce.mul_wide_loop1_loop0
  refine index_loop _ (fun k (s : U128) => u128 s = ((∑ e ∈ range k, rounded (Mldsa.shifted (wideOf b) e j.val * (wideOf a)[e]!) 96 : ℤ) : Z128))
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < 256 := hN ▸ hi
    simp only [nonce.mul_wide_loop1_loop0.body, e, bind_tc_ok, lift]
    step with read_spec size i hi as ⟨x, ex⟩
    step as ⟨p, ep⟩
    step as ⟨m, em⟩
    step with read_spec other m (by simp; omega) as ⟨z, ez⟩
    step as ⟨hi', lo, el⟩
    step as ⟨w1, ew1⟩
    step as ⟨half, eh⟩
    have eh : half.val = 2 ^ 95 := by rw [eh, ew1, hW]; simp [U128.size, U128.numBits]
    have o := oadd lo half
    generalize core.num.U128.overflowing_add lo half = pr at o ⊢
    obtain ⟨lo1, carry⟩ := pr
    simp only [uncurry_apply_pair]
    step as ⟨w2, ew2⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    step with read_spec sign i hi as ⟨s1, es1⟩
    step as ⟨p', ep'⟩
    step as ⟨m', em'⟩
    step with read_spec turned m' (by simp; omega) as ⟨s2, es2⟩
    obtain ⟨F, _, hF, g1, g2⟩ : ∃ (F : Prop) (_ : Decidable F), (Mldsa.shifted (wideOf b) i.val j.val ≠ 0 → (F ↔ Mldsa.shifted (wideOf b) i.val j.val < 0)) ∧
        (z.val : ℤ) = |Mldsa.shifted (wideOf b) i.val j.val| ∧ s2.val = if F then -1 else 0 := by
      rw [ez, es2, Mldsa.shifted]
      split_ifs with c
      · rw [show m.val = 256 + (j.val - i.val) by omega, show m'.val = 256 + (j.val - i.val) by omega, wide_val _ _ (by omega)]
        exact ⟨_, _, fun _ => Iff.rfl, (h _ (by omega)).2.2.2.1, (h _ (by omega)).2.2.2.2.2⟩
      · rw [show m.val = j.val + 256 - i.val by omega, show m'.val = j.val + 256 - i.val by omega, wide_val _ _ (by omega), abs_neg]
        exact ⟨_, _, fun n => by omega, (h _ (by omega)).2.2.1, (h _ (by omega)).2.2.2.2.1⟩
    have g3 : (x.val : ℤ) = |(wideOf a)[i.val]!| ∧ s1.val = if (wideOf a)[i.val]! < 0 then -1 else 0 := by
      rw [wide_val _ _ hi, ex, es1]; exact ⟨(h _ hi).1, (h _ hi).2.1⟩
    have sx : (IScalar.cast .I128 (s1 ^^^ s2)).val = if ¬ ((wideOf a)[i.val]! < 0 ↔ F) then -1 else 0 := by
      rw [up128, sign_xor g2, g3.2]; by_cases c1 : F <;> by_cases c2 : (wideOf a)[i.val]! < 0 <;> simp [c1, c2]
    have l1 := lt128 lo; have l2 := lt128 hi'
    have vu : u.val = (hi'.val + if carry = true then 1 else 0) % 2 ^ 96 * 2 ^ 32 := by
      rw [eu, ew2, hW, core.num.U128.wrapping_add_val_eq, fromBool128, size128, Nat.shiftLeft_eq]
      simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    have vv : v.val = (lo.val + 2 ^ 95) % 2 ^ 128 / 2 ^ 96 := by rw [ev, hW, Nat.shiftRight_eq_div_pow, o.1, eh]
    have term : (u ||| v).val = (x.val * z.val + 2 ^ 95) / 2 ^ 96 % 2 ^ 128 := by
      rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 32) (by omega) vu, vv, ← el]
      exact joined_term _ _ _ l1 (eh ▸ o.2)
    refine ⟨_, rfl, ?_⟩
    rw [u128_add, flip128 _ _ (mask_of_sign sx .U128), hs, sum_range_succ, Int.cast_add, ← signed_term _ _ F hF _ rfl, ← g1, ← g3.1, u128, term,
      ZMod.natCast_mod, ← Int.cast_natCast]
    split_ifs <;> push_cast <;> rfl
  · intro it it' s e hs
    simp only [nonce.mul_wide_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs, hN, wide_get _ _ _ hj]⟩
theorem mul_wide_spec (a b : Wide) (hm : ∀ k < 256, wideMass (wideOf a) (wideOf b) k < 2 ^ 127) :
    nonce.mul_wide a b ⦃ r => wideOf r = wide (wideOf a) (wideOf b) ⦄ := by
  have hN := N_val
  unfold nonce.mul_wide
  step with apart_spec as ⟨size, sign, other, turned, h⟩
  unfold nonce.mul_wide_loop1
  refine spec_mono (fill_loop _ (fun k v => v.val = (wide (wideOf a) (wideOf b))[k]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
    fun r h => wide_ext fun j hj => h.1 j (by simp) (by omega)
  · intro j it it' y _ hj e _ _
    have hj : j.val < 256 := hN ▸ hj
    simp only [nonce.mul_wide_loop1.body, e, bind_tc_ok, lift]
    step with entry_spec h j hj as ⟨s, es⟩
    step as ⟨y', ey⟩
    exact ⟨_, i128_eq ((i128_hcast s).trans es) ((wide_le _ _ _ hj).trans_lt (hm _ hj)), by rw [ey]⟩
  · intro it it' y e
    simp only [nonce.mul_wide_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl


end Refine.GlazeJoined.Fast
