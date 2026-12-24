import Refine.Pingo.Proof.Engine.Tower
import Refine.Glaze.Proof.Rotation.Loops
import Refine.Pingo.Proof.Names.Commit
/-! # Bytes of the small field -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
variable (τ : Tower)

/-- A loop on a..b of i32, from a small a on. -/
theorem int_loop {σ β : Type} (body : core.ops.range.Range I32 × σ → Result (ControlFlow (core.ops.range.Range I32 × σ) β))
    (I : ℕ → σ → Prop) (post : β → Prop) (a n : I32) (l m : ℕ) (hl : a.val = l) (hm : n.val = m) (hlm : l ≤ m) (s : σ) (h0 : I l s)
    (hs : ∀ (k : ℕ) (i : I32) it it' s, k < m → i.val = k → core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (some i, it') → I k s →
      body (it, s) ⦃ r => ∃ s', r = .cont (it', s') ∧ I (k + 1) s' ⦄)
    (hd : ∀ it it' s, core.iter.range.IteratorRange.next core.iter.range.StepI32 it = ok (none, it') → I m s →
      body (it, s) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) : loop body (⟨a, n⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => (n.val - x.1.start.val).toNat)
    (fun x => x.1.end = n ∧ ∃ k : ℕ, x.1.start.val = (k : ℤ) ∧ k ≤ m ∧ I k x.2) _ _ _ ?_ ⟨rfl, l, hl, hlm, h0⟩
  rintro ⟨it, s⟩ ⟨h1, k, h2, h3, h4⟩
  dsimp only at h1 h2 h4
  by_cases c : it.start.val < it.end.val
  · obtain ⟨t, ht, e⟩ := Nm.next_i32 it c
    refine spec_mono (hs k _ _ _ s (by rw [h1] at c; omega) h2 e h4) ?_
    rintro _ ⟨s', rfl, h⟩
    rw [h1] at c
    exact ⟨⟨h1, k + 1, by simp [ht, h2], by omega, h⟩, by dsimp only; omega⟩
  · obtain rfl : k = m := by rw [h1] at c; omega
    refine spec_mono (hd _ _ s (Nm.end_i32 it c) h4) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

theorem byte_double (a : ℕ) (h : a < 256) : τ.byte (a * 2 % 256 ^^^ if a < 128 then 0 else 27) = τ.z * τ.byte a := by
  have e : τ.byte (a * 2) = τ.z * τ.byte a + bitE τ a 7 * τ.z ^ 8 := by
    have t := two_eq τ
    simp only [Tower.byte, bitE, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, show ∀ i, (a * 2).testBit (i + 1) = a.testBit i from fun i => by
        rw [Nat.testBit_succ, Nat.mul_div_cancel _ two_pos], show (a * 2).testBit 0 = false by simp [Nat.testBit_zero], Bool.toNat_false]
    linear_combination (-((a.testBit 7).toNat : τ.E) * τ.z ^ 8) * t
  rw [byte_xor, byte_mod, e]
  split_ifs with c
  · rw [byte_zero, bitE, Nat.testBit_lt_two_pow (by omega)]; simp
  · have b : a.testBit 7 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
    have k : τ.byte 27 = τ.z ^ 8 := by rw [τ.small]; simp [Tower.byte, Finset.sum_range_succ, Nat.testBit]; ring
    rw [bitE, b, k]; simp [add_assoc, CharTwo.add_self_eq_zero]
theorem double_spec (a : U8) : small.double a ⦃ r => τ.byte r.val = τ.z * τ.byte a.val ⦄ := by
  have key : ∀ a : BitVec 8, ((a <<< 1) ^^^ (27#8 &&& -(a >>> 7))).toNat = a.toNat * 2 % 256 ^^^ if a.toNat < 128 then 0 else 27 := by decide +kernel
  unfold small.double
  step as ⟨i, _, hi⟩
  step as ⟨j, _, hj⟩
  simp only [core.num.U8.wrapping_neg, lift, bind_tc_ok, spec_ok]
  rw [← byte_double τ a.val a.hBounds]
  congr 1
  show (i.bv ^^^ (27#8 &&& -j.bv)).toNat = _
  exact (congrArg₂ (fun (u v : BitVec 8) => (u ^^^ (27#8 &&& -v)).toNat) hi hj).trans (key a.bv)
theorem and_one (x : U8) : (x &&& 1#u8 = 1#u8) ↔ x.val.testBit 0 = true := by
  have key : ∀ a : BitVec 8, a &&& 1#8 = 1#8 ↔ a.toNat.testBit 0 = true := by decide +kernel
  exact ⟨fun h => (key x.bv).1 (congrArg UScalar.bv h), fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat ((key x.bv).2 h))⟩
theorem mul_spec (a b : U8) : small.mul a b ⦃ r => τ.byte r.val = τ.byte a.val * τ.byte b.val ⦄ := by
  unfold small.mul small.mul_loop
  refine int_loop _ (fun k (s : U8 × U8) => τ.byte s.1.val = τ.byte a.val * ∑ c ∈ range k, bitE τ b.val c * τ.z ^ c ∧
    τ.byte s.2.val = τ.z ^ k * τ.byte a.val) _ _ _ 0 8 rfl rfl (by omega) _ ⟨by simpa using byte_zero τ, by simp⟩ ?_ ?_
  · rintro k i it it' ⟨o, x⟩ hk hi e ⟨h1, h2⟩
    simp only [small.mul_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨y, hy⟩
    have t : y.val.testBit 0 = b.val.testBit k := by rw [hy, hi, Nat.testBit_shiftRight]; simp
    dsimp only at h1 h2
    split_ifs with c <;> simp only [bind_tc_ok] <;> step with double_spec τ as ⟨d, hd⟩ <;>
      refine ⟨_, rfl, ?_, by rw [hd, h2]; ring⟩ <;> rw [and_one, t] at c <;> rw [Finset.sum_range_succ, bitE]
    · rw [UScalar.val_xor, byte_xor, h1, h2, c]; simp; ring
    · rw [h1, Bool.eq_false_iff.2 c]; simp
  · rintro it it' ⟨o, x⟩ e ⟨h1, -⟩
    simp only [small.mul_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
def dbl (a : ℕ) : ℕ := a * 2 % 256 ^^^ if a < 128 then 0 else 27
theorem dbl_lt (a : ℕ) : dbl a < 256 := Nat.xor_lt_two_pow (n := 8) (Nat.mod_lt _ (by norm_num)) (by split_ifs <;> norm_num)
theorem byte_dbl (k : ℕ) : dbl^[k] 1 < 256 ∧ τ.byte (dbl^[k] 1) = τ.z ^ k := by
  induction k with
  | zero => exact ⟨by simp, by simpa using byte_one τ⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact ⟨dbl_lt _, by rw [dbl, byte_double τ _ ih.1, ih.2, pow_succ']⟩
/-- Each element of the small field is its own 256-th power. -/
theorem byte_pow (a : ℕ) : τ.byte a ^ 256 = τ.byte a := by
  have z : τ.z ^ 256 = τ.z := by
    rw [← (byte_dbl τ 256).2, show dbl^[256] 1 = 2 ^ 1 by decide +kernel, byte_two_pow τ 1 (by norm_num), pow_one]
  rw [Tower.byte, show 256 = 2 ^ 8 from rfl, sum_pow_char_pow]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_pow, ← pow_mul, mul_comm c, pow_mul, show τ.z ^ 2 ^ 8 = τ.z from z]
  cases a.testBit c <;> simp
theorem inverse_spec (a : U8) : small.inverse a ⦃ r => τ.byte r.val = (τ.byte a.val)⁻¹ ⦄ := by
  unfold small.inverse small.inverse_loop
  refine int_loop _ (fun k (s : U8 × U8) => 1 ≤ k ∧ τ.byte s.1.val = τ.byte a.val ^ (2 ^ k - 2) ∧ τ.byte s.2.val = τ.byte a.val ^ 2 ^ (k - 1))
    _ _ _ 1 8 rfl rfl (by omega) _ ⟨le_rfl, by simpa using byte_one τ, by simp⟩ ?_ ?_
  · rintro k i it it' ⟨o, x⟩ hk - e ⟨h0, h1, h2⟩
    simp only [small.inverse_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with mul_spec τ as ⟨y, hy⟩
    step with mul_spec τ as ⟨u, hu⟩
    dsimp only at h1 h2
    have p : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k ∧ 2 ^ k - 2 + 2 ^ k = 2 ^ (k + 1) - 2 := by interval_cases k <;> norm_num
    rw [h2, ← pow_add, p.1] at hy
    exact ⟨_, rfl, by omega, by rw [hu, h1, hy, ← pow_add, p.2], hy⟩
  · rintro it it' ⟨o, x⟩ e ⟨-, h1, -⟩
    simp only [small.inverse_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1.trans ?_⟩
    have p := byte_pow τ a.val
    generalize τ.byte a.val = y at p
    by_cases c : y = 0
    · simp [c]
    · refine eq_inv_of_mul_eq_one_left (mul_right_cancel₀ c ?_)
      rw [one_mul]; nth_rewrite 4 [← p]; norm_num; ring
theorem cast8 (m : Usize) : τ.byte (UScalar.cast .U8 m).val = τ.byte m.val := by
  rw [UScalar.cast_val_eq]; exact byte_mod τ _
theorem weight_spec (i b : Usize) (x : U8) (hi : i.val < b.val) (hb : b.val ≤ 256) :
    small.weight i b x ⦃ r => τ.byte r.val = Engine.lag τ.byte b.val i.val (τ.byte x.val) ⦄ := by
  unfold small.weight small.weight_loop
  refine index_loop _ (fun k (s : U8) => τ.byte s.val = Engine.lag τ.byte k i.val (τ.byte x.val)) _ _ _ _ (by simp)
    (by simpa [Engine.lag] using byte_one τ) ?_ ?_
  · intro m it it' o hm e h
    simp only [small.weight_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split_ifs with c
    · have ne : m.val ≠ i.val := fun q => by simp [UScalar.eq_of_val_eq q] at c
      step with inverse_spec τ as ⟨y, hy⟩
      step with mul_spec τ as ⟨u, hu⟩
      step with mul_spec τ as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, hu, hy, h, cast8, UScalar.val_xor, UScalar.val_xor, byte_xor, byte_xor, cast8, Engine.lag, Engine.lag, Finset.range_add_one,
        Finset.erase_insert_of_ne ne, Finset.prod_insert (by simp), CharTwo.sub_eq_add, CharTwo.sub_eq_add, div_eq_mul_inv, mul_comm]
    · have q : m.val = i.val := by simpa using c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [h, q, Engine.lag, Engine.lag, Finset.range_add_one, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
  · intro it it' o e h
    simp only [small.weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem lagrange_spec {T : ℕ} (π : Places T τ.E) (h : ∀ j, π.x j = τ.byte (j + 1)) (hT : T ≤ 17) (t p : Usize) (j : Fin T) (ht : t.val = T) (hp : p.val = j) :
    small.lagrange t p ⦃ r => τ.byte r.val = π.weight j ⦄ := by
  unfold small.lagrange small.lagrange_loop
  have := j.2
  refine index_loop _ (fun k (s : U8) => τ.byte s.val = ∏ l ∈ (range k).erase j.val, τ.byte (l + 1) / (τ.byte (l + 1) - τ.byte (j + 1))) _ _ _ _
    (by simp) (by simpa using byte_one τ) ?_ ?_
  · intro m it it' o hm e q
    simp only [small.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split_ifs with c
    · have ne : m.val ≠ j.val := fun q => by simp [UScalar.eq_of_val_eq (q.trans hp.symm)] at c
      have c1 : (UScalar.cast .U8 m).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have c2 : (UScalar.cast .U8 p).val = j.val := by rw [UScalar.cast_val_eq, hp]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      step as ⟨a3, h3⟩
      step with inverse_spec τ as ⟨y, hy⟩
      step with mul_spec τ as ⟨u, hu⟩
      step with mul_spec τ as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, hu, hy, q, UScalar.val_xor, byte_xor, h1, h2, h3, c1, c2, Finset.range_add_one,
        Finset.erase_insert_of_ne ne, Finset.prod_insert (by simp), CharTwo.sub_eq_add, div_eq_mul_inv, mul_comm]
    · have z : m.val = j.val := by rw [← hp]; simpa using c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [q, z, Finset.range_add_one, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
  · intro it it' o e q
    simp only [small.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [q, ht, Places.weight]
    refine (Finset.prod_bij (fun l _ => l.val) (fun l hl => ?_) (fun _ _ _ _ e => Fin.ext e) (fun l hl => ?_) fun l _ => by rw [h, h]).symm
    · simpa [Fin.ext_iff] using hl
    · simp only [Finset.mem_erase, Finset.mem_range] at hl
      exact ⟨⟨l, hl.2⟩, by simpa [Fin.ext_iff] using hl.1, rfl⟩

end Refine.Pingo.Eng
