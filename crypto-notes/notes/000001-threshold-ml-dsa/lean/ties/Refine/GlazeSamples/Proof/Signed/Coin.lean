import Refine.GlazeSamples.Statement.Score
import Refine.GlazeJoined.Proof.Prove.Coin
import Refine.GlazeJoined.Proof.Relation.Rows
/-! # Powers of two and the first coin -/
noncomputable section
namespace Refine.GlazeSamples.Score.Sig
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (Flow Runs rounded roundedUp)
open Glaze.Argument (many)
open GlazeJoined (sizes)
open GlazeJoined.Rel (fits valueOf redraw read_part fold_kept valueOf_le runs_map)
open Rust.Scalar
attribute [local irreducible] Glaze.Runs

open GlazeJoined.Prover (signed_loop signed32 signed128 rounded_range rounded_abs shl128 series series_zero series_succ power_eq add128 sub128 add64 sub64 mul64 cast64 cast128 bmod_id bmod_id' and_low' or_zero or_neg not_sign bnd64 larger_spec)

theorem chance_val : relation.signed.CHANCE.val = 120 := by simp [relation.signed.CHANCE]
theorem exponent_val : relation.signed.EXPONENT.val = 100 := by simp [relation.signed.EXPONENT]
theorem one_spec : relation.signed.ONE ⦃ r => r.val = 2 ^ 120 ⦄ := by
  unfold relation.signed.ONE
  have c := chance_val
  step as ⟨one, e1⟩
  rw [e1, c, shl128 _ _ (by simp)]; simp
theorem power_series (x : ℤ) : power x = series (rounded (x * 2 ^ 20 * 58966440806378323534486035691038621099) 126) 28 := by
  rw [power, power_eq, add_sub_cancel_right]
attribute [local irreducible] series power rounded
theorem power_loop_spec (one t : I128) (v1 : one.val = 2 ^ 120) (bt : 0 ≤ t.val ∧ t.val ≤ 2 ^ 120) :
    relation.signed.power_loop ⟨0#i128, relation.signed.TERMS⟩ t one ⦃ r => r.val = series t.val 28 ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 120 ⦄ := by
  have c := chance_val
  have T : relation.signed.TERMS.val = 28 := by simp [relation.signed.TERMS]
  unfold relation.signed.power_loop
  refine signed_loop signed128 _ (fun k a => a.val = series t.val k ∧ 0 ≤ a.val ∧ a.val ≤ 2 ^ 120) _ _ _ 28 rfl T _
    ⟨v1.trans (series_zero _).symm, by omega, by omega⟩ ?_ ?_
  · rintro i k it it' a hi hk e ⟨a1, a2, a3⟩
    simp only [relation.signed.power_loop.body, e, bind_tc_ok, lift]
    have b1 := rounded_range (x := t.val * a.val) (B := 2 ^ 120) (s := 120) (by omega) (mul_nonneg bt.1 a2) (mul_le_mul bt.2 a3 a2 (by omega))
    step with Glaze.mul_shift_spec t a relation.signed.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨u, eu⟩
    step as ⟨w, ew⟩
    step with one_spec as ⟨o1, eo1⟩
    step as ⟨q, eq⟩
    have vq : q.val = 2 ^ 120 / (28 - k) := by rw [eq, ew, T, hi, eo1, Int.tdiv_eq_ediv_of_nonneg (by omega)]
    have bq : 0 ≤ q.val ∧ q.val ≤ 2 ^ 120 := by
      rw [vq]; exact ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_le_self _ (by omega)⟩
    rw [c] at eu
    rw [← eu] at b1
    have b2 := rounded_range (x := u.val * q.val) (B := 2 ^ 120) (s := 120) (by omega) (mul_nonneg b1.1 bq.1) (mul_le_mul b1.2 bq.2 bq.1 (by omega))
    step with Glaze.mul_shift_spec u q relation.signed.CHANCE (by omega) (by omega) (by rw [c, abs_lt]; omega) as ⟨m, em⟩
    step with one_spec as ⟨o2, eo2⟩
    rw [c] at em
    have s := sub128 o2 m (by rw [abs_lt]; omega)
    refine ⟨_, rfl, by rw [series_succ, ← a1, s, eo2, em, eu, vq], by omega, by omega⟩
  · rintro it it' a e h
    simp only [relation.signed.power_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem power_spec (f : I128) (h : 0 ≤ f.val ∧ f.val ≤ 2 ^ 100) : relation.signed.power f ⦃ r => r.val = power f.val ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 120 ⦄ := by
  unfold relation.signed.power
  have c := chance_val; have x := exponent_val
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  have vj : j.val = f.val * 2 ^ 20 := by rw [ej, ei, c, x, shl128 _ _ (by rw [abs_lt]; omega)]
  have l : relation.signed.LN2.val = 58966440806378323534486035691038621099 := by simp [relation.signed.LN2]
  have bt := rounded_range (x := j.val * relation.signed.LN2.val) (B := 2 ^ 120) (s := 126) (by omega) (by rw [vj, l]; omega) (by rw [vj, l]; omega)
  step with Glaze.mul_shift_spec j relation.signed.LN2 126#u32 (by decide) (by decide)
    (show |rounded (j.val * relation.signed.LN2.val) 126| < _ by rw [abs_lt]; omega) as ⟨t, et⟩
  replace et : t.val = rounded (j.val * relation.signed.LN2.val) 126 := et
  step with one_spec as ⟨one, v1⟩
  refine spec_mono (power_loop_spec one t v1 (et ▸ bt)) fun a ⟨ea, a2, a3⟩ => ⟨?_, a2, a3⟩
  rw [ea, et, vj, l, power_series]
theorem wide_spec {f i} (d) (h : Gives d f i) : relation.signed.wide d ⦃ x d' => x.val = number (read f i 16) ∧ Gives d' f (i + 16) ⦄ :=
  GlazeJoined.Prover.wide_spec d h

/-- A signed word under a mask of its own width. -/
theorem and_sign {ty} (x m : IScalar ty) {c : Prop} [Decidable c] (h : m.val = if c then -1 else 0) : x &&& m = if c then x else ⟨0⟩ := by
  have := bv_of_sign h
  cases x; cases m
  show IScalar.mk (_ &&& _) = _
  dsimp only at this
  rw [this]; split <;> simp
theorem small_spec (e : I128) (he : 0 ≤ e.val) : relation.signed.small e ⦃ r => r.val = small e.val ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 120 ⦄ := by
  unfold relation.signed.small
  have x := exponent_val
  have be := Glaze.Fx.bnd e
  step as ⟨w, ew⟩
  have vw : ((IScalar.hcast .U64 w).val : ℤ) = e.val / 2 ^ 100 := by
    rw [IScalar.hcast_val_eq, ew, x, shr_eq, Int.emod_eq_of_lt (by omega) (by simp only [UScalarTy.numBits]; omega), Int.toNat_of_nonneg (by omega)]
  simp only [lift, bind_tc_ok]
  generalize IScalar.hcast .U64 w = whole at vw
  step as ⟨o, eo⟩
  have vo : o.val = 2 ^ 100 := by rw [eo, x, shl128 _ _ (by simp)]; simp
  step as ⟨p, ep⟩
  have va := and_low' e p (k := 100) (by simp) (by omega)
  step with power_spec _ (by rw [va]; omega) as ⟨q, eq, q1, q2⟩
  have loop : relation.signed.small_loop ⟨0#i32, 7#i32⟩ whole q ⦃ s => s.val = q.val / 2 ^ (whole.val % 2 ^ 7) ⦄ := by
    unfold relation.signed.small_loop
    refine signed_loop signed32 _ (fun k s => s.val = q.val / 2 ^ (whole.val % 2 ^ k)) _ _ _ 7 rfl rfl _ (by simp [Nat.mod_one]) ?_ ?_
    · rintro i k it it' s hi hk e s1
      simp only [relation.signed.small_loop.body, e, bind_tc_ok, lift, core.hint.black_box]
      step as ⟨u, eu⟩
      have lo : (u &&& 1#u64).val = whole.val / 2 ^ k % 2 := by
        rw [and_low (k := 1) rfl, eu, show i.val.toNat = k by simp [hi], Nat.shiftRight_eq_div_pow, pow_one]
      step as ⟨n, en⟩
      have vt : (IScalar.cast .I128 (UScalar.hcast .I64 n)).val = if whole.val / 2 ^ k % 2 = 1 then -1 else 0 := by
        rw [cast128, UScalar.hcast_val_eq, en, lo]
        rcases Nat.mod_two_eq_zero_or_one (whole.val / 2 ^ k) with z | z <;> rw [z] <;> decide
      generalize IScalar.cast .I128 (UScalar.hcast .I64 n) = take at vt
      step as ⟨a, ea⟩
      have va : a.val = 2 ^ k ∧ (2 : ℤ) ^ k ≤ 64 := by
        rw [ea, show i.val.toNat = k by simp [hi], show I32.size = 4294967296 by simp [I32.size, I32.numBits]]; interval_cases k <;> decide
      step as ⟨b, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [and_sign _ _ (not_sign vt), and_sign _ _ vt, Nat.mod_pow_succ]
      rcases Nat.mod_two_eq_zero_or_one (whole.val / 2 ^ k) with z | z <;> rw [z]
      · simp only [Nat.zero_ne_one, not_false_iff, if_true, if_false, Nat.mul_zero, Nat.add_zero]
        rw [← s1]; exact congrArg BitVec.toInt BitVec.or_zero
      · simp only [not_true, if_true, if_false, Nat.mul_one]
        rw [pow_add, ← Int.ediv_ediv_of_nonneg (by positivity), ← s1, ← shr_eq, show 2 ^ k = a.val.toNat by rw [va.1]; norm_cast, ← eb]
        exact congrArg BitVec.toInt BitVec.zero_or
    · rintro it it' s e h
      simp only [relation.signed.small_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨s, es⟩
  step as ⟨h, eh⟩
  step as ⟨m, em⟩
  simp only [core.hint.black_box, bind_tc_ok]
  have vh : h.val = whole.val / 128 := by rw [eh, Nat.shiftRight_eq_div_pow]
  have vm : (IScalar.cast .I128 m).val = if whole.val < 128 then -1 else 0 := by
    rw [cast128, em, shr_sign _ rfl, UScalar.hcast_val_eq, core.num.U64.wrapping_sub_val_eq]
    simp only [UScalar.size, UScalarTy.numBits, IScalarTy.numBits, show (1#u64).val = 1 from rfl]
    by_cases c : whole.val < 128
    · rw [vh, Nat.div_eq_of_lt c, if_pos c]; decide
    · have wb : whole.val < 2 ^ 64 := whole.hBounds
      rw [if_neg c, show (h.val + (2 ^ 64 - 1)) % 2 ^ 64 = h.val - 1 by omega, bmod_id' (n := 63) (by omega), if_neg (by omega)]
  have pos : 0 ≤ s.val ∧ s.val ≤ 2 ^ 120 := by rw [es]; exact ⟨Int.ediv_nonneg q1 (by positivity), (Int.ediv_le_self _ q1).trans q2⟩
  refine (spec_ok _).2 ?_
  rw [and_sign _ _ vm, small, ← vw]
  by_cases c : whole.val < 128
  · rw [if_pos c, if_pos (by omega), es, Nat.mod_eq_of_lt (show _ < 2 ^ 7 from c), eq, va, Int.toNat_natCast]
    exact ⟨rfl, by rwa [es, Nat.mod_eq_of_lt (show _ < 2 ^ 7 from c), eq, va] at pos⟩
  · rw [if_neg c, if_neg (by omega)]; exact ⟨rfl, by decide, by decide⟩

attribute [local irreducible] number Mldsa.read in
/-- The coin is 1 or 0. -/
theorem coin_spec {f i} (d) (h : Gives d f i) (e : I128) (he : 0 ≤ e.val) : relation.signed.coin d e ⦃ x d' => x.val ≤ 1 ∧ Gives d' f (i + 32) ∧
    (x.val = 1 ↔ (∀ j : ℕ, j < 128 → (j : ℤ) < e.val / 2 ^ 100 → ¬ (number (read f i 16)).testBit j) ∧
      (number (read f (i + 16) 16) / 2 ^ 8 : ℕ) < power (e.val % 2 ^ 100)) ⦄ := by
  unfold relation.signed.coin
  have c := chance_val; have x := exponent_val
  have be := Glaze.Fx.bnd e
  step as ⟨w, ew⟩
  have vw : (IScalar.cast .I64 w).val = e.val / 2 ^ 100 := by
    rw [IScalar.cast_val_eq, ew, x, shr_eq]; exact bmod_id' (n := 63) (by omega)
  simp only [lift, bind_tc_ok]
  generalize IScalar.cast .I64 w = whole at vw
  step with wide_spec d h as ⟨bits, d1, eb, g1⟩
  have loop : relation.signed.coin_loop ⟨0#i32, 128#i32⟩ whole bits 0#u64 ⦃ s => s.val ≤ 1 ∧
      (s.val = 0 ↔ ∀ j : ℕ, j < 128 → (j : ℤ) < whole.val → ¬ bits.val.testBit j) ⦄ := by
    unfold relation.signed.coin_loop
    refine signed_loop signed32 _ (fun k s => s.val ≤ 1 ∧ (s.val = 0 ↔ ∀ j : ℕ, j < k → (j : ℤ) < whole.val → ¬ bits.val.testBit j)) _ _ _ 128 rfl rfl _
      (by simp) ?_ ?_
    · rintro i k it it' s hi hk e ⟨s1, s2⟩
      simp only [relation.signed.coin_loop.body, e, bind_tc_ok, lift]
      step as ⟨u, eu⟩
      have sb := sub64 (IScalar.cast .I64 i) whole (by rw [cast64, abs_lt]; omega)
      step as ⟨m, em⟩
      have vm : m.val = if (k : ℤ) < whole.val then -1 else 0 := by
        rw [em, shr_sign _ rfl, sb, cast64, hi]; simp
      simp only [core.hint.black_box, bind_tc_ok]
      have mk := (mask_of_sign vm .U64).and_right (UScalar.cast .U64 u &&& 1#u64)
      have lo : (UScalar.cast .U64 u &&& 1#u64).val = if bits.val.testBit k then 1 else 0 := by
        rw [and_low (k := 1) rfl, Glaze.Fx.c64, eu, Nat.mod_mod_of_dvd _ (by norm_num), show i.val.toNat = k by simp [hi],
          Nat.shiftRight_eq_div_pow, pow_one, Glaze.Argument.bit_eq]
      rw [lo] at mk
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [UScalar.val_or, mk]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 s1 with z | z <;> rw [z] <;> split_ifs <;> decide
      · rw [or_zero, mk, s2]
        constructor
        · rintro ⟨p, q⟩ j hj hw
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
          · exact p j c hw
          · simpa [hw] using q
        · intro p
          refine ⟨fun j hj => p j (by omega), ?_⟩
          split_ifs with c1 c2
          · exact absurd c2 (p k (by omega) c1)
          all_goals rfl
    · rintro it it' s e h
      simp only [relation.signed.coin_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with loop as ⟨set, s1, s2⟩
  step with wide_spec d1 g1 as ⟨y, d2, ey, g2⟩
  step as ⟨n, en⟩
  step as ⟨z, ez⟩
  step as ⟨o, eo⟩
  have vo : o.val = 2 ^ 100 := by rw [eo, x, shl128 _ _ (by simp)]; simp
  step as ⟨p, ep⟩
  have va := and_low' e p (k := 100) (by simp) (by omega)
  step with power_spec _ (by rw [va]; omega) as ⟨q, eq, q1, q2⟩
  have vz : z.val = y.val / 2 ^ 8 := by rw [ez, en, c, Nat.shiftRight_eq_div_pow]
  have ly := Glaze.Fx.lt128 y
  have vh : (UScalar.hcast .I128 z).val = z.val := by rw [Glaze.Fx.hcastI, Glaze.Fx.bmod128 (by rw [abs_lt]; omega)]
  have sb := sub128 (UScalar.hcast .I128 z) q (by rw [vh, abs_lt]; omega)
  step as ⟨b, eb'⟩
  have vb : b.val = if (z.val : ℤ) < q.val then -1 else 0 := by
    rw [eb', shr_sign _ rfl, sb, vh]; simp
  have mk := (mask_of_sign vb .U64).and_left 1#u64
  have nt : (IScalar.hcast .U64 b &&& 1#u64 &&& ~~~set).val = if (z.val : ℤ) < q.val ∧ set.val = 0 then 1 else 0 := by
    rw [UScalar.val_and, mk]
    have : (~~~set).val = 2 ^ 64 - 1 - set.val := by
      show (~~~set.bv).toNat = _; rw [BitVec.toNat_not]; rfl
    rw [this]
    by_cases c1 : (z.val : ℤ) < q.val <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 s1 with z | z <;> rw [z] <;> simp only [c1] <;> decide
  refine ⟨by rw [nt]; split <;> omega, by simpa [Nat.add_assoc] using g2, ?_⟩
  rw [nt, ← vw, ← eb, ← s2, ← ey, ← vz, ← va, ← eq]
  by_cases c1 : (z.val : ℤ) < q.val <;> by_cases c2 : set.val = 0 <;> simp only [c1, c2] <;> decide


end Refine.GlazeSamples.Score.Sig
