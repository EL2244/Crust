import Refine.GlazeEngine.Proof.Defs
import Refine.Glaze.Proof.Comb
import Refine.GlazeProof.Proof.Field
/-! # The constants of src/gates.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

theorem signs_eq (p : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ range n, (if p i then (-1 : Fp) else 1) = if ((List.range n).filter p).length % 2 = 1 then -1 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : p n <;> rcases Nat.mod_two_eq_zero_or_one ((List.range n).filter p).length with e | e <;> simp [h, e, Nat.add_mod]
theorem parity {s : ℕ} (hs : s < 128) (j : ℕ) : ∏ i ∈ range 7, (if s.testBit i ∧ ¬ j.testBit i then (-1 : Fp) else 1) =
    if ((List.range 64).filter fun i => s.testBit i && !j.testBit i).length % 2 = 1 then -1 else 1 := by
  rw [← signs_eq, ← prod_subset (range_subset_range.2 (show 7 ≤ 64 by decide)) fun i _ hi => if_neg (by
    rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) (by simpa using hi : 7 ≤ i)))]; simp)]
  exact prod_congr rfl fun _ _ => if_congr (by simp) rfl rfl
theorem comb_lt : ∀ j < 128, Glaze.combIntegers.getD j 0 < 2 ^ 40 := by decide +kernel
theorem signed {ty : UScalarTy} {x : UScalar ty} (h : x.val < 2 ^ 63) :
    moulin_core.field.Fp.from_i64 (UScalar.hcast .I64 x) ⦃ y => Word y (x.val : Fp) ⦄ := by
  have := (spec_ok _).1 (UScalar.hcast_inBounds_spec .I64 x (by scalar_tac))
  exact spec_mono (fp_from_i64 _) fun _ h => by rwa [this, Int.cast_natCast] at h
theorem mask_bits {j s : Usize} (hs : s.val < 128) (i : ℕ) :
    (UScalar.cast .U64 (~~~j &&& s)).val.testBit i = (s.val.testBit i && !j.val.testBit i) := by
  have le : (~~~j &&& s).val ≤ s.val := by rw [UScalar.val_and]; exact Nat.and_le_right
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega), UScalar.val_and, Nat.testBit_and, Bool.and_comm]
  by_cases hi : i < 7
  · have : (~~~j.bv).getLsbD i = !j.bv.getLsbD i := by
      rw [BitVec.getLsbD_not, decide_eq_true, Bool.true_and]
      rcases System.Platform.numBits_eq with e | e <;> simp only [e] <;> omega
    exact congrArg _ this
  · rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) (not_lt.1 hi))), Bool.false_and, Bool.false_and]
variable [X : glaze_engine.Ext]
theorem table_sum {s : Usize} (hs : s.val < 128) :
    gates.table_coefficients_loop0_loop0 ⟨0#usize, 128#usize⟩ s moulin_core.field.Fp.ZERO ⦃ y => Word y (coef s.val * 128) ⦄ := by
  let f (J : ℕ) : Fp := (Glaze.combIntegers.getD J 0 : Fp) * ∏ i ∈ range 7, if s.val.testBit i ∧ ¬ J.testBit i then -1 else 1
  unfold gates.table_coefficients_loop0_loop0
  refine index_loop _ (fun k y => Word y (∑ J ∈ range k, f J)) _ _ _ _ (by simp) fp_zero ?_ ?_
  · intro j it it' y hj e hy
    have hj : j.val < 128 := by simpa using hj
    simp only [gates.table_coefficients_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨c, hc⟩
    step as ⟨o, ho⟩
    step as ⟨x, hx⟩
    have ex : x.val = Glaze.combIntegers.getD j.val 0 := by
      rw [← Glaze.Cm.table, hx, nats, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    refine spec_bind (signed (by have := comb_lt _ hj; omega)) fun z hz => ?_
    have sign : (∏ i ∈ range 7, if s.val.testBit i ∧ ¬ j.val.testBit i then -1 else 1 : Fp) = if o = 1#u32 then -1 else 1 := by
      rw [parity hs, ← funext (mask_bits (j := j) hs), ← hc, ← ho]
      exact if_congr (by rw [UScalar.eq_equiv]; rfl) rfl rfl
    rw [ex] at hz
    split
    · refine spec_bind (fp_sub hy hz) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [sum_range_succ, f]
      rwa [sign, if_pos ‹_›, mul_neg_one, ← sub_eq_add_neg]
    · refine spec_bind (fp_add hy hz) fun v hv => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [sum_range_succ, f]
      rwa [sign, if_neg ‹_›, mul_one]
  · intro it it' y e hy
    simp only [gates.table_coefficients_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [coef, mul_comm, mul_inv_cancel_left₀ (by decide)]⟩
theorem table_spec (_ : Wide) : gates.table_coefficients ⦃ a => Fps a.val 128 coef ⦄ := by
  unfold gates.table_coefficients gates.table_coefficients_loop0
  refine spec_bind (fp_from_i64 _) fun a ha => spec_bind (fp_inv ha) fun b hb => ?_
  refine index_loop _ (fun k (y : Std.Array U64 128#usize) => ∀ i < k, Word y.val[i]! (coef i)) _ _ _ _ (by simp) nofun ?_ ?_
  · intro s it it' y hs e hy
    have hs : s.val < 128 := by simpa using hs
    simp only [gates.table_coefficients_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (table_sum hs) fun u hu => spec_bind (fp_mul hu hb) fun v hv => ?_
    step as ⟨z, hz⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [hz, Std.Array.set_val_eq, get_set]
    split_ifs with c
    · rw [← c.1]
      exact hv.congr (by rw [mul_assoc, show ((128#i64).val : Fp) = 128 from rfl, mul_inv_cancel₀ (by decide), mul_one])
    · exact hy i (by simp at c; omega)
  · intro it it' y e hy
    simp only [gates.table_coefficients_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simp, hy⟩
omit X in
theorem units_spec : glaze.params.UNITS_PER_LN2 ⦃ i => i.val = 3 * 2 ^ 37 ⦄ := by
  unfold glaze.params.UNITS_PER_LN2
  step as ⟨i, hi⟩
  rw [hi, U64.size, U64.numBits]; decide
theorem unit_word {i : U64} (h : i.val = 3 * 2 ^ 37) :
    moulin_core.field.Fp.from_i64 (UScalar.hcast .I64 i) ⦃ u => Word u (3 * 2 ^ 37 : Fp) ⦄ :=
  spec_mono (signed (by omega)) fun _ e => by rwa [h, Nat.cast_mul, Nat.cast_pow] at e
theorem unit_spec : (do let i ← glaze.params.UNITS_PER_LN2; let j ← lift (UScalar.hcast .I64 i); moulin_core.field.Fp.from_i64 j) ⦃ u =>
    Word u (3 * 2 ^ 37 : Fp) ⦄ := 
  spec_bind units_spec fun _ h => by simp only [Std.lift, bind_tc_ok]; exact unit_word h
theorem top_spec {n : Usize} {far : U64} (hn : n.val ≤ 23) (hf : far.val < Moulin.P) :
    gates.top n far ⦃ t => Word t ((far.val : Fp) / (3 * 2 ^ 37) - (n.val : Fp)) ⦄ := by
  unfold gates.top
  simp only [Std.lift, bind_tc_ok]
  exact spec_bind units_spec fun _ h => spec_bind (unit_word h) fun _ hu => spec_bind (signed (by simp only [Moulin.P] at hf; omega)) fun _ ha =>
    spec_bind (fp_inv hu) fun _ hb => spec_bind (fp_mul ha hb) fun _ hc => spec_bind (signed (by omega)) fun _ hd =>
      spec_mono (fp_sub hc hd) fun _ e => by rwa [div_eq_mul_inv]
theorem moved_spec {x : U64} {v : Fp} (h : Word x v) : gates.moved x ⦃ y => Glaze.Canon y ∧ Glaze.fp y = v ⦄ := by
  unfold gates.moved
  rw [fp_value, bind_tc_ok]
  exact spec_mono (Glaze.new_spec x) fun _ e => ⟨e.1, by rw [e.2, h, ZMod.natCast_zmod_val]⟩
end Refine.GlazeEngine.Prog
