import Refine.GlazeJoined.Proof.Gates.Defs
import Refine.Glaze.Proof.Comb
import Refine.GlazeProof.Proof.Field
/-! # The constants of src/gates.rs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.JoinedGates.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_joined Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.Joined.OnEngine
open _root_.Glaze.Game.Joined.OnEngine.Sign _root_.Glaze.Game.Joined.OnEngine.Fresh

theorem signs_eq (p : ℕ → Bool) (n : ℕ) :
    ∏ i ∈ range n, (if p i then (-1 : Fp) else 1) = if ((List.range n).filter p).length % 2 = 1 then -1 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prod_range_succ, ih, List.range_succ, List.filter_append, List.length_append]
    cases h : p n <;> rcases Nat.mod_two_eq_zero_or_one ((List.range n).filter p).length with e | e <;> simp [h, e, Nat.add_mod]
theorem parity {s m : ℕ} (hm : m ≤ 7) (hs : s < 2 ^ m) (j : ℕ) : ∏ i ∈ range m, (if s.testBit i ∧ ¬ j.testBit i then (-1 : Fp) else 1) =
    if ((List.range 64).filter fun i => s.testBit i && !j.testBit i).length % 2 = 1 then -1 else 1 := by
  rw [← signs_eq, ← prod_subset (range_subset_range.2 (show m ≤ 64 by omega)) fun i _ hi => if_neg (by
    rw [Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) (by simpa using hi : m ≤ i)))]; simp)]
  exact prod_congr rfl fun _ _ => if_congr (by simp) rfl rfl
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
variable [X : glaze_joined.Ext]
theorem table_sum {tb : Slice U64} {T : List ℕ} (hT : nats tb.val = T) (lt : ∀ x ∈ T, x < 2 ^ 40) {m : ℕ} (hm : m ≤ 7) {s : Usize} (hs : s.val < 2 ^ m) :
    gates.coefficients_loop0_loop0 ⟨0#usize, tb.len⟩ tb s moulin_core.field.Fp.ZERO ⦃ y => Word y (∑ J ∈ range T.length,
      (T.getD J 0 : Fp) * ∏ i ∈ range m, if s.val.testBit i ∧ ¬ J.testBit i then -1 else 1) ⦄ := by
  let f (J : ℕ) : Fp := (T.getD J 0 : Fp) * ∏ i ∈ range m, if s.val.testBit i ∧ ¬ J.testBit i then -1 else 1
  have len : tb.val.length = T.length := by rw [← hT, nats, List.length_map]
  have : 2 ^ m ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hm
  unfold gates.coefficients_loop0_loop0
  refine index_loop _ (fun k y => Word y (∑ J ∈ range k, f J)) _ _ _ _ (by simp) fp_zero ?_ ?_
  · intro j it it' y hj e hy
    have hj : j.val < tb.val.length := by simpa using hj
    simp only [gates.coefficients_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨c, hc⟩
    step as ⟨o, ho⟩
    step as ⟨x, hx⟩
    have ex : x.val = T.getD j.val 0 := by rw [← hT, hx, nats, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    have : x.val < 2 ^ 40 := lt _ (by rw [ex, List.getD_eq_getElem _ _ (len ▸ hj)]; exact List.getElem_mem _)
    refine spec_bind (signed (by omega)) fun z hz => ?_
    have sign : (∏ i ∈ range m, if s.val.testBit i ∧ ¬ j.val.testBit i then -1 else 1 : Fp) = if o = 1#u32 then -1 else 1 := by
      rw [parity hm hs, ← funext (mask_bits (j := j) (s := s) (by omega)), ← hc, ← ho]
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
    simp only [gates.coefficients_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [show tb.len.val = T.length from len] at hy⟩
theorem coefficients_spec {tb : Slice U64} (w : Bool) (hT : nats tb.val = if w then Glaze.combIntegers else Glaze.Game.Joined.shortComb) :
    gates.coefficients tb ⦃ a => Fps a.val (2 ^ (6 + w.toNat)) (coef w) ⦄ := by
  generalize hT' : (if w then Glaze.combIntegers else Glaze.Game.Joined.shortComb) = T at hT
  have facts : T.length = 2 ^ (6 + w.toNat) ∧ T.length ≤ 128 ∧ ∀ x ∈ T, x < 2 ^ 40 := by rw [← hT']; cases w <;> decide +kernel
  have len : tb.len.val = T.length := by rw [← hT, nats, List.length_map]; rfl
  have big := usize_big
  unfold gates.coefficients gates.coefficients_loop0
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (signed (by omega)) fun a ha => spec_bind (fp_inv ha) fun b hb => ?_
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => Fps y.val k (coef w)) _ _ _ _ (by simp) ⟨rfl, nofun⟩ ?_ ?_
  · intro s it it' y hs e hy
    rw [len, facts.1] at hs
    simp only [gates.coefficients_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (table_sum hT facts.2.2 (by have := w.toNat_le; omega) hs) fun u hu => spec_bind (fp_mul hu hb) fun v hv => ?_
    refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hy.1]; omega)) fun z hz => spec.ret ⟨z, rfl, by simp [hz, hy.1], fun j hj => ?_⟩
    rw [hz]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [prefix_get (List.prefix_append ..) (hy.1 ▸ c)]; exact hy.2 j c
    · have : Word v (coef w s.val) := hv.congr (by rw [coef, hT', len, facts.1, mul_comm, Nat.cast_pow, Nat.cast_ofNat])
      simpa [← hy.1] using this
  · intro it it' y e hy
    simp only [gates.coefficients_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [len, facts.1] at hy⟩
theorem table_spec {i : Usize} {w : Bool} (hi : i.val = 6 + w.toNat) : gates.of_index i ⦃ a => Fps a.val (2 ^ (6 + w.toNat)) (coef w) ⦄ := by
  unfold gates.of_index
  simp only [Std.lift, bind_tc_ok]
  cases w
  · rw [if_pos (UScalar.eq_of_val_eq hi)]
    exact coefficients_spec false (by rw [Array.val_to_slice]; unfold gates.COMB_64; decide +kernel)
  · rw [if_neg fun q => by rw [q] at hi; cases hi]
    exact coefficients_spec true (by rw [Array.val_to_slice]; exact Glaze.Cm.table)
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
end Refine.JoinedGates.Prog
