import Refine.PingoHelped.Proof.Ahead.Defs
import Refine.Pingo.Proof.Engine.Ext
import Refine.Pingo.Proof.Engine.Draw.Planes
/-! # Helpers ahead: the second field -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow Rust.Scalar
open pingo.engine (ext.Ext)
open Refine.Pingo.Eng (extVal poly plane planes bitE wd getA updA getS addU subU mulU lit15 lit8 up_loop)
variable {Γ : Family}

variable (τ : Tower)
namespace Bn
theorem val_eq (x : binary.Big) : bigVal τ x = extVal τ x := by
  rw [extVal, ← Eng.value_pack τ fun c _ => U32.lt_succ_max _, bigVal]
  congr 1
  have hl := Eng.len8 x
  generalize x.val = l at hl
  match l, hl with
  | [a, b, c, d, e, f, g, h], _ => simp [nats, Nat.ofDigits_cons, Eng.pack]
theorem zero_eq : binary.Big.ZERO = engine.ext.Ext.ZERO := by with_unfolding_all rfl
theorem plus_eq : @binary.Big.plus = @engine.ext.Ext.plus := rfl
theorem double_eq : @binary.Big.double = @engine.ext.Ext.double := rfl
theorem decode_eq : @binary.Big.decode = @engine.ext.Ext.decode := rfl
theorem words_eq : @binary.Big.of_words = @engine.ext.Ext.of_words := rfl
theorem scale_eq (x a) : binary.Big.scale x a = engine.ext.Ext.scale x a := by
  unfold binary.Big.scale engine.ext.Ext.scale; rw [zero_eq]; rfl
theorem clmul_eq : @binary.clmul = @engine.ext.clmul := by with_unfolding_all rfl
theorem mul_eq : @binary.mul = @engine.small.mul := by
  have : @binary.mul_loop.body = @engine.small.mul_loop.body := by
    funext b it o a
    simp only [binary.mul_loop.body, engine.small.mul_loop.body, engine.small.double, bind_assoc, lift, bind_tc_ok]
    rfl
  unfold binary.mul binary.mul_loop engine.small.mul engine.small.mul_loop
  rw [this]
theorem inverse_eq : @binary.inverse = @engine.small.inverse := by
  unfold binary.inverse binary.inverse_loop binary.inverse_loop.body engine.small.inverse engine.small.inverse_loop engine.small.inverse_loop.body
  rw [mul_eq]; rfl
theorem mul_spec (a b : U8) : binary.mul a b ⦃ r => τ.byte r.val = τ.byte a.val * τ.byte b.val ⦄ := mul_eq ▸ Eng.mul_spec τ a b
theorem inverse_spec (a : U8) : binary.inverse a ⦃ r => τ.byte r.val = (τ.byte a.val)⁻¹ ⦄ := inverse_eq ▸ Eng.inverse_spec τ a
theorem double_spec (x) : binary.Big.double x ⦃ r => bigVal τ r = τ.z * bigVal τ x ⦄ := by
  simp only [val_eq, double_eq]; exact Eng.ext_double_spec τ x
theorem words_spec (w : Slice U64) (h : 4 ≤ w.length) :
    binary.Big.of_words w ⦃ r => bigVal τ r = valueOf τ.z τ.Z (Nat.ofDigits (2 ^ 64) (nats (w.val.take 4))) ⦄ := by
  simp only [val_eq, words_eq]; exact Eng.of_words_spec τ w h

abbrev Rows := Std.Array U64 15#usize
/-- The sum of z^c times the first n rows. -/
def rows (p : Rows) (n : ℕ) : τ.E := ∑ c ∈ Finset.range n, τ.z ^ c * poly τ (wd p.val c)
def Below (p : Rows) (B : ℕ) : Prop := ∀ c < 15, wd p.val c < 2 ^ B
/-- v is added into row c. -/
def xo (p : Rows) (c : Usize) (v : U64) : Rows := p.set c (p.val[c.val]! ^^^ v)
theorem wd_xo (p : Rows) (c : Usize) (hc : c.val < 15) (v) (d : ℕ) : wd (xo p c v).val d = if d = c.val then wd p.val c.val ^^^ v.val else wd p.val d := by
  rw [xo, Array.set_val_eq, Eng.wd_set _ _ _ _ (by have : p.val.length = 15 := p.property; omega), UScalar.val_xor]; rfl
theorem rows_xo (p : Rows) (c : Usize) (hc : c.val < 15) (v) (n : ℕ) :
    rows τ (xo p c v) n = rows τ p n + if c.val < n then τ.z ^ c.val * poly τ v.val else 0 := by
  have e (d) : poly τ (wd (xo p c v).val d) = poly τ (wd p.val d) + if d = c.val then poly τ v.val else 0 := by
    rw [wd_xo p c hc]; split_ifs with h
    · rw [Eng.poly_xor, h]
    · simp
  simp only [rows, e, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range]
theorem Below.xo {p : Rows} {B} (h : Below p B) (c : Usize) (hc : c.val < 15) (v : U64) (hv : v.val < 2 ^ B) : Below (xo p c v) B := fun d hd => by
  rw [wd_xo p c hc]; split_ifs with e
  exacts [Nat.xor_lt_two_pow (h _ hc) hv, h _ hd]
theorem rows_rep (n : ℕ) (hn : n ≤ 15) : rows τ (Array.repeat 15#usize 0#u64) n = 0 :=
  Finset.sum_eq_zero fun c hc => by rw [wd, Sq.rep_get _ _ (by simp at hc ⊢; omega)]; simp [Eng.poly_zero]

theorem lower_spec (p : Rows) : binary.lower p ⦃ r => rows τ r 8 = rows τ p 15 ∧ ∀ B, Below p B → Below r B ⦄ := by
  unfold binary.lower binary.lower_loop
  refine index_loop _ (fun n (q : Rows) => rows τ q (15 - n) = rows τ p 15 ∧ ∀ B, Below p B → Below q B) _ _ _ _ (by simp) ⟨rfl, fun _ h => h⟩ ?_ ?_
  · intro i it it' q hi e ⟨h1, h2⟩
    replace hi : i.val < 7 := hi
    obtain ⟨c, e0, v0⟩ := subU 14#usize i (by simp; omega)
    replace v0 : c.val = 14 - i.val := v0
    obtain ⟨i1, e1, v1⟩ := subU c 8#usize (by simp; omega)
    obtain ⟨i2, e2, v2⟩ := subU c 7#usize (by simp; omega)
    obtain ⟨i3, e3, v3⟩ := subU c 5#usize (by simp; omega)
    obtain ⟨i4, e4, v4⟩ := subU c 4#usize (by simp; omega)
    replace v1 : i1.val = c.val - 8 := v1
    replace v2 : i2.val = c.val - 7 := v2
    replace v3 : i3.val = c.val - 5 := v3
    replace v4 : i4.val = c.val - 4 := v4
    simp (disch := (rw [lit15]; omega)) only [binary.lower_loop.body, e, bind_tc_ok, e0, e1, e2, e3, e4, getA, updA, lift, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    let q1 := xo q i1 q.val[c.val]!
    let q2 := xo q1 i2 q1.val[c.val]!
    let q3 := xo q2 i3 q2.val[c.val]!
    have a1 : wd q1.val c.val = wd q.val c.val := by rw [wd_xo _ _ (by omega), if_neg (by omega)]
    have a2 : wd q2.val c.val = wd q.val c.val := by rw [wd_xo _ _ (by omega), if_neg (by omega), a1]
    have a3 : wd q3.val c.val = wd q.val c.val := by rw [wd_xo _ _ (by omega), if_neg (by omega), a2]
    show rows τ (xo q3 i4 q3.val[c.val]!) _ = _ ∧ ∀ B, _ → Below (xo q3 i4 q3.val[c.val]!) B
    refine ⟨?_, fun B hB => ?_⟩
    · rw [← h1, show 15 - i.val = c.val + 1 by omega, show 15 - (i.val + 1) = c.val by omega, rows_xo τ _ _ (by omega), rows_xo τ _ _ (by omega),
        rows_xo τ _ _ (by omega), rows_xo τ _ _ (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega),
        show (q3.val[c.val]!).val = _ from a3, show (q2.val[c.val]!).val = _ from a2, show (q1.val[c.val]!).val = _ from a1, rows, rows, Finset.sum_range_succ]
      obtain ⟨d, hd⟩ : ∃ d, c.val = d + 8 := ⟨c.val - 8, by omega⟩
      rw [show i1.val = d by omega, show i2.val = d + 1 by omega, show i3.val = d + 3 by omega, show i4.val = d + 4 by omega,
        show (q.val[c.val]!).val = wd q.val c.val from rfl]
      generalize poly τ (wd q.val c.val) = x
      generalize ∑ j ∈ Finset.range c.val, τ.z ^ j * poly τ (wd q.val j) = y
      rw [hd]
      linear_combination -(τ.z ^ d * x) * τ.small
    · have b1 : Below q1 B := (h2 B hB).xo _ (by omega) _ (h2 B hB _ (by omega))
      have b2 : Below q2 B := b1.xo _ (by omega) _ (b1 _ (by omega))
      have b3 : Below q3 B := b2.xo _ (by omega) _ (b2 _ (by omega))
      exact b3.xo _ (by omega) _ (b3 _ (by omega))
  · intro it it' q e h
    simp only [binary.lower_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
/-- One pass of W^32 = W^3 + z W + z^2. -/
theorem pass_spec (all : Rows) (B : ℕ) (hB : 32 ≤ B) (h : ∀ c < 15, wd all.val c / 2 ^ 32 * 8 < 2 ^ B) :
    binary.Big.times_loop1_loop0 ⟨0#usize, 8#usize⟩ all (Array.repeat 15#usize 0#u64) ⦃ r => rows τ r 15 = rows τ all 8 ∧ Below r B ⦄ := by
  unfold binary.Big.times_loop1_loop0
  refine index_loop _ (fun j (q : Rows) => rows τ q 15 = rows τ all j ∧ Below q B) _ _ _ _ (by simp)
    ⟨by rw [rows_rep τ _ le_rfl]; simp [rows], fun c hc => by rw [wd, Sq.rep_get _ _ hc]; exact Nat.two_pow_pos B⟩ ?_ ?_
  · intro c it it' q hc e ⟨h1, h2⟩
    replace hc : c.val < 8 := hc
    obtain ⟨i1, e1, v1⟩ := addU c 1#usize (by simp; omega)
    obtain ⟨i2, e2, v2⟩ := addU c 2#usize (by simp; omega)
    replace v1 : i1.val = c.val + 1 := v1
    replace v2 : i2.val = c.val + 2 := v2
    have hx := h c.val (by omega)
    unfold wd at hx
    generalize ex : all.val[c.val]! = x at hx
    have xl : x.val < 2 ^ 64 := U64.lt_succ_max _
    obtain ⟨hi, e3, v3, -⟩ := spec_imp_exists (U64.ShiftRight_IScalar_spec x 32#i32 (by decide) (by decide))
    obtain ⟨s3, e4, v4, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec hi 3#i32 (by decide) (by decide))
    obtain ⟨s1, e5, v5, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec hi 1#i32 (by decide) (by decide))
    replace v3 : hi.val = x.val / 2 ^ 32 := by rw [v3, Nat.shiftRight_eq_div_pow]; rfl
    replace v4 : s3.val = hi.val * 2 ^ 3 := by
      rw [v4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
    replace v5 : s1.val = hi.val * 2 ^ 1 := by
      rw [v5, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; omega)
    have v6 : (x &&& 4294967295#u64).val = x.val % 2 ^ 32 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
    simp (disch := (rw [lit15]; omega)) only [binary.Big.times_loop1_loop0.body, e, bind_tc_ok, e1, e2, ex, e3, e4, e5, getA, updA, lift,
      uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    have pB : 2 ^ 32 ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB
    show rows τ (xo (xo (xo q c ((x &&& 4294967295#u64) ^^^ s3)) i1 s1) i2 hi) 15 = _ ∧ Below (xo (xo (xo q c ((x &&& 4294967295#u64) ^^^ s3)) i1 s1) i2 hi) B
    refine ⟨?_, ((h2.xo _ (by omega) _ ?_).xo _ (by omega) _ (by omega)).xo _ (by omega) _ (by omega)⟩
    · rw [rows_xo τ _ _ (by omega), rows_xo τ _ _ (by omega), rows_xo τ _ _ (by omega), h1, if_pos (by omega), if_pos (by omega), if_pos (by omega),
        UScalar.val_xor, Eng.poly_xor, v6, v4, v5, Eng.poly_shift τ (by omega) _ (by omega), Eng.poly_shift τ (by omega) _ (by omega), rows, rows,
        Finset.sum_range_succ, wd, ex, Eng.poly_split τ x.val xl, ← v3, v1, v2, τ.wide]
      ring
    · rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (by omega) (by omega)
  · intro it it' q e h
    simp only [binary.Big.times_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem twice_spec (all : Rows) : binary.Big.times_loop1 ⟨0#i32, 2#i32⟩ all ⦃ r => rows τ r 8 = rows τ all 8 ∧ Below r 32 ⦄ := by
  unfold binary.Big.times_loop1
  refine up_loop _ (fun j (q : Rows) => rows τ q 8 = rows τ all 8 ∧ Below q (if j = 0 then 64 else if j = 1 then 35 else 32)) _ _ 2 rfl _
    ⟨rfl, fun _ _ => U64.lt_succ_max _⟩ ?_ ?_
  · intro j i it it' q hj _ e ⟨h1, h2⟩
    simp only [binary.Big.times_loop1.body, e, bind_tc_ok]
    step with pass_spec τ q (if j = 0 then 35 else 32) (by split_ifs <;> omega) (by
      intro c hc; have := h2 c hc
      interval_cases j <;> simp only [if_true, one_ne_zero, if_false] at this ⊢ <;> omega) as ⟨u, g1, g2⟩
    step with lower_spec τ u as ⟨v, g3, g4⟩
    refine ⟨_, rfl, by rw [g3, g1, h1], ?_⟩
    have := g4 _ g2
    interval_cases j <;> exact this
  · intro it it' q e h
    simp only [binary.Big.times_loop1.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
theorem products_spec (x y : binary.Big) : binary.Big.times_loop0 ⟨0#usize, 8#usize⟩ x y (Array.repeat 15#usize 0#u64) ⦃ r =>
    rows τ r 15 = extVal τ x * extVal τ y ⦄ := by
  let a (c : ℕ) := τ.z ^ c * plane τ (x.val[c]!).val
  let b (c : ℕ) := τ.z ^ c * plane τ (y.val[c]!).val
  have inner (i : Usize) (hi : i.val < 8) (o : Rows) : binary.Big.times_loop0_loop0 ⟨0#usize, 8#usize⟩ x y o i ⦃ x' y' r =>
      x' = x ∧ y' = y ∧ rows τ r 15 = rows τ o 15 + a i.val * extVal τ y ⦄ := by
    unfold binary.Big.times_loop0_loop0
    refine index_loop _ (fun j (q : binary.Big × binary.Big × Rows) => q.1 = x ∧ q.2.1 = y ∧
      rows τ q.2.2 15 = rows τ o 15 + a i.val * ∑ c ∈ Finset.range j, b c) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro j it it' ⟨_, _, q⟩ hj e ⟨rfl, rfl, g⟩
      replace hj : j.val < 8 := hj
      obtain ⟨k, e1, v1⟩ := addU i j (by omega)
      simp (disch := (rw [lit8]; omega)) only [binary.Big.times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, getA, clmul_eq]
      step with Eng.clmul_spec τ as ⟨c, hc⟩
      simp (disch := (rw [lit15]; omega)) only [e1, getA, updA, lift, bind_tc_ok, spec_ok]
      refine ⟨_, rfl, rfl, rfl, ?_⟩
      show rows τ (xo q k c) 15 = _
      dsimp only at g
      rw [rows_xo τ _ _ (by omega), if_pos (by omega), g, hc, v1, Finset.sum_range_succ]
      simp only [a, b]; ring
    · rintro it it' ⟨_, _, q⟩ e ⟨rfl, rfl, g⟩
      simp only [binary.Big.times_loop0_loop0.body, e, bind_tc_ok]
      exact ⟨_, rfl, rfl, rfl, g⟩
  unfold binary.Big.times_loop0
  refine index_loop _ (fun j (q : binary.Big × binary.Big × Rows) => q.1 = x ∧ q.2.1 = y ∧
    rows τ q.2.2 15 = (∑ c ∈ Finset.range j, a c) * extVal τ y) _ _ _ _ (by simp) ⟨rfl, rfl, by simpa using rows_rep τ 15 le_rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, _, q⟩ hi e ⟨rfl, rfl, g⟩
    simp only [binary.Big.times_loop0.body, e, bind_tc_ok]
    step with inner i hi q as ⟨x', y', r, g1, g2, g3⟩
    dsimp only at g
    exact ⟨_, rfl, g1, g2, by dsimp only; rw [g3, g, Finset.sum_range_succ, add_mul]⟩
  · rintro it it' ⟨_, _, q⟩ e ⟨rfl, rfl, g⟩
    simp only [binary.Big.times_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, g⟩
theorem cast_spec (all : Rows) (out) : binary.Big.times_loop2 ⟨0#usize, 8#usize⟩ all out ⦃ r => ∀ c < 8, (r.val[c]!).val = wd all.val c % 2 ^ 32 ⦄ := by
  unfold binary.Big.times_loop2
  refine index_loop _ (fun j (q : Std.Array U32 8#usize) => ∀ c < j, (q.val[c]!).val = wd all.val c % 2 ^ 32) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' q hc e h
    replace hc : c.val < 8 := hc
    simp (disch := first | (rw [lit8]; omega) | (rw [lit15]; omega)) only [binary.Big.times_loop2.body, e, bind_tc_ok, getA, updA, lift,
      uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, fun d hd => ?_⟩
    rw [Eng.set8 _ _ hc]; split_ifs with s
    · rw [UScalar.cast_val_eq, s]; rfl
    · exact h d (by omega)
  · intro it it' q e h
    simp only [binary.Big.times_loop2.body, e, bind_tc_ok]
    exact ⟨_, rfl, h⟩
/-- The bits of the number that bitsIn reads. -/
theorem bits_bit (x : List ℕ) (n j : ℕ) : (∑ p ∈ Finset.range n, x[p]! % 2 ^ 13 * 2 ^ (13 * p)).testBit j =
    (decide (j / 13 < n) && x[j / 13]!.testBit (j % 13)) := by
  have lt (n) : ∑ p ∈ Finset.range n, x[p]! % 2 ^ 13 * 2 ^ (13 * p) < 2 ^ (13 * n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have : x[n]! % 2 ^ 13 < 2 ^ 13 := Nat.mod_lt _ (by norm_num)
      rw [Finset.sum_range_succ, mul_add, pow_add, mul_one]
      generalize x[n]! % 2 ^ 13 = y at *
      nlinarith [Nat.mul_le_mul_right (2 ^ (13 * n)) (Nat.succ_le_of_lt this)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm, mul_comm, Nat.testBit_two_pow_mul_add _ (lt n), ih]
    split_ifs with c
    · rw [decide_eq_true (show j / 13 < n by omega), decide_eq_true (show j / 13 < n + 1 by omega)]
    · rw [Nat.testBit_mod_two_pow]
      by_cases d : j / 13 = n
      · rw [decide_eq_true (show j - 13 * n < 13 by omega), decide_eq_true (show j / 13 < n + 1 by omega), d, show j - 13 * n = j % 13 by omega]
      · rw [decide_eq_false (show ¬ j - 13 * n < 13 by omega), decide_eq_false (show ¬ j / 13 < n + 1 by omega)]; rfl
end Bn
open Bn

theorem big_zero : bigVal τ binary.Big.ZERO = 0 := by rw [val_eq, zero_eq, Eng.ext_zero]
theorem plus_spec (x y) : binary.Big.plus x y ⦃ r => bigVal τ r = bigVal τ x + bigVal τ y ⦄ := by
  simp only [val_eq, plus_eq]; exact Eng.ext_plus_spec τ x y
theorem times_spec (x y) : binary.Big.times x y ⦃ r => bigVal τ r = bigVal τ x * bigVal τ y ⦄ := by
  unfold binary.Big.times
  step with products_spec τ x y as ⟨a1, h1⟩
  step with lower_spec τ a1 as ⟨a2, h2, _⟩
  step with twice_spec τ a2 as ⟨a3, h3, h4⟩
  step with cast_spec a3 as ⟨r, hr⟩
  rw [val_eq, val_eq, val_eq, ← h1, ← h2, ← h3, extVal, planes, Bn.rows]
  exact Finset.sum_congr rfl fun c hc => by
    have hc := Finset.mem_range.1 hc
    beta_reduce
    rw [hr c hc, Nat.mod_eq_of_lt (h4 c (by omega)), Eng.poly_plane τ (h4 c (by omega))]
theorem scale_spec (x a) : binary.Big.scale x a ⦃ r => bigVal τ r = τ.byte a.val * bigVal τ x ⦄ := by
  simp only [val_eq, scale_eq]; exact Eng.scale_spec τ x a
theorem encode_spec (x) : binary.Big.encode x ⦃ r => bytes r.val = τ.put (bigVal τ x) ⦄ := by
  unfold binary.Big.encode binary.Big.encode_loop
  refine index_loop _ (fun k (s : binary.Big × Std.Array U8 32#usize) => s.1 = x ∧ ∀ c < k, ∀ a < 32,
    (x.val[c]!).val.testBit a = (number ((bytes s.2.val).take (4 * k))).testBit (32 * c + a)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, o⟩ hi e ⟨rfl, h⟩
    replace hi : i.val < 8 := hi
    simp only [binary.Big.encode_loop.body, e, lift, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨t, ht⟩
    step as ⟨s, back, hs, hb, hk⟩
    rw [getA (M := 8#usize) _ i hi, bind_tc_ok]
    step as ⟨s2, h2⟩
    refine ⟨_, rfl, rfl, fun d hd a ha => ?_⟩
    dsimp only at h ⊢
    have l2 : s2.val.length = 4 := by rw [h2]; simp
    have lo : o.val.length = 32 := o.property
    have cut : (bytes (back s2).val).take (4 * (i.val + 1)) = (bytes o.val).take (4 * i.val) ++ le 4 (x.val[i.val]!).val := by
      rw [← u32_to_le, ← bytes_take, ← bytes_take, ← bytes_append, hk, hp, List.setSlice!,
        show min s2.val.length (o.val.length - 4 * i.val) = 4 by omega, List.take_of_length_le (l := s2.val) (by omega),
        List.take_append_of_le_length (by simp; omega), List.take_of_length_le (by simp; omega), h2, to_slice_val]
    have lb : ((bytes o.val).take (4 * i.val)).length = 4 * i.val := by simp; omega
    rw [cut, Eng.testBit_number]
    by_cases s : d = i.val
    · rw [List.getD_append_right _ _ _ _ (by omega), s, ← Eng.testBit_le 4 _ a (by omega), Eng.testBit_number, lb,
        show (32 * i.val + a) / 8 - 4 * i.val = a / 8 by omega, show (32 * i.val + a) % 8 = a % 8 by omega]
    · rw [List.getD_append _ _ _ _ (by omega), h d (by omega) a ha, Eng.testBit_number]
  · rintro it it' ⟨_, o⟩ e ⟨rfl, h⟩
    simp only [binary.Big.encode_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h
    rw [val_eq, extVal, Eng.planes_bits τ h, ← Tower.get, Eng.put_get τ _ (by simp)]
theorem decode_spec (b : Slice U8) (h : 32 ≤ b.length) : binary.Big.decode b ⦃ r => bigVal τ r = τ.get ((bytes b.val).take 32) ⦄ := by
  simp only [val_eq, decode_eq]; exact Eng.decode_spec τ b h
theorem of_bits_spec (v : Slice U16) (h : v.length ≤ 17) : binary.Big.of_bits v ⦃ r => bigVal τ r = bitsIn τ (nats v.val) ⦄ := by
  unfold binary.Big.of_bits binary.Big.of_bits_loop
  refine spec_bind (Pₘ := fun r => bigVal τ r = bitsIn τ (nats v.val)) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun n (q : Std.Array U32 8#usize) => ∀ c < 8, ∀ a < 32, (q.val[c]!).val.testBit a =
    (decide ((32 * c + a) / 13 < n) && (v.val[(32 * c + a) / 13]!).val.testBit ((32 * c + a) % 13))) _ _ _ _ (by simp)
    (fun c hc a _ => by rw [Sq.rep_get _ _ hc]; simp) ?_ ?_
  · intro i it it' q hi e g
    replace hi : i.val < v.val.length := by simpa using hi
    have hl : v.val.length ≤ 17 := h
    have b13 : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
    simp only [binary.Big.of_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨s, hs⟩
    rw [getS v i hi, bind_tc_ok]
    step as ⟨m, hm, _⟩
    have hm : m.val = 2 ^ 13 := by rw [hm, b13]; simp [U16.size, U16.numBits]
    step as ⟨k, hk⟩
    step as ⟨t, ht⟩
    step as ⟨x, hx, _⟩
    step as ⟨u, hu⟩
    rw [b13] at hs
    obtain ⟨w, e1, hw⟩ := addU u 1#usize (by simp; omega)
    replace hw : w.val = u.val + 1 := hw
    obtain ⟨y, e2, hy, -⟩ := spec_imp_exists (U64.ShiftRight_IScalar_spec x 32#i32 (by decide) (by decide))
    have e3 : s / 32#usize = ok u := by
      obtain ⟨u', e, h⟩ := spec_imp_exists (Usize.div_spec s (y := 32#usize) (by simp)); rw [e]; congr 1; scalar_tac
    simp (disch := (rw [lit8]; omega)) only [getA, updA, bind_tc_ok, e1, e2, e3, spec_ok]
    have bx (j) (hj : j < 64) : x.val.testBit j = (decide (t.val ≤ j ∧ j < t.val + 13) && (v.val[i.val]!).val.testBit (j - t.val)) := by
      rw [hx, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UScalar.cast_val_eq,
        Nat.testBit_mod_two_pow, UScalar.val_and, show k.val = 2 ^ 13 - 1 by omega, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases a : t.val ≤ j
      · rw [decide_eq_true hj, decide_eq_true (show j ≥ t.val from a), decide_eq_true (show j - t.val < UScalarTy.U64.numBits by simp; omega),
          show decide (t.val ≤ j ∧ j < t.val + 13) = decide (j - t.val < 13) by simp [a]; omega, Bool.true_and, Bool.true_and, Bool.true_and, Bool.and_comm]
      · simp [a]
    refine ⟨_, rfl, fun c hc a ha => ?_⟩
    have low : (UScalar.cast .U32 x).val.testBit a = x.val.testBit a := by rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow]; simp [ha]
    have high : (UScalar.cast .U32 y).val.testBit a = x.val.testBit (32 + a) := by
      rw [UScalar.cast_val_eq, Nat.testBit_mod_two_pow, hy, Nat.testBit_shiftRight]; simp [ha]
    rw [Eng.set8 _ _ (by omega), Eng.set8 _ _ (by omega), Eng.set8 _ _ (by omega), if_neg (show ¬ w.val = u.val by omega)]
    by_cases d : (32 * c + a) / 13 = i.val
    · split_ifs with s1 s2
      · rw [UScalar.val_or, Nat.testBit_or, ← s1, g c hc a ha, high, bx _ (by omega), d, show 32 + a - t.val = (32 * c + a) % 13 by omega]
        simp; omega
      · rw [UScalar.val_or, Nat.testBit_or, ← s2, g c hc a ha, low, bx _ (by omega), d, show a - t.val = (32 * c + a) % 13 by omega]
        simp; omega
      · omega
    · have same : decide ((32 * c + a) / 13 < i.val + 1) = decide ((32 * c + a) / 13 < i.val) := by simp; omega
      rw [same]
      split_ifs with s1 s2
      · rw [UScalar.val_or, Nat.testBit_or, ← s1, g c hc a ha, high, bx _ (by omega), decide_eq_false (show ¬ (t.val ≤ 32 + a ∧ 32 + a < t.val + 13) by omega)]; simp
      · rw [UScalar.val_or, Nat.testBit_or, ← s2, g c hc a ha, low, bx _ (by omega), decide_eq_false (show ¬ (t.val ≤ a ∧ a < t.val + 13) by omega)]; simp
      · exact g c hc a ha
  · intro it it' q e g
    simp only [binary.Big.of_bits_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, (val_eq τ q).trans (Eng.planes_bits τ fun c hc a ha => ?_)⟩
    rw [g c hc a ha, bits_bit]
    by_cases d : (32 * c + a) / 13 < v.val.length
    · rw [Sd.nats_bang _ _ d, getElem!_pos v.val _ d]; simp
    · simp [d]
theorem binaryField : Binary := fun τ x y => ⟨plus_spec τ x y, times_spec τ x y, scale_spec τ x, encode_spec τ x, decode_spec τ, of_bits_spec τ⟩
/-- The weight of the place j among the first t places. -/
theorem lagrange_spec (R : Rig Γ) (hT : Γ.row.T ≤ 17) (t j : Usize) (ht : t.val ≤ Γ.row.T) (hj : j.val = R.K.j) : binary.lagrange t j ⦃ r =>
    R.τ.byte r.val = ∏ q : Place Γ with q.val < t.val ∧ q ≠ R.K.j, R.π.x q / (R.π.x q - R.π.x R.K.j) ⦄ := by
  unfold binary.lagrange binary.lagrange_loop
  have := R.K.j.2
  refine index_loop _ (fun k (s : U8) => R.τ.byte s.val = ∏ l ∈ (Finset.range k).erase j.val, R.τ.byte (l + 1) / (R.τ.byte (l + 1) - R.τ.byte (j.val + 1)))
    _ _ _ _ (by simp) (by simpa using Eng.byte_one R.τ) ?_ ?_
  · intro m it it' o hm e q
    simp only [binary.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    split_ifs with c
    · have ne : m.val ≠ j.val := fun q => by simp [UScalar.eq_of_val_eq q] at c
      have c1 : (UScalar.cast .U8 m).val = m.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      have c2 : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      step as ⟨a1, h1⟩
      step as ⟨a2, h2⟩
      step as ⟨a3, h3⟩
      step with inverse_spec R.τ as ⟨y, hy⟩
      step with mul_spec R.τ as ⟨u, hu⟩
      step with mul_spec R.τ as ⟨w, hw⟩
      refine ⟨_, rfl, ?_⟩
      rw [hw, hu, hy, q, UScalar.val_xor, Eng.byte_xor, h1, h2, h3, c1, c2, Finset.range_add_one,
        Finset.erase_insert_of_ne ne, Finset.prod_insert (by simp), CharTwo.sub_eq_add, div_eq_mul_inv, mul_comm]
    · have z : m.val = j.val := by simpa using c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [q, z, Finset.range_add_one, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
  · intro it it' o e q
    simp only [binary.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, q.trans ?_⟩
    refine (Finset.prod_bij (fun l _ => l.val) (fun l hl => ?_) (fun _ _ _ _ e => Fin.ext e) (fun l hl => ?_) fun l _ => by rw [R.counts, R.counts, hj]).symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff] at hl
      simp only [Finset.mem_erase, Finset.mem_range, hj]; exact ⟨hl.2, hl.1⟩
    · simp only [Finset.mem_erase, Finset.mem_range, hj] at hl
      exact ⟨⟨l, by omega⟩, by simpa [Fin.ext_iff] using ⟨hl.2, hl.1⟩, rfl⟩
theorem weight_eq {E : Type} [Field E] {T : ℕ} (π : Places T E) (j : Fin T) : π.weight j = ∏ q with q.val < T ∧ q ≠ j, π.x q / (π.x q - π.x j) := by
  rw [Places.weight]
  exact Finset.prod_congr (Finset.ext fun q => by simp) fun _ _ => rfl

end Refine.PingoHelped.Ahead
