import Refine.Pingo.Proof.Engine.Sizes
import Refine.PingoHelped.Proof.Low.EngineCircuit
/-! # Sizes, bits and the chain, as the relay reads them -/
noncomputable section
namespace Refine.PingoHelped.Rl
open Refine.Pingo Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Finset (range)
open pingo.engine
open Refine.Pingo.Rig (sentIn width shown batch)
variable {Γ : Family} {d : params.Derived} {n : ℕ} (hd : PingoHelped.Eng.OnRow d Γ.row) (hn : 0 < n ∧ n ≤ 2 ^ 16)
  {ℓ : Layout} (hl : ℓ.blocks.val * ℓ.attempts.val = n)

include hn hl in
theorem count_spec : Layout.count ℓ ⦃ x => x.val = n ⦄ := by
  have big := @usize_big
  unfold Layout.count
  step as ⟨x, hx⟩
  omega
include hd hn
/-- Three levels at least, and the sizes that the check asks. -/
theorem plan : 3 ≤ Engine.levels (batch Γ n) ∧ Engine.levels (batch Γ n) ≤ 10 ∧ batch Γ n < 2 ^ 30 ∧ ∀ i < Engine.levels (batch Γ n),
    (2 ≤ Engine.blocks (batch Γ n) (i + 1) ∧ Engine.blocks (batch Γ n) (i + 1) ≤ 8) ∧ Engine.span (batch Γ n) (i + 1) ≤ Engine.size (batch Γ n) i ∧
    Engine.size (batch Γ n) i ≤ Engine.blocks (batch Γ n) (i + 1) * Engine.span (batch Γ n) (i + 1) := by
  obtain ⟨h1, h2, -⟩ := PingoHelped.Eng.counts hd
  have := hn.1; have := hn.2
  have lo : 64 < batch Γ n := by unfold Rig.batch; nlinarith
  have hi : batch Γ n < 2 ^ 30 := by unfold Rig.batch; nlinarith
  generalize batch Γ n = N at *
  have l3 : 3 ≤ Engine.levels N := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
  have l10 : Engine.levels N ≤ 10 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by omega)
  refine ⟨l3, l10, hi, fun i h => ?_⟩
  have up : N ≤ 8 ^ Engine.levels N := Nat.le_pow_clog (by norm_num) N
  have dn : 8 ^ (Engine.levels N - 1) < N := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  rcases i with _ | i
  · simp only [Engine.blocks, Engine.span, Engine.size, zero_add, if_true]
    have e : 8 ^ Engine.levels N = 8 * 8 ^ (Engine.levels N - 1) := by rw [← pow_succ']; congr 1; omega
    have p : 0 < 8 ^ (Engine.levels N - 1) := by positivity
    generalize 8 ^ (Engine.levels N - 1) = s at *
    refine ⟨⟨(Nat.le_div_iff_mul_le p).2 (by omega), Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul p).2 (by omega))⟩, dn.le, ?_⟩
    have := Nat.div_add_mod (N + s - 1) s; have := Nat.mod_lt (N + s - 1) p
    rw [mul_comm]; omega
  · simp only [Engine.blocks, Engine.span, Engine.size, Nat.add_eq_right, Nat.succ_ne_zero, if_false]
    have e : 8 ^ (Engine.levels N - (i + 1)) = 8 * 8 ^ (Engine.levels N - (i + 1 + 1)) := by rw [← pow_succ']; congr 1; omega
    omega
omit hn in
theorem opens_wide (r : ℕ) (h : 1 ≤ r ∧ r ≤ 25) : n ≤ width Γ n r := by
  have : 0 < (sentIn Γ r).length := ((PingoHelped.Eng.Cc.fine hd).1 r (by omega) h.1).2.2.2.1
  rw [Rig.width, if_pos h.2]; exact Nat.le_mul_of_pos_left _ this
include hl
theorem levels_spec : engine.levels d.row ℓ ⦃ r => nats r.val = (List.range (Engine.levels (batch Γ n))).map fun i => Engine.blocks (batch Γ n) (i + 1) ⦄ := by
  obtain ⟨h1, h2, -⟩ := PingoHelped.Eng.counts hd
  have := hn.1; have := hn.2; have big := @usize_big; have hi := (plan hd hn).2.2.1
  unfold engine.levels
  step with PingoHelped.Eng.products_spec hd as ⟨a, ha⟩
  step with count_spec hn hl as ⟨b, hb⟩
  unfold Rig.batch at hi ⊢
  have : a.val * b.val + 1 < 2 ^ 30 := by rw [ha, hb]; exact hi
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have e : y.val = (Rig.circuit Γ).products.length * n + 1 := by rw [hy, hx, ha, hb]
  exact e ▸ plan_spec y (by rw [e]; nlinarith) (e ▸ hi)
theorem message_bits_spec (r : Usize) (h : 1 ≤ r.val) : engine.message_bits d.row ℓ r ⦃ x => x.val = width Γ n r.val ∧ x.val < 2 ^ 30 ⦄ := by
  obtain ⟨-, -, h3, -⟩ := PingoHelped.Eng.counts hd
  obtain ⟨-, l10, -, hp⟩ := plan hd hn
  have := hn.2; have big := @usize_big
  have R25 : circuit.ROUNDS.val = 25 := by simp [circuit.ROUNDS]
  unfold engine.message_bits Rig.width
  step with levels_spec hd hn hl as ⟨v, hv⟩
  have vl : v.val.length = Engine.levels (batch Γ n) := by simpa using congrArg List.length hv
  split
  · have r25 : r.val ≤ 25 := by scalar_tac
    step with PingoHelped.Eng.outputs_spec hd r ⟨h, r25⟩ as ⟨a, ha⟩
    step with count_spec hn hl as ⟨b, hb⟩
    have : (sentIn Γ r.val).length ≤ 2 ^ 10 := (List.length_filter_le ..).trans h3
    have : a.val * b.val ≤ 2 ^ 10 * 2 ^ 16 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨x, hx⟩
    rw [if_pos r25, ← ha, ← hb]; omega
  · have r25 : ¬ r.val ≤ 25 := by scalar_tac
    rw [if_neg r25]
    step as ⟨a, ha⟩
    split
    · have rl : r.val ≤ 25 + Engine.levels (batch Γ n) := by scalar_tac
      step as ⟨b, hb⟩
      step as ⟨k, hk⟩
      step as ⟨x, hx⟩
      have ex : x.val = Engine.blocks (batch Γ n) (k.val + 1) := by
        have : (nats v.val)[k.val]! = _ := congrArg (·[k.val]!) hv
        rwa [range_get _ _ _ (by omega), nats, getElem!_pos _ _ (by simp; omega), List.getElem_map, ← hx] at this
      have := (hp k.val (by omega)).1
      step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨w, hw⟩
      rw [if_pos rl, Rig.shown, show r.val - 25 = k.val + 1 by omega]; omega
    · have rl : ¬ r.val ≤ 25 + Engine.levels (batch Γ n) := by scalar_tac
      rw [if_neg rl]; simp
omit hd hn hl
theorem take_bits_full (b : Slice U8) (s m : Usize) (h : s.val + m.val ≤ 8 * b.length) (hl : s.val + m.val < 2 ^ 32) :
    small.take_bits b s m ⦃ r => r.val.length = (m.val + 63) / 64 ∧
      ∀ j, bitAt r.val j = (decide (j < m.val) && (number (bytes b.val)).testBit (s.val + j)) ⦄ := by
  have big := @usize_big
  unfold small.take_bits
  step as ⟨n, hn⟩
  step as ⟨o, ho⟩
  unfold small.take_bits_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => r.val.length = (m.val + 63) / 64 ∧ ∀ j, bitAt r.val j =
    (decide (j < k) && (number (bytes b.val)).testBit (s.val + j))) _ _ _ _ (by simp)
    ⟨by simp [ho, hn], fun j => by show (wd _ _).testBit _ = _; simp [ho, wd_replicate]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    simp only [small.take_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨x, hx⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨y, hy⟩
    step as ⟨i5, e5⟩
    step as ⟨z, hz⟩
    step as ⟨i6, e6⟩
    step as ⟨u, back, hu, hback⟩
    refine ⟨_, rfl, by simp [hback, h1], fun j => ?_⟩
    have one : (UScalar.cast .U64 (y &&& 1#u8)).val = ((number (bytes b.val)).testBit (s.val + k.val)).toNat := by
      have lb : (bytes b.val).length = b.length := by simp
      have d := number_digit (bytes b.val) i2.val (by omega)
      have t : (number (bytes b.val)).testBit (s.val + k.val) = x.val.testBit i4.val := by
        rw [show x.val = number (bytes b.val) / 256 ^ i2.val % 256 by rw [d, hx]; simp [bytes], pow256, show 256 = 2 ^ 8 from rfl,
          Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (by omega), Bool.true_and]
        congr 1; omega
      rw [UScalar.cast_val_eq, UScalar.val_and, hy, t, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]
      simp only [UScalarTy.numBits, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod]; omega
    simp only [hback, alloc.vec.Vec.set_val_eq]
    rw [bitAt_or _ _ _ z.val (by omega) (by rw [UScalar.val_or, hu, wd_get]), h2, hz, one]
    simp only [U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, decide_eq_true (by omega : j % 64 < 64), Bool.true_and]
    by_cases c : j = k.val
    · rw [decide_eq_false (by omega), decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_true (by omega), show j % 64 - i5.val = 0 by omega, c]
      cases (number (bytes b.val)).testBit (s.val + k.val) <;> simp
    · have : (decide (j / 64 = i6.val) && (decide (j % 64 ≥ i5.val) && ((number (bytes b.val)).testBit (s.val + k.val)).toNat.testBit (j % 64 - i5.val))) = false := by
        cases (number (bytes b.val)).testBit (s.val + k.val)
        · simp
        · by_cases q : j / 64 = i6.val ∧ j % 64 ≥ i5.val
          · obtain ⟨t, ht⟩ : ∃ t, j % 64 - i5.val = t + 1 := ⟨j % 64 - i5.val - 1, by omega⟩
            simp [ht, Nat.testBit_succ]
          · rw [← Bool.and_assoc, ← Bool.decide_and, decide_eq_false q, Bool.false_and]
      rw [this, Bool.or_false]; congr 1; simp only [decide_eq_decide]; omega
  · rintro it it' r e ⟨h1, h2⟩
    simp only [small.take_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩

theorem testBit_words (v : List U64) (j : ℕ) : (Nat.ofDigits (2 ^ 64) (nats v)).testBit j = bitAt v j := by
  induction v generalizing j with
  | nil => simp [nats, bitAt]
  | cons x v ih =>
    have e : Nat.ofDigits (2 ^ 64) (nats (x :: v)) = 2 ^ 64 * Nat.ofDigits (2 ^ 64) (nats v) + x.val := by
      simp only [nats, List.map_cons, Nat.ofDigits_cons]; ring
    rw [e, Nat.testBit_two_pow_mul_add _ (show x.val < 2 ^ 64 from x.hBounds)]
    split
    · rename_i c
      rw [bitAt, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; rfl
    · rename_i c
      rw [ih, bitAt, bitAt, show j / 64 = (j - 64) / 64 + 1 by omega, show j % 64 = (j - 64) % 64 by omega, List.getElem!_cons_succ]
theorem chain_spec (hw : Words64) (r : Usize) (g : Digest) (x : Slice U8) (hx : x.length < 2 ^ 32) :
    engine.chain r g x ⦃ a _ => bytes a.val = digest cshake "pingo/coin-chain" [two r.val, bytes g.val, bytes x.val] ⦄ := by
  unfold engine.chain
  step as ⟨a, ha⟩
  step as ⟨s1, h1⟩
  step as ⟨s2, h2⟩
  step as ⟨s3, h3⟩
  have e3 : s3.val = [s1, s2, x] := by rw [h3]; simp
  step with (laws hw).xof _ _ (namedE "pingo/coin-chain" (by simp)) s3 (by
    rw [e3]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl)
    · simp [h1]
    · simp [h2]
    · omega) as ⟨d, hd⟩
  rw [e3, show parts [s1, s2, x] = [two r.val, bytes g.val, bytes x.val] by simp [parts, h1, h2, ← ha]] at hd
  step as ⟨t, back, ht, hb⟩
  have l3 : t.val.length = 64 := by rw [ht]; simp
  step with Mldsa.squeeze_spec d t hd as ⟨s', y, g1, g2, g3⟩
  rw [l3] at g1 g2
  rw [hb, Pingo.back_val _ _ g1, g2]; rfl
/-- A sum of strings below 2^w lies below 2^w. -/
theorem xor_small (w k : ℕ) (m : List Bytes) (a : Bytes) (ha : a.length = k ∧ number a < 2 ^ w) (h : ∀ x ∈ m, x.length = k ∧ number x < 2 ^ w) :
    (m.foldl (List.zipWith (· ^^^ ·)) a).length = k ∧ number (m.foldl (List.zipWith (· ^^^ ·)) a) < 2 ^ w := by
  induction m generalizing a with
  | nil => exact ha
  | cons x m ih =>
    obtain ⟨x1, x2⟩ := h x (by simp)
    refine ih _ ⟨by simp [ha.1, x1], Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩ fun y hy => h y (by simp [hy])
    have p := Nat.testBit_lt_two_pow (ha.2.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
    have q := Nat.testBit_lt_two_pow (x2.trans_le (Nat.pow_le_pow_right (by norm_num) hi))
    rw [testBit_number] at p q ⊢
    by_cases c : i / 8 < k
    · rw [List.getD_eq_getElem _ _ (by omega)] at p q
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith]
      show ((a[i / 8].val ^^^ x[i / 8].val) % 2 ^ 8).testBit _ = false
      rw [Nat.testBit_mod_two_pow, Nat.testBit_xor, p, q]; simp
    · rw [List.getD_eq_default _ _ (by simp; omega)]; simp

end Refine.PingoHelped.Rl
