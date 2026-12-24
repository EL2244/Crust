import Refine.GlazeSamples.Proof.Wide.Numbers
/-! # Quotient and rest by Q and by P -/
noncomputable section
namespace Refine.GlazeSamples.Wide.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open _root_.Refine.MoulinUnaided (Word)
open MoulinUnaided.Ring
open GlazeLasting (Q ZQ IsZ Q_eq)
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 4000

theorem cell_p : onP.cell = Q := Nat.mul_div_cancel_left _ (by norm_num [P_eq])
theorem cell_q : onQ.cell = Moulin.P := Nat.mul_div_cancel _ (by norm_num [Q_eq])
theorem both_of {x m k r : ℤ} (e : r = x - m * k) (lo : 0 ≤ r) (hi : r < m) : k = x / m ∧ r = x % m := by
  refine ⟨?_, rest_of e lo hi⟩
  rw [show x = r + m * k by omega, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt lo hi, zero_add]
theorem parts (a b c : U64) (lo : 0 ≤ big (Array.make 3#usize [a, b, c])) : big (Array.make 3#usize [a, b, c]) = a.val + 2 ^ 64 * b.val + 2 ^ 128 * c.val := by
  have := lt64 a; have := lt64 b; have := lt64 c
  rw [big_three] at *; split <;> simp only [*, if_true, if_false] at * <;> omega
theorem hcast128 (x : I128) : ((IScalar.hcast .U128 x).val : ℤ) = x.val % 2 ^ 128 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by simp))]; rfl
theorem low_part (x : I192) : I192.low_i128 x ⦃ r => ((IScalar.hcast .U128 r).val : ℤ) = big x % 2 ^ 128 ⦄ :=
  spec_mono (low_i128_spec x) fun r h => by rw [hcast128, h]; exact Int.bmod_emod
theorem below_p {x : ℤ} (lo : 0 ≤ x) (hi : x < Q2) : 0 ≤ x / Q ∧ x / Q < Moulin.P :=
  ⟨Int.ediv_nonneg lo (Int.natCast_nonneg _), Int.ediv_lt_of_lt_mul (by norm_num [Q_eq]) (by rw [← Nat.cast_mul]; exact hi)⟩
theorem below_q {x : ℤ} (lo : 0 ≤ x) (hi : x < Q2) : 0 ≤ x / Moulin.P ∧ x / Moulin.P < Q :=
  ⟨Int.ediv_nonneg lo (Int.natCast_nonneg _), Int.ediv_lt_of_lt_mul (by norm_num [P_eq]) (by rw [← Nat.cast_mul, mul_comm]; exact hi)⟩
theorem inverse {q y y0 y1 y2 h0 h1 h2 top i16 u m hi t1 t2 t3 t4 t5 t6 t7 : ℤ} (ey : y = 16476570255361 * q) (e1 : u = y * 3001355065566035969 + 2 ^ 192 * t1)
    (e2 : hi = y * 5018209272575901486 + 2 ^ 192 * t2) (e3 : hi = h0 + 2 ^ 64 * h1 + 2 ^ 128 * h2 + 2 ^ 192 * t3)
    (e4 : y = y0 + 2 ^ 64 * y1 + 2 ^ 128 * y2 + 2 ^ 192 * t4) (e5 : top = y0 * 10839264083328934193 - 2 ^ 64 * t5) (e6 : i16 = h1 + top - 2 ^ 64 * t6)
    (e7 : m = 0 + 2 ^ 64 * h0 + 2 ^ 128 * i16 + 2 ^ 192 * t7) : (u + m) % 2 ^ 192 = q % 2 ^ 192 := by
  rw [show u + m = q + 2 ^ 192 * (q * 9681594511842 + t1 + t7 - t5 - t6 + 2 ^ 64 * (t2 - t3) - h2 - 10839264083328934193 * (y1 + 2 ^ 64 * y2 + 2 ^ 128 * t4)) by
    linear_combination e1 + e7 + 2 ^ 128 * e6 + 2 ^ 128 * e5 + 2 ^ 64 * e2 - 2 ^ 64 * e3 - 2 ^ 128 * 10839264083328934193 * e4 +
      (3001355065566035969 + 2 ^ 64 * 5018209272575901486 + 2 ^ 128 * 10839264083328934193) * ey, Int.add_mul_emod_self_left]
theorem fold_top {X a b c h w r : ℤ} (ex : X = a + 2 ^ 64 * b + 2 ^ 128 * c) (ec : c = 16 * h + w) (hr : r = a + 2 ^ 64 * b + 2 ^ 128 * w + h * 10239)
    (la : 0 ≤ a ∧ a < 2 ^ 64) (lb : 0 ≤ b ∧ b < 2 ^ 64) (lh : 0 ≤ h ∧ h < 2 ^ 44) (lw : 0 ≤ w ∧ w < 16) :
    r = X - 5444517870735015415413993718908291373057 * h ∧ 0 ≤ r ∧ r < 2 * 5444517870735015415413993718908291373057 := by
  have := Int.add_one_le_iff.2 lb.2; have := Int.add_one_le_iff.2 lw.2
  norm_num at ex hr la lb lh this
  refine ⟨?_, ?_, ?_⟩ <;> linarith [la.1, la.2, lb.1, lh.1, lh.2, lw.1]
theorem cut88 {X : ℤ} {h m l : ℕ} (lo : 0 ≤ X) (hi : X < 2 ^ 176) (h1 : (h : ℤ) = X / 2 ^ 88 % 2 ^ 128) (h2 : (m : ℤ) = X % 2 ^ 128) (h3 : l = m % 2 ^ 88) :
    X = 2 ^ 88 * h + l ∧ h < 2 ^ 88 ∧ l < 2 ^ 88 := by omega
theorem shift88 : 1 <<< 88 % U128.size = 2 ^ 88 := by rw [Refine.Moulin.u128_size]; decide +kernel
theorem words (x : I192) : ∃ t : ℤ, big x = (x.val[0]!).val + 2 ^ 64 * (x.val[1]!).val + 2 ^ 128 * (x.val[2]!).val + 2 ^ 192 * t := wrap_mod _

variable [A : GlazeLasting.Arith.Laws]
theorem split_p (x : I192) (lo : 0 ≤ big x) (hi : big x < Q2) : moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.split x ⦃ a r =>
    IsP a (big x / onP.cell : ℤ) ∧ big r = big x % onP.cell ⦄ := by
  obtain ⟨a, b, c, rfl⟩ := three x
  have ex := parts a b c lo
  have la := lt64 a; have lb := lt64 b; have := Q2_range
  have lc : c.val < 2 ^ 48 := by omega
  have ql := below_p lo hi
  rw [cell_p]
  generalize big _ = X at *
  unfold moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus.split
  step as ⟨i, e⟩
  obtain rfl : i = c := by simpa using e
  step as ⟨high, hh⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  obtain rfl : i1 = a := by simpa using e1
  obtain rfl : i2 = b := by simpa using e2
  obtain rfl : i3 = i := by simpa using e3
  simp only [lift, bind_tc_ok]
  rw [Nat.shiftRight_eq_div_pow] at hh
  have h4 : (i3 &&& 15#u64).val = i3.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have h5 : (core.num.U64.wrapping_mul high glaze_lasting.zq.FOLD).val = high.val * 10239 := by
    unfold glaze_lasting.zq.FOLD; rw [core.num.U64.wrapping_mul_val_eq, Refine.Moulin.size64]; exact Nat.mod_eq_of_lt (by simp; omega)
  generalize i3 &&& 15#u64 = w at h4
  generalize core.num.U64.wrapping_mul _ _ = z at h5
  refine spec_bind (big_add _ _) fun rest hr => spec_bind q_spec fun q hq => spec_bind (big_sub _ _) fun d hd => spec_bind (sign_spec _) fun s hs => ?_
  rw [big_three, big_three, if_pos (by omega), if_pos (by simp), wrap_eq (by rw [abs_lt]; simp; omega)] at hr
  have hb : high.val < 2 ^ 44 := by omega
  have ec : (i3.val : ℤ) = 16 * high.val + w.val ∧ w.val < 16 := by omega
  have hr : big rest = i1.val + 2 ^ 64 * i2.val + 2 ^ 128 * w.val + high.val * 10239 := by rw [hr, h5]; simp
  obtain ⟨er, r0⟩ := fold_top ex ec.1 hr (by clear * - la; omega) (by clear * - lb; omega) (by clear * - hb; omega) (by clear * - ec; omega)
  clear * - er r0 hb hq hd hs ql A
  rw [hq, wrap_eq (by rw [abs_lt]; omega)] at hd
  refine spec_bind (core.hint.black_box_spec s) fun s' e => ?_
  subst e
  unfold moulin_core.field.Fp.residue
  rw [bind_tc_ok]
  refine spec_bind q_spec fun q1 h1 => spec_bind (big_sub _ _) fun d1 g1 => spec_bind (select_spec _ _ hs) fun r g => (spec_ok _).2 ?_
  rw [h1, wrap_eq (by rw [abs_lt]; omega)] at g1
  have f : (core.num.U64.wrapping_add (core.num.U64.wrapping_add high 1#u64) s').val = ((high.val + 1) % 2 ^ 64 + s'.val) % 2 ^ 64 := by
    rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq, Refine.Moulin.size64]; rfl
  generalize core.num.U64.wrapping_add _ _ = v at f
  have fin (k : ℤ) (hk : (v.val : ℤ) = k) (e : k = X / Q ∧ big r = X % Q) : IsP v (X / Q : ℤ) ∧ big r = X % Q :=
    ⟨Int.natCast_inj.1 (by rw [hk, e.1]; exact ((ZMod.val_intCast (n := Moulin.P) _).trans (Int.emod_eq_of_lt ql.1 ql.2)).symm), e.2⟩
  rw [Q_eq] at fin
  clear ql
  by_cases c : big d < 0
  · have := hs.1 c
    rw [Q_eq]; exact fin high.val (by omega) (both_of (by rw [g.1 c]; exact er) (by rw [g.1 c]; omega) (by rw [g.1 c]; push_cast; omega))
  · have := hs.2 c
    rw [Q_eq]; exact fin (high.val + 1) (by omega) (both_of (by rw [g.2 c]; push_cast; omega) (by rw [g.2 c]; omega) (by rw [g.2 c]; push_cast; omega))

theorem split_q (x : I192) (lo : 0 ≤ big x) (hi : big x < Q2) : glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.split x ⦃ a r =>
    IsZ a (big x / onQ.cell : ℤ) ∧ big r = big x % onQ.cell ⦄ := by
  have ql := below_q lo hi; have := Q2_range
  rw [cell_q]
  unfold glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus.split
  refine spec_bind (shr_spec x 88#u32 (by simp)) fun i hs => spec_bind (low_part i) fun i1 h1 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (low_part x) fun i2 h2 => ?_
  rw [hs] at h1
  generalize IScalar.hcast .U128 i1 = high at h1
  generalize IScalar.hcast .U128 i2 = i3 at h2
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  have hl : (i3 &&& i5).val = i3.val % 2 ^ 88 := by rw [UScalar.val_and, h5, h4, shift88]; exact Nat.and_two_pow_sub_one_eq_mod _ 88
  generalize i3 &&& i5 = low at hl
  have ex : big x = 2 ^ 88 * high.val + low.val ∧ high.val < 2 ^ 88 ∧ low.val < 2 ^ 88 := cut88 lo (hi.trans this.2) h1 h2 hl
  have x176 := hi.trans this.2
  clear * - ex ql x176 lo A
  refine spec_bind (Refine.Moulin.fp_reduce_wide_spec high (by omega)) fun f hf => ?_
  have st : wide.STEP ⦃ r => r.val = 4434161404031 ⦄ := by
    unfold wide.STEP moulin_core.field.Fp.residue
    step as ⟨j, hj⟩
    refine spec_bind p_spec fun p hp => ?_
    simp only [lift, bind_tc_ok]
    have hc : (UScalar.cast .U128 p).val = 16476570255361 := by rw [← hp]; clear * -; scalar_tac
    step as ⟨k, hk⟩
    rw [UScalar.cast_val_eq, hk, hj, hc, shift88]; decide +kernel
  refine spec_bind st fun f1 h1 => spec_bind (Refine.Moulin.fp_times_spec f f1) fun i6 h6 => ?_
  have lf : f.val < 16476570255361 := hf.1
  have h7 : (core.num.U128.wrapping_add i6 low).val = f.val * 4434161404031 + low.val := by
    rw [core.num.U128.wrapping_add_val_eq, h6, h1, Refine.Moulin.size128]; omega
  generalize core.num.U128.wrapping_add _ _ = i7 at h7
  refine spec_bind (Refine.Moulin.fp_reduce_wide_spec i7 (by omega)) fun f2 h2 => ?_
  rw [MoulinUnaided.fp_value, bind_tc_ok]
  have rest : (f2.val : ℤ) = big x % Moulin.P := by
    have e : ((big x : ℤ) : Moulin.Fp) = (i7.val : ℕ) := by
      have k : ((2 : Moulin.Fp)) ^ 88 = 4434161404031 := by decide +kernel
      have g : ((f.val : ℕ) : Moulin.Fp) = (high.val : ℕ) := hf.2
      rw [ex.1, h7, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, k, Int.cast_natCast, Int.cast_natCast, ← g, mul_comm]; push_cast; rfl
    rw [← ZMod.val_intCast (n := Moulin.P), e, show f2.val = _ from MoulinUnaided.Word.ofp h2]
  have lr : f2.val < 16476570255361 := h2.1
  have er : big (Array.make 3#usize [f2, 0#u64, 0#u64]) = f2.val := by rw [big_three]; simp
  refine spec_bind (big_sub _ _) fun y hy => ?_
  rw [er, wrap_eq (by rw [abs_lt]; clear * - lr lo x176; omega)] at hy
  have ey : big y = 16476570255361 * (big x / Moulin.P) := by rw [hy, rest, Int.emod_def, P_eq]; push_cast; ring
  generalize big x / Moulin.P = q at *
  rw [← er] at rest
  clear * - ey ql rest A
  unfold wide.OVER_P
  step as ⟨o1, g1⟩
  refine spec_bind (mul_u64_spec _ _) fun high1 g2 => ?_
  step as ⟨y0, g3⟩
  step as ⟨o2, g4⟩
  step as ⟨o0, g5⟩
  refine spec_bind (mul_u64_spec _ _) fun u g6 => ?_
  step as ⟨a0, g7⟩
  step as ⟨a1, g8⟩
  refine spec_bind (big_add _ _) fun quo g9 => spec_bind (low_part quo) fun l gl => ?_
  step as ⟨top, gt⟩
  obtain ⟨t1, e1⟩ := wrap_mod (big y * o0.val); obtain ⟨t2, e2⟩ := wrap_mod (big y * o1.val)
  obtain ⟨t3, e3⟩ := words high1; obtain ⟨t4, e4⟩ := words y
  obtain ⟨t7, e7⟩ := words (Array.make 3#usize [0#u64, a0, core.num.U64.wrapping_add a1 (core.num.U64.wrapping_mul y0 o2)])
  rw [← g6, show o0.val = 3001355065566035969 by rw [g5]; rfl] at e1
  rw [← g2, show o1.val = 5018209272575901486 by rw [g1]; rfl] at e2
  rw [getElem!_pos high1.val 0 (by simp), getElem!_pos high1.val 1 (by simp), ← g7, ← g8] at e3
  rw [getElem!_pos y.val 0 (by simp), ← g3] at e4
  have e5 : ((core.num.U64.wrapping_mul y0 o2).val : ℤ) = y0.val * 10839264083328934193 - 2 ^ 64 * (y0.val * 10839264083328934193 / 2 ^ 64) := by
    rw [core.num.U64.wrapping_mul_val_eq, Refine.Moulin.size64, show o2.val = 10839264083328934193 by rw [g4]; rfl, ← Int.emod_def, Int.natCast_mod, Nat.cast_pow, Nat.cast_mul]; rfl
  generalize core.num.U64.wrapping_mul y0 o2 = tp at *
  have e6 : ((core.num.U64.wrapping_add a1 tp).val : ℤ) = a1.val + tp.val - 2 ^ 64 * ((a1.val + tp.val) / 2 ^ 64) := by
    rw [core.num.U64.wrapping_add_val_eq, Refine.Moulin.size64, ← Int.emod_def, Int.natCast_mod, Nat.cast_pow, Nat.cast_add]; rfl
  have q132 : q < 2 ^ 132 := ql.2.trans (by norm_num [Q_eq])
  rw [wrap_congr (inverse ey e1 e2 e3 e4 e5 e6 e7), wrap_eq (by rw [abs_of_nonneg ql.1]; exact q132.trans (by norm_num))] at g9
  refine spec_bind (A.from_words _ _) fun z hz => (spec_ok _).2 ⟨hz.congr ?_, rest⟩
  obtain ⟨a, b, c, rfl⟩ := three quo
  obtain rfl : top = c := by simpa using gt
  have p := parts a b top (g9 ▸ ql.1)
  have : ((IScalar.hcast .U128 l).val + 2 ^ 128 * top.val : ℕ) = q := by
    have la := lt64 a; have lb := lt64 b
    push_cast; rw [gl, ← g9, p]; clear * - la lb; omega
  rw [← this, Int.cast_natCast]

end Refine.GlazeSamples.Wide.Own
