import Refine.Glaze.Proof.Sizes
import Refine.Glaze.Statement.Parts.Rows
/-! # params::derive computes the derived numbers -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem tdiv_nonneg_le {x y B : ℤ} (hx : 0 ≤ x) (hy : 0 < y) (h : x ≤ B * y) : 0 ≤ x.tdiv y ∧ x.tdiv y ≤ B ∧ x.tdiv y = x / y := by
  rw [Int.tdiv_eq_ediv_of_nonneg hx]
  exact ⟨Int.ediv_nonneg hx hy.le, Int.ediv_le_of_le_mul hy h, rfl⟩
theorem one_spec : fixed.ONE ⦃ r => r.val = 2 ^ 64 ⦄ := by
  have : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
  unfold fixed.ONE
  step as ⟨r, e⟩
  rw [e, this, shl_eq]; exact (bmod128 (by norm_num)).trans (by norm_num)
theorem ln2_val : fixed.LN2.val = ln2 := by simp [fixed.LN2, ln2]
theorem rounded_nonneg {x : ℤ} (s : ℕ) (h : 0 ≤ x) : 0 ≤ rounded x s :=
  mul_nonneg (Int.sign_nonneg_iff.2 h) (Int.ediv_nonneg (by positivity) (by positivity))

theorem units_spec (x : I128) (h0 : 0 ≤ x.val) (h : x.val ≤ 2 ^ 80) : params.units_of_nats x ⦃ r => r.val = units x.val ⦄ := by
  have hL := ln2_val
  have hl : ln2 = 12786308645202655660 := rfl
  have per : params.UNITS_PER_LN2 ⦃ r => r.val = 3 * 2 ^ 37 ⦄ := by
    unfold params.UNITS_PER_LN2; step as ⟨r, e⟩; rw [e]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  unfold params.units_of_nats
  step with per as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have v1 : i1.val = 3 * 2 ^ 37 := by rw [e1, UScalar.hcast_val_eq, ei]; rfl
  step as ⟨i2, e2⟩
  have v2 : i2.val = 2 * 3 * 2 ^ 37 := by omega
  obtain ⟨a, b, -⟩ := tdiv_nonneg_le (x := x.val * (2 * 3 * 2 ^ 37)) (y := ln2) (B := 2 ^ 60) (by omega) (by omega) (by omega)
  step with mul_div_spec x i2 fixed.LN2 (by omega) (by rw [v2, hL, abs_lt]; omega) as ⟨u, eu⟩
  rw [v2, hL] at eu
  rw [← eu] at a b
  step as ⟨i3, e3⟩
  have v3 : i3.val = u.val.sign := by
    rw [e3]
    rcases a.eq_or_lt with c | c
    · have : ¬ u > 0#i128 := by scalar_tac
      simp [this, ← c]
    · have : u > 0#i128 := by scalar_tac
      simp [this, Int.sign_eq_one_of_pos c]
  have : 0 ≤ i3.val ∧ i3.val ≤ 1 := by rw [e3]; cases decide (u > 0#i128) <;> simp
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have v5 : i5.val = 0 := by
    have : ¬ u < 0#i128 := by scalar_tac
    rw [e5]; simp [this]
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  obtain ⟨a', b', -⟩ := tdiv_nonneg_le (x := i6.val) (y := 2) (B := 2 ^ 61) (by omega) (by omega) (by omega)
  rw [cast_down (by rw [e7, abs_lt]; constructor <;> omega), e7, units, ← eu, ← v3, e6, e4, v5, sub_zero]

/-- The printed numbers of a row are small. -/
structure Printed (r : params.Row) : Prop where
  b : 100 ≤ r.b.val ∧ r.b.val ≤ 2000
  level : 0 ≤ r.level.val ∧ r.level.val ≤ 2 ^ 13
  dev : 0 ≤ r.dev1.val ∧ r.dev1.val ≤ 2 ^ 18 ∧ 0 ≤ r.dev2.val ∧ r.dev2.val ≤ 2 ^ 18
  signers : r.signers.val ≤ 25
  bits : r.cell_bits.val = 10 ∨ r.cell_bits.val = 11
  wide : 0 ≤ r.dev0.val ∧ r.dev0.val ≤ 2 ^ 18

theorem derive_spec (r : params.Row) (h : Printed r) : params.derive r ⦃ d => Derives r d ⦄ := by
  obtain ⟨⟨b0, b1⟩, ⟨l0, l1⟩, ⟨d0, d1, d2, d3⟩, hs, hb, d4, d5⟩ := h
  have hL := ln2_val
  have hl : ln2 = 12786308645202655660 := rfl
  have hC : params.CUT.val = 531441 := by simp [params.CUT]
  have hF : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
  have hQ := Q_val
  have hW : params.LN2_WIDE.val = ln2Wide := by simp [params.LN2_WIDE, ln2Wide]
  have hw : ln2Wide = 58966440806378323534486035691038621100 := rfl
  have hH : params.WINDOW_HUNDREDTHS.val = 350 := by simp [params.WINDOW_HUNDREDTHS]
  unfold params.derive
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨m0, em⟩
  have vm : m0.val = multiplier r.b.val := by
    rw [em, multiplier, Int.tdiv_eq_ediv_of_nonneg (by omega), e1, ei]
  have m1 : 1 ≤ m0.val ∧ m0.val ≤ 16 := by rw [vm, multiplier]; omega
  step as ⟨i2, e2⟩
  simp only [lift, bind_tc_ok]
  have c2 := cast_up i2
  have cm := cast_up m0
  step with one_spec as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have v5 : i5.val = 9 ^ 6 * 6 * 2 ^ 64 := by rw [e5, c2, e4, e2, hC]; norm_num
  step as ⟨i7, e7⟩
  rw [cm, hL] at e7
  have r7 : 2 ^ 63 ≤ i7.val ∧ i7.val ≤ 2 ^ 68 := by rw [e7, hl]; omega
  obtain ⟨s0, s1, s2⟩ := tdiv_nonneg_le (x := i5.val * 2 ^ 64) (y := i7.val) (B := 2 ^ 87) (by omega) (by omega) (by omega)
  step with div_spec i5 i7 (by omega) (by rw [abs_lt]; omega) as ⟨S, eS⟩
  have vS : S.val = scale r.b.val := by rw [eS, s2, v5, e7, vm]; rfl
  have S0 : 2 ^ 81 ≤ S.val := by rw [eS, s2]; exact Int.le_ediv_of_mul_le (by omega) (by omega)
  rw [← eS] at s1
  have cb := cast_up r.b
  step with one_spec as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  rw [cb, e9] at e10
  step as ⟨i11, e11⟩
  have v11 : i11.val = r.b.val * 2 ^ 64 / 10000 := by rw [e11, Int.tdiv_eq_ediv_of_nonneg (by omega), e10]
  have p12 : |S.val * i11.val| ≤ 2 ^ 87 * 2 ^ 62 := abs_mul_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have q12 := rounded_le (s := 64) (B := 2 ^ 85) (by norm_num) (p12.trans (by norm_num))
  have n12 := rounded_nonneg 64 (mul_nonneg (by omega : 0 ≤ S.val) (by omega : 0 ≤ i11.val))
  step with mul_spec' S i11 (q12.trans_lt (by norm_num)) as ⟨i12, e12⟩
  rw [← e12] at q12 n12
  have q12 := abs_le.1 q12
  step as ⟨b, eb⟩
  rw [hF, Scalar.shr_eq] at eb
  have cd : (IScalar.cast .I64 b).val = b.val := cast_down (by rw [abs_lt]; omega)
  have cu := cast_up (IScalar.cast .I64 b)
  have vb : b.val = scaled r.b.val := by rw [eb, e12, vS, v11]; rfl
  step with one_spec as ⟨i14, e14⟩
  step as ⟨i15, e15⟩
  rw [cu, cd, e14] at e15
  obtain ⟨t0, t1, t2⟩ := tdiv_nonneg_le (x := i15.val * 2 ^ 64) (y := S.val) (B := 2 ^ 69) (by omega) (by omega) (by omega)
  step with div_spec i15 S (by omega) (by rw [abs_lt]; omega) as ⟨bq, eq⟩
  rw [← eq] at t0 t1
  have p16 : |bq.val * bq.val| ≤ 2 ^ 69 * 2 ^ 69 := abs_mul_le (by rw [abs_le]; omega) (by rw [abs_le]; omega)
  have q16 := rounded_le (s := 64) (B := 2 ^ 74) (by norm_num) (p16.trans (by norm_num))
  have n16 := rounded_nonneg 64 (mul_nonneg t0 t0)
  step with mul_spec' bq bq (q16.trans_lt (by norm_num)) as ⟨i16, e16⟩
  rw [← e16] at q16 n16
  have q16 := abs_le.1 q16
  step as ⟨half, eh⟩
  rw [Int.tdiv_eq_ediv_of_nonneg n16] at eh
  have eh : half.val = i16.val / 2 := eh
  have vh : half.val = halfSquare r.b.val := by rw [eh, e16, eq, t2, e15, vb, vS, halfSquare, pow_two]
  have ct : (UScalar.hcast .I64 r.signers).val = r.signers.val := by
    rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I64 r.signers = t at ct
  step as ⟨i17, e17⟩
  step with IScalar.ShiftRight_spec i17 r.cell_bits (by simp only [IScalarTy.numBits]; omega) as ⟨cell, ec⟩
  rw [Scalar.shr_eq, e17, hQ] at ec
  have rc : 0 ≤ cell.val ∧ cell.val ≤ 2 ^ 13 := by rw [ec]; rcases hb with c | c <;> rw [c] <;> norm_num
  have p18 := abs_le.1 (abs_mul_le (A := 2 ^ 18) (B := 2 ^ 18) (abs_le.2 ⟨by omega, d3⟩) (abs_le.2 ⟨by omega, d3⟩))
  step as ⟨i18, e18⟩
  step as ⟨i19, e19⟩
  have p20' := abs_mul_le (a := t.val) (A := 25) (B := 2 ^ 13) (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, rc.2⟩)
  have p20 := abs_le.1 p20'
  step as ⟨i20, e20⟩
  have p21 := abs_le.1 (abs_mul_le (B := 2 ^ 13) (e20 ▸ p20') (abs_le.2 ⟨by omega, rc.2⟩))
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  step as ⟨i23, e23⟩
  simp only [params.Row.centred, bind_tc_ok]
  refine spec_bind (Pₘ := fun v : I64 × I64 => v.1.val = 12 * (if r.dev0.val = 0 then r.dev2.val else r.dev0.val) ^ 2 -
    t.val * cell.val ^ 2 ∧ v.2.val = 12 * t.val) ?_ ?_
  · have p0 := abs_le.1 (abs_mul_le (A := 2 ^ 18) (B := 2 ^ 18) (abs_le.2 ⟨by omega, d5⟩) (abs_le.2 ⟨by omega, d5⟩))
    split
    · rename_i c
      have c' : r.dev0.val ≠ 0 := by simpa [IScalar.eq_equiv] using c
      step as ⟨a, ea⟩
      step as ⟨a1, ea1⟩
      step as ⟨a2, ea2⟩
      have : a2.val = i20.val := by rw [ea2, e20]
      rw [← this] at p21
      step as ⟨a3, ea3⟩
      step as ⟨a4, ea4⟩
      step as ⟨a5, ea5⟩
      rw [if_neg c', ea4, ea1, ea, ea3, ea2, ea5]
      exact ⟨by ring, rfl⟩
    · rename_i c
      have c' : r.dev0.val = 0 := by simpa [IScalar.eq_equiv] using c
      rw [spec_ok, if_pos c', e22, e19, e18, e21, e20, e23]
      exact ⟨by ring, rfl⟩
  rintro ⟨w1, w2⟩ ⟨ew1, ew2⟩
  rw [uncurry_apply_pair]
  step as ⟨i25, e25⟩
  have c25 := cast_up i25
  obtain ⟨u0, u1, u2⟩ := tdiv_nonneg_le (x := ln2Wide * m0.val) (y := i25.val) (B := 2 ^ 110) (by rw [hw]; omega) (by omega)
    (by rw [hw]; omega)
  step with mul_div_spec params.LN2_WIDE (IScalar.cast .I128 m0) (IScalar.cast .I128 i25) (by omega)
    (by rw [hW, cm, c25, abs_lt]; omega) as ⟨i27, e27⟩
  rw [hW, cm, c25, u2] at e27
  step with units_spec half (by omega) (by omega) as ⟨i28, e28⟩
  have cl := cast_up r.level
  step with one_spec as ⟨i30, e30⟩
  step as ⟨i31, e31⟩
  rw [cl, e30] at e31
  step as ⟨i32, e32⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at e32
  have e32 : i32.val = i31.val / 1000 := e32
  step with units_spec i32 (by omega) (by omega) as ⟨i33, e33⟩
  have cw := cast_up params.WINDOW_HUNDREDTHS
  step with one_spec as ⟨i35, e35⟩
  step as ⟨i36, e36⟩
  rw [cw, hH, e35] at e36
  step as ⟨i37, e37⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at e37
  have e37 : i37.val = i36.val / 100 := e37
  step with units_spec i37 (by omega) (by omega) as ⟨i38, e38⟩
  have p39 := abs_le.1 (abs_mul_le (A := 2 ^ 18) (B := 2 ^ 18) (abs_le.2 ⟨by omega, d1⟩) (abs_le.2 ⟨by omega, d1⟩))
  step as ⟨i39, e39⟩
  have slack : params.SLACK_UNITS ⦃ r => r.val = Argument.slack ⦄ := by
    unfold params.SLACK_UNITS; step; step; simp [Argument.slack, Argument.half]; omega
  step with slack as ⟨i40, e40⟩
  refine ⟨⟨rfl, rfl, ec⟩, ⟨vm, vS, cd.trans vb, ?_⟩, ⟨vh, vh ▸ e28⟩, ⟨?_, ?_, e40⟩, ?_, ?_⟩ <;> dsimp only
  · rw [e27, vm, e25, hC]; rfl
  · rw [e33, e32, e31]
  · rw [e38, e37, e36]
  · simp only [pairs, List.map_cons, List.map_nil]
    rw [e39, ct, e22, e19, e18, e21, e20, e23, ct]
    congr 3 <;> ring
  · simp only [pairs, List.map_cons, List.map_nil]
    rw [← ct, ← ew1, ← ew2]

end Refine.Glaze
