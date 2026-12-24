import Refine.GlazeJoined.Proof.Rows.Follow
/-! # The program of rows::follows -/
noncomputable section
namespace Refine.GlazeJoined.RowsProof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow
open Glaze (rounded roundedUp ln2 ln2Wide units pairs cast_up cast_down bmod128 tdiv_nonneg_le rounded_nonneg rounded_le roundedUp_le abs_mul_le
  mul_div_spec div_spec mul_shift_spec)

theorem quot (a c d : I128) (B : ℤ) (h0 : 0 ≤ a.val * c.val) (hd : 0 < d.val) (h : a.val * c.val / d.val ≤ B) (hB : B < 2 ^ 127) :
    glaze.fixed.mul_div a c d ⦃ r => r.val = a.val * c.val / d.val ⦄ := by
  have := Int.ediv_nonneg h0 hd.le
  refine spec_mono (mul_div_spec a c d hd.ne' ?_) fun _ e => e.trans (Int.tdiv_eq_ediv_of_nonneg h0)
  rw [Int.tdiv_eq_ediv_of_nonneg h0, abs_lt]; omega
theorem part {x t : ℤ} (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ x * 2 ^ 120 / (2 ^ 120 + t) ∧ x * 2 ^ 120 / (2 ^ 120 + t) ≤ x :=
  ⟨Int.ediv_nonneg (by positivity) (by positivity), Int.ediv_le_of_le_mul (by positivity) (by nlinarith)⟩

structure Eqs (x : Follow) (B m1 D0 : ℤ) : Prop where
  (e1 : x.m0 = (4017 * B + 999999) / 10 ^ 6) (e2 : x.scale = 6 * 2 ^ 21 * 2 ^ 64 * 2 ^ 64 / (x.m0 * ln2)) (e3 : x.inverse = ln2Wide * x.m0 / (6 * 2 ^ 21))
  (e4 : x.b = x.scale * B / 10 ^ 5 / 2 ^ 64) (e5 : x.t = ln2Wide * m1 / (3 * 2 ^ 22)) (e6 : x.root = ((2 ^ 120 + x.t) * 2 ^ 120).sqrt)
  (e7 : x.square = rounded ((x.b * x.inverse / 2 ^ 6) ^ 2) 120) (e8 : x.Ct = 257 * ((logs x.t 16).1 / 2) - x.square * 2 ^ 120 / (2 ^ 120 + x.t) / 2)
  (e9 : x.room = (x.square - 2 ^ 120 * D0 ^ 2 / 10 ^ 8) * 2 ^ 120 / (2 ^ 120 + x.t) / 2 ^ 56)
set_option maxHeartbeats 800000 in
theorem follows_spec {r : rows.Row} (h : IsRow r) : rows.follows r ⦃ f => Follows r f ⦄ := by
  obtain ⟨⟨⟨B0, B1, M0, M1, D0, D1⟩, ⟨m0, m1, s0, s1⟩, ⟨v0, v1, b0, b1, t0, t1⟩, ⟨r0, r1⟩, ⟨q0, q1⟩, ⟨g0, g1, c0, c1⟩, sr⟩, l0, l1⟩ := fit h
  have S := row_sizes h
  generalize ex : follow r.b5.val r.m1.val r.d0.val = x at *
  have X : Eqs x r.b5.val r.m1.val r.d0.val := by rw [← ex]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hl : ln2 = 12786308645202655660 := rfl
  have hw : ln2Wide = 58966440806378323534486035691038621100 := rfl
  have hL := Glaze.ln2_val
  have hW : rows.LN2_WIDE.val = ln2Wide := by simp [rows.LN2_WIDE, ln2Wide]
  have hF : glaze.fixed.FRAC.val = 64 := by simp [glaze.fixed.FRAC]
  have hI : glaze.params.INVERSE_BITS.val = 126 := by simp [glaze.params.INVERSE_BITS]
  have hN := fine_val
  have sc : rows.SCALE ⦃ y => y.val = 6 * 2 ^ 21 ⦄ := by
    unfold rows.SCALE; exact spec_mono (shl' _ _ 21 rfl (by omega) (by decide)) fun _ e => e
  have dd : 0 ≤ r.d0.val * r.d0.val ∧ r.d0.val * r.d0.val ≤ 2 ^ 18 := ⟨by positivity, by nlinarith⟩
  have dq : 0 ≤ 2 ^ 120 * r.d0.val ^ 2 / 10 ^ 8 := Int.ediv_nonneg (by positivity) (by norm_num)
  have sb : 0 ≤ x.scale * r.b5.val ∧ x.scale * r.b5.val ≤ 2 ^ 99 := ⟨by positivity, by nlinarith⟩
  have bi : 0 ≤ x.b * x.inverse ∧ x.b * x.inverse ≤ 2 ^ 124 := ⟨by positivity, by nlinarith⟩
  obtain ⟨p0, p1⟩ := part (x := x.square) (by omega) t0
  obtain ⟨p2, p3⟩ := part (x := x.square - 2 ^ 120 * r.d0.val ^ 2 / 10 ^ 8) (by omega) t0
  have lm : 0 < x.m0 * ln2 ∧ x.m0 * ln2 ≤ 2 ^ 71 ∧ 0 ≤ ln2Wide * x.m0 ∧ 0 ≤ ln2Wide * r.m1.val := by rw [hl, hw]; omega
  have c8 := X.e8
  have vr : x.inverse * 2 ^ 120 / x.root ≤ 2 ^ 108 := Int.ediv_le_of_le_mul (by omega) (mul_le_mul v1 r0 (by norm_num) (by norm_num))
  clear hl hw
  unfold rows.follows
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨m, em⟩
  have em : m.val = x.m0 := by rw [em, Int.tdiv_eq_ediv_of_nonneg (by omega), e1, ei, X.e1]; rfl
  have cm : (IScalar.cast .I128 m).val = x.m0 := (cast_up m).trans em
  step with sc as ⟨i2, e2⟩
  step with Glaze.one_spec as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with I128.mul_spec (x := IScalar.cast .I128 m) (y := glaze.fixed.LN2) (by rw [cm, hL]; scalar_tac) (by rw [cm, hL]; scalar_tac) as ⟨i6, e6⟩
  rw [cm, hL] at e6
  have n4 : 0 ≤ i4.val * 2 ^ 64 := by rw [e4, e2, e3]; positivity
  have es : (i4.val * 2 ^ 64).tdiv i6.val = x.scale := by rw [Int.tdiv_eq_ediv_of_nonneg n4, e4, e2, e3, e6, X.e2]
  step with div_spec i4 i6 (by omega) (by rw [es, abs_lt]; omega) as ⟨sc', esc⟩
  rw [es] at esc
  step with sc as ⟨i8, e8⟩
  step with quot rows.LN2_WIDE (IScalar.cast .I128 m) i8 (2 ^ 108) (by rw [hW, cm]; omega) (by omega) (by rw [hW, cm, e8, ← X.e3]; exact v1) (by norm_num) as ⟨inv, einv⟩
  rw [hW, cm, e8, ← X.e3] at einv
  have cb := cast_up r.b5
  step as ⟨i10, e10⟩
  rw [esc, cb] at e10
  step as ⟨i11, e11⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e10] at e11
  step with shr i11 _ 64 hF (by omega) as ⟨i12, e12⟩
  have e12 : i12.val = x.b := by rw [e12, e11, X.e4]; rfl
  have cb' : (IScalar.cast .I64 i12).val = x.b := (cast_down (by rw [e12, abs_lt]; omega)).trans e12
  generalize IScalar.cast .I64 i12 = b at cb' ⊢
  step with shl 1#i128 _ 120 hN (by omega) (by decide) as ⟨one, eo⟩
  have eo : one.val = 2 ^ 120 := eo
  step with shl' 3#i128 22#i32 22 rfl (by omega) (by decide) as ⟨i14, e14⟩
  have e14 : i14.val = 3 * 2 ^ 22 := e14
  have c1' := cast_up r.m1
  step with quot rows.LN2_WIDE (IScalar.cast .I128 r.m1) i14 (2 ^ 111) (by rw [hW, c1']; omega) (by omega) (by rw [hW, c1', e14, ← X.e5]; exact t1) (by norm_num) as ⟨t, et⟩
  rw [hW, c1', e14, ← X.e5] at et
  step as ⟨i15, e15⟩
  step as ⟨i16, e16⟩
  step with shr i15 i16 8 (by omega) (by omega) as ⟨i17, e17⟩
  step as ⟨i19, e19⟩
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  have rt : (i22.val : ℤ) = x.root := by
    have := root_eq i19 (by omega) i17 (by omega) i21 (by rw [e21, hN])
    rw [e22, X.e6, Int.sqrt, ← et, ← eo, ← e19, eo, ← this, Int.toNat_natCast]
  have cr : (UScalar.hcast .I128 i22).val = x.root := by
    rw [UScalar.hcast_val_eq, rt]; exact Int.bmod_eq_of_le (by simp only [IScalarTy.numBits]; omega) (by simp only [IScalarTy.numBits]; omega)
  generalize UScalar.hcast .I128 i22 = root at cr ⊢
  have cb2 := (cast_up b).trans cb'
  step as ⟨i24, e24⟩
  rw [cb2, einv] at e24
  step as ⟨i25, e25⟩
  step with shr i24 i25 6 (by omega) (by omega) as ⟨big, ebig⟩
  have e2' : rounded (big.val * big.val) rows.FINE.val = x.square := by rw [hN, ebig, e24, X.e7, pow_two]
  step with mul_shift_spec big big rows.FINE (by omega) (by omega) (by rw [e2', abs_lt]; omega) as ⟨b2, eb2⟩
  rw [e2'] at eb2
  step with log_spec t (by omega) as ⟨i26, e26⟩
  rw [et] at e26
  step as ⟨i27, e27⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at e27
  step as ⟨i28, e28⟩
  step as ⟨i29, e29⟩
  rw [eo, et] at e29
  step with quot b2 one i29 (2 ^ 115) (by rw [eb2, eo]; omega) (by omega) (by rw [eb2, eo, e29]; omega) (by norm_num) as ⟨i30, e30⟩
  rw [eb2, eo, e29] at e30
  step as ⟨i31, e31⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega)] at e31
  step as ⟨ct, ect⟩
  have ect : ct.val = x.Ct := by rw [ect, e28, e27, e31, e30, e26, X.e8]
  step as ⟨i32, e32⟩
  have c32 := (cast_up i32).trans e32
  step with quot one (IScalar.cast .I128 i32) 100000000#i128 (2 ^ 115) (by rw [eo, c32]; omega) (by decide) (by rw [eo, c32, ← pow_two]; exact q0.trans q1) (by norm_num) as ⟨d2, ed2⟩
  have ed2 : d2.val = 2 ^ 120 * r.d0.val ^ 2 / 10 ^ 8 := by rw [ed2, eo, c32, pow_two]; rfl
  step as ⟨i34, e34⟩
  rw [eb2, ed2] at e34
  step as ⟨i35, e35⟩
  rw [eo, et] at e35
  step with quot i34 one i35 (2 ^ 115) (by rw [e34, eo]; omega) (by omega) (by rw [e34, eo, e35]; omega) (by norm_num) as ⟨i36, e36⟩
  rw [e34, eo, e35] at e36
  step as ⟨i37, e37⟩
  step with shr i36 i37 56 (by omega) (by omega) as ⟨room, eroom⟩
  have rm : 0 ≤ room.val ∧ room.val ≤ 2 ^ 60 := by omega
  have eroom : room.val = x.room := by rw [eroom, e36, X.e9]
  step with Glaze.derive_spec { r.core with b := 1000#i64 } ⟨by simp, ⟨l0, l1⟩, by have := S.dev; simp only; omega, by have := S.signers; simp only; omega,
    .inr S.bits.1, by have := S.dev; simp only; omega⟩ as ⟨d, D⟩
  step as ⟨i38, e38⟩
  step as ⟨i39, e39⟩
  step with down_spec b2 i39 57 (by omega) (by omega) (by rw [abs_lt]; omega) as ⟨i40, e40⟩
  rw [eb2] at e40
  step with Glaze.units_spec i40 (by rw [e40, roundedUp]; omega) (by rw [e40, roundedUp]; omega) as ⟨i41, e41⟩
  step with mul_shift_spec sc' root rows.FINE (by omega) (by omega) (by rw [esc, cr, hN]; exact sr.trans (by norm_num)) as ⟨i42, e42⟩
  rw [esc, cr, hN] at e42
  step with quot inv one root (2 ^ 108) (by rw [einv, eo]; omega) (by omega)
    (by rw [einv, eo, cr]; exact vr) (by norm_num) as ⟨i43, e43⟩
  rw [einv, eo, cr] at e43
  step with shl' 1#i128 72#i32 72 rfl (by omega) (by decide) as ⟨i44, e44⟩
  have e44 : i44.val = 2 ^ 72 := e44
  step as ⟨i45, e45⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e44] at e45
  have e45 : i45.val = 2 ^ 72 / 10 ^ 6 := e45
  step as ⟨i46, e46⟩
  step as ⟨i47, e47⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), e46, eroom, e45] at e47
  step as ⟨i48, e48⟩
  step with down_spec ct i48 56 (by omega) (by omega) (by rw [abs_lt]; omega) as ⟨i49, e49⟩
  rw [ect] at e49
  step with Glaze.units_spec i49 (by rw [e49, roundedUp]; omega) (by rw [e49, roundedUp]; omega) as ⟨i50, e50⟩
  step as ⟨i51, e51⟩
  step as ⟨i52, e52⟩
  have e52 : i52.val = 2 ^ 20 := by rw [e52]; simp [I64.size, I64.numBits, Glaze.shl_eq]
  step as ⟨i53, e53⟩
  step as ⟨i54, e54⟩
  step as ⟨i55, e55⟩
  have e55 : i55.val = (25998000 * x.b + 2 ^ 20 - 1) / 2 ^ 20 := by rw [e55, Scalar.shr_eq, e54, e53, e52, e51, cb', mul_comm]
  step with forms r.form as ⟨o, eo'⟩
  rw [if_pos h.2.2.1] at eo'
  obtain ⟨l, rfl, hl'⟩ := eo'
  step as ⟨i56, e56⟩
  step as ⟨i57, e57⟩
  step with down_spec t i57 25 (by omega) (by omega) (by rw [abs_lt]; omega) as ⟨i58, e58⟩
  step as ⟨i59, e59⟩
  rw [Int.tdiv_eq_ediv_of_nonneg (by omega), eb2] at e59
  have e59 : i59.val = x.square / 2 := e59
  step as ⟨i60, e60⟩
  step as ⟨i61, e61⟩
  step with down_spec i60 i61 40 (by omega) (by omega) (by rw [abs_lt]; omega) as ⟨i62, e62⟩
  step as ⟨i63, e63⟩
  step with down_spec root i63 24 (by omega) (by omega) (by rw [abs_lt]; omega) as ⟨i64, e64⟩
  obtain ⟨⟨f1, f2, f3⟩, -, -, ⟨w1, w2, -⟩, v12, v0'⟩ := D
  have lv := S.level
  have w0 : 0 ≤ window := by decide +kernel
  have w1 : d.level.val = level r := w1
  have w2 : d.window.val = window := w2
  step with far_spec d.level d.window (by omega) as ⟨fr, efr⟩
  have cell : d.cell.val = 4092 := by rw [f3]; simp only [S.bits.1]; decide
  have vs : pairs [d.var1, d.var2, d.var0] = variances r := by
    have := S.dev
    simp only [pairs, List.map_cons, List.map_nil, List.cons.injEq, and_true, cell] at v12 v0' ⊢
    rw [if_neg (by omega)] at v0'
    rw [variances, v12.1, v12.2, v0']
  have bits : d.cell_bits.val = 11 := by rw [f2]; exact S.bits.1
  have fo : followOf r = x := ex
  refine ⟨⟨?_, hl'⟩, ⟨⟨f1, bits, cell, ?_, ?_, w1, w2, rfl, vs, ?_⟩, ?_⟩, ⟨⟨f1, bits, cell, ?_, ?_, w1, w2, rfl, vs, ?_⟩, ?_⟩, ?_⟩ <;>
    simp only [numbersOf, numbers, fo, em, cb', e50, e49, e55, e41, e40, esc, einv, e42, e43, e47, e58, et, e62, e60, e59, ect, e64, cr, efr, w1, w2, far,
      and_self, IScalar.ofInt_val_eq]

end Refine.GlazeJoined.RowsProof
