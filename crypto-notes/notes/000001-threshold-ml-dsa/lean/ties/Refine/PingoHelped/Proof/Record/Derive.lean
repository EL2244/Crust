import Refine.PingoHelped.Proof.Low.Derive
import Refine.PingoHelped.Statement.Plans
/-! # derive on the rows of all forms -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open _root_.Pingo
open Rust.Scalar
open Refine.Glaze (rounded mul_div_spec mul_shift_spec)

/-- Follows, for signer sets of up to 25. -/
def Wide (r : Coin.Row) : Prop :=
  (r.B4 ≤ 2000 ∧ r.level2 ≤ 400 ∧ r.f < r.T ∧ r.T ≤ 25 ∧ r.Bt < 2 ^ 20 ∧ r.v0 < 2 ^ 12 ∧ r.v1 < 2 ^ 12) ∧
  (2 ^ 212 / ln2w * (r.B4 : ℤ) / 10000 / 2 ^ 64 = r.Bt ∧ stepsOf r.level2 = r.v0 ∧ stepsOf (r.level2 + 600) = r.v1 ∧
    (r.v0 + r.v1 + 8192) / 512 * 256 = r.far ∧ Glaze.rounded (r.Bt * r.Bt * ln2w) 100 = r.half ∧ r.half < 2 ^ 70 ∧
    (2 ^ 83 + 226 * r.Bt * 2 ^ 69 / 10000 + 2 ^ 200 / (100000 * (ln2w / 2 ^ 17))) / 2 ^ 20 = r.theta) ∧
  44 ≤ r.extra ∧ r.extra ≤ 60 ∧ (∀ e < r.extra - 44, 10000 * 4 ^ e ≤ 2574 * 2574 * (r.T - 1).choose r.f) ∧
    2574 * 2574 * (r.T - 1).choose r.f < 10000 * 4 ^ (r.extra - 44)
theorem wide : ∀ l ∈ online ++ aheadLines ++ dealtLines, Wide l.base := by unfold Wide; decide +kernel

set_option maxHeartbeats 1000000 in
theorem derive_wide (x : params.Row) (r : Coin.Row) (hx : Nine x r) (h : Wide r) : params.derive x ⦃ d => d.row = x ∧ IsRow d r ⦄ := by
  obtain ⟨r1, r2, r3, r4, r5, r6, a7, a8, r7⟩ := hx
  obtain ⟨⟨b1, l1, f1, t1, s1, s2, s3⟩, ⟨g1, g2, g3, g4, g5, g5', g6⟩, x1, x2, x3, x4⟩ := h
  rw [← a7] at g1
  rw [← a8] at g2 g3
  have b0 : 0 ≤ x.b.val := by omega
  have l0 : 0 ≤ x.level.val := by omega
  replace b1 : x.b.val ≤ 2000 := by omega
  replace l1 : x.level.val ≤ 400 := by omega
  have hL : params.LN2_WIDE.val = ln2w := LN2_val
  have w : 2 ^ 212 / ln2w = 111623122224681666408825855 := by decide +kernel
  have w2 : 100000 * (ln2w / 2 ^ 17) = 44987824101545962169255093148070200000 := by decide +kernel
  have := STEP_BITS_val
  unfold params.derive
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have t0 : (i.val * i1.val).tdiv params.LN2_WIDE.val = 2 ^ 212 / ln2w := by
    rw [ei, e1, hL, shl128 _ (by norm_num), shl128 _ (by norm_num)]; decide +kernel
  step with mul_div_spec i i1 params.LN2_WIDE (by rw [hL]; decide) (by rw [t0, w]; norm_num) as ⟨sc, es⟩
  rw [t0, w] at es
  have c2 := up128 x.b
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  have v5 : i5.val = r.Bt := by rw [e5, shr_eq, e4, Int.tdiv_eq_ediv_of_nonneg (by rw [e3, c2, es]; positivity), e3, c2, es, ← g1, w]
  have vb : (IScalar.cast .I64 i5).val = r.Bt := by
    rw [IScalar.cast_val_eq, v5]; simp only [IScalarTy.numBits]; exact Int.bmod_eq_of_le (by norm_num) (by norm_num; omega)
  generalize IScalar.cast .I64 i5 = b at vb ⊢
  have cb := up128 b
  have bb : (r.Bt : ℤ) * r.Bt < 2 ^ 40 := by
    have : r.Bt * r.Bt < 2 ^ 20 * 2 ^ 20 := Nat.mul_lt_mul'' s1 s1
    exact_mod_cast this
  have bb' : (0 : ℤ) ≤ r.Bt * r.Bt := by positivity
  step as ⟨b2, eb2⟩
  rw [cb, vb] at eb2
  step with steps_spec x.level l0 (by omega) as ⟨lo, elo⟩
  step as ⟨i8, e8⟩
  step with steps_spec i8 (by omega) (by omega) as ⟨hi, ehi⟩
  rw [g2] at elo
  rw [e8, g3] at ehi
  step as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step as ⟨i11, e11⟩
  step as ⟨i12, e12⟩
  step as ⟨i13, e13⟩
  step as ⟨i14, e14⟩
  step as ⟨far, efar⟩
  step with mul_shift_spec b2 params.LN2_WIDE 100#u32 (by simp) (by simp) (by rw [eb2, hL]; show |rounded _ 100| < _; rw [g5, abs_lt]; omega) as ⟨half, eh⟩
  step as ⟨i15, e15⟩
  step as ⟨i17, e17⟩
  step as ⟨i18, e18⟩
  rw [shl128 _ (by norm_num)] at e15 e18
  have t1' : (i17.val * i18.val).tdiv 10000 = 226 * r.Bt * 2 ^ 69 / 10000 := by
    rw [e17, e18, cb, vb, Int.tdiv_eq_ediv_of_nonneg (by omega)]
  step with mul_div_spec i17 i18 10000#i128 (by simp) (by show |Int.tdiv _ 10000| < _; rw [t1', abs_lt]; omega) as ⟨i19, e19⟩
  rw [t1'] at e19
  step as ⟨i20, e20⟩
  step as ⟨i21, e21⟩
  step as ⟨i22, e22⟩
  step as ⟨i23, e23⟩
  rw [hL, shr_eq] at e23
  have w3 : ln2w / 2 ^ 17 = 449878241015459621692550931480702 := by omega
  step as ⟨i24, e24⟩
  have t2 : (i21.val * i22.val).tdiv i24.val = 2 ^ 200 / (100000 * (ln2w / 2 ^ 17)) := by
    rw [e21, e22, e24, e23, shl128 _ (by norm_num), shl128 _ (by norm_num)]; decide +kernel
  have w4 : 2 ^ 200 / (100000 * (ln2w / 2 ^ 17)) = 35719399111898133250824 := by decide +kernel
  step with mul_div_spec i21 i22 i24 (by rw [e24, e23]; decide) (by rw [t2, w4]; norm_num) as ⟨i25, e25⟩
  rw [t2] at e25
  step as ⟨i26, e26⟩
  step as ⟨tol, et⟩
  step as ⟨i27, e27⟩
  step with choose_spec i27 x.f (by omega) (by omega) as ⟨i28, e28⟩
  rw [e27, r1, r3] at e28
  step with extra_spec (UScalar.cast .U64 i28) (r.extra - 44) (by omega) (by rwa [usize_cast_u64, e28]) (by rwa [usize_cast_u64, e28]) as ⟨e, ee⟩
  step as ⟨i29, e29⟩
  step as ⟨i30, e30⟩
  refine ⟨r1, r2, r3, r4, r5, r6, r7, vb, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, ?_, ?_, by dsimp only; omega⟩
  · rw [eh, eb2, hL]; exact g5
  · rw [et, shr_eq, e26, e20, e15, e19, e25, ← g6]

end Refine.PingoHelped
