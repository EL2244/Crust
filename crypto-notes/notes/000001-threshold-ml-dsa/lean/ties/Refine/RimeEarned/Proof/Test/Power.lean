import Refine.RimeEarned.Proof.Test.Shift
import Refine.RimeEarned.Proof.Test.Divide
import Refine.RimeEarned.Proof.Test.Weights
/-! # The exponent -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open ControlFlow Basics Signed Fx Rust.Scalar
namespace Exact
theorem power_mod (h : IsRow x ρ) (y n : Slice SignedPoly) (w : Slice Long) {Y N W u I} (hy : Holds ρ.l y.val Y) (hn : Holds ρ.k n.val N)
    (hw : Holds (ρ.l + ρ.k) w.val W) (hu : IsPlaces ρ u I) : test.power x y n w u ⦃ (Mod · (ρ.power Y N W I)) ⦄ := by
  have hρ := h.sizes
  obtain ⟨d1, d2, lm⟩ := hρ.den
  have el := h.lm; have := hρ.k
  have one1 : (1#usize).val = 1 := rfl
  unfold test.power
  refine spec_bind (l1_spec h) fun a ha => spec_bind (upTo_spec w hw _ (by omega)) fun one h1 => ?_
  refine spec_bind (l1_spec h) fun a' ha' => spec_bind (from_spec w hw _ (by omega)) fun two h2 => ?_
  rw [ha] at h1
  rw [ha', Nat.add_sub_cancel_left] at h2
  refine spec_bind (den_spec h) fun den hd => ?_
  refine spec_bind (refined_spec n two hρ hn h2 hu) fun ⟨square, inner⟩ ⟨m1, m2⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (upTo_spec n hn _ (by omega)) fun s0 k0 => spec_bind (upTo_spec two h2 _ (by omega)) fun s1 k1 => ?_
  refine spec_bind (along_spec s0 s1 k0 k1) fun i m3 => ?_
  refine spec_bind (from_spec n hn _ (by omega)) fun s2 k2 => spec_bind (from_spec two h2 _ (by omega)) fun s3 k3 => ?_
  refine spec_bind (along_spec s2 s3 k2 k3) fun i1 m4 => spec_bind (second_spec h m3 m4 m2) fun rest m5 => ?_
  refine spec_bind (along_spec y one hy h1) fun i3 m6 => spec_bind (times_mod x.b1 m6) fun i4 m7 => ?_
  refine spec_bind (squares_mod one h1) fun i14 m12 => ?_
  refine spec_bind (upTo_spec two h2 _ (by omega)) fun s4 k4 => spec_bind (squares_mod s4 k4) fun i6 m9 => ?_
  refine spec_bind (from_spec two h2 _ (by omega)) fun s5 k5 => spec_bind (squares_mod s5 k5) fun i7 m10 => ?_
  refine spec_bind (weigh_mod h m12 m9 m10 m1) fun energy m13 => ?_
  have : den.val * den.val < 2 ^ 19 * 2 ^ 19 := by rw [hd]; exact Nat.mul_lt_mul'' d2 d2
  step as ⟨i18, g18⟩
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ 45#i32 (by decide) (by decide)) fun i20 ⟨g20, _⟩ => ?_
  have g20 : i20.val = x.lm.val * 2 ^ 45 := by
    rw [g20, wide_val, Int.shiftLeft_eq]; exact b128 (by show |(x.lm.val : ℤ) * 2 ^ 45| < _; rw [abs_lt]; omega)
  refine spec_bind (times_mod i18 (Mod.refl g20)) fun fx m15 => ?_
  refine spec_bind (shl64 den _ 11 rfl (by omega)) fun i21 g21 => ?_
  rw [Nat.mod_eq_of_lt (by omega)] at g21
  refine spec_bind (times_mod i21 (m7.add m5)) fun i22 m16 => (spec_ok _).2 ?_
  obtain ⟨nd, sc⟩ := scored hρ hu
  have w1 := weight_sum hρ nd sc fun p => N p * W (256 * ρ.l + p)
  have w2 := weight_sum hρ nd sc fun p => W (256 * ρ.l + p) ^ 2
  simp only [← mul_assoc] at w1
  convert (m16.add m13).add m15 using 1
  rw [Row.power, Row.energy, w1, w2, g21, g18, hd, h.b1, el]
  simp only [one1, Nat.mul_one]
  push_cast; ring
theorem exponent_val (h : IsRow x ρ) (rest : Slice Long) {X} (hX : Holds (ρ.l + ρ.k) rest.val X)
    (hb : ∀ p < 256 * (ρ.l + ρ.k), |X p| ≤ 2 ^ 29 * ρ.den ∧ |X p| ≤ 2 ^ 42) {c z} (hc : IsBall c z) (y n : Slice SignedPoly) {Y N}
    (hy : Holds ρ.l y.val Y ∧ Within (256 * ρ.l) (2 ^ 20) Y) (hn : Holds ρ.k n.val N ∧ Within ρ.nP (2 ^ 20) N) {u I} (hu : IsPlaces ρ u I) :
    test.exponent x rest c y n u ⦃ e => e.val = ρ.exponent X z Y N I ∧ |e.val| < 2 ^ 120 ⦄ := by
  have hm : Within (256 * (ρ.l + ρ.k)) (min (2 ^ 29 * ρ.den) (2 ^ 42)) X := fun p hp => by have := hb p hp; omega
  obtain ⟨p1, p2⟩ := power_small h.sizes I hy.2 hn.2 (times_within hc.2.2 hm)
  unfold test.exponent
  refine spec_bind (shift_spec hc rest hX fun p hp => by have := hb p hp; omega) fun w hw => ?_
  refine spec_bind (power_mod h y n _ hy.1 hn.1 (by rwa [deref_val]) hu) fun e he => ?_
  have := he.exact p1
  rw [Row.exponent, ← this]
  exact reduced_spec h e (this ▸ p2)
end Exact
end Refine.RimeEarned
