import Refine.RimeEarned.Proof.Test.Words
import Refine.RimeEarned.Proof.Rows
/-! # Division by public numbers, and the reduced exponent -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open ControlFlow Basics Signed Fx Rust.Scalar
namespace Exact
omit [rime_earned.Ext] in
theorem div_inverse {A D M : ℕ} (hD : 0 < D) (h : A * D < M) : A * (M / D + 1) / M = A / D := by
  have a := Nat.div_add_mod M D; have a' := Nat.mod_lt M hD
  have b := Nat.div_add_mod A D; have b' := Nat.mod_lt A hD
  generalize M / D = I at *; generalize M % D = r at *; generalize A / D = u at *; generalize A % D = v at *
  subst a b
  refine Nat.div_eq_of_lt_le (by nlinarith [Nat.zero_le (v * (I + 1)), Nat.mul_le_mul_left u a'.le]) ?_
  refine Nat.lt_of_mul_lt_mul_left (a := D) ?_
  nlinarith [Nat.mul_le_mul_right (D * I + r) (Nat.succ_le_of_lt b'), Nat.zero_le ((D * u + v) * r)]
theorem inverse_val (d : U64) (h : 1 ≤ d.val) : test.inverse d ⦃ r => r.val = 2 ^ 64 / d.val + 1 ⦄ := by
  unfold test.inverse
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl _ _ 64 rfl (by omega)) fun i hi => ?_
  replace hi : i.val = 2 ^ 64 := hi
  refine spec_bind (U128.div_spec _ (by rw [Fx.up]; omega)) fun i2 h2 => ?_
  rw [Fx.up, hi] at h2
  have := Nat.div_le_self (2 ^ 64) d.val
  refine spec_mono (U128.add_spec (by simp [U128.max, U128.numBits]; omega)) fun r hr => ?_
  rw [hr, h2]; rfl
theorem over_val (y : U64) (inv : U128) {d : ℕ} (hd : 1 ≤ d) (hi : inv.val = 2 ^ 64 / d + 1) (h : y.val * d < 2 ^ 64) :
    test.over y inv ⦃ r => r.val = y.val / d ⦄ := by
  unfold test.over
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun i2 h2 => (spec_ok _).2 ?_
  have := lt64 y
  have := Nat.div_le_self (2 ^ 64) d
  have b : y.val * inv.val ≤ (2 ^ 64 - 1) * (2 ^ 64 + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [wmul, Fx.up, Nat.mod_eq_of_lt (by omega), hi, div_inverse hd h] at h2
  have := Nat.div_le_self y.val d
  rw [c64, h2, Nat.mod_eq_of_lt (by omega)]
omit [rime_earned.Ext] in
/-- One more word of a long division. -/
theorem long_step {X d P : ℕ} (hd : 0 < d) (hP : P = X / 2 ^ 32) :
    X / d = P / d * 2 ^ 32 + (P % d * 2 ^ 32 + X % 2 ^ 32) / d ∧ X % d = (P % d * 2 ^ 32 + X % 2 ^ 32) % d := by
  have e : X = (P % d * 2 ^ 32 + X % 2 ^ 32) + P / d * 2 ^ 32 * d := by
    have := Nat.div_add_mod X (2 ^ 32); have := Nat.div_add_mod P d
    rw [← hP] at *
    nlinarith
  constructor
  · conv_lhs => rw [e]
    rw [Nat.add_mul_div_right _ _ hd, Nat.add_comm]
  · conv_lhs => rw [e]
    rw [Nat.add_mul_mod_self_right]
theorem divided_spec (y : U128) (d : U64) (hd : 1 ≤ d.val ∧ d.val < 2 ^ 16) : test.divided y d ⦃ r => r.val = y.val / d.val ⦄ := by
  unfold test.divided test.divided_loop
  refine spec_bind (inverse_val d hd.1) fun inv hi => ?_
  have hy := lt128 y
  refine span_loop steps32 _ (fun k (s : U128 × U64) => s.1.val = y.val / 2 ^ (128 - 32 * k) / d.val ∧
    s.2.val = y.val / 2 ^ (128 - 32 * k) % d.val) _ _ _ _ ?_ ?_ ?_
  · have : y.val / 2 ^ 128 = 0 := Nat.div_eq_of_lt hy
    exact ⟨by show 0 = y.val / 2 ^ 128 / _; rw [this, Nat.zero_div], by show 0 = y.val / 2 ^ 128 % _; rw [this, Nat.zero_mod]⟩
  · rintro i it it' ⟨o, l⟩ - hi4 e ⟨h1, h2⟩
    have hi4 : i.val < 4 := hi4
    dsimp only at h1 h2
    simp only [test.divided_loop.body, e, bind_tc_ok, lift]
    have ll : l.val < d.val := h2 ▸ Nat.mod_lt _ (by omega)
    refine spec_bind (shl64 l _ 32 rfl (by omega)) fun a ha => ?_
    rw [Nat.mod_eq_of_lt (by omega)] at ha
    step as ⟨i1, g1⟩
    step as ⟨i2, g2⟩
    step as ⟨i3, g3, _⟩
    obtain ⟨X, hX⟩ : ∃ X, X = y.val / 2 ^ (128 - 32 * (i.val + 1)) := ⟨_, rfl⟩
    have e3 : i3.val = X := by rw [g3, hX, Nat.shiftRight_eq_div_pow, g2, g1, show 96 - 32 * i.val = 128 - 32 * (i.val + 1) by omega]
    have hP : y.val / 2 ^ (128 - 32 * i.val) = X / 2 ^ 32 := by
      rw [hX, Nat.div_div_eq_div_mul, ← pow_add, show 128 - 32 * (i.val + 1) + 32 = 128 - 32 * i.val by omega]
    obtain ⟨s1, s2⟩ := long_step (X := X) (d := d.val) (by omega) hP
    rw [← h1, ← h2] at s1
    rw [← h2] at s2
    have e5 : (core.convert.num.FromU64U32.from (UScalar.cast .U32 i3)).val = X % 2 ^ 32 := by
      rw [core.convert.num.FromU64U32.from_val_eq, UScalar.cast_val_eq, e3]; rfl
    have ew : (a ||| core.convert.num.FromU64U32.from (UScalar.cast .U32 i3)).val = l.val * 2 ^ 32 + X % 2 ^ 32 := by
      rw [UScalar.val_or, ha, e5, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
    generalize (a ||| core.convert.num.FromU64U32.from (UScalar.cast .U32 i3)) = word at ew ⊢
    have hm := Nat.mod_lt X (show 0 < 2 ^ 32 by norm_num)
    have lw : word.val < d.val * 2 ^ 32 := by omega
    have lw' : word.val * d.val < 2 ^ 64 := by nlinarith
    refine spec_bind (over_val word inv hd.1 hi lw') fun q hq => ?_
    have lq : q.val < 2 ^ 32 := by rw [hq, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have lo : o.val < 2 ^ 96 := by
      have : y.val / 2 ^ (128 - 32 * i.val) < 2 ^ 96 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        exact hy.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact h1 ▸ (Nat.div_le_self _ _).trans_lt this
    refine spec_bind (shl o _ 32 rfl (by omega)) fun b hb => (spec_ok _).2 (.inl ⟨_, rfl, ?_, ?_⟩)
    · rw [Nat.mod_eq_of_lt (by omega)] at hb
      show (b ||| _).val = _
      rw [UScalar.val_or, hb, Fx.up, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt lq, Nat.shiftLeft_eq, ← hX, s1, hq, ew]
    · show (core.num.U64.wrapping_sub _ _).val = _
      have m := Nat.div_add_mod word.val d.val
      have m' := Nat.div_mul_le_self word.val d.val
      have := lt64 word
      rw [wsub64, wmul64, hq, ← hX, s2, ← ew, Nat.mod_eq_of_lt (show word.val / d.val * d.val < 2 ^ 64 by omega)]
      rw [Nat.mul_comm] at m
      have := Nat.mod_le word.val d.val
      omega
  · rintro it it' ⟨o, l⟩ e ⟨h1, -⟩
    simp only [test.divided_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩
omit [rime_earned.Ext] in
/-- den is a power of two times a number below 2^16. -/
theorem den_split : ∀ ρ ∈ rows, let t := (List.range 64).findIdx ρ.den.testBit
    t < 32 ∧ 1 ≤ ρ.den >>> t ∧ ρ.den >>> t < 2 ^ 16 ∧ 2 ^ t * (ρ.den >>> t) = ρ.den := by decide +kernel
theorem reduced_spec (h : IsRow x ρ) (e : I128) (he : e.val ≤ 2 ^ 99 * ρ.den ^ 2) :
    test.reduced x e ⦃ r => r.val = 2 ^ 20 * (e.val.toNat ⌈/⌉ ρ.den ^ 2 : ℕ) ∧ |r.val| < 2 ^ 120 ⦄ := by
  obtain ⟨d1, d2, -⟩ := h.sizes.den
  obtain ⟨t1, t2, t3, t4⟩ := den_split ρ h.1
  have be : -2 ^ 127 ≤ e.val ∧ e.val < 2 ^ 127 := e.hBounds
  have lD : 1 ≤ ρ.den * ρ.den ∧ ρ.den * ρ.den < 2 ^ 19 * 2 ^ 19 := ⟨Nat.mul_pos d1 d1, Nat.mul_lt_mul'' d2 d2⟩
  unfold test.reduced
  refine spec_bind (den_spec h) fun i h0 => spec_bind (den_spec h) fun i1 h1 => ?_
  step as ⟨t, ht⟩
  rw [h1] at ht
  rw [← ht] at t1 t2 t3 t4
  step as ⟨odd, ho, _⟩
  rw [h0] at ho
  rw [← ho] at t2 t3 t4
  refine spec_bind (den_spec h) fun den h2 => ?_
  step as ⟨i3, g⟩
  replace g := g.trans (shr_sign _ (k := 127) rfl)
  simp only [lift, bind_tc_ok]
  step as ⟨neg, gn⟩
  have m : Mask neg (e.val < 0) := gn ▸ mask_of_sign g .U128
  have : den.val * den.val < 2 ^ 38 := by rw [h2]; omega
  step as ⟨i5, g5⟩
  rw [h2] at g5
  step as ⟨i6, g6⟩
  step as ⟨t', ht'⟩
  rw [h2, ← ht] at ht'
  step as ⟨t2', ht2⟩
  step as ⟨i8, g8, _⟩
  refine spec_bind (divided_spec i8 odd ⟨t2, t3⟩) fun q0 gq0 => spec_bind (divided_spec q0 odd ⟨t2, t3⟩) fun q gq => ?_
  have hc := hcast128 e
  have v := m.not.and_right (IScalar.hcast .U128 e)
  have v' : (IScalar.hcast .U128 e &&& ~~~neg).val = e.val.toNat := by rw [v]; split <;> omega
  rw [wadd, Fx.up, v', g6, g5, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow] at g8
  have eD : 2 ^ t2'.val * odd.val * odd.val = ρ.den ^ 2 := by rw [ht2, ht', ← t4]; ring
  have eq : q.val = e.val.toNat ⌈/⌉ ρ.den ^ 2 := by
    rw [gq, gq0, g8, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.mul_assoc, eD, Nat.ceilDiv_eq_add_pred_div, sq]
    congr 1; omega
  have lq : q.val ≤ 2 ^ 99 := by
    rw [eq, ceilDiv_le_iff_le_mul (by positivity)]
    have : ((ρ.den ^ 2 * 2 ^ 99 : ℕ) : ℤ) = 2 ^ 99 * ρ.den ^ 2 := by push_cast; ring
    omega
  refine spec_bind (shl _ _ 20 rfl (by omega)) fun s hs => (spec_ok _).2 ?_
  rw [Nat.mod_eq_of_lt (by omega)] at hs
  have ev : (UScalar.hcast .I128 s).val = s.val := by rw [UScalar.hcast_val_eq]; exact b128 (by rw [abs_lt]; omega)
  rw [ev, ← eq, abs_lt]
  omega
end Exact
end Refine.RimeEarned
