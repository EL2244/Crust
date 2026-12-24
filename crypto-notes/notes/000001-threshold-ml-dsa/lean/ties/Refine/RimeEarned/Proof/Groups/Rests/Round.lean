import Refine.RimeEarned.Proof.Groups.Class
/-! # The rounding of sums -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
omit [rime_earned.Ext] in
theorem round_math {B e : ℕ} (hB : B = 3 ∨ B = 5) (he : e = 19 ∨ e = 29) {y : ℤ} (hy : |y| ≤ 3 * 2 ^ 55 - 2 ^ 40) :
    let a := (y + B * 2 ^ (e - 1)) / 2 ^ e + B * 2 ^ 36
    0 ≤ a ∧ a < 2 ^ 41 ∧ |(B : ℤ) * 2 ^ (e - 1)| ≤ 2 ^ 31 ∧
      ((a.toNat * ((2 ^ 64 + B - 1) / B) / 2 ^ 64 : ℕ) : ℤ) - 2 ^ 36 = (y + 2 ^ (e - 1) * B) / (2 ^ e * B) := by
  rw [abs_le] at hy
  rcases hB with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num <;> omega
omit [rime_earned.Ext] in
theorem size64 : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
theorem round_row (v : Slice (Array I64 256#usize)) {n : ℕ} {y F : ℕ → ℤ} (l : Usize) (hl : l.val < n) (e : U32) (he : e.val = 19 ∨ e.val = 29)
    (bar lift : I64) (inv : U128) {B : ℕ} (hB : B = 3 ∨ B = 5) (hb : bar.val = B) (hf : lift.val = B * 2 ^ 36)
    (hi : inv.val = (2 ^ 64 + B - 1) / B) (hy : ∀ p < 256 * n, |y p| ≤ 3 * 2 ^ 55 - 2 ^ 40)
    (hF : ∀ p, F p = (y p + 2 ^ (e.val - 1) * B) / (2 ^ e.val * B)) (hv : Holds n v.val fun p => if p < 256 * l.val then F p else y p) :
    groups.rests.Source.round_loop0_loop0 ⟨0#usize, 256#usize⟩ v e bar inv lift l
      ⦃ r => Holds n r.val fun p => if p < 256 * (l.val + 1) then F p else y p ⦄ := by
  unfold groups.rests.Source.round_loop0_loop0
  refine index_loop _ (fun k (r : Slice (Array I64 256#usize)) => Holds n r.val fun p => if p < 256 * l.val + k then F p else y p)
    _ _ _ _ (by simp) hv ?_ ?_
  · rintro c it it' r hc en h
    have hc : c.val < 256 := hc
    have lr : r.val.length = n := h.1
    simp only [groups.rests.Source.round_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, Std.lift]
    refine spec_bind (slice_index r l (by omega)) fun a ha => spec_bind (array_index a c hc) fun u hu => ?_
    have eu : u.val = y (256 * l.val + c.val) := by rw [hu, ha, h.at hl hc, if_neg (by omega)]
    obtain ⟨m1, m2, m3, m4⟩ := round_math hB he (hy (256 * l.val + c.val) (by omega))
    have yb := hy (256 * l.val + c.val) (by omega)
    rw [← hF] at m4
    generalize y (256 * l.val + c.val) = Y at eu m1 m2 m4 yb
    have e19 : 19 ≤ e.val ∧ e.val ≤ 29 := by omega
    clear he
    step as ⟨i1, e1⟩
    step as ⟨i2, e2, _⟩
    have e2 : i2.val = B * 2 ^ (e.val - 1) := by rw [e2, hb, e1, Int.shiftLeft_eq, size64]; exact Signed.b64 (z := (B : ℤ) * 2 ^ (e.val - 1)) (by omega)
    have e3 := Signed.add64 u i2 (by rw [eu, e2]; exact (abs_add_le _ _).trans_lt (by omega))
    generalize core.num.I64.wrapping_add u i2 = i3 at e3 ⊢
    step as ⟨i4, e4, _⟩
    rw [Scalar.shr_eq, e3, eu, e2] at e4
    have e5 := Signed.add64 i4 lift (by rw [e4, hf, abs_lt]; omega)
    rw [e4, hf] at e5
    generalize core.num.I64.wrapping_add i4 lift = i5 at e5 ⊢
    rw [← e5] at m1 m2 m4
    have e6 : (IScalar.hcast .U64 i5).val = i5.val.toNat := by rw [IScalar.hcast_val_eq]; show (_ % 2 ^ 64 : ℤ).toNat = _; omega
    generalize IScalar.hcast .U64 i5 = up at e6 ⊢
    have il : inv.val ≤ 2 ^ 63 := by rcases hB with rfl | rfl <;> omega
    have pr : up.val * inv.val ≤ 2 ^ 41 * 2 ^ 63 := Nat.mul_le_mul (by omega) il
    have e7 : (core.num.U128.wrapping_mul (core.convert.num.FromU128U64.from up) inv).val = up.val * inv.val := by
      rw [core.num.U128.wrapping_mul_val_eq, Scalar.size_eq]; exact Nat.mod_eq_of_lt (show up.val * inv.val < 2 ^ 128 by omega)
    generalize core.num.U128.wrapping_mul _ inv = i7 at e7 ⊢
    step as ⟨i8, e8, _⟩
    rw [Nat.shiftRight_eq_div_pow, e7] at e8
    have e9 : (UScalar.hcast .I64 i8).val = i8.val := by rw [UScalar.hcast_val_eq]; exact Signed.b64 (by rw [abs_lt]; omega)
    step as ⟨i10, e10, _⟩
    have e10 : i10.val = 2 ^ 36 := by rw [e10, size64]; decide
    have e11 := Signed.sub64 (UScalar.hcast .I64 i8) i10 (by rw [e9, e10, abs_lt]; omega)
    rw [e9, e10, e8, e6, hi, m4] at e11
    generalize core.num.I64.wrapping_sub _ i10 = w at e11 ⊢
    step as ⟨row, back, hr, hback⟩
    step as ⟨row', hrow⟩
    refine ⟨_, rfl, by simp [hback, lr], fun p hp => ?_⟩
    rw [hback, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    have old := h.2 p hp
    dsimp only at old ⊢
    by_cases d : p / 256 = l.val
    · rw [if_pos d, hrow, Mldsa.set_get _ _ _ _ hc]
      by_cases d' : p % 256 = c.val
      · rw [if_pos d', if_pos (by omega), e11]; congr 1; omega
      · rw [if_neg d', hr, ← getElem!_pos r.val _ (by omega), ← d, old]; split_ifs <;> first | rfl | omega
    · rw [if_neg d, old]; split_ifs <;> first | rfl | omega
  · rintro it it' r en h
    simp only [groups.rests.Source.round_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem round_spec {x : groups.copies.Source} {sid salt} (h : IsSource x ρ sid salt) (v : Slice (Array I64 256#usize)) {n y} (hv : Holds n v.val y)
    (hy : ∀ p < 256 * n, |y p| ≤ 3 * 2 ^ 55 - 2 ^ 40) (e : U32) (he : e.val = 19 ∨ e.val = 29) :
    groups.rests.Source.round x v e ⦃ r => Holds n r.val fun p => (y p + 2 ^ (e.val - 1) * bar ρ) / (2 ^ e.val * bar ρ) ⦄ := by
  have hB : bar ρ = 3 ∨ bar ρ = 5 := by have := h.cls.three.nums; omega
  unfold groups.rests.Source.round
  refine spec_bind (class_bar h.cls) fun b hb => ?_
  generalize bar ρ = B at hB hb ⊢
  step as ⟨i, hi, _⟩
  have hi : i.val = 2 ^ 64 := by rw [hi]; simp [U128.size, U128.numBits]
  have e1 : (IScalar.hcast .U128 b).val = B := by rw [IScalar.hcast_val_eq, hb]; show (_ % 2 ^ 128 : ℤ).toNat = _; omega
  simp only [Std.lift, bind_tc_ok]
  generalize IScalar.hcast .U128 b = b' at e1 ⊢
  refine spec_bind (Pₘ := fun r : U128 => r.val = (2 ^ 64 + B - 1) / B) ?_ fun inv hinv => ?_
  · exact spec_mono (Rust.roundUp_spec _ _ (by omega)) fun r hr => by rw [hr, hi, e1]
  step as ⟨lift, hl, _⟩
  have hl : lift.val = B * 2 ^ 36 := by rw [hl, hb, Int.shiftLeft_eq, size64]; exact Signed.b64 (z := (B : ℤ) * 2 ^ 36) (by rw [abs_lt]; omega)
  have ln : v.len.val = n := by simpa using hv.1
  unfold groups.rests.Source.round_loop0
  refine index_loop _ (fun k (r : Slice (Array I64 256#usize)) => Holds n r.val fun p =>
    if p < 256 * k then (y p + 2 ^ (e.val - 1) * B) / (2 ^ e.val * B) else y p) _ _ _ _ (by simp) (by simpa using hv) ?_ ?_
  · rintro l it it' r hl' en g
    simp only [groups.rests.Source.round_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact spec_bind (round_row r l (by omega) e he b lift inv hB hb hl hinv hy (fun _ => rfl) g) fun r' hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · rintro it it' r en g
    simp only [groups.rests.Source.round_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, g.congr fun p hp => if_pos (by omega)⟩
end Refine.RimeEarned.Groups
