import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Signed
/-! # Tri and centred places -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
def IsWidth (u : pick.Width) (w : ℕ) : Prop := u.w.val = w ∧ u.inverse.val = 2 ^ 40 / w ∧ 0 < w ∧ w < 2 ^ 32
namespace Widths
theorem widen64 (u : U64) (h : u.val < 2 ^ 63) : (UScalar.hcast .I64 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem widen32 (u : U32) (h : u.val < 2 ^ 31) : (UScalar.hcast .I32 u).val = u.val := by
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
theorem abs32 (a : I32) : core.num.I32.unsigned_abs a ⦃ r => r.val = a.val.natAbs ⦄ := by
  have : -2 ^ 31 ≤ a.val ∧ a.val < 2 ^ 31 := by scalar_tac
  exact (spec_ok _).2 (u32_mk_val _ (by omega))
theorem scaled_le (a w : ℕ) (h : a ≤ 2 * w) : a * (2 ^ 40 / w) ≤ 2 ^ 41 :=
  calc a * (2 ^ 40 / w) ≤ 2 * w * (2 ^ 40 / w) := Nat.mul_le_mul_right _ h
    _ = 2 * (w * (2 ^ 40 / w)) := by ring
    _ ≤ 2 * 2 ^ 40 := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
theorem max64 (a b : I64) : core.cmp.Ord.max.trait_default core.cmp.OrdI64 a b ⦃ r => r.val = max a.val b.val ⦄ := by
  step as ⟨r, e⟩
  rw [e, core.cmp.impls.OrdI64.max]
  split <;> scalar_tac
theorem min64 (a b : I64) : core.cmp.Ord.min.trait_default core.cmp.OrdI64 a b ⦃ r => r.val = min a.val b.val ⦄ := by
  by_cases c : b.val < a.val <;>
    simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdI64.lt, liftFun2, c] <;>
    omega
theorem place_nat (a : ℕ) : place a = ((a + 261888 - 1) % 523776 : ℕ) - ((261888 - 1 : ℕ) : ℤ) := by
  simp only [place, G]; omega
end Widths
open Widths
theorem width_spec (s : U64) (h : 0 < s.val) : pick.Width.new s ⦃ (IsWidth · s.val.sqrt) ⦄ := by
  have hs : s.val < 2 ^ 64 := by scalar_tac
  have b : s.val.sqrt < 2 ^ 32 := Nat.sqrt_lt'.2 (by omega)
  have p : 0 < s.val.sqrt := Nat.sqrt_pos.2 h
  have e : (⟨BitVec.ofNat 64 s.val.sqrt⟩ : U64).val = s.val.sqrt := by
    show (BitVec.ofNat 64 _).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold pick.Width.new
  simp only [core.num.U64.isqrt, lift, bind_tc_ok]
  generalize (⟨BitVec.ofNat 64 s.val.sqrt⟩ : U64) = w at e
  step as ⟨i1, e1⟩
  have e1 : i1.val = 2 ^ 40 := by rw [e1]; simp [U64.size, U64.numBits]
  step as ⟨i2, e2⟩
  exact ⟨by show (UScalar.hcast .I64 w).val = _; rw [widen64 _ (by omega), e], by show i2.val = _; rw [e2, e1, e], p, b⟩
theorem tri_le (w : ℕ) (d : ℤ) : tri w d ≤ 2 ^ 17 := by
  unfold tri
  dsimp only
  split
  · next c => exact (Nat.pow_le_pow_left c 2).trans (by norm_num)
  · exact Nat.sub_le _ _
theorem tri_spec {u w} (h : IsWidth u w) (v : I32) : pick.Width.tri u v ⦃ r => r.val = tri w (G / 2 - |v.val|) ⦄ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hc := cell_val
  have hv : -2 ^ 31 ≤ v.val ∧ v.val < 2 ^ 31 := by scalar_tac
  unfold pick.Width.tri
  step as ⟨i, ei⟩
  have ei : i.val = 261888 := by rw [ei, hc]
  step as ⟨i1, e1⟩
  step with abs32 v as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨d, ed⟩
  have ed : d.val = G / 2 - |v.val| := by rw [ed, e1, e3, ei, e2, Int.natCast_natAbs]; rfl
  have bd : -2 ^ 31 ≤ d.val ∧ d.val ≤ 261888 := by omega
  step as ⟨i4, e4⟩
  refine spec_bind (max64 i4 0#i64) fun i5 (e5 : i5.val = max i4.val 0) => ?_
  step as ⟨i6, e6⟩
  refine spec_bind (min64 i5 i6) fun i7 e7 => ?_
  simp only [lift, bind_tc_ok]
  have e8 : (IScalar.hcast .U64 i7).val = min (w - d.val).toNat (2 * w) := by
    rw [IScalar.hcast_val_eq]
    simp only [UScalarTy.numBits]
    omega
  generalize IScalar.hcast .U64 i7 = i8 at e8
  have b9 := scaled_le _ w (show i8.val ≤ 2 * w by omega)
  step as ⟨i9, e9⟩
  · rw [h2]; exact b9.trans (by simp [U64.max, U64.numBits])
  step as ⟨i10, e10⟩
  rw [h2] at e9
  have b10 : i10.val ≤ 512 := by rw [e10, Nat.shiftRight_eq_div_pow]; omega
  have es : (UScalar.cast .U32 i10).val = i10.val := Basics.cast_val _ _ (by simp only [UScalarTy.numBits]; omega)
  generalize UScalar.cast .U32 i10 = s at es
  rw [tri, ← ed, ← e8, ← e9, ← e10, ← es]
  have : s.val * s.val ≤ 512 * 512 := Nat.mul_le_mul (by omega) (by omega)
  split
  · next c =>
    have c : s.val ≤ 256 := by scalar_tac
    step as ⟨r, er⟩
    rw [if_pos c, er, pow_two]
  · next c =>
    have c : ¬ s.val ≤ 256 := by scalar_tac
    step as ⟨i11, e11⟩
    have e11 : i11.val = 2 ^ 17 := by rw [e11]; simp [U32.size, U32.numBits]
    step as ⟨i12, e12⟩
    step as ⟨i13, e13⟩
    have : i12.val * i13.val ≤ 256 * 256 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i14, e14⟩
    step as ⟨r, er⟩
    rw [if_neg c, er, e11, e14, e12, e13, pow_two]
theorem place_range (a : ℤ) : -261888 < place a ∧ place a ≤ 261888 := by
  simp only [place, G]; omega
theorem centred_spec (a : U32) (h : a.val < 2 ^ 31) : pick.centred a ⦃ r => r.val = place a.val ⦄ := by
  have hc := cell_val
  unfold pick.centred
  step as ⟨i, ei⟩
  have ei : i.val = 261888 := by rw [ei, hc]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [hc] at e3
  simp only [lift, bind_tc_ok]
  step as ⟨i5, e5⟩
  have e5 : i5.val = 261888 := by rw [e5, hc]
  step as ⟨i6, e6⟩
  have a4 := widen32 i3 (by omega)
  have a7 := widen32 i6 (by omega)
  step as ⟨r, er⟩
  rw [er, a4, a7, place_nat, e3, e2, e1, ei, e6, e5]
end Refine.RimeEarned
