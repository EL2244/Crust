import NistP.Spec.Curve
import Mathlib.Algebra.Module.ZMod

/-!
# The points as a line over the scalars

The group has prime order `n`, so it is a vector space of dimension one over `ZMod n`, and
`k ↦ k • G` is an isomorphism.
-/
namespace NistP.Curve
variable (C : Curve)

noncomputable instance : Module C.S C.Point := AddCommGroup.zmodModule C.n_smul

variable {C}

theorem natCast_smul (k : ℕ) (P : C.Point) : (k : C.S) • P = k • P := Nat.cast_smul_eq_nsmul _ k P

theorem intCast_smul (k : ℤ) (P : C.Point) : (k : C.S) • P = k • P := Int.cast_smul_eq_zsmul _ k P

theorem val_smul (k : C.S) (P : C.Point) : k.val • P = k • P := by
  rw [← natCast_smul, ZMod.natCast_zmod_val]

theorem smul_eq_zero_iff (k : C.S) (P : C.Point) : k • P = 0 ↔ k = 0 ∨ P = 0 := smul_eq_zero

theorem smul_left_inj {P : C.Point} (h : P ≠ 0) {k l : C.S} : k • P = l • P ↔ k = l :=
  _root_.smul_left_inj h

theorem nsmul_eq_nsmul_iff {P : C.Point} (h : P ≠ 0) (k l : ℕ) :
    k • P = l • P ↔ k ≡ l [MOD C.n] := by
  rw [← natCast_smul, ← natCast_smul, smul_left_inj h, ZMod.natCast_eq_natCast_iff]

theorem zsmul_eq_zsmul_iff {P : C.Point} (h : P ≠ 0) (k l : ℤ) :
    k • P = l • P ↔ k ≡ l [ZMOD C.n] := by
  rw [← intCast_smul, ← intCast_smul, smul_left_inj h, ZMod.intCast_eq_intCast_iff]

/-- Multiplication of a finite point by scalars reaches every point. -/
theorem smul_bijective {P : C.Point} (h : P ≠ 0) : Function.Bijective fun k : C.S => k • P := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨fun k l e => (smul_left_inj h).1 e, ?_⟩
  rw [Nat.card_zmod, C.card_eq]

variable (C)

/-- STATUS: The map `k ↦ k • G` is an isomorphism from the scalars modulo `n` onto the group of points. -/
noncomputable def scalarEquiv : C.S ≃ₗ[C.S] C.Point :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton C.S C.Point C.G) (smul_bijective C.G_ne_zero)

@[simp] theorem scalarEquiv_apply (k : C.S) : C.scalarEquiv k = k • C.G := rfl

variable {C}

theorem exists_smul_G (P : C.Point) : ∃ k : C.S, P = k • C.G :=
  let ⟨k, h⟩ := (smul_bijective C.G_ne_zero).2 P; ⟨k, h.symm⟩

end NistP.Curve
