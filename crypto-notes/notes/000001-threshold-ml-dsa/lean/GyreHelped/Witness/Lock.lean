import GyreHelped.Statement.Layer
import Common.Tools.RingSlots
import Mathlib.FieldTheory.Finite.GaloisField
/-! # The design's lock field

The claims on the signing layer hold for every finite field over `ℤ/q` and every injective `pack`. Here is the design's own:
the field with `q^11` elements, and `pack` into 284 of its elements. Element `p < 256` holds the eleven values of `(ψ, ψ')` at
the `p`-th root of `X^256 + 1` (the five ring elements of `ψ`, then the six of `ψ'`), and the last 28 elements hold the 308
packed digits of `Ē`, eleven to an element. Eleven values make one element as its coordinates in a fixed basis of the field
over `ℤ/q`. Both sides have dimension `3124 = 284 · 11` over `ℤ/q`, so `pack` is a bijection. -/
noncomputable section
namespace GyreHelped.Witness
open Classical Finset Function Common Common.Slots GyreHelped.Layer

/-- The field with `q^11` elements. -/
abbrev F11 := GaloisField q 11
instance : Fintype F11 := Fintype.ofFinite _
/-- A basis of the field over `ℤ/q`. -/
def basis11 : Module.Basis (Fin 11) Fq F11 := Module.finBasisOfFinrankEq Fq F11 (GaloisField.finrank q (by norm_num))

/-- Coordinate `b` of element `a`: a value of `ψ` or `ψ'` at root `a` for `a < 256`, and a packed digit beyond. -/
def coord (x : (Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) (a : Fin 284) (b : Fin 11) : Fq :=
  if ha : a.val < 256 then
    if hb : b.val < 5 then ev (rt ⟨a, ha⟩) (elt x.2.1 ⟨b, hb⟩) else ev (rt ⟨a, ha⟩) (elt x.2.2 ⟨b - 5, by omega⟩)
  else x.1 ⟨11 * (a - 256) + b, by omega⟩

theorem ev_add (x : Fq) (u v : Fin 256 → Fq) : ev x (u + v) = ev x u + ev x v := by
  simp only [ev, Pi.add_apply, add_mul, sum_add_distrib]
theorem ev_smul (x c : Fq) (u : Fin 256 → Fq) : ev x (c • u) = c * ev x u := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

/-- The coordinates, as a linear map. -/
def coords : ((Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) →ₗ[Fq] (Fin 284 → Fin 11 → Fq) where
  toFun := coord
  map_add' x y := by
    funext a b
    simp only [coord, Pi.add_apply]
    split_ifs
    · exact ev_add _ (elt x.2.1 _) (elt y.2.1 _)
    · exact ev_add _ (elt x.2.2 _) (elt y.2.2 _)
    · rfl
  map_smul' c x := by
    funext a b
    simp only [coord, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · exact ev_smul _ c (elt x.2.1 _)
    · exact ev_smul _ c (elt x.2.2 _)
    · rfl

/-- The coordinates fix `(Ē, ψ, ψ')`. -/
theorem coords_injective : Injective coords := by
  intro x y h
  have e (a : Fin 284) (b : Fin 11) : coord x a b = coord y a b := congrFun (congrFun h a) b
  refine Prod.ext (funext fun i => ?_) (Prod.ext (ext_ev fun j p => ?_) (ext_ev fun j p => ?_))
  · have := e ⟨256 + i / 11, by omega⟩ ⟨i % 11, by omega⟩
    simp only [coord, dif_neg (show ¬ 256 + i.val / 11 < 256 by omega)] at this
    convert this using 3 <;> omega
  · have := e ⟨p, by omega⟩ ⟨j, by omega⟩
    simpa only [coord, dif_pos p.2, dif_pos j.2] using this
  · have := e ⟨p, by omega⟩ ⟨j + 5, by omega⟩
    simpa only [coord, dif_pos p.2, dif_neg (show ¬ j.val + 5 < 5 by omega), Nat.add_sub_cancel] using this

/-- The design's `pack`: eleven coordinates to an element. -/
def pack284 : ((Fin 308 → Fq) × Vec 5 Fq × Vec 6 Fq) →ₗ[Fq] (Fin 284 → F11) :=
  (LinearEquiv.piCongrRight fun _ : Fin 284 => basis11.equivFun.symm).toLinearMap ∘ₗ coords

/-- The design's `pack` is injective. -/
theorem pack284_injective : Injective pack284 :=
  (LinearEquiv.piCongrRight fun _ : Fin 284 => basis11.equivFun.symm).injective.comp coords_injective

/-- **The design's lock field**: `𝔽_{q^11}`, with `pack` into 284 elements. -/
def designLock : LockField where
  F := F11
  ℓ := 284
  pack := pack284
  inj := pack284_injective

/-- The design's lock field has `q^11` elements, so each call of `G` costs `q^-11`. -/
theorem card_designLock : Fintype.card designLock.F = q ^ 11 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card q 11 (by norm_num)

/-- The design's `pack` is a bijection onto `F^284`. -/
theorem pack284_bijective : Bijective pack284 := by
  refine ⟨pack284_injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 pack284_injective⟩
  rw [Module.finrank_pi_fintype, GaloisField.finrank q (by norm_num : (11 : ℕ) ≠ 0)]
  simp
end GyreHelped.Witness
