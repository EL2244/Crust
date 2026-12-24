import StagedHelpers.Statement
import Common.Tools.RingSlots
import Mathlib.FieldTheory.Finite.GaloisField
/-! # The lock of the design, and a matrix that five rows fix

The premise on locks is `Lock.Ok`. Here is the design's own lock: the field with `q^11` elements, where element `n` of a packed pair holds the eleven
values of `(ψ, ψ')` at root `n` of `X^256 + 1`, as its coordinates in a fixed basis over `ℤ/q`. A challenge acts on element `n` by its own value at that root. -/
noncomputable section
namespace StagedHelpers.Witness
open Classical Finset Function Common Common.Slots
open Nunatak.Protocol (ModPair)

/-- The field with `q^11` elements. -/
abbrev F11 := GaloisField q 11
instance : Fintype F11 := Fintype.ofFinite _
/-- A basis of the field over `ℤ/q`. -/
def basis11 : Module.Basis (Fin 11) Fq F11 := Module.finBasisOfFinrankEq Fq F11 (GaloisField.finrank q (by norm_num))

/-- Coordinate `b` of element `n`: the value at root `n` of one of the five ring elements of `ψ` or the six of `ψ'`. -/
def coord (v : ModPair) (n : Fin 256) (b : Fin 11) : Fq :=
  if hb : b.val < 5 then ev (rt n) (elt v.1 ⟨b, hb⟩) else ev (rt n) (elt v.2 ⟨b - 5, by omega⟩)

theorem ev_add (x : Fq) (u v : Fin 256 → Fq) : ev x (u + v) = ev x u + ev x v := by
  simp only [ev, Pi.add_apply, add_mul, sum_add_distrib]
theorem ev_smul (x c : Fq) (u : Fin 256 → Fq) : ev x (c • u) = c * ev x u := by
  simp only [ev, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]
theorem ev_scale {m : ℕ} (n : Fin 256) (c : Chal) (v : Vec m Fq) (j : Fin m) :
    ev (rt n) (elt (scale c v) j) = ev (rt n) (fun k => (c k : Fq)) * ev (rt n) (elt v j) := by
  rw [← ev_ringMul (rt_pow n)]
  exact congrArg _ (Negacyclic.elt_scale c v j)

/-- The coordinates, as a linear map. -/
def coords : ModPair →ₗ[Fq] (Fin 256 → Fin 11 → Fq) where
  toFun := coord
  map_add' x y := by
    funext a b
    simp only [coord, Pi.add_apply]
    split_ifs
    · exact ev_add _ (elt x.1 _) (elt y.1 _)
    · exact ev_add _ (elt x.2 _) (elt y.2 _)
  map_smul' c x := by
    funext a b
    simp only [coord, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · exact ev_smul _ c (elt x.1 _)
    · exact ev_smul _ c (elt x.2 _)

theorem coords_injective : Injective coords := by
  intro x y h
  have e (a : Fin 256) (b : Fin 11) : coord x a b = coord y a b := congrFun (congrFun h a) b
  refine Prod.ext (ext_ev fun j p => ?_) (ext_ev fun j p => ?_)
  · simpa only [coord, dif_pos j.2] using e p ⟨j, by omega⟩
  · simpa only [coord, dif_neg (show ¬ j.val + 5 < 5 by omega), Nat.add_sub_cancel] using e p ⟨j + 5, by omega⟩

/-- The lock of the design. -/
def designLock : Lock where
  F := F11
  pack := (LinearEquiv.piCongrRight fun _ : Fin 256 => basis11.equivFun.symm).toLinearMap ∘ₗ coords
  slot c n := ev (rt n) fun k => (c k : Fq)

theorem card_designLock : Fintype.card designLock.F = q ^ 11 := by
  rw [← Nat.card_eq_fintype_card]
  exact GaloisField.card q 11 (by norm_num)

/-- **The lock of the design meets the premise at `ε = q^-11`.** -/
theorem designLock_ok : designLock.Ok (1 / q ^ 11) where
  inj := (LinearEquiv.piCongrRight fun _ : Fin 256 => basis11.equivFun.symm).injective.comp coords_injective
  acts c v n := by
    have e : coord (scale c v.1, scale c v.2) n = ev (rt n) (fun k => (c k : Fq)) • coord v n := by
      funext b
      simp only [coord, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> exact ev_scale ..
    exact (congrArg basis11.equivFun.symm e).trans (map_smul ..)
  large := ⟨by rw [card_designLock, Nat.cast_pow], one_div_le_one_div_of_le (by norm_num [q]) (by norm_num [q])⟩

/-- The matrix whose five rows other than `r` are those of the identity. -/
def unitRows (r : Fin 6) : Mat := fun i j => if i = r.succAbove j then Pi.single 0 1 else 0

/-- **For each row there is a matrix whose other five rows fix a vector.** -/
theorem fiveRows (r : Fin 6) : FiveRows (unitRows r) r := by
  intro v h
  refine ext_ev fun j n => ?_
  have e : elt ((unitRows r).app v) (r.succAbove j) = 0 := funext fun k => h _ (by
    rw [Negacyclic.divNat_pair]; exact Fin.succAbove_ne r j)
  have h1 : ev (rt n) (Pi.single 0 1) = 1 := by
    rw [ev, sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]; simp
  have h0 : ev (rt n) 0 = 0 := by simp [ev]
  have := ev_elt_app (rt_pow n) (unitRows r) v (r.succAbove j)
  simp only [e, unitRows, Fin.succAbove_right_inj, apply_ite (ev (rt n)), h1, h0, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true] at this
  exact this.symm.trans h0.symm
/-- The control: the zero matrix fails the premise. -/
theorem not_fiveRows (r : Fin 6) : ¬ FiveRows 0 r := fun h => by
  have := congrFun (h 1 fun k _ => by simp [Mat.app, ringMul]) 0
  exact one_ne_zero this

end StagedHelpers.Witness
