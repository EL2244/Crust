import SeedEngine.Witness.Rings
import SeedEngine.Witness.Link
import SeedEngine.Statement.Plain

/-! # The rings of a setting at the sizes in use

For up to 255 holders: bits with points in the field of 256 elements and the check field `K` of `2²⁵⁶` elements, residues with
the check field `F` of `q¹¹` elements, whole values of `F`, and values modulo 16 with points in a Galois ring of degree 8 and
a check ring of degree 256. -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical

/-- The number of holders, the cap `f` on corrupt holders, the corrupt set and the set `C⁺` of `f` holders. -/
structure Sizes where
  N : ℕ
  f : ℕ
  one : 1 ≤ f
  many : 2 * f + 1 ≤ N
  few : N ≤ 255
  corrupt : Finset (Fin N)
  plus : Sets (Fin N) f
  within : corrupt ⊆ plus.1

abbrev FieldE := GaloisField 2 8
abbrev FieldK := GaloisField 2 256
abbrev FieldF := GaloisField q 11

/-- An embedding of the points of bits into their check field. -/
def intoK : FieldE →+* FieldK := (exists_embedding 2 8 256 (by norm_num)).some
/-- The Galois ring of degree 8. -/
def small : Galois 8 := (exists_galois 8).some
/-- The Galois ring of degree 256 that contains it. -/
def large : Galois 256 := (small.exists_extension 256 intoK).choose
/-- The embedding. -/
def intoLarge : small.R →+* large.R := (small.exists_extension 256 intoK).choose_spec.choose

theorem intoLarge_injective : Injective intoLarge := (small.exists_extension 256 intoK).choose_spec.choose_spec.1

/-- A basis of `F` over the residues. -/
def basisF : Module.Basis (Fin 11) (ZMod q) FieldF := Module.finBasisOfFinrankEq _ _ (GaloisField.finrank q (by norm_num))

namespace Sizes
variable (Z : Sizes)

instance : NeZero Z.N := ⟨by have := Z.many; omega⟩

/-- Points and the slot in the field of 256 elements. -/
def spotsE : Spots (Fin Z.N) (Fin 1) FieldE :=
  (exists_spots FieldE (by rw [GaloisField.card 2 8 (by norm_num)]; have := Z.few; simp; omega) (0 : Fin 1)).choose
/-- Their lifts. -/
def spotsR : Spots (Fin Z.N) (Fin 1) small.R := Z.spotsE.lift small
/-- Points and the slot modulo `q`. -/
def spotsQ : Spots (Fin Z.N) (Fin 1) (ZMod q) := primeSpots q Z.N 1 (by have := Z.few; unfold q; omega)
/-- Their images in `F`. -/
def spotsF : Spots (Fin Z.N) (Fin 1) FieldF := Z.spotsQ.map (algebraMap _ _)

/-- A check ring from points and fifteen nodes. -/
@[reducible] def check {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [Fintype Λ] (s : Spots (Fin Z.N) (Fin 1) Λ)
    (h : 15 ≤ residues Λ) : CheckRing (Fin Z.N) (Fin 1) where
  Λ := Λ
  pts := s.points
  slot := s.slots.a
  isSlot := s.slots.slot
  node := (exists_nodes Λ h).choose
  nodes := (exists_nodes Λ h).choose_spec.1

@[reducible] def ringK := Z.check (Z.spotsE.map intoK) (by rw [residues_galoisField]; norm_num)
@[reducible] def ringF := Z.check Z.spotsF (by rw [residues_galoisField]; norm_num)
@[reducible] def ringR := Z.check (Z.spotsR.map intoLarge) (by rw [large.residues_eq]; norm_num)

/-- Coordinate 0 of a point of a bit. -/
def prE : FieldE →+ ZMod 2 := ((powers 8).basis.coord ⟨0, (powers 8).dim_pos⟩).toAddMonoidHom

theorem prE_one : prE 1 = 1 := by
  have := repr_algebraMap _ (powers_first 8) 1
  rwa [map_one] at this

/-- Bits. -/
@[reducible] def bit : Kind (Fin Z.N) (Fin 1) where
  V := ZMod 2
  P := FieldE
  pts := Z.spotsE.points
  slot := Z.spotsE.slots.a
  isSlot := Z.spotsE.slots.slot
  W := (ZMod.castHom (dvd_refl 2) FieldE).range
  pr := prE
  up := ZMod.castHom (dvd_refl 2) FieldE
  up_mem v := ⟨v, rfl⟩
  pr_up v := by
    rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl
    exacts [by simp, by simpa using prE_one]

/-- Residues. -/
@[reducible] def res : Kind (Fin Z.N) (Fin 1) where
  V := ZMod q
  P := ZMod q
  pts := Z.spotsQ.points
  slot := Z.spotsQ.slots.a
  isSlot := Z.spotsQ.slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- Whole values of `F`. -/
@[reducible] def tag : Kind (Fin Z.N) (Fin 1) where
  V := FieldF
  P := FieldF
  pts := Z.spotsF.points
  slot := Z.spotsF.slots.a
  isSlot := Z.spotsF.slots.slot
  W := ⊤
  pr := AddMonoidHom.id _
  up := id
  up_mem _ := trivial
  pr_up _ := rfl

/-- Values modulo 16. -/
@[reducible] def word : Kind (Fin Z.N) (Fin 1) where
  V := ZMod 16
  P := small.R
  pts := Z.spotsR.points
  slot := Z.spotsR.slots.a
  isSlot := Z.spotsR.slots.slot
  W := (algebraMap (ZMod 16) small.R).range
  pr := (small.basis.coord 0).toAddMonoidHom
  up := algebraMap (ZMod 16) small.R
  up_mem v := ⟨v, rfl⟩
  pr_up := repr_algebraMap _ small.first

theorem exact_of_range {k : Kind (Fin Z.N) (Fin 1)} (h : ∀ w ∈ k.W, ∃ v, k.up v = w) (h0 : k.up 0 = 0) : k.Exact := by
  intro w hw e
  obtain ⟨v, rfl⟩ := h w hw
  rw [k.pr_up] at e
  rw [e, h0]

theorem bit_exact : Z.bit.Exact := Z.exact_of_range (fun _ h => h) (map_zero _)
theorem res_exact : Z.res.Exact := fun _ _ h => h
theorem tag_exact : Z.tag.Exact := fun _ _ h => h
theorem word_exact : Z.word.Exact := Z.exact_of_range (fun _ h => h) (map_zero _)

/-- An embedding of an exact kind, with the factor 1. -/
def into {k : Kind (Fin Z.N) (Fin 1)} {c : CheckRing (Fin Z.N) (Fin 1)} (hk : k.Exact) (φ : k.P →+* c.Λ) (inj : Injective φ)
    (point : ∀ j, φ (k.pts.x j) = c.pts.x j) (slot : ∀ s, φ (k.slot s) = c.slot s) : k.Into c :=
  ⟨φ, point, slot, 1, fun w hw => by
    rw [one_mul, map_eq_zero_iff φ inj]
    exact ⟨fun e => by rw [e, map_zero], hk w hw⟩⟩

def bitInto : Z.bit.Into Z.ringK := Z.into Z.bit_exact intoK intoK.injective (fun _ => rfl) fun _ => rfl
def resInto : Z.res.Into Z.ringF :=
  Z.into Z.res_exact (algebraMap (ZMod q) FieldF) (algebraMap (ZMod q) FieldF).injective (fun _ => rfl) fun _ => rfl
def tagInto : Z.tag.Into Z.ringF := Z.into Z.tag_exact (.id _) injective_id (fun _ => rfl) fun _ => rfl
def wordInto : Z.word.Into Z.ringR := Z.into Z.word_exact intoLarge intoLarge_injective (fun _ => rfl) fun _ => rfl

/-- A residue as a whole value. -/
def resToTag : Z.res.Map Z.tag := mapOfHom (algebraMap (ZMod q) FieldF) (fun _ => rfl) (fun _ => rfl) fun _ _ => trivial

end Sizes
end SeedEngine.Witness
