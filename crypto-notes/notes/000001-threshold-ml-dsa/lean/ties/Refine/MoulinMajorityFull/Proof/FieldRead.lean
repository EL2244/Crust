import Aeneas
import Refine.MoulinMajorityFull.Proof.Game.Field
/-! # How the code's field values are read in the game's fields

An Fp of the code is a word of 64 bits that holds a value below P, and an Fq is a word of 32 bits that holds a value
below q. An element of an extension field is the array of its coefficients, that of Z^0 first. Each reading has a
range predicate, which the claims ask of inputs and give of results. The names kp, kq, lp and lq read the types Kp,
Kq, Lp and Lq of field.rs. -/
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.ResharingField
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std

/-- The value mod P of a word. -/
def fpOf (x : U64) : Fp := (x.val : Fp)
/-- The word lies below P. -/
def FpOk (x : U64) : Prop := x.val < Moulin.P
/-- The value mod q of a word. -/
def fqOf (x : U32) : Fq := (x.val : Fq)
/-- The word lies below q. -/
def FqOk (x : U32) : Prop := x.val < q

/-- The element of F_P[Z]/(Z^8 - 7) with these 8 coefficients. -/
def kpOf (x : Array U64 8#usize) : Kp :=
  ofCoords fun i => fpOf (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- Each of the 8 words lies below P. -/
def KpOk (x : Array U64 8#usize) : Prop := ∀ i : Fin 8, FpOk (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- The element of F_q[Z]/(Z^16 - 5) with these 16 coefficients. -/
def kqOf (x : Array U32 16#usize) : MoulinMajority.Kq :=
  coordsq.symm fun i => fqOf (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- Each of the 16 words lies below q. -/
def KqOk (x : Array U32 16#usize) : Prop := ∀ i : Fin 16, FqOk (x.val.get ⟨i.val, by simp [x.property]⟩)

theorem coords_kpOf (x : Array U64 8#usize) (i : Fin 8) :
    Check.coords (kpOf x) i = fpOf (x.val.get ⟨i.val, by simp [x.property]⟩) := by
  simp [kpOf]
theorem coordsq_kqOf (x : Array U32 16#usize) (i : Fin 16) :
    coordsq (kqOf x) i = fqOf (x.val.get ⟨i.val, by simp [x.property]⟩) := by
  simp [kqOf]

/-- The element of F_P[Z]/(Z^16 - 7) with these 16 coefficients. -/
def lpOf (x : Array U64 16#usize) : KP := valsP.symm fun i => fpOf (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- Each of the 16 words lies below P. -/
def LpOk (x : Array U64 16#usize) : Prop := ∀ i : Fin 16, FpOk (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- The element of F_q[Z]/(Z^32 - 5) with these 32 coefficients. -/
def lqOf (x : Array U32 32#usize) : ResharingField.Kq := valsq.symm fun i => fqOf (x.val.get ⟨i.val, by simp [x.property]⟩)
/-- Each of the 32 words lies below q. -/
def LqOk (x : Array U32 32#usize) : Prop := ∀ i : Fin 32, FqOk (x.val.get ⟨i.val, by simp [x.property]⟩)

theorem fpOf_inj {x y : U64} (hx : FpOk x) (hy : FpOk y) (h : fpOf x = fpOf y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x.val y.val Moulin.P).1 h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact UScalar.eq_of_val_eq this
theorem fqOf_inj {x y : U32} (hx : FqOk x) (hy : FqOk y) (h : fqOf x = fqOf y) : x = y := by
  have := (ZMod.natCast_eq_natCast_iff' x.val y.val q).1 h
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
  exact UScalar.eq_of_val_eq this
end Refine.MoulinMajorityFull
