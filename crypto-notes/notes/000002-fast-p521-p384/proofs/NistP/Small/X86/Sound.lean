import NistP.Small.X86.Lanes
import NistP.Small.Main
/-! # What the bases of a field have to mean -/
namespace NistP.Small.X86
variable [rt : Routines]
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word
variable {C : Curve} {F : Field} {t : List (Option Fn)}

/-- What the judges (the tests that match a function to a unit) of the field accept has the meaning that they give it. -/
def Sound (C : Curve) (R : C.S) (X : Format C.p) (F : Field) (t : List (Option Fn)) : Prop :=
  ∀ G, Gives G (F.fns C.p C.n t) → ∀ j tr f r, Inlines G tr → F.test C.p C.n t j tr f = some r → Judged X (ideal C R) G f r

omit rt in
theorem radix {C : Curve} (k : ℕ) : ((2 ^ k : ℕ) : C.S) = 2 ^ k ∧ ((2 ^ k : ℕ) : C.S) ≠ 0 := by
  rw [Nat.cast_pow, Nat.cast_two]; exact ⟨rfl, pow_ne_zero _ two_S⟩

end NistP.Small.X86
