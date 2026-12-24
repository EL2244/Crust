import Mathlib
import Common.Basic
/-! # Scalar forms: the shared values of one coordinate in a game

A game keeps its uniform values as wires. Each wire is a vector of N values of F_q, and the game keeps its opened
values as affine forms of the wires. The signing circuit reads one value of F_q at a time. A scalar form `Sc` is such
a value: a linear map from the coordinates of the wires to F_q, plus a constant.

The scalar forms are a module over F_q with a one, the constant 1, so the circuits run on them unchanged. The
evaluation `Sc.ev` at the wires' values is a linear map that sends 1 to 1. The form `Sc.coord` gives one coordinate of
one wire, which is a fresh value of a circuit. -/
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

/-- A scalar form on wires named by `ι`, where each wire is a vector of `N` values of F_q. The form is a pair of a linear
map from the coordinates of the wires to F_q and a constant in F_q. -/
def Sc (ι : Type) (N : ℕ) : Type := ((ι → Fin N → Fq) →ₗ[Fq] Fq) × Fq

variable {ι : Type} {N : ℕ}

instance : AddCommGroup (Sc ι N) := inferInstanceAs (AddCommGroup (((ι → Fin N → Fq) →ₗ[Fq] Fq) × Fq))
instance : Module Fq (Sc ι N) := inferInstanceAs (Module Fq (((ι → Fin N → Fq) →ₗ[Fq] Fq) × Fq))
/-- The constant 1: the zero linear part with constant 1. -/
instance : One (Sc ι N) := ⟨((0 : (ι → Fin N → Fq) →ₗ[Fq] Fq), (1 : Fq))⟩

/-- The value of a scalar form at the wires' values `x`: the linear part applied to `x`, plus the constant. This map is
linear in the form. -/
def Sc.ev (x : ι → Fin N → Fq) : Sc ι N →ₗ[Fq] Fq where
  toFun s := s.1 x + s.2
  map_add' a b := by
    show (a.1 + b.1) x + (a.2 + b.2) = (a.1 x + a.2) + (b.1 x + b.2)
    rw [LinearMap.add_apply]; ring
  map_smul' r a := by
    show (r • a.1) x + r • a.2 = r • (a.1 x + a.2)
    rw [LinearMap.smul_apply, smul_add]

theorem Sc.ev_one (x : ι → Fin N → Fq) : Sc.ev x (1 : Sc ι N) = 1 := by
  show (0 : (ι → Fin N → Fq) →ₗ[Fq] Fq) x + 1 = 1
  simp

/-- Coordinate `i` of the wire `w`, a fresh value of a circuit. Its linear part projects onto that coordinate and its
constant is 0. -/
def Sc.coord (w : ι) (i : Fin N) : Sc ι N :=
  (((LinearMap.proj (R := Fq) (φ := fun _ : Fin N => Fq) i).comp (LinearMap.proj (R := Fq) (φ := fun _ : ι => Fin N → Fq) w)), 0)

theorem Sc.ev_coord (x : ι → Fin N → Fq) (w : ι) (i : Fin N) : Sc.ev x (Sc.coord w i) = x w i := by
  show ((LinearMap.proj (R := Fq) (φ := fun _ : Fin N => Fq) i).comp
    (LinearMap.proj (R := Fq) (φ := fun _ : ι => Fin N → Fq) w)) x + 0 = x w i
  simp

end Forms
end Gyre.Async.Arith
