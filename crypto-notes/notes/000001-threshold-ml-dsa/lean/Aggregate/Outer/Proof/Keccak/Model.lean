import Aggregate.Outer.Proof.Keccak.Steps

open Finset
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] (ly : Layout) (w : ℕ → ℕ → Fin 64 → E)

def uOf (t : ℕ) : ℕ := t / 2 ^ (ly.lu - 2 + ly.lf) + 8 * (t % 2 ^ (ly.lu - 3))
def jOf (t : ℕ) : ℕ := t / 2 ^ (ly.lu - 3) % 2
def bOf (t : ℕ) : ℕ := t / 2 ^ (ly.lu - 2) % 2 ^ ly.lf

def cls (b : ℕ) : ℕ :=
  if b < ly.nn then 0 else if b < ly.nb then 1 else if b < ly.nb + ly.na then 2 else 3

def kindOf (t : ℕ) : ℕ := 4 * jOf ly t + cls ly (bOf ly t)
def instOf (t : ℕ) : ℕ := uOf ly t + 2 ^ ly.lu * bOf ly t

def eqT (p : ℕ → E) (t : ℕ) : E := eqv ly.fv (fun b => p (9 + b)) t

def S0 (k n : ℕ) : State E := fun x y z => (laneColumn k (lane x y)).elim 0 fun c => w n c z

def Si (k n i : ℕ) : State E := if k % 4 < 2 then run (k / 4) (S0 w k n) i else 0

def lin3 {R : Type} [CommRing R] (A : State R) : State R := piStep (rhoStep (theta A))

def Bi (k n i : ℕ) (x : Fin 5) (y : ℕ) (z : Fin 64) : E :=
  if h : y < 5 then lin3 (Si w k n i) x ⟨y, h⟩ z else 0

def carVal (car : List (Carried E)) (k n : ℕ) (z : Fin 64) : E :=
  (car.map fun e => if e.1 = k then e.2.2 * e.2.1.elim (fun c => w n c z) (fun c => bitOf c z)
    else 0).sum

def formValue (i : ℕ) (f : Form E) : E :=
  ∑ t ∈ range (2 ^ ly.fv), eqT ly f.r t * ∑ z : Fin 64, eqv 6 f.r z *
    (∑ x : Fin 5, ∑ y : Fin 5, f.η ^ (x.1 + 1) * pl f.r y *
        lin3 (Si w (kindOf ly t) (instOf ly t) i) x y z +
      carVal w f.car (kindOf ly t) (instOf ly t) z)

def ext (F : ℕ → ℕ → Fin 64 → E) (p : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ ly.fv), eqT ly p t * ∑ z : Fin 64, eqv 6 p z * ∑ y ∈ range 8, pl p y * F t y z

def extTZ (F : ℕ → Fin 64 → E) (p : ℕ → E) : E :=
  ∑ t ∈ range (2 ^ ly.fv), eqT ly p t * ∑ z : Fin 64, eqv 6 p z * F t z

def Wt [Fintype E] (f : Form E) (s : Fin 64 → E) (x y : Fin 5) : E :=
  Ga f s x y + ∑ y', (Ga f s (x + 1) y' + Gb f s (x + 4) y')

def zOf (j : ℕ) : Fin 64 := ⟨j % 64, Nat.mod_lt _ (by norm_num)⟩

def trueSlices (f : Form E) (p : ℕ → E) (z : Fin 64) : E :=
  ∑ c ∈ range 64, ∑ b ∈ range (2 ^ ly.lf), eqv 6 p c * eqv ly.lf (fun i => p (6 + i)) b *
    ∑ u ∈ range (2 ^ ly.lu), eqv ly.lu (onU ly f.r) u * w (u + 2 ^ ly.lu * b) c z

noncomputable def wordsIn {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (W : ℕ → K) (n c : ℕ) (z : Fin 64) : E :=
  if word β ly W n c z = 1 then 1 else 0

end Aggregate.Iop.Keccak
