import Graupel.Statement.Circuit.Slots
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Finset Function Polynomial Graupel.Proof.Rows

abbrev Jet := QuadraticAlgebra (QuadraticAlgebra (ZMod P4) 0 0) ⟨0, 1⟩ 0
def lifted {B : Type} [CommRing B] (t : Fin 2) (y : B) : B := let p (j : Fin 4) := horner (lifts t j) (y * y)
  zeros y * zeros y * (zeros y * p 3 + y * p 2) + zeros y * p 1 + y * p 0
def Flat (t : Fin 2) (n : Fin 31) : Prop := let y : Jet := ⟨⟨n - 15, 0⟩, ⟨1, 0⟩⟩; let x := lifted t y
  x.re.re = height t (n - 15) ∧ 769 * x.im.re = 0 ∧ 769 ^ 2 * x.re.im = 0 ∧ 769 ^ 3 * x.im.im = 0 ∧ (zeros y).re.re = 0
instance (t n) : Decidable (Flat t n) := by unfold Flat; infer_instance
theorem flat_first : ∀ n, Flat 0 n := by decide +kernel
theorem flat_second : ∀ n, Flat 1 n := by decide +kernel
end Graupel.Proof.Noise.Slots
