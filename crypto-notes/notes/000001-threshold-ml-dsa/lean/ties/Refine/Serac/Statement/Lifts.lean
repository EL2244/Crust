import Refine.Serac.Statement.Turns
import MoulinCores.Statement.Circuits
/-! # Lifted wires on values

A lifted wire is an affine function of the points of its source, with public coefficients. On the values that the points share, the sums
of Algorithms 2 and 3 of specs/serac.md are the wires of MoulinCores.Circuits. -/
noncomputable section
namespace Refine.Serac
open Refine.SeedEngine
open _root_.MoulinCores.Circuits (Pick placeValue difference)

/-- A value as a point of degree 0. -/
abbrev constant (m : ℕ) {h : ℕ} (a : Zn h) : GR m h := AdjoinRoot.of _ a

/-- **x and the cover of a kit are those of the model,** on all even replies θ. The code reads a source modulo 2^(17 - i) or 2^(41 - i) in
the full width, with any high bits, and only times 2^i. -/
def LiftsTrue : Prop := ∀ m,
  (∀ (ϱ : Fin 5 → Zn 17) (s : Zn 17) (θ : Fin 5 → ℕ) (η : ℕ) (e : Fin 5 → Bool) (y : Pick 5 60), (∀ i, Even (θ i)) → Even η →
    ∑ i, 2 ^ i.val * liftedG (constant m (ϱ i)) (θ i) (e i) - 31 * liftedG (constant m s) η false =
      constant m (placeValue (y, fun i => ((ϱ i).val : ℕ), s) (fun i => θ i, η, fun i => (e i).toNat))) ∧
  ∀ (ϱ : Zn 41) (β : Fin 41 → Zn 41) (θ : Fin 41 → ℕ), (∀ i, Even (θ i)) →
    constant m ϱ - ∑ i, 2 ^ i.val * liftedG (constant m (β i)) (θ i) false =
      constant m (difference ϱ (fun i => ((β i).val : ℕ)) fun i => θ i)

end Refine.Serac
