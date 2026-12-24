import Moulin.Model.Functions
/-! # Threshold ML-DSA: public weights of opened rows after the final check

A line is what one party holds of a row once the coefficients of the row
are public. This module defines three public weightings that lines use:
the weighted vector `weighed`, the weight `along` of a slot in the sum
of c_i u_i, and the weight `onGram` of a Gram value in the opened scalar
v. -/
open Common
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games
open Shared.Gauss (Chal times conj)

/-- Value `l` of the weighted vector. It is the sum over i of (`g l i` − 128) times `x i`, in any commutative ring, so it
serves values modulo P and modulo q. -/
def weighed {F : Type} [CommRing F] (g : Weights) (x : Vec 5 F) (l : Fin 21) : F := ∑ i, (((g l i).val - 128 : ℤ) : F) * x i

/-- The weight of slot `k` in the sum of c_i u_i. It is 1/256 times the NTT of the challenge `c` at slot 255 − `k`. -/
def along (c : Chal) (k : Fin 256) : Fp := (256 : Fp)⁻¹ * ntt (fun i => (c i : Fp)) k.rev
/-- The weight of Gram value `i` in the opened scalar v. It is −12 times coefficient `i` of the product of `c` and the
conjugate of `c`. It is doubled for `i` > 0. -/
def onGram (c : Chal) (i : Fin 128) : Fp :=
  -12 * (if i.val = 0 then 1 else 2) * (times c (conj c) (i.castLE (by decide)) : ℤ)
end Moulin.Proof.Up
