import Refine.GyreHelped.Statement.Values
import Rust.GyreHelpedBatch.Funs
/-! # The image of a key

The last MACs of key generation cover the image (`Statement/Keygen`), and a stored key holds its hash (`GyreHelped/Statement/Store`). Each
party forms it from `ρ` and `t`. It shows the matrix by one product. It is meant to show the order of the slots too, and no claim says that
another order gives another image. The claims fix its value alone: that the routines of key generation and signing form it is read from
src/image.rs, and a change outside these routines leaves it as it is. No claim plays two builds, or bounds the chance that two matrices agree
on this product. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Common Refine.GyreHelped _root_.GyreHelped
open List (ofFn)

/-- The matrix that ExpandA gives within the crate's bound. -/
def expand (rho : Rho) : Option Mat := (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (ofFn rho)).map Fips204.toMat
/-- The first five polynomials of `t`. -/
def firstFive (t : Vec 6 Fq) : Vec 5 Fq := fun i => t (i.castLE (by decide))
/-- With `u` the first five polynomials of `t`: the packed vector `V` on the first 308 values of `t`, `u` and `A u`, then, with `V` for a key
and `u` for `s₁`, the products by slot, the tag, and the products against the transform of the first polynomial. Values take three bytes. -/
def imageOn (A : Mat) (t : Vec 6 Fq) : Bytes :=
  let u := firstFive t
  let V := pack (fun i => t (i.castLE (by decide)), u, A.app u)
  let σ (p : Fin 256) := V ⟨28 + p, by omega⟩ * pack (0, 8 • u, 16 • A.app u) ⟨28 + p, by omega⟩
  three ((ofFn V ++ ofFn σ ++ [Layer.dot lock V V] ++ [∑ p, Fips204.Ntt.ntt (Fips204.Ntt.elt t 0) p • σ p]).flatMap fun y => ofFn (coords y))
/-- The image of the key with the seed `ρ`. -/
def keyImage (rho : Rho) (t : Vec 6 Fq) : Bytes := imageOn ((expand rho).getD 0) t
/-- **The image.** The call gives it, and two matrices with one image give one product with the first five polynomials of `t`. -/
def Images : Prop := Wide → (∀ p P, IsPublic p P → gyre_helped.image.image p ⦃ r => Sent r (keyImage P.a.1 P.t) ⦄) ∧
  ∀ A A' t, imageOn A t = imageOn A' t → A.app (firstFive t) = A'.app (firstFive t)
end Refine.GyreHelpedBatch
