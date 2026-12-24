import Refine.GyreHelpedBatch.Statement.Play.Public
import Refine.GyreHelpedBatch.Statement.Play.Raw
/-! # The games on the code, with MLWE at the masks' own width

The inequalities of `Public.ToStandard` and `Hashed.Raw.ToStandard`, with each term of MLWE at the distribution of the masks
(`GyreHelped.Own`), where the terms are the same numbers. To take
that problem as harder than ML-DSA-65's is a further assumption. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Classical Finset Common Common.Regularity _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query chance liftCost
open Gyre.Standard (forging)
open Fips204 (real)
open Mldsa (used)
open scoped BigOperators

/-- The inequality of `Public.ToStandard`. -/
def Public.OwnWidth : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Public.Forger c) (count n Qc QG Qb Rk E R k : ℕ) pre S,
  Public.Bounds B Qc QG Qb Rk E R →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (Public.toModel O key B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  W.Pr (Public.game O key count n B) ≤ ∑ g ∈ range count, (forging real used pre S k false (prep.toStock H x 1000 (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H x true (B₁ g) τ) - W.mlwe maskKey (Online.lieTest H x false (B₁ g) τ) +
        W.mlwe maskKey (prep.test H x 1000 (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / q ^ 11) + luck c.p (Qc + R) (Qb + E) Rk
/-- The inequality of `Hashed.Raw.ToStandard`. -/
def Hashed.Raw.OwnWidth : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Hashed.Raw.Forger c)
    (count n Q Qc Qb Rk E a k : ℕ) pre S, Hashed.Raw.Bounds B Q Qc Qb Rk E a →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (Hashed.toModel named (Hashed.Raw.plain B))))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  Hashed.Raw.chance (Hashed.Raw.game named count n B) ≤ ∑ g ∈ range count, (forging real used pre S k false (prep.toStock H x 1000 (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H x true (B₁ g) τ) - W.mlwe maskKey (Online.lieTest H x false (B₁ g) τ) +
        W.mlwe maskKey (prep.test H x 1000 (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * Q / q ^ 11) + luck c.p (Qc + 2 * Q + a) (Qb + E) Rk + Hashed.liftCost c.runs Q a
end Refine.GyreHelpedBatch.Play
