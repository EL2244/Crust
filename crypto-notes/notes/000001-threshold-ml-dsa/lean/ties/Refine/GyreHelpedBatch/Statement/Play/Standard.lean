import Refine.GyreHelpedBatch.Statement.Play.Public
import Refine.GyreHelpedBatch.Statement.Play.Oracle
import Gyre.Standard.Statement
/-! # The games on the code, down to FIPS 204 as written

The bounds of `Public.Unforgeable` and `Hashed.Unforgeable`, with `Gyre.Standard.forging` at SHAKE and at the crate's bounds on
loops in place of the forger on ideal draws with `t` given. `Gyre.Standard` says what its terms cost, and `k` counts the probes that find `t₀`. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Classical Finset Common Common.Regularity _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Query chance liftCost
open Gyre.Standard (forging Requests)
open Fips204 (real)
open Mldsa (used)
open scoped BigOperators

/-- **Through the public call of round 1, at level 4.** -/
def Public.ToStandard : Prop := Wide → ∀ (c : Scene) (O : Oracles) (key : Keys c) (B : Public.Forger c) (count n Qc QG Qb Rk E R k : ℕ) pre S,
  Public.Bounds B Qc QG Qb Rk E R →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (Public.toModel O key B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  W.Pr (Public.game O key count n B) ≤ ∑ g ∈ range count, (forging real used pre S k false (prep.toStock H x 1000 (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x 1000 (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * QG / q ^ 11) + luck c.p (Qc + R) (Qb + E) Rk ∧
  ∀ g, Requests real used pre S k (prep.toStock H x 1000 (B₂ g)) n
/-- **Under one random function**, with the private call of round 1. -/
def Hashed.ToStandard : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Hashed.Forger c) (count n Q Qc Qb Rk E a k : ℕ) pre S,
  Hashed.Bounds B Q Qc Qb Rk E a →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (Hashed.toModel named B)))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  Hashed.chance (Hashed.game named count n B) ≤ ∑ g ∈ range count, (forging real used pre S k false (prep.toStock H x 1000 (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x 1000 (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * Q / q ^ 11) + luck c.p (Qc + 2 * Q + a) (Qb + E) Rk +
    Hashed.liftCost c.runs Q a ∧
  ∀ g, Requests real used pre S k (prep.toStock H x 1000 (B₂ g)) n
end Refine.GyreHelpedBatch.Play
