import Gyre.Async.Statement.Circuit.Online
import Gyre.Async.Statement.Game.Digests
/-! # The asynchronous protocol in one claim, reduced to an ordinary ML-DSA-65 signer

This module uses the game of `Gyre.Async.Statement.Game.Digests`. The hash and ExpandA of FIPS 204 are arbitrary fixed
functions `H` and `Ex`. For each place at which a key may open, the simulator yields a forger of the online game. The
bound uses the terms of the theorem on the online game (`Gyre.Online`). -/
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Ordinary
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests
open scoped BigOperators
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat)
  (𝒮 : User)
/-- The forger of the online game under the key that opens at place `i`. It runs the simulator `𝒮`, which in turn runs the
adversary. `Circuit.toOnline` turns the routed simulator into a forger of the online game. -/
def forger (i : ℕ) : Gyre.Online.Forger (.plain H Ex) := Circuit.toOnline H Ex (routed Ex 𝒮 i)
/-- The total bound, summed over each place `i` below `p.NG` at which a key may open. Each place contributes three kinds
of term. The first is the probability of a forgery against an ordinary ML-DSA-65 signer that gives up after `passes`
runs of its loop. The second is one MLWE term of ML-DSA-65 for each attempt `r` below `p.N`. The third is the
statistical terms of the online game: `p.N` times the expectation over `rho` of `min 1 (7 / 4 * Common.Regularity.fine
(Ex rho))`, plus `p.N / 2 ^ 299`. -/
def terms (passes : ℕ) : ℝ := let W := Common.World.plain H Ex
  ∑ i ∈ Finset.range p.NG, (W.euf65 true passes (Gyre.Online.toStock W passes (forger H Ex 𝒮 i))
    + ∑ r ∈ Finset.range p.N, W.mlwe65 (Gyre.Online.toMlwe W false passes (forger H Ex 𝒮 i) r)
    + (p.N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (Ex rho))) + p.N / 2 ^ 299))
variable (L) [Fintype L]
/-- Unforgeability for a valid, blind setup, a bounded adversary and a stock signer with at least six passes. `unbound` is
at most 2^-138. For large enough `S`, a forgery in the game with digests has probability at most `terms` + `cost` +
`unbound`, and `unbound` occurs again inside `cost`. Each forger makes at most `p.N` signing calls, one for each
attempt. -/
def Unforgeable : Prop := unbound ≤ 1 / 2 ^ 138 ∧
  ∀ (p : Game.Setup L) H Ex (𝒜 : Adv L) (q a passes : ℕ), p.Ok → Blind p → Bounded 𝒜 q a → 6 ≤ passes →
    (∀ᶠ S in Filter.atTop, Coin.Pr (real p H Ex S 𝒜 forged) ≤
      terms p H Ex (p.sim H S (wrap p 𝒜)) passes + p.cost H Ex S (wrap p 𝒜) forged q a + unbound) ∧
    ∀ S i pk, (Gyre.Online.toStock _ passes (forger H Ex (p.sim H S (wrap p 𝒜)) i) pk).Calls Sum.isRight p.N
end Gyre.Async.Ordinary
