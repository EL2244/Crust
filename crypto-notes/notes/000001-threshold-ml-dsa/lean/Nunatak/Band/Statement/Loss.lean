import Nunatak.Band.Statement.Protocol
import Common.LowBits.Statement
/-! # The size of the loss, the standard's public key and the cost of the reduction

The bounds on forgers read `lossOf`, the true distance of the views, so by themselves they carry no number. The number
comes from `SmallSigner` and `SmallDealer`, with `Common.Regularity.MeanFine` (`Sizes`). It is a mean over a uniform matrix. For
a fixed ExpandA it is a premise, and it speaks of one seed `ρ` drawn uniformly: a party that can choose among `2^i` seeds may
multiply the term by `2^i`, and no bound for every seed follows at this size. `StandardKey` carries the bounds to the standard's
public key, which shows `t₁` alone, and `Hashes` counts the calls of the hash in the reduction from the online game.
`Statement.Total` sums these terms into one number; the second payment of `M.loss` for the salted words (`Opens`) is not among
them.

The counts have the same letters in all claims. `N` counts attempts in the online game and signing requests in the protocol, where an
attempt takes two requests if both signers are honest. `m` counts the probes of `Common.LowBits`, `n` the queries to `𝖦` and the
requests to the dealer in all, and `k` the forger's own calls of the oracles. In `Protocol.StockAsks` alone, `k` is the public key. -/
noncomputable section
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity
open scoped BigOperators

/-- For a uniform matrix, the statistical term of `N` attempts is at most `N/2^199`. -/
def UniformLoss : Prop := ∀ N : ℕ, 𝔼 A, min 1 ((N : ℝ) * lossOf A) ≤ N / 2 ^ 199
/-- For a uniformly random ExpandA, the statistical term of `Unforgeable` has a mean of at most `N/2^199`. The mean has the same
value as that of `UniformLoss`, since each seed gets a uniform matrix. -/
def RandomExpand : Prop := ∀ N : ℕ, (𝔼 e : Rho → Mat, 𝔼 rho, min 1 ((N : ℝ) * lossOf (e rho))) ≤ N / 2 ^ 199
/-- **The size of the loss.** The bounds on the two views, with the mean of `fine`, give the size of the statistical term. -/
def Sizes : Prop := SmallSigner → SmallDealer → Small ∧ UniformLoss ∧ RandomExpand
/-- **With the standard's public key.** The forger of the online game gives a forger of the stock signer whose key shows `t₁`
alone, by `Common.LowBits`, which asks `m` more signatures on random messages with the prefix `pre` and solves for `t₀`. That step
adds its own terms: the chance of an atypical key or matrix, which is a premise on the hash and on ExpandA, the cone term
(under `2^-256` at `m = 2^38`) and the guess of a probed message. The cone term passes 1 below about `2^37.5` probes, so this claim
and `Protocol.StandardKey` are trivial there. At `m = 2^38` the step reads `2^49.7` bytes of signatures and solves six linear
programs of `2^47` rows in 256 unknowns, and no claim counts this time. -/
def StandardKey : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L m : ℕ) (B : Forger (.plain H expandA)) (pre : Bytes)
    (S : LowBits.Solver), Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  let loss : ℝ := (𝔼 rho, min 1 (N * lossOf (expandA rho))) + N / 2 ^ 299 +
    (LowBits.atypical W pre Stock.key L + LowBits.cone m + m / 2 ^ 512)
  W.Pr (game W false B) ≤ W.euf65 false L (LowBits.reduce W pre S m (toStock W L B)) + loss ∧
  W.Pr (game W true B) ≤ W.suf65 false L (LowBits.reduce W pre S m (toStock W L B)) + loss + N * L / 2 ^ 25600
/-- **The cost in calls of the hash.** Where one hash value costs one call, the reduction makes at most `416 L (L - 1) + 259`
calls for each attempt, beside the forger's own: two for `μ`, two for each simulated stock pass of the coin (at most `208 L`
rounds of at most `L - 1` passes), one for Fit, and two for each of at most 128 simulated views. At `L = 814` this cap is about
`2^28`. The mean is about `L` simulated passes an attempt, which is computed and not claimed. The count is of `toStock` alone: the
protocol's simulator adds four calls for each request of either kind (`Protocol.Hashes` in `Statement.Total`), and `LowBits.reduce` one for each
probe (`Common.LowBits.Hashes`). All bounds on forgers here are stated for fixed functions (`World.plain`), where a hash value costs
no call and every program meets the count with 0. So the count is void in those worlds, and is to be read of the same program
under a hash that costs a call. No bound on forgers is stated in such a world, so this count and the bounds never hold in one
world. -/
def Hashes : Prop := ∀ (W : World) (L N k : ℕ) (B : Forger W), (∀ x, (W.hash x).Calls (fun _ => true) 1) → Starts W B N →
  (∀ pk, (B pk).Calls (!·.isRight) k) → ∀ pk, (toStock W L B pk).Calls (!·.isRight) ((416 * L * (L - 1) + 259) * N + k)
/-- **The protocol, with the standard's public key.** The same step for the forger of the protocol, with `N` signing requests,
`n` queries to `𝖦` and requests to the dealer, and `m` probes. -/
def Protocol.StandardKey : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (M : Protocol.Mac)
    (c : Nunatak.Protocol.Corruption) (N n L m : ℕ) (B : Protocol.Forger (.plain H expandA) M) (pre : Bytes)
    (S : LowBits.Solver), B.Bounded N n → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := LowBits.reduce W pre S m (toStock W L (Protocol.toOnline W c B))
  let loss : ℝ := (𝔼 rho, min 1 (N * lossOf (expandA rho))) + N / 2 ^ 299 + M.loss N n +
    (LowBits.atypical W pre Stock.key L + LowBits.cone m + m / 2 ^ 512)
  W.Pr (Protocol.game W M false c B) ≤ W.euf65 false L B' + loss ∧
  W.Pr (Protocol.game W M true c B) ≤ W.suf65 false L B' + loss + N * L / 2 ^ 25600
end Nunatak.Band
