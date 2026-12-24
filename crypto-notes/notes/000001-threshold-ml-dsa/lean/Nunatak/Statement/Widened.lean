import Nunatak.Statement.Protocol
/-! # The bounds against ML-DSA-65's own MLWE instance

The masks' distribution is the key's distribution plus an independent widening (`Widens`). So each term of decision MLWE at
the masks' distribution equals a term of ML-DSA-65's own instance, for a distinguisher that first adds the image of a fresh
widening to its sample (`Common.Ladder.widenM`). This file states the four bounds in that form: the online game and the
protocol, each ordinary and strong. They rest on the unforgeability of the stock signer with `t` given and on the key's own
MLWE problem. For a fixed ExpandA, that the term for the matrix is small is a premise on ExpandA, and each MLWE term is a
premise on its matrices too. The other terms are statistical and hold for every hash and ExpandA. The models and limits are
those of `Statement.Online`, `Statement.Strong` and `Statement.Protocol`. -/
noncomputable section
namespace Nunatak
open Classical Finset Common Common.Regularity
open scoped BigOperators

/-- **Unforgeability against ML-DSA-65's own MLWE**, ordinary game. -/
def Unforgeable65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W false B) ≤ W.euf65 true L (toStock W L B) +
    ∑ τ ∈ range N, (W.mlwe65 (Ladder.widenM widening (detachTest W false B τ)) -
      W.mlwe65 (Ladder.widenM widening (detachTest W true B τ)) + W.mlwe65 (Ladder.widenM widening (maskTest W L N B τ))) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- **Unforgeability against ML-DSA-65's own MLWE**, strong game. -/
def StrongUnforgeable65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : Forger (.plain H expandA)),
  Starts _ B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (game W true B) ≤ W.suf65 true L (toStock W L B) +
    ∑ τ ∈ range N, (W.mlwe65 (Ladder.widenM widening (strongDetachTest W false B τ)) -
      W.mlwe65 (Ladder.widenM widening (strongDetachTest W true B τ)) +
      W.mlwe65 (Ladder.widenM widening (nearTest W N B τ)) + W.mlwe65 (Ladder.widenM widening (strongMaskTest W L N B τ))) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 + N * count + N * L / 2 ^ 25600

namespace Protocol
/-- **The protocol against ML-DSA-65's own MLWE**, ordinary game. -/
def Unforgeable65 : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (c : Corruption) (N L : ℕ)
    (B : Forger (.plain H expandA) M), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c B
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  W.Pr (game W M false c B) ≤ W.euf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (w (detachTest W false B' τ) - w (detachTest W true B' τ) + w (maskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * M.forgery
/-- **The protocol against ML-DSA-65's own MLWE**, strong game. -/
def StrongUnforgeable65 : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (M : EtaMac) (c : Corruption)
    (N L : ℕ) (B : Forger (.plain H expandA) M), B.Requests N → 6 ≤ L →
  let W : World := .plain H expandA
  let B' := toOnline W c B
  let w (D : W.Distinguisher (Vec 6 Fq)) := W.mlwe65 (Ladder.widenM widening D)
  W.Pr (game W M true c B) ≤ W.suf65 true L (toStock W L B') +
    ∑ τ ∈ range N, (w (strongDetachTest W false B' τ) - w (strongDetachTest W true B' τ) + w (nearTest W N B' τ) +
      w (strongMaskTest W L N B' τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (expandA rho))) + N / 2 ^ 299 + N * Nunatak.count + N * L / 2 ^ 25600 +
    N * M.forgery
end Protocol
end Nunatak
