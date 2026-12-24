import GyreHelped.Statement.Attempt
/-! # helped Gyre as a wrapped preprocessing

A nonce of helped Gyre is one prepared attempt, and its public output is the opened value `D`, which the adversary
names here. An attempt shows the high bits `w₁` with its message, since round 1 opens the digits `E` and `w₁ = (-D - E) mod 16`.
When it is opened it shows `(ψ, ψ')`, and the mask `m` if the test passes. The bound is `Wrapped.claim` for this
preprocessing. A second attempt on a nonce of the wrapped game draws `ξ` afresh, so this is not the variant with reuse of
nonces.

majority Gyre's statistical term `𝔼 rho, min 1 (7/4 · fine (expandA rho))` measures how far the matrix is from regular
(`Common.Regularity`). Its mean over a uniform matrix is under `2^-394` (`Gyre.Online.Small`); for a fixed ExpandA its size
is a premise on that function. -/
noncomputable section
namespace GyreHelped
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open scoped BigOperators ENNReal

/-- helped Gyre as a preprocessing of `Wrapped`. `Kn` is `D`, named by the adversary, and nothing else is named. -/
abbrev prep : Wrapped.Prep where
  Kn := Vec 6 Fq
  Pub := Unit
  Arg := Unit
  View := View
  Rel := Vec 5 ℤ
  Early := Vec 6 (ZMod 16)
  Late := Vec 5 Fq × Vec 6 Fq
  pub _ := PMF.pure ()
  zero := 0
  early v := v.1
  late v := v.2
  high v := v.1
  Passes d _ := Passes d
  masks := maskKey
  view H A s d _ _ mu b := (law (view (fixedHash H) A s b d mu)).map Prod.fst
  real H A s d _ _ mu := law (attempt (fixedHash H) A s d mu)
  fit H A t d _ _ σ := law (fit (fixedHash H) A t d σ)

/-- **Unforgeability with ideal preprocessing.** A forger of the wrapped game for helped Gyre that starts `N` attempts
gives a forger of the stock signer with `L ≥ 6` passes and `t` given, for every function in place of the hash and of ExpandA.
The loss is one term of decision MLWE at the masks' distribution for each attempt (rung 2, by `Widens`), `N` times Gyre's statistical
term and `N/2^299` for capped loops. -/
def Unforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : prep.Forger H expandA),
  prep.Starts H expandA B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (prep.game H expandA B) ≤ W.euf65 true L (prep.toStock H expandA L B) +
    ∑ τ ∈ range N, W.mlwe maskKey (prep.test H expandA L B τ) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299
/-- **Unforgeability against ML-DSA-65's own MLWE**, with ideal preprocessing. A forger of the wrapped game for Gyre with
helpers that starts `N` attempts gives a forger of the stock signer with `L ≥ 6` passes and `t` given, for every function in
place of the hash and of ExpandA. The loss is one term of ML-DSA-65's own MLWE instance for each attempt, for the
distinguisher that adds a fresh widening to its sample (rung 2), `N` times majority Gyre's statistical term and `N/2^299` for capped loops. -/
def Unforgeable65 : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : prep.Forger H expandA),
  prep.Starts H expandA B N → 6 ≤ L →
  let W : World := .plain H expandA
  W.Pr (prep.game H expandA B) ≤ W.euf65 true L (prep.toStock H expandA L B) +
    ∑ τ ∈ range N, W.mlwe65 (Ladder.widenM widening (prep.test H expandA L B τ)) +
    N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299

/-- **One call.** The reduction to the stock signer asks for at most one signature for each attempt. -/
def Asks : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : prep.Forger H expandA),
  prep.Starts H expandA B N → ∀ pk, (prep.toStock H expandA L B pk).Calls Sum.isRight N
end GyreHelped
