import Gyre.Records.Statement.Givers
import Gyre.Band.Reshare.Statement
/-! # Wide masks with resharing: honest givers agree

The wider games of `Gyre.Reshare.Givers` and `Gyre.Records.Statement.Givers` run the circuit with wide masks. The adversary wins by a forgery, or when
honest givers of a resharing disagree, or, on real links, when a newcomer reads vectors in the name of honest givers that disagree. This last mark does not
test that the vectors are those that were sent. The bounds have the form of those in `Gyre.Band.Reshare.Statement` and `Gyre.Band.Records.Statement`, with
their models and limits. The forgers are those of these files: `Gyre.Band.Reshare.Realizes` counts the attempts that they start, and
`Gyre.Band.Records.Unforgeable` their requests on real links. The solvers in `linkTerms` run the wider game.
These wider games have no form for quantum queries, for strong forgery, for `t₁` alone or for FIPS 204 on bytes. The mark on typed inputs has the first
and the third (`Gyre.Band.Records.Quantum`, `Gyre.Band.Records.Typed.Statement.Givers`).
`Main.lean` also proves, for wide masks, the claims `Agree` on ideal and on real links (the new events alone), `TrueShare` (what a newcomer stores)
and `Joined` (that event or the loss of the key). -/
noncomputable section
namespace Gyre.Band.Givers
open Common Classical Finset
open Gyre.Engine (Setup)
open Gyre.Reshare (Bounded luck)
open Gyre.Records (Primitives Text Fair chance simulator linkTerms oracleTerms)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)
open scoped BigOperators

/-- On ideal links, down to the game of `Gyre.Band`, with luck counted once. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Gyre.Reshare.Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.Givers.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.game W false (toBand H E g N 𝒜)) + (qG + p.T * a) * luck p
/-- On ideal links, down to the stock signer. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Gyre.Reshare.Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Gyre.Reshare.Givers.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N 𝒜)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
/-- On real links, down to the stock signer, the identity signatures and the KEM. -/
def OnLinks : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc : Text p π → Bytes) H E (𝒜 : Records.Adversary p π)
  (NG N Q a L : ℕ), Fair p π enc 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Records.Givers.client enc band H E NG N 𝒜
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N (simulator enc band H E 𝒜))) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracleTerms p π Q a
end Gyre.Band.Givers
