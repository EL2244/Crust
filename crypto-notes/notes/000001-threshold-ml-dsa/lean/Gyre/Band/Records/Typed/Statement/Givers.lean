import Gyre.Band.Records.Typed.Statement
import Gyre.Records.Statement.TypedGivers
/-! # Wide masks on the party with typed inputs: a newcomer reads vectors of honest givers that agree

The game is that of `Gyre.Records.Statement.TypedGivers`, which is also won if a newcomer reads vectors that disagree in the name of honest givers of a
committee within its bound. The scope, the model and the form of the terms are those of `Gyre.Band.Records.Typed.Statement`. The forgers of ML-DSA-65 are
those of that file. The solvers in `linkTerms` run the wider game, and `Gyre.Records.Typed.Givers.Requests` counts their requests. `Same` and `Wider` there
hold for each circuit, and `GiversMain.lean` also proves `Agree` for wide masks, the bound on the new event alone. The wider game has no form of
`UniformHighBits`.

Any `f + 1` vectors agree, so the event needs `f + 2` gifts under honest names. It ties no two newcomers, and no claim on typed inputs says that a share fits
the key. `Gyre.Band.Records.Quantum` has the bounds for quantum queries. -/
noncomputable section
namespace Gyre.Band.Records.Typed.Givers
open Common Classical Gyre.Records Gyre.Records.Typed
open Gyre.Engine (Setup)
open Gyre.Band.Engine (band)
open Gyre.Band.Reshare (toBand)
open Finset hiding image
open scoped BigOperators

/-- The bound of `Gyre.Band.Records.Typed.Unforgeable`, with its count of signatures, holds for the wider game. -/
def Unforgeable : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L : ℕ), Typed.Fair p π enc enc₀ mat band H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Gyre.Records.Typed.Givers.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N S)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracle p π Q a ∧
  ∀ g pk, (toStock W L (toBand H E g N S) pk).Calls Sum.isRight N
/-- So does the bound of `Gyre.Band.Records.Typed.FromHighBits`, against the game with `t₁` alone. -/
def FromHighBits : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.kem.CT] [Inhabited π.kem.EK] [Inhabited π.sig.Sig] enc
  (enc₀ : Text p π.bare → Bytes) mat H E (𝒜 : Typed.Adversary p π) (NG N Q a L n : ℕ) pre (R : LowBits.Solver),
  Typed.Fair p π enc enc₀ mat band H E 𝒜 Q a → 6 ≤ L →
  let W := World.plain H E; let B := Gyre.Records.Typed.Givers.client enc mat band H E NG N 𝒜
  let S := simulator enc₀ band H E (extractor enc mat band H E 𝒜)
  chance p.C False B ≤ ∑ g ∈ range NG, W.euf65 false L (LowBits.reduce W pre R n (toStock W L (toBand H E g N S))) +
    NG * (LowBits.atypical W pre Stock.key L + LowBits.cone n + n / 2 ^ 512) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + linkTerms B + oracle p π Q a ∧
  ∀ g pk, (LowBits.reduce W pre R n (toStock W L (toBand H E g N S)) pk).Calls Sum.isRight (N + n)
/-- So does the bound of `Gyre.Band.Records.Typed.UniformExpand`, in the mean over functions with uniform values in place of ExpandA. -/
def UniformExpand : Prop := ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (E : Ω → Rho → Mat), (∀ (g : Mat → ℝ) rho, 𝔼 ω, g (E ω rho) = 𝔼 A : Mat, g A) →
  ∀ (p : Setup) (π : Ω → Primitives) [∀ ω, Inhabited (π ω).kem.CT] [∀ ω, Inhabited (π ω).kem.EK] [∀ ω, Inhabited (π ω).sig.Sig] enc
  (enc₀ : ∀ ω, Text p (π ω).bare → Bytes) (mat : Ω → _) (H : Ω → Bytes → Out) (𝒜 : ∀ ω, Typed.Adversary p (π ω)) (NG N Q a L : ℕ),
  (∀ ω, Typed.Fair p (π ω) enc (enc₀ ω) (mat ω) band (H ω) (E ω) (𝒜 ω) Q a) → 6 ≤ L →
  let B ω := Gyre.Records.Typed.Givers.client enc (mat ω) band (H ω) (E ω) NG N (𝒜 ω)
  let S ω := simulator (enc₀ ω) band (H ω) (E ω) (extractor enc (mat ω) band (H ω) (E ω) (𝒜 ω))
  (𝔼 ω, chance p.C False (B ω)) ≤
    (𝔼 ω, (∑ g ∈ range NG, (World.plain (H ω) (E ω)).euf65 true L (toStock _ L (toBand (H ω) (E ω) g N (S ω))) + linkTerms (B ω) +
      oracle p (π ω) Q a)) + NG * (N / 2 ^ 199 + N / 2 ^ 299)
end Gyre.Band.Records.Typed.Givers
