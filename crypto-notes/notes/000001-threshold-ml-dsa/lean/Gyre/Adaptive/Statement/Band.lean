import Gyre.Adaptive.Statement
import Gyre.Band.Engine.Statement
/-! # Band opening under adaptive corruption

The game and the reduction of `Gyre/Adaptive/Statement.lean`, with the circuit for wide masks and band opening. The same parts are ideal
and the same limits hold. No MLWE term appears. -/
noncomputable section
namespace Gyre.Adaptive.Band
open Common Classical Finset Gyre.Band Gyre.Band.Engine
open Gyre.Engine (Setup luck)
open scoped BigOperators

/-- The forger of the game of `Gyre.Band`. -/
def toBand {p : Setup} (H : Bytes → Out) (E : Rho → Mat) (g N : ℕ) (𝒜 : Adversary p) : Forger (.plain H E) := fun pk =>
  (·.1.2) <$> play band H E (planted band H E g N pk.1.1 pk.2 fun x =>
    let d : Vec 6 Fq := fun k => x.1.getD k 0
    openings d <$> call (R := Two _ fun _ => Shown) (Sum.inr (d, x.2))) (mend band H E g pk.1.1 pk.2) ([], 0) 𝒜
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), p.Ok → p.C = ∅ → Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (Adaptive.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Band.game W false (toBand H E g N 𝒜)) + (qG + p.N * a) * luck p ∧
  ∀ g, Starts W (toBand H E g N 𝒜) N
/-- From the engine under adaptive corruption to the stock signer, with a statistical loss alone. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), p.Ok → p.C = ∅ → Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (Adaptive.game band H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.euf65 true L (toStock W L (toBand H E g N 𝒜)) +
    NG * ((𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + (qG + p.N * a) * luck p
end Gyre.Adaptive.Band
