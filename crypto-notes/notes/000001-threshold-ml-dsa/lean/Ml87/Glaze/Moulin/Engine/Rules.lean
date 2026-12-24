import Ml87.Glaze.Moulin.Engine.Simulator
import Moulin.Proof.Stock.Plan
-- A copy of `Moulin.Engine.Rules`, cut to what is used here, with no constant changed.
/-! # The law of a draw, and the tosses that test a dealing

`lawH H p`, from the module `Moulin.Proof.Stock.Plan`, which is no copy, is the distribution of the result of `p` when the hash is the function `H`. The samplers call no hash. -/
open Common Common.Coin Shared.Circuit.Stock
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {G : Setup}

/-- The ideal distribution, or that of the table sampler. -/
def Dist.pmf (exact : Bool) (l : Dist) : PMF ℤ := if exact then gauss l.aim.1 l.aim.2 else lawH 0 l.built
/-- A program for the party `i₀`. -/
abbrev Code (G : Setup) := Scene G → Party G → FirstDraws G → Steps G (Kept G)
/-- The tosses that test a dealing, each with its committee and the dealt values named before it. -/
abbrev Tossed (G : Setup) := List (ℕ × Points G × Coin)
/-- The toss `g` came after the values at the point 0, and what the honest receivers hold, were named. -/
def Fair (c : Tossed G) (ρ : ℕ) (g : Coin) (v : Points G) : Prop :=
  ∃ w, (ρ, w, g) ∈ c ∧ w none = v none ∧ ∀ i ∈ G.on ρ \ G.C, w (some i) = v (some i)
/-- The values at the point 0, and what each receiver holds. -/
def Account.points (a : Account G) (u : Secrets) : Points G | none => a.zero u | some i => a.holds u i
end Moulin.Engine
