import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Whole.Steps
/-! # Shapes of committees and caps of a setup
This module defines the shape of a committee that the adversary names during
the game: its threshold T, its size N, its parameter row and its corrupt
parties. `Shaped` says that a committee of a setup has a given shape. `Caps`
holds the caps that all keys share, and `Caps.Of` says that a setup has
them. -/
noncomputable section
namespace MoulinUnaided.Whole.Parts.Shapes
open Classical Finset Shared.Games Common MoulinUnaided.Box
open Common (Layer Gains Nothing Sends)
variable {I Q α : Type} {R : Q → Type}

/-- The shape of a committee: its threshold `t`, its size `size`, its parameter row `cls` and its set `C` of corrupt
parties. An index `i` in `C` stands for the party at point i + 1. -/
structure Shape where (t size : ℕ) (cls : Moulin.Proof.Class) (C : Finset ℕ)
/-- Committee `ρ` of setup `G` has shape `s`. This means it has threshold `s.t` and parameter row `s.cls`, its parties
have the points 1 to `s.size`, and the party at point i + 1 is corrupt exactly when `i` lies in `s.C`. -/
def Shaped (G : Setup) (ρ : ℕ) (s : Shape) : Prop := G.t ρ = s.t ∧ G.cls ρ = s.cls ∧
  (G.on ρ).image G.point = Icc 1 s.size ∧ ∀ j ∈ G.on ρ, j ∈ G.C ↔ G.point j - 1 ∈ s.C
structure Caps where (R B Rh N coins : ℕ)
def Caps.Of (c : Caps) (G : Setup) : Prop := G.R = c.R ∧ G.B = c.B ∧ G.Rh = c.Rh ∧ G.N = c.N ∧ G.coins = c.coins

end MoulinUnaided.Whole.Parts.Shapes
