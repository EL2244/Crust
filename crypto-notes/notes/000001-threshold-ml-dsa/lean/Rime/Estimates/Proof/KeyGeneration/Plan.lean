import Common.Hops.Gains
import Common.Laws
import Rime.Model.Protocol
/-! # Suites 7 and 11: notions that the steps of key generation share -/
noncomputable section
namespace Rime.Estimates.Keygen
open Classical Finset Function Shared.Games Common
variable {G : Setting}
def Barred (i : Party G) {P : Type} : Ask G P → Bool
  | .own (.id ..) | .pair _ (.id ..) => true | .pair j _ => ¬ G.pairs ∨ j = i | _ => false
def Pos (v : Gains) : Prop := ∀ k n, (∀ μ, 0 ≤ μ → 0 ≤ v.hideX k n μ ∧ 0 ≤ v.hideE k n μ ∧ 0 ≤ v.collide k n μ) ∧ ∀ M, 0 ≤ v.factor k n M
/-- A bound on the calls that a layer makes to answer one oracle call on the route tested: the larger of 2 and the number
of corrupt parties plus 1. -/
def width (G : Setting) : ℕ := max 2 (#G.W.C + 1)

/-- The honest parties. -/
abbrev HonestParty (G : Setting) := {i : Party G // Honest i}
/-- The keys of F that the proof hides: the own key of each honest party, the pair key of each honest pair, and the key of
the hidden piece. -/
abbrev HiddenKey (G : Setting) := HonestParty G ⊕ {x : HonestParty G × HonestParty G // G.pairs ∧ x.1.1 < x.2.1} ⊕ Unit
def Hop (v : Gains) (n : ℕ) (left right : ℝ) (b m s : ℕ) : Prop :=
  Near left right (v.hideX 1 n (b / 2 ^ s)) (v.hideE 1 n (b / 2 ^ s) + m ^ 2 / (2 * 2 ^ s))
end Rime.Estimates.Keygen
