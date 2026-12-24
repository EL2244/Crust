import Flurry.Proof.Tool
import Common.Oracle
import Common.Prog
/-! # A game on a private oracle, beside other oracles -/
noncomputable section
open Common
namespace Flurry
open Classical Function
variable {Q Z Z' σ : Type} {R : Q → Type} {V : Z → Type} {V' : Z' → Type}
/-- The distributions of two families of oracles. -/
def laws (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (c : Z ⊕ Z') → PMF (Two V V' c)
  | .inl z => ν z | .inr z => ν' z
/-- The host that passes the side calls on and answers the game's calls by h, which alone calls the private oracle. -/
def hosting (h : (x : Q) → σ → Prog Z' V' (R x × σ)) : (c : Z ⊕ Q) → σ → Prog (Z ⊕ Z') (Two V V') (Two V R c × σ)
  | .inl z, s => (·, s) <$> call (Sum.inl z)
  | .inr x, s => (h x s).via fun z => call (Sum.inr z)
end Flurry
