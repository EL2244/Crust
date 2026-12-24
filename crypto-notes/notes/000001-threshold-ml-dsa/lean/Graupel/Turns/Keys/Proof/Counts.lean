import Graupel.Turns.Keys.Statement.FormZero
import Graupel.Turns.Keys.Statement.Tokens.Claim
/-! # After key generation: each count lies below the count on ciphertexts, at one more ε in the clear -/
noncomputable section
namespace Graupel.Turns.Keys
open Graupel.Tamper.Release (Opens)
def Counts : Prop := ∀ (E : Evaluator) (F : Primitives E) T N (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε → o.Correct E ε →
  forge F T N o C c.test A ≤ forge F T N o C Opens A + (c.error ε - ε)
def FormZero.Counts : Prop := ∀ (E : Evaluator) (F : Crew.Primitives E) Z (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε → o.Correct E ε →
  FormZero.forge F Z o C c.test A ≤ FormZero.forge F Z o C Opens A + (c.error ε - ε)
def WithTokens.Counts : Prop := ∀ (E : Evaluator) (F : Whole.Primitives E) Z (o : Origin) C (c : Count) (ε : ℝ) A, 0 ≤ ε →
  o.Correct E ε → WithTokens.forge F Z o C c.test A ≤ WithTokens.forge F Z o C Opens A + (c.error ε - ε)
end Graupel.Turns.Keys
