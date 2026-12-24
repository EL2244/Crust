import Graupel.Turns.Request.Refused.Statement
/-! # On request: the game as it stands has the loss -/
namespace Graupel.OnRequest.Refused
open Finset
/-- Beside T - 1 corrupt members, the adversary of Won has chance 0 in the game as it stands, at both moments, when
its command goes to an honest member. -/
def Lost : Prop := ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) i msg moment, #C + 1 = T → i ∉ C →
  (∀ j ∈ insert i C, j.val < N) → OnRequest.forge F T N moment C (spoiler F T N i msg) = 0
end Graupel.OnRequest.Refused
