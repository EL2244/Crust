import Refine.Serac.Statement.Joined
/-! # The claims that the programs for nonces and kits return, with plain plans -/
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine
open Refine.SeedEngine.Batch (Plain)
variable [X : serac.Ext]
def PlansNonces : Prop := Words64 → ∀ p t S A count, Row p → Valid t → ∃ r, Nonces.program p t S A count = .ok r ∧ ∀ a, r = .Ok a → Plain a.2
def PlansKits : Prop := Words64 → ∀ p t S A count, Row p → Valid t → ∃ r, Kits.program p t S A count = .ok r ∧ ∀ a, r = .Ok a → Plain a.2
end Refine.Serac.Proof.Joined
