import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.MoulinUnaided.Bytes.Witness
-- A copy of `Glaze.Game.Bytes.Statement` over the definitions of this folder.
/-! # The term for the hash, on bytes

Each bound in the game of `OnWire` holds `OnWire.cost` once, as a summand. Its term for collisions reads the hash on whole replies of the model, so it is 1 for a digest
that skips a field and a network that varies it (`Needed`, for the count of a batch). For a network whose tasks and replies have the forms that bytes can carry, it is at most the chance of a
named solver against the hash on bytes (`Cost`). `Bytes/Witness` shows a network that signs and speaks in form, under a writing that skips less than the specified digest. `MoulinUnaided/Bytes/Statement` has the definitions and what is left out. -/
noncomputable section
namespace Glaze.Game.OnWire.Bytes
open Common hiding Vec
open Common.Threshold Common.Channels Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (Setup Face After Piece)
open MoulinUnaided.EngineWire (Suite toPrf toHash guesses)
open MoulinUnaided.EngineWire.Bytes (Writing Hashed Speaks toBytes skipping twice)

/-- **What real messages cost, where the hash reads bytes.** -/
def Cost : Prop := ∀ (G : Setup) (α B : Type) (F : Face G) (Φ : Suite G) (W : Writing G B) (H : B → Piece) ρ (K : After F α)
  (A : MoulinUnaided.EngineWire.Attacker F Φ α) m q, Φ.hash = H ∘ W.write → (∀ x, Speaks W (A x) .empty) → let D := openGame ρ K A
  cost ρ K A m q ≤ prfMany (.random K.ν) Φ.F (toPrf K D) + collision (.random K.ν) (fun b => pure (H b)) (toBytes W H K D) + guesses Φ m q
/-- **Control.** On each set with two honest members, four moves put the term on whole replies at 1 under this writing, whatever `H` is. -/
def Needed : Prop := ∀ (Γ : Setting) C R (α : Type) (F : Face (setup Γ C R)) (Φ : Suite (setup Γ C R)) (H : Hashed _ → Piece) (K : After F α) r
  (S : Finset (Party Γ.ρ)) i j B v a, Φ.hash = H ∘ (skipping _).write → Γ.ρ.T ≤ #S → #S ≤ 256 → i ∈ S \ C → j ∈ S \ C → i ≠ j → 2 ≤ r →
  collision (.random K.ν) (fun y => pure (Φ.hash y)) (toHash K (openGame (rules r) K (twice (Γ := Φ) j S 0 B v a))) = 1
end Glaze.Game.OnWire.Bytes
