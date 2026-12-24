import MoulinUnaided.Proof.Shared.GrantUpperLines
import MoulinUnaided.Whole.Digest.Handed
open Moulin.Engine MoulinUnaided.Whole.DigestLayer.Handed
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded
open Classical
open _root_.Common (ofCoins Two)
open _root_.Common (Nothing)
open Moulin.Proof.Taken
variable {G : Setup} {It Pad Share Long P σ₀ Q O E α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

variable (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E)
def Call.notes {B : Stack G It Pad Share Long σ₀ R} : Call B → List E | .pass y .. => y.bare.notes st nt | _ => []
variable {st nt} {B : Stack G It Pad Share Long σ₀ R}

namespace Ends
variable {Λ : Lines.Many n R α}
def _root_.MoulinUnaided.Whole.DigestLayer.Handed.onLine (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E) (x : Fin (n + 1)) :
    Fin (n + 1) × Option (Turn G It O) → List E
  | (x', some y) => if x' = x then y.bare.notes st nt else [] | (_, none) => []
def _root_.MoulinUnaided.Whole.DigestLayer.Handed.Call.notes (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E) (x : Fin (n + 1)) : Handed.Call B Λ → List E
  | .pass x' y .. => onLine st nt x (x', some y) | _ => []
namespace Named
def _root_.MoulinUnaided.Whole.DigestLayer.OnKeys.notes (st : Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Party G → It → List E) (x : Fin (n + 1)) : Handed.Call B Λ ⊕ P → List E :=
  Sum.elim (Handed.Call.notes st nt x) fun _ => []
end Named
end Ends
end MoulinUnaided.Whole.DigestLayer.Seeded
