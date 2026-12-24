-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapePlan`.
import MoulinMajority.Adaptive.Static.Proof.FlowBase
import MoulinMajority.Adaptive.Static.Proof.Programs.Plan
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof
variable {β : Type}

def Program.Prof (last : Option β → Prop) : Program Affine β → ℕ → (ℕ → List (Option Bool) × ℕ) → Prop
  | .done b, 0, _ => last (some b)
  | .fail, 0, _ => last none
  | .step c k, s + 1, F => c.map (·.mask) = (F 0).1 ∧ productsOf c = (F 0).2 ∧
      ∀ r : List (Moulin.Fp × Affine), r.length = c.length → (k r).Prof last s fun j => F (j + 1)
  | _, _, _ => False

namespace Packed
def coinCount (j : ℕ) : ℕ := [320, 352, 373, 75, 30, 15].getD j 0
def coinProf (K j : ℕ) : List (Option Bool) × ℕ :=
  if j < 6 then (List.replicate (coinCount j * K) (some false), coinCount j * K)
  else if j = 6 then (List.replicate (2 * K) none ++ List.replicate (242 * K) (some true), 0) else ([], 0)
def CoinsProf : Prop := ∀ K, 0 < K → ∀ b : ℕ → ℕ → Affine, (noiseAndMasks K b).Prof (fun _ => True) 7 (coinProf K)
end Packed
end MoulinMajority.Adaptive
