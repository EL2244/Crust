import Rime.Mldsa87.Proof.Adaptive.Event
import Rime.Mldsa87.Proof.Adaptive.GuessRel
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (Φ : Face (signer ρ W)) (tr : (z : Ora (signer ρ W)) → Prog Φ.O Φ.Rep z.Ans) (x : Tests)

def FirstAt (g : (z : Φ.Z) → Φ.V z) : Prop :=
  ∀ (F : Keys ρ W × State ρ W → ℝ≥0∞) (F' : Keys ρ W × (Kept ρ W × Model.State ρ W) → ℝ≥0∞),
    (∀ i s u, ¬ Out s → Rel s u → F (i, s) ≤ F' (i, u)) → avg (fixed g (opening.via Φ.text)) F ≤ avg (fixed g (opening' tr x)) F'
def StepAt (g : (z : Φ.Z) → Φ.V z) (y : Φ.O ⊕ Act ρ W) : Prop :=
  ∀ s u (F : Replies Φ y × State ρ W → ℝ≥0∞) (F' : Replies Φ y × (Kept ρ W × Model.State ρ W) → ℝ≥0∞), ¬ Out s → Rel s u →
    (∀ r s' u', ¬ Out s' → Rel s' u' → F (r, s') ≤ F' (r, u')) → (∀ r s', Out s' → F (r, s') = 0) →
    avg (fixed g (host Φ x y s)) F ≤ avg (fixed g (joint tr x y u)) F'
def LastAt (g : (z : Φ.Z) → Φ.V z) (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : Prop :=
  ∀ (f : Output ρ W) s u, ¬ Out s → Rel s u →
    fixed g ((fitted c k least weak W.C f s).via Φ.text) true ≤
      fixed g (final' (Φ := Φ) k least weak f u) true

def Stays : Prop := ∀ (g : (z : Φ.Z) → Φ.V z) (y : Φ.O ⊕ Act ρ W) (s : State ρ W), Out s →
  ∀ r ∈ (fixed g (host Φ x y s)).support, Out r.2
def Lost (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) : Prop := ∀ (g : (z : Φ.Z) → Φ.V z) (f : Output ρ W) (s : State ρ W), Out s →
  fixed g ((fitted c k least weak W.C f s).via Φ.text) true = 0

theorem within_le_of [∀ z, Countable (Φ.V z)] (c : ℕ) (k : Counts) (least : Prop) (weak : Bool) (first : ∀ g, FirstAt Φ tr x g)
    (step : ∀ g y, StepAt Φ tr x g y) (last : ∀ g, LastAt Φ g c k least weak) (stay : Stays Φ x)
    (lost : Lost Φ c k least weak) (A : Player Φ (Output ρ W)) :
    within Φ x c k least weak W.C A ≤ Model.chance x Φ k least weak (guess tr x A) := by
  rw [guess_on]
  exact on_le_until Φ.ν Out (fun _ s u => Rel s u) (first ·) stay lost
    (fun g y s u F F' b r e z => step g y s u F F' b r e z) (fun g f s u b r => last g f s u b r) A
end Rime.Mldsa87.MaskedForm.Model.Adaptive
