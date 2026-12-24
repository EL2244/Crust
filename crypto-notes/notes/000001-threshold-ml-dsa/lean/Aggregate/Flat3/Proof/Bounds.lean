import Aggregate.Flat.Proof.Digest.Meaning
import Aggregate.Flat.Proof.Slot
import Aggregate.Flat3.Proof.Frame
import Aggregate.Flat3.Proof.Front

/-! # Flat Moraine with a digest at category 3: the theorems -/

set_option exponentiation.threshold 600

noncomputable section
namespace Aggregate.Flat3
open Classical Aggregate.Iop Aggregate.Iop.Compile Aggregate.Flat

theorem Proof.extracts : Extracts := fun T => by
  have h := bounds frontShaped frontSound Flat.Proof.meaning DigestRing.digestMeaning T
  refine ⟨fun n P hP => (h.1 n P hP).trans (le_of_eq (by simp [error, numsOf, show Frame.hw = 6 from rfl]; ring)), ?_⟩
  intro i g a e ha he
  obtain rfl : i = inferInstanceAs (Fintype (Option (Fin 8 → Word) × Cell (Outer.Named Srt (Fin 8 → Word)))) := Subsingleton.elim _ _
  intro W _ K P ψ q d n hP hψ
  refine (@h.2 g a e ha he W _ K P ψ q d n hP hψ).trans (le_of_eq ?_)
  simp [quantumError, numsOf, div_eq_mul_inv]

theorem Proof.classical : Bounds := fun _ => ⟨digestBounds (fun _ _ h => h) fun T => (extracts T).1,
  digestOnDemand (read := id) (fun _ _ h => h) fun T => (extracts T).1⟩
theorem Proof.quantum : QuantumBounds := fun _ i g a e ha he =>
  digestQuantumBounds (fun _ _ h => h) fun T => @(extracts T).2 i g a e ha he

end Aggregate.Flat3
