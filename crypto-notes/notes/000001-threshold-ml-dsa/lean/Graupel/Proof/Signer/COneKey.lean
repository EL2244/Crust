import Common.Laws
import Common.MLDSA
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common
noncomputable section
namespace Graupel.Proof.Signer.One
open Classical Finset

theorem size_le {n m : ℕ} {v : Fin n → ℤ} : size v ≤ m ↔ ∀ i, |v i| ≤ m := by
  simp only [size, Finset.sup_le_iff, mem_univ, true_imp_iff]
  exact forall_congr' fun i => by rw [Int.abs_eq_natAbs, Int.ofNat_le]

end Graupel.Proof.Signer.One
