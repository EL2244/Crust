-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchLaw`.
import MoulinHelped.Adaptive.Static.Proof.Programs.BatchDefs
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)

def SqB (K : ℕ) (y : Vals) (v : Dealt) : Prop := ∀ n < 62716 * K, v false n * v false n = (y n).1
def LawBatch : Prop := ∀ (r : Row) (y : Vals) (K : ℕ) (live : ℕ → ℕ) (ys : List (List Fp)) (Fr : Bool → ℕ → Prop)
  (base : Dealt), 4 ≤ K → K ≤ 32 → 4 ∣ K → (∀ i < K, live i < 2 * K) → (∀ i < K, ∀ j < K, live i = live j → i = j) →
  (∀ n < 62716 * K, Fr false n) → (∀ i < K, ∀ g < 2816, Fr true (2816 * live i + g)) → (∀ k < 2816, Fr true (5632 * K + k)) →
  (∀ k < 2 * K, goodOf ys k = 0 ∨ goodOf ys k = 1) → (∀ n < 62716 * K, (y n).1 ≠ 0) →
  (∃ x, SqB K y (mergeWith Fr base x) ∧ CondB K live ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x)) →
  (given (unif Fresh) fun x => SqB K y (mergeWith Fr base x) ∧
      CondB K live ys (progSignAt y (mergeWith Fr base x)) (mergeWith Fr base x)).map
    (fun x => batchFirst r (toldOf K ys) (mOf K (mergeWith Fr base x)) (zOf K ys (progSignAt y (mergeWith Fr base x)))) =
  (do let m ← nth <$> unif (Fin 2816 → Fp); let z ← each 8 fun _ => unif (Block × (Fin 4 → Coin × Fp))
      pure (batchFirst r (toldOf K ys) m z))

end MoulinHelped.Adaptive
