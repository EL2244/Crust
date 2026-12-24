import MoulinHelped.Proof.Packed.SizeForms
import MoulinHelped.Witness.Runs.KeyAll
import MoulinHelped.Witness.Runs.KeyVal
import MoulinHelped.Witness.Runs.OwnAt
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common

theorem tz_zero (A : Mat) (hA : ∀ c j k, A c j k = 0) (o : OutputShares) :
    publicVectorShares A o = ofP (Moulin.Engine.nth fun c : Fin (6 * 256) => (o .key (1280 + c)).1 + q * (o .quotient c).1) := by
  simp [publicVectorShares, hA, both, ringMul]

theorem keep_field (T : Table (trio 1)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 1)) (N : ℕ) (hN : 2 ≤ N) (κ : PrepResult (trio 1))
    (wd : Party (trio 1) → Vals) (i : Party (trio 1)) (x : Output) (hx1 : x ≠ .pad) (hx2 : x ≠ .wideMask) :
    keepK T δ r N (fun _ => κ) wd i x = κ.out i (own' mk0 T δ i) x := by
  have hN1 : N - 1 + 1 = N := by omega
  simp only [keepK, entryAt, hN1, own_ge_two mk0 T δ r rfl hN i, passedAfter]
  simp [hx1, hx2]

end MoulinHelped.Witness
