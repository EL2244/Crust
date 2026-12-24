import MoulinMajority.LateNames.Proof.Algorithm
import MoulinMajority.LateNames.Proof.Consistent
import MoulinMajority.LateNames.Proof.Checks
/-! # The theorems for the game with late names -/
namespace MoulinMajority
open Common Moulin.Proof.Chain
theorem LateNames.simulated : SimulatedLate := simulatedLate LateNames.checkSound LateNames.redrawsLate LateNames.simulationLate
/-- The bound for an adversary with given gains, for reductions to this game. -/
theorem KeyOnly.wins_ofLate {G : Setup} (ok : G.Ok) {M : ℕ} (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 64)
    (hM₀ : M ≤ 2 ^ 125) (A : Adversary G Win) (v : Gains) (hv : v.Bounds Move.isOra A) (hM : Common.Sends Move.isOra A M) {e : ℝ}
    (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) :
    KeyOnly.WinsLate G A e (v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)) :=
  KeyOnly.wins_of_sim LateNames.simulated ok hR hB hN hM₀ A v hv hM he small
namespace LateNames
theorem unforgeable : Unforgeable := fun G A n M ⟨ok, s, c, a, m⟩ =>
  KeyOnly.bound_eqLate G A _ ▸ (KeyOnly.classical_of_sim simulated A n M ok s c a m false).2
theorem unforgeable_quantum : UnforgeableQuantum := fun G A n d h M ok s c a m =>
  (KeyOnly.quantum_of_sim simulated A n d h M ok s c a m false).2.trans_eq (congrArg (· + _) (KeyOnly.bound_eqLate G A.shadow _))
theorem secret : Secret := ⟨fun _ A n M ⟨ok, s, c, a, m⟩ => KeyOnly.classical_of_sim simulated A n M ok s c a m,
  fun _ A n d h M ok s c a m => KeyOnly.quantum_of_sim simulated A n d h M ok s c a m⟩
theorem forger_is_algorithm : ForgerIsAlgorithm := KeyOnly.algorithmLate
theorem key_consistent : KeyConsistent := keyConsistent
theorem same_when_early : SameWhenEarly := sameWhenEarly
theorem deal_is_exact : DealIsExact := fun _ _ _ _ => late_sane
theorem names_count : NamesCount := namesCount
end LateNames
end MoulinMajority
