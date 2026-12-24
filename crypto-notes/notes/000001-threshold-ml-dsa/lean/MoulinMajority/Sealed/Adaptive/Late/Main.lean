import MoulinMajority.Sealed.Adaptive.Late.Proof.All
/-! # The theorems for the game with falls and late names -/
namespace MoulinMajority.Adaptive.Late
open Common Moulin.Proof.Chain
theorem simulation : Simulated := simulated_holds
/-- The bound for an adversary with given gains, for reductions to this game. -/
theorem wins_of {G : Setup} {M : ℕ} (hs : Sized G M) (A : Attacker G Win) (v : Gains) (hv : v.Bounds Act.isOra A)
    (hM : Common.Sends Act.isOra A M) {e : ℝ} (he : ∀ j ≤ 4096 * (M + 2), max 0 (v.search 1 j (1 / 2 ^ 512)) ≤ e)
    (small : ∀ j ≤ 2 ^ 150, let E := v.freshE 1 j G.maxAttempts eCell; 0 ≤ E ∧ E ≤ 1 / 2 ^ 4996 ∧ v.freshX 1 j G.maxAttempts eCell ≤ √E) (all : Bool) :
    (gameFallsLate (stock all false)).chance A ≤ lossFalls G (advantageLate G all A · + e) + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) :=
  wins_from simulation profilesLate clashesLate hs A v hv hM he small all
theorem unforgeable : Unforgeable := unforgeable_of simulation profilesLate clashesLate
theorem unforgeable_quantum : UnforgeableQuantum := quantum_of' simulation profilesLate clashesLate
theorem secret : Secret := secret_of simulation profilesLate clashesLate
theorem secret_quantum : SecretQuantum := secretQuantum_of simulation profilesLate clashesLate
theorem unforgeable_from_stock : UnforgeableFromStock := fromStock_of simulation profilesLate clashesLate
theorem unforgeable_from_lattices : UnforgeableFromLattices := fromLattices_of simulation profilesLate clashesLate
theorem forger_is_algorithm : ForgerIsAlgorithm := forger_of profilesLate
theorem finder_is_algorithm : FinderIsAlgorithm := finder_of profilesLate
theorem signer_is_algorithm : SignerIsAlgorithm := signer_of profilesLate
theorem oracles_passed : OraclesPassed := fun _ _ _ _ _ => rfl
end MoulinMajority.Adaptive.Late
