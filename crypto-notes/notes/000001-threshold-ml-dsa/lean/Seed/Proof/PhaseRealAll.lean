import Seed.Proof.PhaseReal
import Seed.Proof.Phase
/-! # The keys phase with a real KEM, drawn seeds and real digests -/
noncomputable section
namespace Seed.Phase.Real
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
  (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) [Fintype Hs] [Nonempty Hs]
theorem kclaim : KClaim kem w := kclaim_of w kem Game.claim
theorem dclaim : DClaim kem w Hs := (claims_of kem w Hs Game.claim).2
end Seed.Phase.Real
