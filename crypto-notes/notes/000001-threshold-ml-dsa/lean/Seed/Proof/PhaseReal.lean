import Seed.Proof.PhaseKem
import Seed.Proof.PhaseDigests
/-! # The claims of both real layers, from those of Seed.Statement.Phase -/
noncomputable section
namespace Seed.Phase.Real
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct : Type} {k f : ℕ} [Fintype Bs] [Fintype EK]
  [Fintype Ct] [Fintype F] [Fintype V] [Fintype Col] [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype I]
  [Fintype Tl] [Nonempty Bs] [Fintype Sd] [Nonempty Sd] [Fintype Cn] [Nonempty Cn] (kem : Kem Sd Cn EK DK Ct K)
  (w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f) (Hs : Type) [Fintype Hs] [Nonempty Hs]
theorem claims_of (hC : ∀ u : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f, u.Claim) :
    KClaim kem w ∧ DClaim kem w Hs := ⟨kclaim_of w kem hC, dclaim_of (kclaim_of w kem hC)⟩
end Seed.Phase.Real
