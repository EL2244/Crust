import GyreHelped.Approved.Proof
import GyreHelped.Main
/-! # Helped Gyre with approvals that name the signers: the theorems -/
namespace GyreHelped.Approved

theorem reduces' : Reduces := reduces
theorem unforgeable65' : Unforgeable65 := fun p lock sl H E 𝒜 count n Qc QG Qb Rk passes hp hℓ b hL =>
  (reduces p lock sl H E 𝒜 count n).1.trans (cellsUnforgeable65' p lock sl H E (toEngine 𝒜) count n Qc QG Qb Rk passes hp hℓ
    ((reduces p lock sl H E 𝒜 count n).2 Qc QG Qb Rk b) hL)
end GyreHelped.Approved
