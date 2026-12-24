import MoulinMajority.Counted.Proof.Programs.SafeMany
import MoulinMajority.Counted.Proof.Programs.SafeTop
import MoulinMajority.Counted.Proof.Programs.SafeVault
noncomputable section
namespace MoulinMajority.Counted.Programs
open MoulinMajority
variable {G : Setup} (k : Kit G)

theorem vault_cert (ideal : Bool) : VaultCert k ideal (2 ^ 20) vaultPrices := Safe.vault_cert k ideal
theorem safe_cert : SafeCert k (2 ^ 20) 16 safePrices := Safe.safe_cert k
theorem many_cert : ManyCert k (2 ^ 16) ⟨2 ^ 16, 4, 0, 0, 0, 0⟩ ⟨2 ^ 20, 4, 1, 0, 0, 0⟩ := Safe.many_cert k
end MoulinMajority.Counted.Programs
