import Common.Threshold.Proof.Rounds.ObedienceVault
/-! # Corrupt parties that follow the code change nothing: the theorems -/
namespace Common.Threshold.Rounds.Witness
theorem obeying_changes_nothing : ObeyingChangesNothing := Rounds.obeying_changes_nothing
theorem obeying_is_not_named : ObeyingIsNotNamed := Rounds.obeying_is_not_named
theorem served_beside_corrupt : ServedBesideCorrupt := Rounds.served_beside_corrupt
theorem narrow_vault_loses : VaultLoses := Vault.loses
theorem wide_vault_is_served : WideVaultIsServed := Vault.wide_served
end Common.Threshold.Rounds.Witness
