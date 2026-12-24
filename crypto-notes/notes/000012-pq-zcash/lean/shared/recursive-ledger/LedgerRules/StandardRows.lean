import LedgerRules.BranchRecord
import LedgerRules.DesignLaws
namespace LedgerRules.ChainCircuits.DevicePress
/-- the standard rows: Signer.recSig with r = 16, and spread, pass ok and live -/
theorem std_rows_ok (K : PS W4) : ∀ y ∈ [(Signer.recSig, 16), (.spread, 2)], let T : Table W4 :=
    ⟨[{ par := .stdFour, au := y.1, r := y.2, tmax := 16, cc := false, shares := false, memo := [(vsDf K, true)], pin := W4.z }], ps1 K, 8⟩; T.ok = true ∧ T.live = true := by
  simp [Table.ok, Table.live, Branch.ok, tabOk, Table.dev, Table.tab, DefaultFormat.all, vsDf, Vs.s, psB, PS.wide]; decide
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.std_rows_ok
