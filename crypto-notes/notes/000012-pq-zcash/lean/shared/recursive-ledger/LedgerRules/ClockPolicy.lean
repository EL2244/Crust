import LedgerRules.HostPolicy
/-! Default clock policy: a clock can be old too. -/
namespace LedgerRules.ChainCircuits
/-- now is the host's own clock: a tip over 2 hours ahead of it means ask; so does a plan read from disk -/
def unattendedB (disk : Bool) (now tipTime n : Nat) (tried : Option Nat) : Bool :=
  !disk && tipTime ≤ now + 7200 && unattended now tipTime n tried
theorem unattendedB_inv {disk now t n tried} (h : unattendedB disk now t n tried) :
    disk = false ∧ t ≤ now + 7200 ∧ now ≤ t + 1800 ∧ ∃ k ∈ tried, n ≤ k + 40 := by
  cases tried <;> simp_all [unattendedB, unattended, tipFresh]
end LedgerRules.ChainCircuits
