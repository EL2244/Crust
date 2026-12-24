import DebtFrame.Instances
/-! An approval exists: seat 0 approves the group of the example, and then signs the word of its debt. -/
namespace DebtFrame
open Call Tm
def approval : Log good :=
  ⟨member 0, α, ι, m, atom 3, [A], 0, 1, is _, is _, fun | 0, _, _ => ⟨A, rfl, opens⟩⟩
theorem approval_signs : approval.Signs f := ⟨hash (cov (atom 4) m), atom 4, is (tx _ ι), is (cov _ m)⟩
end DebtFrame
