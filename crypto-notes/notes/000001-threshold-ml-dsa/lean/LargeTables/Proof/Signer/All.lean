import LargeTables.Proof.Signer.Whole
import LargeTables.Proof.Signer.Use.Once
import LargeTables.Proof.Signer.Verdict.Pass
import LargeTables.Proof.Signer.Verdict.Constants
import LargeTables.Proof.Signer.Sampled.Games
import LargeTables.Proof.Signer.Sampled.Chains
import LargeTables.Proof.Signer.Honest.Run
import LargeTables.Proof.Signer.Honest.May
import LargeTables.Proof.Signer.Lattices

/-! # All claims over the ideal steps -/
namespace LargeTables.Signer

theorem maySign' : MaySign := maySign verdict MoulinTables.shifts
theorem toLattices : ToLattices := toLattices_of inNumbers'
theorem all : Constants ∧ Verdict ∧ FarEnd ∧ OneUse ∧ Unforgeable ∧ InNumbers ∧ ForgerCalls ∧ Noise ∧ ChainsExist ∧ Shown ∧ SignsWhen ∧ MaySign ∧ PassRate :=
  ⟨constants, verdict, farEnd, oneUse, unforgeable', inNumbers', forgerCalls, noise, chainsExist, shown, signsWhen, maySign', passRate'⟩

end LargeTables.Signer
