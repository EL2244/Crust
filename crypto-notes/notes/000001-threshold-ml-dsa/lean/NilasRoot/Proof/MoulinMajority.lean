import NilasRoot.Statement.MoulinMajority
import NilasRoot.Proof.Families
/-! # The join under majority Moulin -/
namespace NilasRoot
theorem underMoulinMajority : UnderMoulinMajority := fun G level B =>
  (inScheme_holds _ _ _ majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level B).1
end NilasRoot
