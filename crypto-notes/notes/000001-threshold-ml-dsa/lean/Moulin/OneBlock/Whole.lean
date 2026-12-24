import Moulin.OneBlock.Main
import Moulin.Rejection.Main
import Moulin.Verdict.Main
/-! # One block of attempts, with no hypothesis left -/
namespace Moulin.OneBlock
theorem holds : (∀ k ≥ 1, Close k ∧ AcceptBits k) ∧ RealTest :=
  ⟨(claim rejection).1, (claim rejection).2 verdict.2.2.2.1⟩
end Moulin.OneBlock
