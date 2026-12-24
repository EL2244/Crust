import Refine.Gyre.Main
import Refine.Gyre.Proof.Raw
/-! # The bound on the code, against an adversary that reads the bytes of the hash -/
namespace Refine.Gyre.Raw.Main
theorem reads : Reads := Raw.reads
theorem real : Real := Raw.real
theorem counts : Counts := Raw.counts
theorem standard : ToStandard := fun w p κ K X enc₀ 𝒜 wide NG N Q a F G n pre R s x h =>
  (reads ..).trans_le (Refine.Gyre.Main.manyStandard w p κ K X enc₀ (plain 𝒜) wide NG N Q a F G n pre R s x h).1
end Refine.Gyre.Raw.Main
