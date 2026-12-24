import Common.Laws
import MoulinMajority.Model.Fold
noncomputable section
namespace MoulinMajority.Check
open Classical Finset

namespace Chk.Change
theorem masked_zero (R : Fold) (c : InnerProduct) (ρ : ℕ → Kp) (m : ℕ) : R.masked c ρ m = R.masked c 0 m - ρ m := by
  simp [Fold.masked]
end Chk.Change

end MoulinMajority.Check
