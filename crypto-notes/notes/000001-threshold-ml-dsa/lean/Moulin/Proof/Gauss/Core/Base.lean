import Common.Tools.Prog
import Moulin.Model.Numbers
noncomputable section
namespace Shared.Gauss.Core
open Classical Finset Function Common
theorem coin_true {r : ℝ} (h : r ≤ 1) : Numbers.coin r true = .ofReal r :=
  min_eq_left (ENNReal.ofReal_le_one.2 h)
end Shared.Gauss.Core
