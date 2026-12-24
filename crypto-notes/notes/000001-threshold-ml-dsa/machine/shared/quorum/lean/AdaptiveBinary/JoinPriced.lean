import AdaptiveBinary.PricedStmt
import Adaptive.Work
/-! From the bound with all terms to that against the work. -/
namespace Threshold.Moulin
theorem pricedOnA_of {ι : Type} {B : ι → Processor.Binary Entry} {code red} (h : SecureOnA B code red) : PricedOnA B code red :=
  fun W A z _ hW o hq u a b c d => ar_workA (h W A z _ _ hW o).1.1 (workA u hq (Nat.le_refl _) hW.2.2.2.1 (few_ciphertexts a b) c d) (tie_nn ..)
    (Skel.div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (part_nn ..).2
end Threshold.Moulin
