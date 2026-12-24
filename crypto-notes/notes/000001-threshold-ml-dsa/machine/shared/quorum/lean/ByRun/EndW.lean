import ByRun.Priced
import ByRun.End
import ByRun.EndS
import Adaptive.Work
/-! The priced bounds, counted by run. -/
namespace Threshold.Moulin.ByRun
theorem priced_of {code red} (h : Secure code red) : Priced code red := fun m W A q n k r g _ hW hm hγ hq hn a b c d h0 h1 h2 h3 h4 =>
  ar_work (h m W A q n k r g _ hW hm hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn h0 h1 h2 h3 h4).1
    (work (Nat.le_add_left ..) hq (by omega) (few_ciphertexts a b) c d) (tie_nn ..) (part_nn ..).1 (Rat.add_nonneg (part_nn ..).1 (part_nn ..).2)
theorem pricedQ_of {code red} (h : SecureQ code red) : PricedQ code red := fun m G W A q n k r g _ hW hm hγ hq hn a b hA h0 h1 h2 h3 h4 =>
  (h m G W A q n k r g _ hW hm hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn hA h0 h1 h2 h3 h4).1.imp fun _ x z c d => (x z c d).imp fun _ y z' e f =>
    ar_workQ (y z' e f) (workQ (Nat.le_refl _) hq hn a b)
theorem per_all (z : Size) (m e : Nat) : (z.per m).all e = z.all e := by simp only [Size.per, Size.all]
theorem pricedA_of {code red} (h : SecureG code red) : PricedA code red := fun m W A z _ hm hW hq u a b c d => by
  have k := ar_workA (h m W A z _ _ hm hW).1.1 (workA (z := z.per m) u (by rw [per_all]; exact hq) (Nat.le_refl _) hW.2.2.2.1 (few_ciphertexts a b) c d) (tie_nn ..)
    (Skel.div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (part_nn ..).2
  rw [per_all] at k
  exact k
theorem pricedOnA_of {ι : Type} {B : ι → Processor.Binary Entry} {code red} (h : SecureOnG B code red) : PricedOnA B code red :=
  fun m W A z _ hm hW o hq u a b c d => by
  have k := ar_workA (h m W A z _ _ hm hW o).1.1 (workA (z := z.per m) u (by rw [per_all]; exact hq) (Nat.le_refl _) hW.2.2.2.1 (few_ciphertexts a b) c d) (tie_nn ..)
    (Skel.div_nonneg' (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) (Rat.pow_nonneg (by decide))) (part_nn ..).2
  rw [per_all] at k
  exact k
variable {ι : Type} {B : ι → Processor.Binary Entry} {code : Entry → Lang.Proc}
theorem pricedOn_of {red} (h : SecureOn B code red) : PricedOn B code red := fun m W A q n k r g _ hW hm hγ hq hn a b c d o h0 h1 h2 h3 h4 =>
  ar_work (h m W A q n k r g _ hW hm hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn o h0 h1 h2 h3 h4).1
    (work (Nat.le_add_left ..) hq (by omega) (few_ciphertexts a b) c d) (tie_nn ..) (part_nn ..).1 (Rat.add_nonneg (part_nn ..).1 (part_nn ..).2)
theorem pricedOnQ_of {red} (h : SecureOnQ B code red) : PricedOnQ B code red := fun m G W A x q n k r g _ hW hm hγ hq hn a b hA o h0 h1 h2 h3 h4 =>
  (h m G W A x q n k r g _ hW hm hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn hA o h0 h1 h2 h3 h4).1.imp fun _ u z c d => (u z c d).imp fun _ y z' e f =>
    ar_workQ (y z' e f) (workQ (Nat.le_refl _) hq hn a b)
open Processor
/-- **The priced bounds with g / m for g, on program text and binaries.** -/
theorem priced : Priced JCode.entry reduction := priced_of secure
theorem pricedQ : PricedQ JCode.entry reductionQ := pricedQ_of secureQ
theorem pricedA : PricedA JCode.entry Few.reduction := pricedA_of Few.secure
theorem pricedOn : PricedOn (moulin JCode.entry) JCode.entry reductionOn := pricedOn_of secureOn
theorem pricedOnQ : PricedOnQ (moulin JCode.entry) JCode.entry reductionOnQ := pricedOnQ_of secureOnQ
theorem pricedOnA : PricedOnA (moulin JCode.entry) JCode.entry Few.reductionOn := pricedOnA_of Few.secureOn
end Threshold.Moulin.ByRun
