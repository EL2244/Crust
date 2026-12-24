import MoulinBinary.PricedStmt
import Moulin.Work
/-! From the bounds with all terms to those against the work. -/
namespace Threshold.Moulin
variable {ι : Type} {B : ι → Processor.Binary Entry} {code : Entry → Lang.Proc}
theorem pricedOn_of {red} (h : SecureOn B code red) : PricedOn B code red := fun W A q n k r g _ hW hγ hq hn a b c d o h0 h1 h2 h3 h4 =>
  ar_work (h W A q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn o h0 h1 h2 h3 h4).1
    (work (Nat.le_add_left ..) hq (by omega) (few_ciphertexts a b) c d) (tie_nn ..) (part_nn ..).1 (Rat.add_nonneg (part_nn ..).1 (part_nn ..).2)
theorem pricedOnQ_of {red} (h : SecureOnQ B code red) : PricedOnQ B code red := fun G W A x q n k r g _ hW hγ hq hn a b hA o h0 h1 h2 h3 h4 =>
  (h G W A x q n k r g _ hW hγ (Nat.le_trans (Nat.le_add_right ..) hq) hn hA o h0 h1 h2 h3 h4).1.imp fun _ u z c d => (u z c d).imp fun _ y z' e f =>
    ar_workQ (y z' e f) (workQ (Nat.le_refl _) hq hn a b)
end Threshold.Moulin
