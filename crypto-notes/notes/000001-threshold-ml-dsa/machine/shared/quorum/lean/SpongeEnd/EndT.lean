import SpongeEnd.TimeOneOracle
import SpongeKem.TimeTop
import SpongeKem.TimeReads
/-! The end theorems over the permutation, with the clock. -/
namespace Threshold.Moulin.Perm
open Skel Processor

noncomputable def reductionT := reduceT showsOn JCode.entry fits
attribute [local irreducible] Ora.reduceT OneOracle.dual
/-- **Unforgeability over a random permutation**, under adaptive corruption and with the clock; SelfTargetMSIS with one oracle; the priced bounds. -/
theorem secureT : SecureT (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reductionT := fun m W C A z l ν hW hm hC h => by
  obtain ⟨a, b0, b, b1, b2, b3, b4, b5⟩ := ticking_le carried (fun d => (hW d).1) C h
  have s := Ora.secureT_of joins hm spread (q := 4 * z.q) (by have := h.1; omega) (by omega) h.2.1 hC hW _ b0 b b1 b2 b3 b4 b5
  unfold Under
  intro few all
  rw [dual_term]
  exact ⟨Rat.le_trans a (Rat.le_trans (Rat.add_le_add_right.2 s.1) (Rat.add_le_add_left.2 (term_le
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _) _)))), dual_calls s.2.1, s.2.2,
    Ora.reduceT_counted fits C cost m b0 b b1⟩
theorem OneOracle.secureT (c : Bool) : SecureT (moulin JCode.entry) JCode.entry moulinK (Moulin.OneOracle.way c) reductionT := fun m W C A z l ν hW hm hC h =>
  OneOracle.under c (OneOracle.usesT (fun d => (hW d).1) C h) (Perm.secureT m W C A z l ν hW hm hC h)
theorem pricedT : PricedT (moulin JCode.entry) JCode.entry moulinK OneOracle.dual reductionT := pricedT_of secureT
theorem OneOracle.pricedT (c : Bool) : PricedT (moulin JCode.entry) JCode.entry moulinK (Moulin.OneOracle.way c) reductionT := pricedT_of (OneOracle.secureT c)
end Threshold.Moulin.Perm
