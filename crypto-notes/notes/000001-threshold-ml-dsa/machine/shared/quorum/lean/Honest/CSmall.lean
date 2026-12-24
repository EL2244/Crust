import Honest.Chance
import Honest.CWrapA
/-! Wraps on the blocks. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast

theorem wraps_on (o : Ops) (G : List Place) (x : Nat → Int) (P P' : Place → SP) : Wraps o G x P P' ↔
    WrapsOn G x (tieOf (((P' (G.headD 0)).cs.getD []).getD 23 .nil).word)
      fun y => (omOf [o.ro (.key (derive o (P y.1).sv (.seed (P y.1).th y.1 0)) .wide)]).2.2 y := by
  have e : ∀ n, wides o G P n = (G.map fun i => Par.wide (vw (zeroOm.1, zeroOm.2.1,
      fun y => (omOf [o.ro (.key (derive o (P y.1).sv (.seed (P y.1).th y.1 0)) .wide)]).2.2 y) i) n).sum := fun n => rfl
  unfold Wraps WrapsOn
  simp only [e]
end Threshold.Moulin.Hon
