import Quantum.Statement.Independent
import Quantum.Witness.Examples
/-! # A control for WiseServes -/
noncomputable section
namespace Quantum
open Classical Common
/-- Deutsch's algorithm on an oracle of the tree's own. -/
def sideSum : Tree (Wit.one 2) (Empty ⊕ Fin 2) (Two (fun _ => Unit) fun _ => ZMod 2) (ZMod 2) :=
  .layer {0} (fun x => .ask (.inr x) .ret) (.act 1 Wit.signs fun i => .ret (if i = 1 then 1 else 0))
/-- A control: the factor 2 is needed. One slot tells constant tables, which are independent on one point, from random
ones. All other premises of WiseServes hold, with j = q = d = 1 and N = 0. -/
def NeedsTwo : Prop := let tab (k : ZMod 2) (_ : Fin 2) := k; let host : (x : Empty) → Unit → PMF (Unit × Unit) := (·.elim)
  mass (Wit.first 2) = 1 ∧ sideSum.Caps (fun _ => false) (Law.Plain (Sum.elim (fun _ => true) fun _ => true) · 1) 1 1 0 ∧
  sideSum.Live (fun _ => true) (Wit.first 2) 0 ∧ Wise (unif (ZMod 2)) tab 1 ∧ Still (fun _ => true) host ∧
  lawWith host (aside (fun _ => unif (ZMod 2)) (sideSum.shadow (Wit.first 2))) () (1, ()) = 1 / 2 ∧
  ((unif (ZMod 2)).bind fun k => lawWith host (fixSide (tab k) (sideSum.shadow (Wit.first 2))) ()) (1, ()) = 0
end Quantum
