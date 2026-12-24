import Aggregate.Kernel.Proof.Fast.Outer
import Aggregate.Kernel.Proof.Fast.Paths
import Aggregate.Kernel.Proof.Follows.Recorder
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_bitForms {O : Ops R} :
    (@Fast.bitForms R O) = (@bitForms R O) := by
  first | rfl | (funext; unfold Fast.bitForms bitForms; try dsimp only)

theorem eq_stackPoint {O : Ops R} :
    (@Fast.stackPoint R O) = (@stackPoint R O) := by
  delta Fast.stackPoint stackPoint
  try simp only [eq_bitForms]
  all_goals rfl

theorem sim_demand {x1 : Bool} :
    Sim (@demand R x1) (@Fast.demand R x1) := by
  cases x1
  · exact ⟨fun _ e => (nomatch e), fun _ _ _ _ e => nomatch e⟩
  · exact Sim.prim (fun _ => id) fun pl gr li pe ra an nP nG nL w u n o _ _ _ _ _ _ => ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, o.plain, o.grp, o.lin, o.unit, o.ands, o.and⟩⟩

theorem sim_innerRows {O : Ops R} {x4 : Type} {x5 : Dims} {x6 : Nat → List (Lc R) → List (Lc R) → List (Lc R) → M R (Left R x4)} {x6' : Nat → List (Lc R) → List (Lc R) → List (Lc R) → M R (Left R x4)} {x7 : Nat} (hx6 : ∀ y0 y1 y2 y3, Sim (x6 y0 y1 y2 y3) (x6' y0 y1 y2 y3)) :
    Sim (@innerRows R _ _ O x4 x5 x6 x7) (@Fast.innerRows R _ _ _ O x4 x5 x6' x7) := by
  unfold innerRows Fast.innerRows
  try simp only [len_eq, eq_salt]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintK
     | with_reducible apply sim_hashIn | with_reducible apply sim_climb | with_reducible apply hx6
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_foldKey {O : Ops R} :
    (@Fast.foldKey R O) = (@foldKey R O) := by
  delta Fast.foldKey foldKey
  try simp only [eq_stmt, eq_var]
  all_goals rfl

theorem eq_foldClaims {O : Ops R} :
    (@Fast.foldClaims R O) = (@foldClaims R O) := by
  delta Fast.foldClaims foldClaims
  try simp only [eq_stackPoint]
  all_goals rfl

theorem sim_outerRows {O : Ops R} {x4 : Type} {x5 : Type} {x6 : Dims} {x7 : Stack} {x8 : Nat → List (Lc R) → List (Lc R) → List (Lc R) → M R (Left R x5)} {x8' : Nat → List (Lc R) → List (Lc R) → List (Lc R) → M R (Left R x5)} {x9 : Lc R → List (Lc R) → List (Claim R) → M R x4} {x9' : Lc R → List (Lc R) → List (Claim R) → M R x4} (hx8 : ∀ y0 y1 y2 y3, Sim (x8 y0 y1 y2 y3) (x8' y0 y1 y2 y3)) (hx9 : ∀ y0 y1 y2, Sim (x9 y0 y1 y2) (x9' y0 y1 y2)) :
    Sim (@outerRows R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.outerRows R _ _ _ O x4 x5 x6 x7 x8' x9') := by
  unfold outerRows Fast.outerRows
  try simp only [len_eq, eq_stmt, eq_var, eq_foldKey, eq_foldClaims]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_eqK | with_reducible apply sim_each
     | with_reducible apply sim_demand | with_reducible apply sim_innerRows | with_reducible apply hx8
     | with_reducible apply hx9 | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
