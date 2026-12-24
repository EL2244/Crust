import Aggregate.Kernel.Proof.Fast.AnyBool
import Aggregate.Kernel.Proof.Follows.BoolHalf

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R}

theorem sim_BoolHalf_Any_blockSide {f pj r} :
    Sim (BoolHalf.Any.blockSide O f pj r)
      (Fast.BoolHalf.Any.blockSide O f pj r) := by
  unfold BoolHalf.Any.blockSide Fast.BoolHalf.Any.blockSide
  simp only [eq_eq1, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply sim_eqEval | with_reducible apply sim_mul

theorem sim_BoolHalf_Any_blocks {rw pj} :
    Sim (BoolHalf.Any.blocks O rw pj)
      (Fast.BoolHalf.Any.blocks O rw pj) := by
  unfold BoolHalf.Any.blocks Fast.BoolHalf.Any.blocks
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply sim_each | with_reducible apply sim_BoolHalf_Any_blockSide

theorem sim_BoolHalf_Any_shifts {r tk pj et} :
    Sim (BoolHalf.Any.shifts O r tk pj et)
      (Fast.BoolHalf.Any.shifts O r tk pj et) := by
  unfold BoolHalf.Any.shifts Fast.BoolHalf.Any.shifts
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_BoolHalf_shiftedPairs | with_reducible apply sim_dot

theorem sim_BoolHalf_Any_closed {C rw tk ps pj eh} :
    Sim (BoolHalf.Any.closed O C rw tk ps pj eh)
      (Fast.BoolHalf.Any.closed O C rw tk ps pj eh) := by
  unfold BoolHalf.Any.closed Fast.BoolHalf.Any.closed
  simp only [eq_eq1, eq_add, eq_BoolHalf_scaled, eq_BoolHalf_wo, eq_sum, eq_lincombK, eq_scale]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_eqWires | with_reducible apply sim_correlate
     | with_reducible apply sim_BoolHalf_pulled | with_reducible apply sim_BoolHalf_bySide
     | with_reducible apply sim_BoolHalf_Any_shifts | with_reducible apply sim_BoolHalf_prodLoop
     | with_reducible apply sim_dot | with_reducible apply sim_mul | with_reducible apply sim_prod
     | with_reducible apply sim_each | with_reducible apply sim_fix

theorem sim_BoolHalf_Any_generic {C rw zc} :
    Sim (BoolHalf.Any.generic O C rw zc)
      (Fast.BoolHalf.Any.generic O C rw zc) := by
  unfold BoolHalf.Any.generic Fast.BoolHalf.Any.generic
  simp only [eq_add, eq_scale, eq_BoolHalf_g, eq_eq1, eq_BoolHalf_scaled, eq_BoolHalf_zk]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_eqWires | with_reducible apply sim_mul | with_reducible apply sim_dot
     | with_reducible apply sim_BoolHalf_prodLoop | with_reducible apply sim_BoolHalf_tsum
     | with_reducible apply sim_correlate | with_reducible apply sim_prod

theorem sim_BoolHalf_Any_wideSide {eu onGen onUnit tk a gen r7} :
    Sim (BoolHalf.Any.wideSide O eu onGen onUnit tk a gen r7)
      (Fast.BoolHalf.Any.wideSide O eu onGen onUnit tk a gen r7) := by
  unfold BoolHalf.Any.wideSide Fast.BoolHalf.Any.wideSide
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_dot
     | with_reducible apply sim_mul | with_reducible apply sim_lerp

theorem sim_BoolHalf_Any_wRowWide {C rw tk zc} :
    Sim (BoolHalf.Any.wRowWide O C rw tk zc)
      (Fast.BoolHalf.Any.wRowWide O C rw tk zc) := by
  unfold BoolHalf.Any.wRowWide Fast.BoolHalf.Any.wRowWide
  simp only [eq_add, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_BoolHalf_Any_generic | with_reducible apply sim_eqWires
     | with_reducible apply sim_BoolHalf_pulled | with_reducible apply sim_BoolHalf_bySide
     | with_reducible apply sim_mul | with_reducible apply sim_prod | with_reducible apply sim_each
     | with_reducible apply sim_BoolHalf_Any_wideSide

theorem sim_BoolHalf_Any_zerocheck {C n l0 l1 l2 l3 tau value} :
    SimT (BoolHalf.Any.zerocheck O C n l0 l1 l2 l3 tau value)
      (Fast.BoolHalf.Any.zerocheck O C n l0 l1 l2 l3 tau value) := by
  unfold BoolHalf.Any.zerocheck Fast.BoolHalf.Any.zerocheck
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Transcript_readList
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_BoolHalf_whatAt
     | with_reducible apply sim_BoolHalf_skipEval | with_reducible apply sim_dot
     | with_reducible apply sim_BoolHalf_rounds | with_reducible apply sim_BoolHalf_gruen
     | with_reducible apply sim_BoolHalf_interp | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_each
     | with_reducible apply sim_eqEval | with_reducible apply sim_mul | with_reducible apply sim_assertEq
     | with_reducible apply sim_BoolHalf_cubic | with_reducible apply sim_BoolHalf_zkAt
     | with_reducible apply sim_assertMul

theorem sim_BoolHalf_Any_linkWeight {eval eval' l lw ps pj}
    (heval : ∀ a b, Sim (eval a b) (eval' a b)) :
    Sim (BoolHalf.Any.linkWeight O eval l lw ps pj)
      (Fast.BoolHalf.Any.linkWeight O eval' l lw ps pj) := by
  unfold BoolHalf.Any.linkWeight Fast.BoolHalf.Any.linkWeight
  simp only [eq_add, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply heval

theorem sim_BoolHalf_Any_closingStart {C eval eval' l0 l1 l2 l3 p1w lw count rw zo pt claim v}
    (heval : ∀ a b c, Sim (eval a b c) (eval' a b c)) :
    Sim (BoolHalf.Any.closingStart O C eval l0 l1 l2 l3 p1w lw count rw zo pt claim v)
      (Fast.BoolHalf.Any.closingStart O C eval' l0 l1 l2 l3 p1w lw count rw zo pt claim v) := by
  unfold BoolHalf.Any.closingStart Fast.BoolHalf.Any.closingStart
  simp only [eq_add, eq_one, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_BoolHalf_Any_linkWeight | with_reducible apply sim_BoolHalf_bindWeight
     | with_reducible apply sim_flush | with_reducible apply sim_BoolHalf_signerSelector
     | with_reducible apply sim_BoolHalf_Any_blocks | with_reducible apply sim_BoolHalf_slotTables
     | with_reducible apply sim_BoolHalf_Any_closed | with_reducible apply sim_BoolHalf_prodLoop
     | with_reducible apply sim_mul | with_reducible apply heval

theorem sim_BoolHalf_Any_lastTest {C rw S zc claim v tb kb ts ks} :
    Sim (BoolHalf.Any.lastTest O C rw S zc claim v tb kb ts ks)
      (Fast.BoolHalf.Any.lastTest O C rw S zc claim v tb kb ts ks) := by
  unfold BoolHalf.Any.lastTest Fast.BoolHalf.Any.lastTest
  simp only [eq_add, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_BoolHalf_Any_wRowWide | with_reducible apply sim_dot
     | with_reducible apply sim_mul | with_reducible apply sim_prod | with_reducible apply sim_assertMul

theorem sim_BoolHalf_Any_values {pt lam tb kb ts ks} :
    Sim (BoolHalf.Any.values O pt lam tb kb ts ks)
      (Fast.BoolHalf.Any.values O pt lam tb kb ts ks) := by
  unfold BoolHalf.Any.values Fast.BoolHalf.Any.values
  simp only [eq_add, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_BoolHalf_prodLoop | with_reducible apply sim_mul
     | with_reducible apply sim_each | with_reducible apply sim_lerp

theorem sim_BoolHalf_Any_closing {C eval eval' l0 l1 l2 l3 p1w count Z}
    (heval : ∀ a b c, Sim (eval a b c) (eval' a b c)) :
    SimT (BoolHalf.Any.closing O C eval l0 l1 l2 l3 p1w count Z)
      (Fast.BoolHalf.Any.closing O C eval' l0 l1 l2 l3 p1w count Z) := by
  unfold BoolHalf.Any.closing Fast.BoolHalf.Any.closing
  simp only [eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_BoolHalf_lagFixed | with_reducible apply sim_Transcript_chals
     | with_reducible apply sim_BoolHalf_rowsNew | with_reducible apply sim_dot
     | with_reducible apply sim_BoolHalf_plain | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_BoolHalf_Any_closingStart | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_BoolHalf_Any_lastTest | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_BoolHalf_Any_values | with_reducible apply heval

theorem sim_BoolHalf_Any_finish {lb C n eval eval' l0 l1 l2 l3 tau p1w value count}
    (heval : ∀ a b c, Sim (eval a b c) (eval' a b c)) :
    SimT (BoolHalf.Any.finish O lb C n eval l0 l1 l2 l3 tau p1w value count)
      (Fast.BoolHalf.Any.finish O lb C n eval' l0 l1 l2 l3 tau p1w value count) := by
  unfold BoolHalf.Any.finish Fast.BoolHalf.Any.finish
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_eachT | with_reducible apply sim_BoolHalf_absorbLink
     | with_reducible apply sim_BoolHalf_Any_zerocheck | with_reducible apply sim_BoolHalf_Any_closing
     | with_reducible apply heval

theorem sim_BoolHalf_Any_boolean {lb C n lr0 S links count eval eval'}
    (heval : ∀ a b c, Sim (eval a b c) (eval' a b c)) :
    SimT (BoolHalf.Any.boolean O lb C n lr0 S links count eval)
      (Fast.BoolHalf.Any.boolean O lb C n lr0 S links count eval') := by
  unfold BoolHalf.Any.boolean Fast.BoolHalf.Any.boolean
  simp only [eq_one]
  match links with
  | [_, _, _, _] => exact .bind (.lift sim_need) fun _ => .bind (sim_BoolHalf_Any_finish heval) fun _ => .pure _
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => exact .bind (.lift sim_need) fun _ => .pure _

end Aggregate.Iop.Fidelity.Kernel
