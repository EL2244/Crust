import Aggregate.Kernel.Proof.Fast.BoolHalf
import Aggregate.Kernel.Proof.Fast.Paths
import Aggregate.Kernel.Proof.Follows.Gadgets
import Aggregate.Kernel.Proof.Follows.Transcript
open Aggregate.Iop.Fidelity.BoolHalf Aggregate.Iop.Fidelity.Fast.BoolHalf

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_BoolHalf_f8 {O : Ops R} :
    (@Fast.BoolHalf.f8 R _ _ O) = (@BoolHalf.f8 R _ _ O) := by
  first | rfl | (funext; unfold Fast.BoolHalf.f8 BoolHalf.f8; try dsimp only)

theorem eq_BoolHalf_whatC {O : Ops R} :
    (@Fast.BoolHalf.whatC R _ _ O) = (@BoolHalf.whatC R _ _ O) := by
  funext C k z
  induction k with
  | zero => simp only [Fast.BoolHalf.whatC, BoolHalf.whatC, eq_BoolHalf_f8]
  | succ k ih => simp only [Fast.BoolHalf.whatC, BoolHalf.whatC, ih]

theorem eq_BoolHalf_tw {O : Ops R} :
    (@Fast.BoolHalf.tw R _ O) = (@BoolHalf.tw R _ O) := by
  first | rfl | (funext; unfold Fast.BoolHalf.tw BoolHalf.tw; try dsimp only)

theorem eq_BoolHalf_zk {O : Ops R} :
    (@Fast.BoolHalf.zk R _ _ O) = (@BoolHalf.zk R _ _ O) := by
  delta Fast.BoolHalf.zk BoolHalf.zk
  try simp only [eq_BoolHalf_f8, eq_BoolHalf_tw]
  all_goals rfl

theorem eq_BoolHalf_g {O : Ops R} :
    (@Fast.BoolHalf.g R _ O) = (@BoolHalf.g R _ O) := by
  first | rfl | (funext; unfold Fast.BoolHalf.g BoolHalf.g; try dsimp only)

theorem eq_BoolHalf_wb0 {O : Ops R} :
    (@Fast.BoolHalf.wb0 R _ _ O) = (@BoolHalf.wb0 R _ _ O) := by
  delta Fast.BoolHalf.wb0 BoolHalf.wb0
  try simp only [eq_BoolHalf_zk, eq_BoolHalf_g]
  all_goals rfl

theorem eq_BoolHalf_wo {O : Ops R} :
    (@Fast.BoolHalf.wo R _ _ O) = (@BoolHalf.wo R _ _ O) := by
  delta Fast.BoolHalf.wo BoolHalf.wo
  try simp only [eq_BoolHalf_zk, eq_BoolHalf_g]
  all_goals rfl

theorem sim_BoolHalf_whatFrom {O : Ops R} {x4 : Cn R} {x5 : Lc R} {x6 : List Nat} :
    Sim (@BoolHalf.whatFrom R _ _ O x4 x5 x6) (@Fast.BoolHalf.whatFrom R _ _ _ O x4 x5 x6) := by
  fun_induction BoolHalf.whatFrom O x4 x5 x6
  all_goals
    unfold Fast.BoolHalf.whatFrom
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte, eq_add, eq_scale]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_sq
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_BoolHalf_whatAt {O : Ops R} {x4 : Cn R} {x5 : Lc R} :
    Sim (@BoolHalf.whatAt R _ _ O x4 x5) (@Fast.BoolHalf.whatAt R _ _ _ O x4 x5) := by
  unfold BoolHalf.whatAt Fast.BoolHalf.whatAt
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_BoolHalf_whatFrom
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_BoolHalf_side {O : Ops R} :
    (@Fast.BoolHalf.side R _ _ O) = (@BoolHalf.side R _ _ O) := by
  delta Fast.BoolHalf.side BoolHalf.side
  try simp only [eq_add, eq_BoolHalf_whatC]
  all_goals rfl

theorem sim_BoolHalf_skipEval {O : Ops R} {x4 : Cn R} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    Sim (@BoolHalf.skipEval R _ _ O x4 x5 x6) (@Fast.BoolHalf.skipEval R _ _ _ O x4 x5 x6) := by
  unfold BoolHalf.skipEval Fast.BoolHalf.skipEval
  try simp only [len_eq, eq_add, eq_one, eq_BoolHalf_side]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_mul | with_reducible apply sim_dot
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_lagrangeFrom {O : Ops R} {x4 : Cn R} {x5 : List (Lc R)} :
    Sim (@BoolHalf.lagrangeFrom R _ _ O x4 x5) (@Fast.BoolHalf.lagrangeFrom R _ _ _ O x4 x5) := by
  unfold BoolHalf.lagrangeFrom Fast.BoolHalf.lagrangeFrom
  try simp only [len_eq, eq_add, eq_BoolHalf_side]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_mul | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_lagFixed {O : Ops R} {x4 : Cn R} {x5 : List (Lc R)} :
    Sim (@BoolHalf.lagFixed R _ _ O x4 x5) (@Fast.BoolHalf.lagFixed R _ _ _ O x4 x5) := by
  unfold BoolHalf.lagFixed Fast.BoolHalf.lagFixed
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_fix | with_reducible apply sim_BoolHalf_lagrangeFrom
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_zkAt {O : Ops R} {x4 : Cn R} {x5 : List (Lc R)} :
    Sim (@BoolHalf.zkAt R _ _ O x4 x5) (@Fast.BoolHalf.zkAt R _ _ _ O x4 x5) := by
  unfold BoolHalf.zkAt Fast.BoolHalf.zkAt
  try simp only [len_eq, eq_add, eq_scale, eq_BoolHalf_zk]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_lerp | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_selector {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@BoolHalf.selector R _ _ O x4 x5) (@Fast.BoolHalf.selector R _ _ _ O x4 x5) := by
  unfold BoolHalf.selector Fast.BoolHalf.selector
  try simp only [len_eq, eq_add, eq_one, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mul | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_signerSelector {O : Ops R} {x4 : List (Lc R)} {x5 : Lc R} :
    Sim (@BoolHalf.signerSelector R _ _ O x4 x5) (@Fast.BoolHalf.signerSelector R _ _ _ O x4 x5) := by
  unfold BoolHalf.signerSelector Fast.BoolHalf.signerSelector
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply sim_hintK | with_reducible apply sim_assertMul
     | with_reducible apply sim_each | with_reducible apply sim_need
     | with_reducible apply sim_combK | with_reducible apply sim_inv
     | with_reducible apply sim_allBits | with_reducible apply sim_BoolHalf_selector
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_msgAt {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@BoolHalf.msgAt R _ _ O x4 x5) (@Fast.BoolHalf.msgAt R _ _ _ O x4 x5) := by
  unfold BoolHalf.msgAt Fast.BoolHalf.msgAt
  try simp only [len_eq, eq_add, eq_one, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_dot | with_reducible apply sim_bits | with_reducible apply sim_prod
     | with_reducible apply sim_eqWires | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_prodLoop {O : Ops R} {x4 : List (Lc R)} :
    Sim (@BoolHalf.prodLoop R _ _ O x4) (@Fast.BoolHalf.prodLoop R _ _ _ O x4) := by
  unfold BoolHalf.prodLoop Fast.BoolHalf.prodLoop
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mul | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_rowsNew {O : Ops R} {x4 : Cn R} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} :
    Sim (@BoolHalf.rowsNew R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.BoolHalf.rowsNew R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold BoolHalf.rowsNew Fast.BoolHalf.rowsNew
  try simp only [len_eq, eq_add, eq_scale]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_mul | with_reducible apply sim_eqWires
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_shiftedPairs {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@BoolHalf.shiftedPairs R _ _ O x4 x5) (@Fast.BoolHalf.shiftedPairs R _ _ _ O x4 x5) := by
  unfold BoolHalf.shiftedPairs Fast.BoolHalf.shiftedPairs
  try simp only [len_eq, eq_add, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_eachFold | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_slotTables {O : Ops R} {x4 : Rows R} :
    Sim (@BoolHalf.slotTables R _ _ O x4) (@Fast.BoolHalf.slotTables R _ _ _ O x4) := by
  unfold BoolHalf.slotTables Fast.BoolHalf.slotTables
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_eqWires | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_pulled {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@BoolHalf.pulled R _ _ O x4 x5) (@Fast.BoolHalf.pulled R _ _ _ O x4 x5) := by
  unfold BoolHalf.pulled Fast.BoolHalf.pulled
  try simp only [len_eq, eq_add, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_dot | with_reducible apply sim_fix
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_BoolHalf_scaled {O : Ops R} :
    (@Fast.BoolHalf.scaled R _ _ O) = (@BoolHalf.scaled R _ _ O) := by
  delta Fast.BoolHalf.scaled BoolHalf.scaled
  try simp only [eq_add, eq_scale]
  all_goals rfl

theorem sim_BoolHalf_bySide {O : Ops R} {x4 : Cn R} {x5 : Rows R} {x6 : List (Lc R)} :
    Sim (@BoolHalf.bySide R _ _ O x4 x5 x6) (@Fast.BoolHalf.bySide R _ _ _ O x4 x5 x6) := by
  unfold BoolHalf.bySide Fast.BoolHalf.bySide
  try simp only [len_eq, eq_BoolHalf_wb0, eq_BoolHalf_scaled]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_dot
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_shifts {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@BoolHalf.shifts R _ _ O x4 x5 x6 x7) (@Fast.BoolHalf.shifts R _ _ _ O x4 x5 x6 x7) := by
  unfold BoolHalf.shifts Fast.BoolHalf.shifts
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_dot
     | with_reducible apply sim_BoolHalf_shiftedPairs | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_closed {O : Ops R} {x4 : Cn R} {x5 : Rows R} {x6 : List (Lc R) × List (Lc R)} {x7 : List (Lc R)} {x8 : List (Lc R)} :
    Sim (@BoolHalf.closed R _ _ O x4 x5 x6 x7 x8) (@Fast.BoolHalf.closed R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold BoolHalf.closed Fast.BoolHalf.closed
  try simp only [len_eq, eq_add, eq_scale, eq_eq1, eq_sum, eq_lincombK, eq_BoolHalf_wo, eq_BoolHalf_scaled]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_mul | with_reducible apply sim_dot | with_reducible apply sim_fix
     | with_reducible apply sim_prod | with_reducible apply sim_eqWires
     | with_reducible apply sim_correlate | with_reducible apply sim_BoolHalf_prodLoop
     | with_reducible apply sim_BoolHalf_pulled | with_reducible apply sim_BoolHalf_bySide
     | with_reducible apply sim_BoolHalf_shifts | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_tsum {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@BoolHalf.tsum R _ _ O x4 x5) (@Fast.BoolHalf.tsum R _ _ _ O x4 x5) := by
  unfold BoolHalf.tsum Fast.BoolHalf.tsum
  try simp only [len_eq, eq_add, eq_one, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_BoolHalf_prodLoop
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_wRow {O : Ops R} {x4 : Cn R} {x5 : Rows R} {x6 : List (Lc R) × List (Lc R)} {x7 : List (Lc R)} :
    Sim (@BoolHalf.wRow R _ _ O x4 x5 x6 x7) (@Fast.BoolHalf.wRow R _ _ _ O x4 x5 x6 x7) := by
  unfold BoolHalf.wRow Fast.BoolHalf.wRow
  try simp only [len_eq, eq_add, eq_scale, eq_one, eq_eq1, eq_BoolHalf_zk, eq_BoolHalf_g, eq_BoolHalf_scaled]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_dot | with_reducible apply sim_prod
     | with_reducible apply sim_eqWires | with_reducible apply sim_correlate
     | with_reducible apply sim_BoolHalf_prodLoop | with_reducible apply sim_BoolHalf_pulled
     | with_reducible apply sim_BoolHalf_bySide | with_reducible apply sim_BoolHalf_tsum
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_interp {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} :
    Sim (@BoolHalf.interp R _ O x3 x4 x5 x6) (@Fast.BoolHalf.interp R _ _ O x3 x4 x5 x6) := by
  unfold BoolHalf.interp Fast.BoolHalf.interp
  try simp only [len_eq, eq_add, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_gruen {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} :
    Sim (@BoolHalf.gruen R _ O x3 x4 x5 x6 x7) (@Fast.BoolHalf.gruen R _ _ O x3 x4 x5 x6 x7) := by
  unfold BoolHalf.gruen Fast.BoolHalf.gruen
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_BoolHalf_interp | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_cubic {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} :
    Sim (@BoolHalf.cubic R _ O x3 x4 x5 x6 x7) (@Fast.BoolHalf.cubic R _ _ O x3 x4 x5 x6 x7) := by
  unfold BoolHalf.cubic Fast.BoolHalf.cubic
  try simp only [len_eq, eq_add, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_plainStep {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} :
    Sim (@BoolHalf.plainStep R _ O x3 x4 x5 x6) (@Fast.BoolHalf.plainStep R _ _ O x3 x4 x5 x6) := by
  unfold BoolHalf.plainStep Fast.BoolHalf.plainStep
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_rounds {O : Ops R} {x4 : Type} {x5 : Nat} {x6 : Nat → x4 → List (Lc R) → Lc R → M R x4} {x6' : Nat → x4 → List (Lc R) → Lc R → M R x4} {x7 : List Nat} {x8 : x4} (hx6 : ∀ y0 y1 y2 y3, Sim (x6 y0 y1 y2 y3) (x6' y0 y1 y2 y3)) :
    SimT (@BoolHalf.rounds R _ _ O x4 x5 x6 x7 x8) (@Fast.BoolHalf.rounds R _ _ _ O x4 x5 x6' x7 x8) := by
  fun_induction BoolHalf.rounds O x5 x6 x7 x8
  all_goals
    unfold Fast.BoolHalf.rounds
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
       | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
       | with_reducible apply hx6 | with_reducible apply_assumption -exfalso -symm | split
       | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_plain {O : Ops R} {x4 : Lc R} {x5 : Nat} :
    SimT (@BoolHalf.plain R _ _ O x4 x5) (@Fast.BoolHalf.plain R _ _ _ O x4 x5) := by
  unfold BoolHalf.plain Fast.BoolHalf.plain
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_BoolHalf_plainStep
     | with_reducible apply sim_BoolHalf_rounds | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_absorbE {O : Ops R} {x4 : R → Nat → R} {x5 : Lc R} :
    SimT (@BoolHalf.absorbE R _ _ O x4 x5) (@Fast.BoolHalf.absorbE R _ _ _ O x4 x5) := by
  unfold BoolHalf.absorbE Fast.BoolHalf.absorbE
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_split
     | with_reducible apply sim_Transcript_absorb | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_absorbLink {O : Ops R} {x4 : R → Nat → R} {x5 : Link R} :
    SimT (@BoolHalf.absorbLink R _ _ O x4 x5) (@Fast.BoolHalf.absorbLink R _ _ _ O x4 x5) := by
  unfold BoolHalf.absorbLink Fast.BoolHalf.absorbLink
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_absorb
     | with_reducible apply sim_BoolHalf_absorbE | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_zerocheck {O : Ops R} {x4 : Cn R} {x5 : Nat} {x6 : Link R} {x7 : Link R} {x8 : List (Lc R)} {x9 : Lc R} :
    SimT (@BoolHalf.zerocheck R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.BoolHalf.zerocheck R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold BoolHalf.zerocheck Fast.BoolHalf.zerocheck
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_each | with_reducible apply sim_assertEq
     | with_reducible apply sim_mul | with_reducible apply sim_dot | with_reducible apply sim_eqEval
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_readList | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_BoolHalf_whatAt
     | with_reducible apply sim_BoolHalf_skipEval | with_reducible apply sim_BoolHalf_zkAt
     | with_reducible apply sim_BoolHalf_interp | with_reducible apply sim_BoolHalf_gruen
     | with_reducible apply sim_BoolHalf_cubic | with_reducible apply sim_BoolHalf_rounds
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_linkWeight {O : Ops R} {x3 : List (Lc R) → List (Lc R) → M R (Lc R)} {x3' : List (Lc R) → List (Lc R) → M R (Lc R)} {x4 : Link R} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} (hx3 : ∀ y0 y1, Sim (x3 y0 y1) (x3' y0 y1)) :
    Sim (@BoolHalf.linkWeight R _ O x3 x4 x5 x6 x7) (@Fast.BoolHalf.linkWeight R _ _ O x3' x4 x5 x6 x7) := by
  unfold BoolHalf.linkWeight Fast.BoolHalf.linkWeight
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_prod | with_reducible apply hx3
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_bindWeight {O : Ops R} {x4 : List (Lc R)} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@BoolHalf.bindWeight R _ _ O x4 x5 x6 x7) (@Fast.BoolHalf.bindWeight R _ _ _ O x4 x5 x6 x7) := by
  unfold BoolHalf.bindWeight Fast.BoolHalf.bindWeight
  try simp only [len_eq, eq_add, eq_scale, eq_one, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_BoolHalf_prodLoop
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_lastTest {O : Ops R} {x4 : Cn R} {x5 : Rows R} {x6 : List (Lc R) × List (Lc R)} {x7 : Option (List (Lc R))} {x8 : List (Lc R)} {x9 : Lc R} {x10 : Lc R} {x11 : Lc R} {x12 : Lc R} {x13 : Lc R} {x14 : Lc R} {x15 : Lc R} :
    Sim (@BoolHalf.lastTest R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) (@Fast.BoolHalf.lastTest R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) := by
  unfold BoolHalf.lastTest Fast.BoolHalf.lastTest
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply sim_mul
     | with_reducible apply sim_BoolHalf_msgAt | with_reducible apply sim_BoolHalf_wRow
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_closingStart {O : Ops R} {x4 : Cn R} {x5 : List (Lc R) → List (Lc R) → M R (Lc R)} {x5' : List (Lc R) → List (Lc R) → M R (Lc R)} {x6 : List (Lc R) → List (Lc R) → M R (Lc R)} {x6' : List (Lc R) → List (Lc R) → M R (Lc R)} {x7 : Link R} {x8 : Link R} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : Lc R} {x12 : Rows R} {x13 : List (Lc R)} {x14 : List (Lc R)} {x15 : Lc R} {x16 : Lc R} (hx5 : ∀ y0 y1, Sim (x5 y0 y1) (x5' y0 y1)) (hx6 : ∀ y0 y1, Sim (x6 y0 y1) (x6' y0 y1)) :
    Sim (@BoolHalf.closingStart R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16) (@Fast.BoolHalf.closingStart R _ _ _ O x4 x5' x6' x7 x8 x9 x10 x11 x12 x13 x14 x15 x16) := by
  unfold BoolHalf.closingStart Fast.BoolHalf.closingStart
  try simp only [len_eq, eq_add, eq_one, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_mul | with_reducible apply sim_BoolHalf_signerSelector
     | with_reducible apply sim_BoolHalf_prodLoop | with_reducible apply sim_BoolHalf_slotTables
     | with_reducible apply sim_BoolHalf_closed | with_reducible apply sim_BoolHalf_linkWeight
     | with_reducible apply sim_BoolHalf_bindWeight | with_reducible apply hx5
     | with_reducible apply hx6 | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_BoolHalf_closing {O : Ops R} {x4 : Cn R} {x5 : List (Lc R) → List (Lc R) → M R (Lc R)} {x5' : List (Lc R) → List (Lc R) → M R (Lc R)} {x6 : List (Lc R) → List (Lc R) → M R (Lc R)} {x6' : List (Lc R) → List (Lc R) → M R (Lc R)} {x7 : Link R} {x8 : Link R} {x9 : List (Lc R)} {x10 : Lc R} {x11 : Option (List (Lc R))} {x12 : Zerocheck R} (hx5 : ∀ y0 y1, Sim (x5 y0 y1) (x5' y0 y1)) (hx6 : ∀ y0 y1, Sim (x6 y0 y1) (x6' y0 y1)) :
    SimT (@BoolHalf.closing R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Fast.BoolHalf.closing R _ _ _ O x4 x5' x6' x7 x8 x9 x10 x11 x12) := by
  unfold BoolHalf.closing Fast.BoolHalf.closing
  try simp only [len_eq, eq_add, eq_one, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_mul | with_reducible apply sim_dot
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_BoolHalf_lagFixed
     | with_reducible apply sim_BoolHalf_rowsNew | with_reducible apply sim_BoolHalf_plain
     | with_reducible apply sim_BoolHalf_lastTest | with_reducible apply sim_BoolHalf_closingStart
     | with_reducible apply hx5 | with_reducible apply hx6
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_BoolHalf_finish {O : Ops R} {x4 : R → Nat → R} {x5 : Cn R} {x6 : Nat} {x7 : List (Lc R) → List (Lc R) → M R (Lc R)} {x7' : List (Lc R) → List (Lc R) → M R (Lc R)} {x8 : List (Lc R) → List (Lc R) → M R (Lc R)} {x8' : List (Lc R) → List (Lc R) → M R (Lc R)} {x9 : Link R} {x10 : Link R} {x11 : List (Lc R)} {x12 : List (Lc R)} {x13 : Lc R} {x14 : Lc R} {x15 : Option (List (Lc R))} (hx7 : ∀ y0 y1, Sim (x7 y0 y1) (x7' y0 y1)) (hx8 : ∀ y0 y1, Sim (x8 y0 y1) (x8' y0 y1)) :
    SimT (@BoolHalf.finish R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) (@Fast.BoolHalf.finish R _ _ _ O x4 x5 x6 x7' x8' x9 x10 x11 x12 x13 x14 x15) := by
  unfold BoolHalf.finish Fast.BoolHalf.finish
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_BoolHalf_absorbLink | with_reducible apply sim_BoolHalf_zerocheck
     | with_reducible apply sim_BoolHalf_closing | with_reducible apply hx7 | with_reducible apply hx8
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
