import Aggregate.Kernel.Proof.Fast.Fold
import Aggregate.Kernel.Proof.Follows.Paths
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_Fold_held {O : Ops R} :
    (@Fast.Fold.held R _ O) = (@Fold.held R _ O) := by
  delta Fast.Fold.held Fold.held
  try simp only [eq_add]
  all_goals rfl

theorem sim_Fold_tied {O : Ops R} {x4 : Lc R} :
    SimT (@Fold.tied R _ _ O x4) (@Fast.Fold.tied R _ _ _ O x4) := by
  unfold Fold.tied Fast.Fold.tied
  try simp only [len_eq, eq_Transcript_joined]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertEq
     | with_reducible apply sim_Transcript_readKs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Fold_piece {O : Ops R} {x4 : List (Lc R)} :
    SimT (@Fold.piece R _ _ O x4) (@Fast.Fold.piece R _ _ _ O x4) := by
  unfold Fold.piece Fast.Fold.piece
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Fold_tied | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Fold_powers {O : Ops R} {x3 : Lc R} {x4 : List (Lc R)} :
    Sim (@Fold.powers R _ O x3 x4) (@Fast.Fold.powers R _ _ O x3 x4) := by
  unfold Fold.powers Fast.Fold.powers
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

theorem sim_Fold_rounds {O : Ops R} {x4 : Nat} {x5 : Lc R} :
    SimT (@Fold.rounds R _ _ O x4 x5) (@Fast.Fold.rounds R _ _ _ O x4 x5) := by
  fun_induction Fold.rounds O x4 x5
  all_goals
    unfold Fast.Fold.rounds
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
       | with_reducible apply sim_Paths_round | with_reducible apply_assumption -exfalso -symm | split
       | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Fold_accAt {O : Ops R} :
    (@Fast.Fold.accAt R _ _ O) = (@Fold.accAt R _ _ O) := by
  delta Fast.Fold.accAt Fold.accAt
  try simp only [eq_stmt, eq_var, eq_Transcript_joined]
  all_goals rfl

theorem sim_Fold_tieAcc {O : Ops R} {x4 : List (Lc R)} :
    Sim (@Fold.tieAcc R _ _ O x4) (@Fast.Fold.tieAcc R _ _ _ O x4) := by
  unfold Fold.tieAcc Fast.Fold.tieAcc
  try simp only [len_eq, eq_stmt, eq_var, eq_Fold_accAt]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply sim_each | with_reducible apply sim_scope
     | with_reducible apply sim_assertEq | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Fold_factors {O : Ops R} {x4 : List (Lc R)} {x5 : List Nat} {x6 : Lc R} :
    Sim (@Fold.factors R _ _ O x4 x5 x6) (@Fast.Fold.factors R _ _ _ O x4 x5 x6) := by
  unfold Fold.factors Fast.Fold.factors
  try simp only [len_eq, eq_eq1, eq_Fold_accAt]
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

theorem sim_Fold_eqOf {O : Ops R} {x4 : List Nat} {x5 : List (Lc R)} :
    Sim (@Fold.eqOf R _ _ O x4 x5) (@Fast.Fold.eqOf R _ _ _ O x4 x5) := by
  unfold Fold.eqOf Fast.Fold.eqOf
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_Fold_factors | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Fold_point {O : Ops R} :
    (@Fast.Fold.point R O) = (@Fold.point R O) := by
  first | rfl | (funext; unfold Fast.Fold.point Fold.point; try dsimp only)

theorem sim_Fold_body {O : Ops R} {x4 : Stack} {x5 : Nat} {x6 : List (Lc R)} {x7 : List (Claim R)} :
    SimT (@Fold.body R _ _ O x4 x5 x6 x7) (@Fast.Fold.body R _ _ _ O x4 x5 x6 x7) := by
  unfold Fold.body Fast.Fold.body
  try simp only [len_eq, eq_Fold_accAt, eq_Fold_point]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_assertMul | with_reducible apply sim_Transcript_absorb
     | with_reducible apply sim_Transcript_boundary | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Fold_piece
     | with_reducible apply sim_Fold_powers | with_reducible apply sim_Fold_rounds
     | with_reducible apply sim_Fold_tieAcc | with_reducible apply sim_Fold_eqOf
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Fold_fold {O : Ops R} {x4 : Stack} {x5 : Nat} {x6 : Lc R} {x7 : List (Lc R)} {x8 : List (Claim R)} :
    Sim (@Fold.fold R _ _ O x4 x5 x6 x7 x8) (@Fast.Fold.fold R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Fold.fold Fast.Fold.fold
  try simp only [len_eq, eq_add, eq_salt, eq_one, eq_Transcript_new, eq_Fold_held]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_needK | with_reducible apply sim_scope
     | with_reducible apply sim_Fold_body | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
