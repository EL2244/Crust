import Aggregate.Kernel.Proof.Fast.Rows
import Aggregate.Kernel.Proof.Follows.InnerVerifier
import Aggregate.Kernel.Proof.Follows.Trees
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Transcript

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_Rows_nots {O : Ops R} :
    (@Fast.Rows.nots R _ O) = (@Rows.nots R _ O) := by
  delta Fast.Rows.nots Rows.nots
  try simp only [eq_compl]
  all_goals rfl

theorem eq_Rows_notsOn {O : Ops R} :
    (@Fast.Rows.notsOn R _ O) = (@Rows.notsOn R _ O) := by
  delta Fast.Rows.notsOn Rows.notsOn
  try simp only [eq_compl]
  all_goals rfl

theorem eq_Rows_bitsOf {O : Ops R} :
    (@Fast.Rows.bitsOf R O) = (@Rows.bitsOf R O) := by
  delta Fast.Rows.bitsOf Rows.bitsOf
  try simp only [eq_one]
  all_goals rfl

theorem sim_Rows_ladder {O : Ops R} {x2 : Nat} {x3 : Lc R} :
    Sim (@Rows.ladder R O x2 x3) (@Fast.Rows.ladder R _ O x2 x3) := by
  fun_induction Rows.ladder O x2 x3
  all_goals
    unfold Fast.Rows.ladder
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_sq
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Rows_rounds {O : Ops R} {x4 : Lc R → T R (Lc R × Lc R)} {x4' : Lc R → T R (Lc R × Lc R)} {x5 : List Nat} {x6 : Lc R} (hx4 : ∀ y0, SimT (x4 y0) (x4' y0)) :
    SimT (@Rows.rounds R _ _ O x4 x5 x6) (@Fast.Rows.rounds R _ _ _ O x4' x5 x6) := by
  unfold Rows.rounds Fast.Rows.rounds
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_along
     | with_reducible apply sim_Tree_closed | with_reducible apply hx4
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_sameHalf {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} :
    Sim (@Rows.sameHalf R _ O x3 x4 x5) (@Fast.Rows.sameHalf R _ _ O x3 x4 x5) := by
  unfold Rows.sameHalf Fast.Rows.sameHalf
  try simp only [len_eq, eq_eq1]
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

theorem sim_Rows_draw {O : Ops R} {x4 : Rows.Shape} :
    SimT (@Rows.draw R _ _ O x4) (@Fast.Rows.draw R _ _ _ O x4) := by
  unfold Rows.draw Fast.Rows.draw
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_inv | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Rows_ladder
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_r1End {O : Ops R} {x3 : Rows.Shape} {x4 : Top.Chal R} {x5 : Lc R} {x6 : Tree.Pt R} {x7 : Tree.Pt R} :
    Sim (@Rows.r1End R _ O x3 x4 x5 x6 x7) (@Fast.Rows.r1End R _ _ O x3 x4 x5 x6 x7) := by
  unfold Rows.r1End Fast.Rows.r1End
  try simp only [len_eq, eq_add, eq_one, eq_sum, eq_Rows_notsOn]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mul | with_reducible apply sim_mulAdd
     | with_reducible apply sim_prod | with_reducible apply sim_eqEval
     | with_reducible apply sim_eqAt | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_r1 {O : Ops R} {x4 : Rows.Shape} {x5 : Top.Chal R} :
    SimT (@Rows.r1 R _ _ O x4 x5) (@Fast.Rows.r1 R _ _ _ O x4 x5) := by
  unfold Rows.r1 Fast.Rows.r1
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Tree_polyRound | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Rows_r1End | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_blk {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Tree.Pt R} {x6 : Nat} {x7 : Nat} {x8 : Nat} :
    Sim (@Rows.blk R _ O x3 x4 x5 x6 x7 x8) (@Fast.Rows.blk R _ _ O x3 x4 x5 x6 x7 x8) := by
  unfold Rows.blk Fast.Rows.blk
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_eqEval | with_reducible apply sim_eqAt
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_closedPart {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Tree.Pt R} :
    Sim (@Rows.closedPart R _ O x3 x4 x5) (@Fast.Rows.closedPart R _ _ O x3 x4 x5) := by
  unfold Rows.closedPart Fast.Rows.closedPart
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Rows_blk
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_r2Start {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} {x8 : Lc R} :
    Sim (@Rows.r2Start R _ O x3 x4 x5 x6 x7 x8) (@Fast.Rows.r2Start R _ _ O x3 x4 x5 x6 x7 x8) := by
  unfold Rows.r2Start Fast.Rows.r2Start
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply sim_eqAt | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_r2End {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} {x8 : Tree.Pt R} {x9 : Tree.Pt R} :
    Sim (@Rows.r2End R _ O x3 x4 x5 x6 x7 x8 x9) (@Fast.Rows.r2End R _ _ O x3 x4 x5 x6 x7 x8 x9) := by
  unfold Rows.r2End Fast.Rows.r2End
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Rows_sameHalf
     | with_reducible apply sim_Rows_closedPart | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_denseChal {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Rows.denseChal R _ _ O x4 x5 x6 x7) (@Fast.Rows.denseChal R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.denseChal Fast.Rows.denseChal
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Tree_dense | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_r2 {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.Pt R} {x6 : Lc R} :
    SimT (@Rows.r2 R _ _ O x4 x5 x6) (@Fast.Rows.r2 R _ _ _ O x4 x5 x6) := by
  unfold Rows.r2 Fast.Rows.r2
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Tree_plainRound
     | with_reducible apply sim_Rows_rounds | with_reducible apply sim_Rows_r2Start
     | with_reducible apply sim_Rows_r2End | with_reducible apply sim_Rows_denseChal
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_eqClaim {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} :
    Sim (@Rows.eqClaim R _ O x3 x4 x5 x6) (@Fast.Rows.eqClaim R _ _ O x3 x4 x5 x6) := by
  unfold Rows.eqClaim Fast.Rows.eqClaim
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

theorem sim_Rows_eqTurn {O : Ops R} {x4 : Nat} {x5 : Lc R} {x6 : Lc R} :
    SimT (@Rows.eqTurn R _ _ O x4 x5 x6) (@Fast.Rows.eqTurn R _ _ _ O x4 x5 x6) := by
  unfold Rows.eqTurn Fast.Rows.eqTurn
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Rows_eqClaim
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_plainTurn {O : Ops R} {x4 : Lc R} :
    SimT (@Rows.plainTurn R _ _ O x4) (@Fast.Rows.plainTurn R _ _ _ O x4) := by
  unfold Rows.plainTurn Fast.Rows.plainTurn
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_products {O : Ops R} {x2 : Lc R} {x3 : Nat} {x4 : List (Lc R)} :
    Sim (@Rows.products R O x2 x3 x4) (@Fast.Rows.products R _ O x2 x3 x4) := by
  unfold Rows.products Fast.Rows.products
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_prod | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_lerps {O : Ops R} {x3 : List (Lc R)} {x4 : Lc R} :
    Sim (@Rows.lerps R _ O x3 x4) (@Fast.Rows.lerps R _ _ O x3 x4) := by
  unfold Rows.lerps Fast.Rows.lerps
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_lerp
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_cellLayer {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Rows.cellLayer R _ _ O x4 x5 x6 x7) (@Fast.Rows.cellLayer R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.cellLayer Fast.Rows.cellLayer
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Tree_along
     | with_reducible apply sim_Tree_closed | with_reducible apply sim_Rows_eqTurn
     | with_reducible apply sim_Rows_products | with_reducible apply sim_Rows_lerps
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_horner {O : Ops R} {x4 : Bool} {x5 : Lc R} {x6 : List (Lc R)} :
    Sim (@Rows.horner R _ _ O x4 x5 x6) (@Fast.Rows.horner R _ _ _ O x4 x5 x6) := by
  unfold Rows.horner Fast.Rows.horner
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mul | with_reducible apply sim_sq
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_leaves {O : Ops R} {x4 : Lc R} {x5 : Tree.Pt R} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Rows.leaves R _ _ O x4 x5 x6 x7) (@Fast.Rows.leaves R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.leaves Fast.Rows.leaves
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_assertEq | with_reducible apply sim_mul
     | with_reducible apply sim_dot | with_reducible apply sim_eqWires
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_twist {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} :
    Sim (@Rows.twist R _ O x3 x4) (@Fast.Rows.twist R _ _ O x3 x4) := by
  unfold Rows.twist Fast.Rows.twist
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_prod
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_twistEnd {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : List (Lc R)} {x8 : List (Lc R)} :
    Sim (@Rows.twistEnd R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.twistEnd R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.twistEnd Fast.Rows.twistEnd
  try simp only [len_eq, eq_Rows_nots]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_each | with_reducible apply sim_eachFold
     | with_reducible apply sim_sq | with_reducible apply sim_sqrtHint
     | with_reducible apply sim_Rows_horner | with_reducible apply sim_Rows_twist
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_limbsEnd {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} {x8 : Lc R} {x9 : Lc R} {x10 : List (Lc R)} :
    Sim (@Rows.limbsEnd R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Rows.limbsEnd R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Rows.limbsEnd Fast.Rows.limbsEnd
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_each | with_reducible apply sim_lerp
     | with_reducible apply sim_Rows_sameHalf | with_reducible apply sim_Rows_horner
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_cellTree {O : Ops R} {x4 : Nat} {x5 : Lc R × Tree.Pt R} :
    SimT (@Rows.cellTree R _ _ O x4 x5) (@Fast.Rows.cellTree R _ _ _ O x4 x5) := by
  unfold Rows.cellTree Fast.Rows.cellTree
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Rows_cellLayer
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_r3 {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.Pt R} {x6 : Lc R} :
    SimT (@Rows.r3 R _ _ O x4 x5 x6) (@Fast.Rows.r3 R _ _ _ O x4 x5 x6) := by
  unfold Rows.r3 Fast.Rows.r3
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Top_scopeT | with_reducible apply sim_Tree_along
     | with_reducible apply sim_Tree_closed | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Rows_eqTurn | with_reducible apply sim_Rows_plainTurn
     | with_reducible apply sim_Rows_horner | with_reducible apply sim_Rows_leaves
     | with_reducible apply sim_Rows_twistEnd | with_reducible apply sim_Rows_limbsEnd
     | with_reducible apply sim_Rows_cellTree | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_high {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} :
    Sim (@Rows.high R _ O x3 x4) (@Fast.Rows.high R _ _ O x3 x4) := by
  unfold Rows.high Fast.Rows.high
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqAt
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_weights {O : Ops R} {x3 : Rows.Shape} {x4 : Nat} {x5 : Tree.Pt R} {x6 : Tree.Pt R} :
    Sim (@Rows.weights R _ O x3 x4 x5 x6) (@Fast.Rows.weights R _ _ O x3 x4 x5 x6) := by
  unfold Rows.weights Fast.Rows.weights
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Rows_high | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_atPoint {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.Pt R} :
    Sim (@Rows.atPoint R _ _ O x4 x5) (@Fast.Rows.atPoint R _ _ _ O x4 x5) := by
  unfold Rows.atPoint Fast.Rows.atPoint
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_eqWires | with_reducible apply sim_eqAt
     | with_reducible apply sim_Rows_high | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_limbClaim {O : Ops R} {x4 : Rows.Shape} {x5 : Rows.Cells R} {x6 : List (Lc R)} :
    Sim (@Rows.limbClaim R _ _ O x4 x5 x6) (@Fast.Rows.limbClaim R _ _ _ O x4 x5 x6) := by
  unfold Rows.limbClaim Fast.Rows.limbClaim
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_dot | with_reducible apply sim_eqWires
     | with_reducible apply sim_Rows_atPoint | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_power {O : Ops R} {x3 : Lc R} {x4 : Lc R × Lc R} {x5 : Lc R} :
    Sim (@Rows.power R _ O x3 x4 x5) (@Fast.Rows.power R _ _ O x3 x4 x5) := by
  unfold Rows.power Fast.Rows.power
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_mulAdd | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Rows_extend {O : Ops R} :
    (@Fast.Rows.extend R O) = (@Rows.extend R O) := by
  delta Fast.Rows.extend Rows.extend
  try simp only [eq_Rows_bitsOf]
  all_goals rfl

theorem sim_Rows_basesEnd {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.Pt R} {x6 : Tree.Pt R} {x7 : Tree.Pt R} {x8 : Tree.Pt R} {x9 : Tree.Pt R} {x10 : Lc R} {x11 : Lc R} {x12 : Tree.Pt R} {x13 : Tree.Pt R} :
    Sim (@Rows.basesEnd R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (@Fast.Rows.basesEnd R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) := by
  unfold Rows.basesEnd Fast.Rows.basesEnd
  try simp only [len_eq, eq_Rows_extend]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_eachFold | with_reducible apply sim_eqEval
     | with_reducible apply sim_Rows_sameHalf | with_reducible apply sim_Rows_power
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_r45 {O : Ops R} {x4 : Rows.Shape} {x5 : Top.B2 R} {x6 : Top.GClaims R} {x7 : Rows.Cells R} :
    SimT (@Rows.r45 R _ _ O x4 x5 x6 x7) (@Fast.Rows.r45 R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.r45 Fast.Rows.r45
  try simp only [len_eq, eq_Rows_nots]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Transcript_chals
     | with_reducible apply sim_Tree_plainRound | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Rows_limbClaim | with_reducible apply sim_Rows_power
     | with_reducible apply sim_Rows_basesEnd | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_primeLadder {O : Ops R} {x2 : Rows.Shape} {x3 : List (List (Lc R))} {x4 : Nat} :
    Sim (@Rows.primeLadder R O x2 x3 x4) (@Fast.Rows.primeLadder R _ O x2 x3 x4) := by
  unfold Rows.primeLadder Fast.Rows.primeLadder
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply sim_mul
     | with_reducible apply sim_Rows_ladder | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_nibble {O : Ops R} {x4 : Tree.Pt R} {x5 : Lc R} {x6 : Nat} {x7 : List (Lc R)} {x8 : Nat} :
    Sim (@Rows.nibble R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.nibble R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.nibble Fast.Rows.nibble
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_mulAdd | with_reducible apply sim_prod
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_nibbles {O : Ops R} {x4 : Tree.Pt R} {x5 : Lc R} {x6 : List (List (Lc R))} {x7 : Nat} :
    Sim (@Rows.nibbles R _ _ O x4 x5 x6 x7) (@Fast.Rows.nibbles R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.nibbles Fast.Rows.nibbles
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_Rows_nibble | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_eq2 {O : Ops R} {x4 : Tree.Pt R} {x5 : Tree.Pt R} :
    Sim (@Rows.eq2 R _ _ O x4 x5) (@Fast.Rows.eq2 R _ _ _ O x4 x5) := by
  unfold Rows.eq2 Fast.Rows.eq2
  try simp only [len_eq, eq_one, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_mul | with_reducible apply sim_tensor
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_laneSums {O : Ops R} {x4 : Rows.Shape} {x5 : List (Lc R)} {x6 : Tree.Pt R} {x7 : Tree.Pt R} {x8 : Tree.Pt R} :
    Sim (@Rows.laneSums R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.laneSums R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.laneSums Fast.Rows.laneSums
  try simp only [len_eq, eq_sum, eq_Rows_notsOn]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_dot | with_reducible apply sim_prod
     | with_reducible apply sim_Rows_ladder | with_reducible apply sim_Rows_primeLadder
     | with_reducible apply sim_Rows_nibbles | with_reducible apply sim_Rows_eq2
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_groupSums {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Tree.Pt R} {x6 : List (Lc R × Lc R)} {x7 : Lc R} {x8 : List (Lc R)} {x9 : List (Lc R)} :
    Sim (@Rows.groupSums R _ O x3 x4 x5 x6 x7 x8 x9) (@Fast.Rows.groupSums R _ _ O x3 x4 x5 x6 x7 x8 x9) := by
  unfold Rows.groupSums Fast.Rows.groupSums
  try simp only [len_eq, eq_add, eq_one, eq_eq1, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_dot | with_reducible apply sim_prod
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_tableValue {O : Ops R} {x4 : Rows.Shape} {x5 : List (Lc R)} {x6 : Tree.Pt R} {x7 : Tree.Pt R} {x8 : Tree.Pt R} :
    Sim (@Rows.tableValue R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.tableValue R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.tableValue Fast.Rows.tableValue
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Rows_laneSums
     | with_reducible apply sim_Rows_groupSums | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_tableCheck {O : Ops R} {x4 : Rows.Shape} {x5 : List (Lc R)} {x6 : Tree.BotOut R} :
    Sim (@Rows.tableCheck R _ _ O x4 x5 x6) (@Fast.Rows.tableCheck R _ _ _ O x4 x5 x6) := by
  unfold Rows.tableCheck Fast.Rows.tableCheck
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_assertEq | with_reducible apply sim_Rows_tableValue
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_splitCheck {O : Ops R} {x3 : Rows.Shape} {x4 : Tree.Pt R} {x5 : Tree.Pt R} {x6 : Lc R} :
    Sim (@Rows.splitCheck R _ O x3 x4 x5 x6) (@Fast.Rows.splitCheck R _ _ O x3 x4 x5 x6) := by
  unfold Rows.splitCheck Fast.Rows.splitCheck
  try simp only [len_eq, eq_sum, eq_Rows_notsOn]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertEq
     | with_reducible apply sim_mul | with_reducible apply sim_mulAdd
     | with_reducible apply sim_prod | with_reducible apply sim_eqAt
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_fixedClaims {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.BotOut R} {x6 : Tree.Pt R} {x7 : Lc R} :
    Sim (@Rows.fixedClaims R _ _ O x4 x5 x6 x7) (@Fast.Rows.fixedClaims R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.fixedClaims Fast.Rows.fixedClaims
  try simp only [len_eq, eq_Rows_bitsOf]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply sim_eqWires | with_reducible apply sim_Rows_weights
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_r6 {O : Ops R} {x4 : Rows.Shape} {x5 : List (Lc R)} {x6 : Tree.Pt R} {x7 : Lc R} :
    SimT (@Rows.r6 R _ _ O x4 x5 x6 x7) (@Fast.Rows.r6 R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.r6 Fast.Rows.r6
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Top_scopeT | with_reducible apply sim_Tree_tree4
     | with_reducible apply sim_Rows_tableCheck | with_reducible apply sim_Rows_splitCheck
     | with_reducible apply sim_Rows_fixedClaims | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_rankStart {O : Ops R} {x4 : Rows.Shape} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Rows.rankStart R _ _ O x4 x5 x6 x7) (@Fast.Rows.rankStart R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.rankStart Fast.Rows.rankStart
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_eachFold | with_reducible apply sim_assertZero
     | with_reducible apply sim_assertEq | with_reducible apply sim_mul
     | with_reducible apply sim_sq | with_reducible apply sim_mulAdd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_powerPair {O : Ops R} {x3 : Lc R × List (Lc R × Lc R)} {x4 : Lc R} :
    Sim (@Rows.powerPair R _ O x3 x4) (@Fast.Rows.powerPair R _ _ O x3 x4) := by
  unfold Rows.powerPair Fast.Rows.powerPair
  try simp only [len_eq, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul | with_reducible apply sim_sq
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_rankLeft {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : List (Lc R)} :
    Sim (@Rows.rankLeft R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.rankLeft R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.rankLeft Fast.Rows.rankLeft
  try simp only [len_eq, eq_add, eq_one, eq_Rows_nots]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply sim_mulAdd
     | with_reducible apply sim_eqTabs | with_reducible apply sim_tensor
     | with_reducible apply sim_fold16 | with_reducible apply sim_Rows_powerPair
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_prefixSum {O : Ops R} {x4 : List (Lc R)} {x5 : Lc R} {x6 : List (Lc R)} :
    Sim (@Rows.prefixSum R _ _ O x4 x5 x6) (@Fast.Rows.prefixSum R _ _ _ O x4 x5 x6) := by
  unfold Rows.prefixSum Fast.Rows.prefixSum
  try simp only [len_eq, eq_add, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mul | with_reducible apply sim_mulAdd
     | with_reducible apply sim_prod | with_reducible apply sim_Rows_powerPair
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_rankEnd {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : Lc R} {x10 : List (Lc R)} {x11 : Tree.Pt R} :
    Sim (@Rows.rankEnd R _ _ O x4 x5 x6 x7 x8 x9 x10 x11) (@Fast.Rows.rankEnd R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11) := by
  unfold Rows.rankEnd Fast.Rows.rankEnd
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_assertEq | with_reducible apply sim_mul
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Rows_rankLeft
     | with_reducible apply sim_Rows_prefixSum | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Rows_k64 {O : Ops R} :
    (@Fast.Rows.k64 R O) = (@Rows.k64 R O) := by
  first | rfl | (funext; unfold Fast.Rows.k64 Rows.k64; try dsimp only)

theorem sim_Rows_rankClaims {O : Ops R} {x3 : Rows.Shape} {x4 : Lc R} {x5 : Tree.Pt R} {x6 : Tree.Pt R} :
    Sim (@Rows.rankClaims R _ O x3 x4 x5 x6) (@Fast.Rows.rankClaims R _ _ O x3 x4 x5 x6) := by
  unfold Rows.rankClaims Fast.Rows.rankClaims
  try simp only [len_eq, eq_one, eq_Rows_bitsOf, eq_Rows_k64]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Rows_weights | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_copyHalf {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R) × List (Nat × Nat)} :
    Sim (@Rows.copyHalf R _ _ O x4 x5 x6 x7) (@Fast.Rows.copyHalf R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.copyHalf Fast.Rows.copyHalf
  try simp only [len_eq, eq_add, eq_scale, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_dot | with_reducible apply sim_Paths_foldList
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_copyClaim {O : Ops R} {x4 : Rows.Shape} {x5 : Tree.Pt R} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Rows.copyClaim R _ _ O x4 x5 x6 x7) (@Fast.Rows.copyClaim R _ _ _ O x4 x5 x6 x7) := by
  unfold Rows.copyClaim Fast.Rows.copyClaim
  try simp only [len_eq, eq_Rows_k64]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_lerp | with_reducible apply sim_eqWires
     | with_reducible apply sim_eqTabs | with_reducible apply sim_Rows_weights
     | with_reducible apply sim_Rows_copyHalf | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Rows_r7 {O : Ops R} {x4 : Rows.Shape} {x5 : Lc R} {x6 : Lc R} {x7 : List (Lc R)} {x8 : List (Lc R)} :
    SimT (@Rows.r7 R _ _ O x4 x5 x6 x7 x8) (@Fast.Rows.r7 R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Rows.r7 Fast.Rows.r7
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Tree_polyRound | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Rows_rankStart | with_reducible apply sim_Rows_rankEnd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_lastClaims {O : Ops R} {x4 : Rows.Shape} {x5 : Top.Chal R} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : Tree.Pt R} {x9 : Tree.Pt R} :
    Sim (@Rows.lastClaims R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.Rows.lastClaims R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Rows.lastClaims Fast.Rows.lastClaims
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_Rows_rankClaims | with_reducible apply sim_Rows_copyClaim
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Rows_rows {O : Ops R} {x4 : Rows.Shape} {x5 : Top.Chal R} {x6 : Top.B2 R} {x7 : Top.GClaims R} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} :
    SimT (@Rows.rows R _ _ O x4 x5 x6 x7 x8 x9 x10 x11) (@Fast.Rows.rows R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11) := by
  unfold Rows.rows Fast.Rows.rows
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Rows_r2
     | with_reducible apply sim_Rows_r3 | with_reducible apply sim_Rows_r45
     | with_reducible apply sim_Rows_r6 | with_reducible apply sim_Rows_r7
     | with_reducible apply sim_Rows_lastClaims | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
