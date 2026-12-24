import Aggregate.Kernel.Proof.Fast.Link
import Aggregate.Kernel.Proof.Follows.Paths
import Aggregate.Kernel.Proof.Follows.Trees
open Aggregate.Iop.Fidelity.Fast

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_Link_ladder {O : Ops R} {x2 : Nat} {x3 : Lc R} :
    Sim (@Link.ladder R O x2 x3) (@Fast.Link.ladder R _ O x2 x3) := by
  fun_induction Link.ladder O x2 x3
  all_goals
    unfold Fast.Link.ladder
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_sqrtHint
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Link_readSlots {O : Ops R} :
    SimT (@Link.readSlots R _ _ O) (@Fast.Link.readSlots R _ _ _ O) := by
  unfold Link.readSlots Fast.Link.readSlots
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Transcript_readEs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Link_slots {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@Link.slots R _ _ O x4 x5) (@Fast.Link.slots R _ _ _ O x4 x5) := by
  unfold Link.slots Fast.Link.slots
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_foldList
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_sides {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} {x8 : Lc R} :
    Sim (@Link.sides R _ O x3 x4 x5 x6 x7 x8) (@Fast.Link.sides R _ _ O x3 x4 x5 x6 x7 x8) := by
  unfold Link.sides Fast.Link.sides
  try simp only [len_eq, eq_add, eq_compl]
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

theorem sim_Link_horner {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} :
    Sim (@Link.horner R _ _ O x4 x5 x6) (@Fast.Link.horner R _ _ _ O x4 x5 x6) := by
  unfold Link.horner Fast.Link.horner
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mul | with_reducible apply sim_sq | with_reducible apply sim_mulAdd
     | with_reducible apply sim_sqrtHint | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Link_running {O : Ops R} {x2 : List (Lc R)} {x3 : Lc R} :
    Sim (@Link.running R O x2 x3) (@Fast.Link.running R _ O x2 x3) := by
  fun_induction Link.running O x2 x3
  all_goals
    unfold Fast.Link.running
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Link_rung {O : Ops R} {x3 : Lc R} {x4 : Tree.Pt R} {x5 : Tree.Pt R} {x6 : List (Lc R)} {x7 : Option Nat} :
    Sim (@Link.rung R _ O x3 x4 x5 x6 x7) (@Fast.Link.rung R _ _ O x3 x4 x5 x6 x7) := by
  unfold Link.rung Fast.Link.rung
  try simp only [len_eq, eq_add, eq_one, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Link_ladder | with_reducible apply sim_Link_running
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_twist {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} {x7 : Tree.Pt R} {x8 : Tree.Pt R} {x9 : Tree.Pt R} {x10 : Tree.Pt R} {x11 : Lc R} {x12 : Lc R} {x13 : Lc R} {x14 : Lc R} :
    Sim (@Link.twist R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) (@Fast.Link.twist R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14) := by
  unfold Link.twist Fast.Link.twist
  try simp only [len_eq, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_each | with_reducible apply sim_eachFold
     | with_reducible apply sim_assertEq | with_reducible apply sim_mul
     | with_reducible apply sim_Link_slots | with_reducible apply sim_Link_rung
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_mergeAt {O : Ops R} {x3 : Tree.Pt R} {x4 : Tree.Pt R} {x5 : Lc R × Tree.Pt R} {x6 : Nat} :
    Sim (@Link.mergeAt R _ O x3 x4 x5 x6) (@Fast.Link.mergeAt R _ _ O x3 x4 x5 x6) := by
  unfold Link.mergeAt Fast.Link.mergeAt
  try simp only [len_eq, eq_eq1]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_hintE | with_reducible apply sim_mul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_merged {O : Ops R} {x4 : Nat} {x5 : Tree.Pt R} {x6 : Tree.Pt R} {x7 : Lc R} :
    Sim (@Link.merged R _ _ O x4 x5 x6 x7) (@Fast.Link.merged R _ _ _ O x4 x5 x6 x7) := by
  unfold Link.merged Fast.Link.merged
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_eachFold | with_reducible apply sim_hintE
     | with_reducible apply sim_inv | with_reducible apply sim_Link_mergeAt
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_tableRows {O : Ops R} {x3 : Tree.Pt R} {x4 : List (Lc R)} {x5 : Lc R} :
    Sim (@Link.tableRows R _ O x3 x4 x5) (@Fast.Link.tableRows R _ _ O x3 x4 x5) := by
  unfold Link.tableRows Fast.Link.tableRows
  try simp only [len_eq, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mul | with_reducible apply sim_mulAdd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_bases {O : Ops R} {x4 : Nat} {x5 : Tree.Pt R} {x6 : Tree.Pt R} {x7 : Tree.Pt R} {x8 : Lc R} :
    SimT (@Link.bases R _ _ O x4 x5 x6 x7 x8) (@Fast.Link.bases R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Link.bases Fast.Link.bases
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Tree_mle
     | with_reducible apply sim_Tree_eqRoundsD | with_reducible apply sim_Link_sides
     | with_reducible apply sim_Link_merged | with_reducible apply sim_Link_tableRows
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_roots {O : Ops R} {x4 : Nat} {x5 : Tree.Pt R} {x6 : Tree.Pt R} {x7 : Lc R} {x8 : Lc R} :
    SimT (@Link.roots R _ _ O x4 x5 x6 x7 x8) (@Fast.Link.roots R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Link.roots Fast.Link.roots
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Tree_dense
     | with_reducible apply sim_Tree_bot | with_reducible apply sim_Link_sides
     | with_reducible apply sim_Link_bases | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Link_verify {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : Lc R} {x7 : Lc R} :
    SimT (@Link.verify R _ _ O x4 x5 x6 x7) (@Fast.Link.verify R _ _ _ O x4 x5 x6 x7) := by
  unfold Link.verify Fast.Link.verify
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Tree_plainRounds | with_reducible apply sim_Tree_dense
     | with_reducible apply sim_Link_readSlots | with_reducible apply sim_Link_horner
     | with_reducible apply sim_Link_twist | with_reducible apply sim_Link_roots
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_squares {O : Ops R} {x2 : Nat} {x3 : Lc R} :
    Sim (@Link.squares R O x2 x3) (@Fast.Link.squares R _ O x2 x3) := by
  fun_induction Link.squares O x2 x3
  all_goals
    unfold Fast.Link.squares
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

theorem sim_Link_point {O : Ops R} {x4 : Lc R} {x5 : Nat} :
    Sim (@Link.point R _ _ O x4 x5) (@Fast.Link.point R _ _ _ O x4 x5) := by
  unfold Link.point Fast.Link.point
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqFirst
     | with_reducible apply sim_Link_squares | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Link_value {O : Ops R} {x4 : List (Lc R)} {x5 : Link.Point R} :
    Sim (@Link.value R _ _ O x4 x5) (@Fast.Link.value R _ _ _ O x4 x5) := by
  unfold Link.value Fast.Link.value
  simp only [len_eq, blocks_eq, each_map]
  refine Sim.bind sim_need fun _ => Sim.bind (sim_each fun _ => sim_dot) fun _ => ?_
  all_goals
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_each
       | with_reducible apply sim_need | with_reducible apply sim_dot
       | with_reducible apply sim_Paths_foldList | with_reducible apply_assumption -exfalso -symm
       | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Link_pushLinks {O : Ops R} {x4 : Nat} {x5 : Top.BitClaim R} {x6 : List (Lc R)} :
    SimT (@Link.pushLinks R _ _ O x4 x5 x6) (@Fast.Link.pushLinks R _ _ _ O x4 x5 x6) := by
  unfold Link.pushLinks Fast.Link.pushLinks
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Link_point | with_reducible apply sim_Link_value
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_weight {O : Ops R} {x4 : Link.Point R} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    Sim (@Link.weight R _ _ O x4 x5 x6) (@Fast.Link.weight R _ _ _ O x4 x5 x6) := by
  unfold Link.weight Fast.Link.weight
  try simp only [len_eq, eq_add, eq_scale, eq_one]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_dot | with_reducible apply sim_prod
     | with_reducible apply sim_eqEval | with_reducible apply sim_eqFirst
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Link_linkEval {O : Ops R} {x4 : Link.Point R} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Link.linkEval R _ _ O x4 x5 x6 x7) (@Fast.Link.linkEval R _ _ _ O x4 x5 x6 x7) := by
  unfold Link.linkEval Fast.Link.linkEval
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqEval
     | with_reducible apply sim_Link_weight | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
