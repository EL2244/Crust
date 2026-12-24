import Aggregate.Kernel.Proof.Fast.Paths
import Aggregate.Kernel.Proof.Follows.Gadgets
import Aggregate.Kernel.Proof.Follows.Transcript
open Aggregate.Iop.Fidelity.Fast.Paths Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_Paths_eachFoldT {O : Ops R} {x4 : Type} {x5 : Type} {x6 : List x4} {x7 : x5} {x8 : x5 → x4 → T R x5} {x8' : x5 → x4 → T R x5} (hx8 : ∀ y0 y1, SimT (x8 y0 y1) (x8' y0 y1)) :
    SimT (@Paths.eachFoldT R _ _ O x4 x5 x6 x7 x8) (@Fast.Paths.eachFoldT R _ _ _ O x4 x5 x6 x7 x8') := by
  unfold Paths.eachFoldT Fast.Paths.eachFoldT
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx8
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_readRound {O : Ops R} :
    SimT (@Paths.readRound R _ _ O) (@Fast.Paths.readRound R _ _ _ O) := by
  unfold Paths.readRound Fast.Paths.readRound
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_chal | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_round {O : Ops R} {x4 : Lc R} :
    SimT (@Paths.round R _ _ O x4) (@Fast.Paths.round R _ _ _ O x4) := by
  unfold Paths.round Fast.Paths.round
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_nextClaim
     | with_reducible apply sim_Paths_readRound | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_plainStep {O : Ops R} {x4 : Lc R × List (Lc R)} :
    SimT (@Paths.plainStep R _ _ O x4) (@Fast.Paths.plainStep R _ _ _ O x4) := by
  unfold Paths.plainStep Fast.Paths.plainStep
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Paths_readRound | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_plain {O : Ops R} {x4 : Lc R} {x5 : Nat} :
    SimT (@Paths.plain R _ _ O x4 x5) (@Fast.Paths.plain R _ _ _ O x4 x5) := by
  unfold Paths.plain Fast.Paths.plain
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_eachFoldT
     | with_reducible apply sim_Paths_plainStep | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_foldFour {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Nat → Lc R} :
    Sim (@Paths.foldFour R _ O x3 x4 x5 x6) (@Fast.Paths.foldFour R _ _ O x3 x4 x5 x6) := by
  unfold Paths.foldFour Fast.Paths.foldFour
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintE
     | with_reducible apply sim_assertGroup | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_foldDown {O : Ops R} {x4 : Nat → Lc R} {x5 : Nat} {x6 : List (Lc R)} :
    Sim (@Paths.foldDown R _ _ O x4 x5 x6) (@Fast.Paths.foldDown R _ _ _ O x4 x5 x6) := by
  fun_induction Paths.foldDown O x4 x5 x6
  · exact Sim.pure _
  · unfold Fast.Paths.foldDown; simp only [eq_add]; exact sim_mulAdd
  · rename_i k v ih
    unfold Fast.Paths.foldDown
    simp only [quads_eq, each_map]
    refine Sim.bind sim_mul fun p => Sim.bind (sim_each fun i => ?_) ih
    have e : foldQuad O (x4 k) (x4 (k + 1)) p (v.getD i [], (v.drop (2 ^ k)).getD i [],
        (v.drop (2 * 2 ^ k)).getD i [], (v.drop (3 * 2 ^ k)).getD i []) =
        Fast.Paths.foldFour O (x4 k) (x4 (k + 1)) p fun c => v.getD (i + c * 2 ^ k) [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm _ i]
      unfold foldQuad Fast.Paths.foldFour
      simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
      rfl
    rw [e]; exact sim_Paths_foldFour

theorem sim_Paths_foldListWith {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    Sim (@Paths.foldListWith R _ _ O x4 x5 x6) (@Fast.Paths.foldListWith R _ _ _ O x4 x5 x6) := by
  unfold Paths.foldListWith Fast.Paths.foldListWith
  simp only [len_eq, blocks_eq, each_map, Nat.mul_comm (2 ^ _)]
  all_goals
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_each
       | with_reducible apply sim_need | with_reducible apply sim_dot
       | with_reducible apply sim_Paths_foldDown | with_reducible apply_assumption -exfalso -symm
       | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_foldList {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} :
    Sim (@Paths.foldList R _ _ O x4 x5) (@Fast.Paths.foldList R _ _ _ O x4 x5) := by
  unfold Paths.foldList Fast.Paths.foldList
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqFirst
     | with_reducible apply sim_Paths_foldListWith | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_hashRow {O : Ops R} {x4 : Nat → Lc R} {x5 : Lc R} {x6 : Nat} {x7 : Nat} :
    Sim (@Paths.hashRow R _ _ O x4 x5 x6 x7) (@Fast.Paths.hashRow R _ _ _ O x4 x5 x6 x7) := by
  unfold Paths.hashRow Fast.Paths.hashRow
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_hashWith
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_Paths_digestsOf {x0 : Type} :
    (@Fast.Paths.digestsOf x0) = (@Paths.digestsOf x0) := by
  funext n w; exact blocks_eq 7 n w

theorem sim_Paths_climbSel {O : Ops R} {x4 : Nat → Lc R} {x5 : Lc R} {x6 : Nat} {x7 : List (Lc R)} {x8 : Nat} {x9 : Option (List (Lc R))} :
    Sim (@Paths.climbSel R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.Paths.climbSel R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Paths.climbSel Fast.Paths.climbSel
  try simp only [len_eq, eq_Paths_digestsOf]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_selected
     | with_reducible apply sim_selectNew | with_reducible apply sim_Paths_hashRow
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_climbPathSel {O : Ops R} {x4 : Nat → Lc R} {x5 : Lc R} {x6 : Type} {x7 : Nat} {x8 : Nat} {x9 : Nat} {x10 : List Nat} {x11 : Option (List (List (Lc R)))} {x12 : Nat → List (Lc R) → x6 → M R x6} {x12' : Nat → List (Lc R) → x6 → M R x6} {x13 : x6} (hx12 : ∀ y0 y1 y2, Sim (x12 y0 y1 y2) (x12' y0 y1 y2)) :
    Sim (@Paths.climbPathSel R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13) (@Fast.Paths.climbPathSel R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12' x13) := by
  unfold Paths.climbPathSel Fast.Paths.climbPathSel
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_scope | with_reducible apply sim_Transcript_hashWith
     | with_reducible apply sim_Paths_climbSel | with_reducible apply hx12
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_climbPath {O : Ops R} {x4 : Nat → Lc R} {x5 : Lc R} {x6 : Nat} {x7 : Nat} {x8 : Nat} {x9 : List Nat} :
    Sim (@Paths.climbPath R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.Paths.climbPath R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Paths.climbPath Fast.Paths.climbPath
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_climbPathSel
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_selectCap {O : Ops R} {x4 : List (List (Lc R))} {x5 : List (Lc R)} :
    Sim (@Paths.selectCap R _ _ O x4 x5) (@Fast.Paths.selectCap R _ _ _ O x4 x5) := by
  unfold Paths.selectCap Fast.Paths.selectCap
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_selectNew
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_indexField {O : Ops R} {x4 : List (Lc R)} :
    Sim (@Paths.indexField R _ _ O x4) (@Fast.Paths.indexField R _ _ _ O x4) := by
  unfold Paths.indexField Fast.Paths.indexField
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqK
     | with_reducible apply sim_hintK | with_reducible apply sim_combK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_indexFields {O : Ops R} {x4 : List (Lc R)} :
    Sim (@Paths.indexFields R _ _ O x4) (@Fast.Paths.indexFields R _ _ _ O x4) := by
  unfold Paths.indexFields Fast.Paths.indexFields
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_indexField
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_Paths_indexRow {O : Ops R} :
    (@Fast.Paths.indexRow R _ _ O) = (@Paths.indexRow R _ _ O) := by
  delta Fast.Paths.indexRow Paths.indexRow
  try simp only [eq_add, eq_scale]
  all_goals rfl

theorem sim_Paths_bindIndex {O : Ops R} {x4 : List (Lc R)} {x5 : List (List (Lc R))} {x6 : List Nat} {x7 : List Nat} :
    Sim (@Paths.bindIndex R _ _ O x4 x5 x6 x7) (@Fast.Paths.bindIndex R _ _ _ O x4 x5 x6 x7) := by
  unfold Paths.bindIndex Fast.Paths.bindIndex
  try simp only [len_eq, eq_add, eq_Paths_indexRow]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_zeroK
     | with_reducible apply sim_and | with_reducible apply sim_each | with_reducible apply sim_need
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_part {O : Ops R} {x3 : List (Lc R)} {x4 : Nat} {x5 : Nat} {x6 : List (Lc R)} :
    Sim (@Paths.part R _ O x3 x4 x5 x6) (@Fast.Paths.part R _ _ O x3 x4 x5 x6) := by
  unfold Paths.part Fast.Paths.part
  try simp only [len_eq]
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

theorem sim_Paths_atCall {O : Ops R} {x3 : Bool} {x4 : Opened R} {x5 : List (Lc R)} {x6 : Nat} {x7 : List (Lc R)} {x8 : List (Nat × Lc R)} :
    Sim (@Paths.atCall R _ O x3 x4 x5 x6 x7 x8) (@Fast.Paths.atCall R _ _ O x3 x4 x5 x6 x7 x8) := by
  unfold Paths.atCall Fast.Paths.atCall
  try simp only []
  generalize x4.weights = z
  cases z
  all_goals
    dsimp only
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_dot
       | with_reducible apply sim_Paths_part | with_reducible apply_assumption -exfalso -symm | split
       | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_topBits {O : Ops R} {x4 : Nat} {x5 : Qv R} {x6 : Paths.Path R (List (Nat × Lc R))} :
    Sim (@Paths.topBits R _ _ O x4 x5 x6) (@Fast.Paths.topBits R _ _ _ O x4 x5 x6) := by
  unfold Paths.topBits Fast.Paths.topBits
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintK
     | with_reducible apply sim_allBits | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_elemParts {O : Ops R} {x4 : Opened R} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    Sim (@Paths.elemParts R _ _ O x4 x5 x6) (@Fast.Paths.elemParts R _ _ _ O x4 x5 x6) := by
  unfold Paths.elemParts Fast.Paths.elemParts
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_join | with_reducible apply sim_Paths_part
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_moreParts {O : Ops R} {x4 : Bool} {x5 : Opened R} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Paths.moreParts R _ _ O x4 x5 x6 x7) (@Fast.Paths.moreParts R _ _ _ O x4 x5 x6 x7) := by
  unfold Paths.moreParts Fast.Paths.moreParts
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_elemParts
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_openTree {O : Ops R} {x4 : Nat → Lc R} {x5 : QuerySet R} {x6 : List (Lc R)} {x7 : Qv R} {x8 : Opened R} :
    Sim (@Paths.openTree R _ _ O x4 x5 x6 x7 x8) (@Fast.Paths.openTree R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Paths.openTree Fast.Paths.openTree
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_climbPathSel
     | with_reducible apply sim_Paths_atCall | with_reducible apply sim_Paths_topBits
     | with_reducible apply sim_Paths_moreParts | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_capEntry {O : Ops R} {x4 : QuerySet R} {x5 : Nat × Nat} {x6 : Qv R} :
    Sim (@Paths.capEntry R _ _ O x4 x5 x6) (@Fast.Paths.capEntry R _ _ _ O x4 x5 x6) := by
  unfold Paths.capEntry Fast.Paths.capEntry
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_selectors
     | with_reducible apply sim_selected | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_caps {O : Ops R} {x4 : QuerySet R} {x5 : List (Qv R)} :
    Sim (@Paths.caps R _ _ O x4 x5) (@Fast.Paths.caps R _ _ _ O x4 x5) := by
  unfold Paths.caps Fast.Paths.caps
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_eachFold | with_reducible apply sim_Paths_capEntry
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_factor {O : Ops R} {x4 : List Nat} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : Nat} :
    Sim (@Paths.factor R _ _ O x4 x5 x6 x7) (@Fast.Paths.factor R _ _ O x4 x5 x6 x7) := by
  unfold Paths.factor Fast.Paths.factor
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_combK
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Paths_batch {O : Ops R} {x4 : List Nat} {x5 : Nat} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : Lc R} {x9 : Lc R × List (List (Lc R))} {x10 : Qv R} :
    Sim (@Paths.batch R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Paths.batch R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Paths.batch Fast.Paths.batch
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_dot
     | with_reducible apply sim_prod | with_reducible apply sim_Paths_indexFields
     | with_reducible apply sim_Paths_factor | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Paths_checkQueries {O : Ops R} {x4 : Nat → Lc R} {x5 : List Nat} {x6 : QuerySet R} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : Lc R} {x11 : Lc R} :
    Sim (@Paths.checkQueries R _ _ O x4 x5 x6 x7 x8 x9 x10 x11) (@Fast.Paths.checkQueries R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11) := by
  unfold Paths.checkQueries Fast.Paths.checkQueries
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_eachFold
     | with_reducible apply sim_Paths_openTree | with_reducible apply sim_Paths_caps
     | with_reducible apply sim_Paths_batch | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
