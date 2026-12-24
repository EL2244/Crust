import Aggregate.Kernel.Proof.Fast.Paths
import Aggregate.Kernel.Proof.Fast.Trees
import Aggregate.Kernel.Proof.Follows.Gadgets
import Aggregate.Kernel.Proof.Follows.Transcript
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Fast.Tree Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_Tree_halve {O : Ops R} {x3 : List (Lc R)} {x4 : Lc R} :
    Sim (@Tree.halve R _ O x3 x4) (@Fast.Tree.halve R _ _ O x3 x4) := by
  unfold Tree.halve Fast.Tree.halve
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_mle {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} :
    Sim (@Tree.mle R _ O x3 x4) (@Fast.Tree.mle R _ _ O x3 x4) := by
  unfold Tree.mle Fast.Tree.mle
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_halve
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_next {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} :
    Sim (@Tree.next R _ O x3 x4 x5 x6 x7) (@Fast.Tree.next R _ _ O x3 x4 x5 x6 x7) := by
  unfold Tree.next Fast.Tree.next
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

theorem sim_Tree_rise {O : Ops R} {x3 : Lc R} {x4 : List (Lc R)} :
    Sim (@Tree.rise R _ O x3 x4) (@Fast.Tree.rise R _ _ O x3 x4) := by
  unfold Tree.rise Fast.Tree.rise
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_empty :
    Sim (@Tree.empty R) (@Fast.Tree.empty R _) := by
  unfold Tree.empty Fast.Tree.empty
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_join4 {O : Ops R} {x3 : Lc R} {x4 : Lc R} {x5 : Lc R} {x6 : Lc R} {x7 : Lc R} {x8 : Lc R} {x9 : Lc R} :
    Sim (@Tree.join4 R _ O x3 x4 x5 x6 x7 x8 x9) (@Fast.Tree.join4 R _ _ O x3 x4 x5 x6 x7 x8 x9) := by
  unfold Tree.join4 Fast.Tree.join4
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

theorem sim_Tree_eqRound {O : Ops R} {x4 : Bool} {x5 : Lc R} {x6 : Lc R} :
    SimT (@Tree.eqRound R _ _ O x4 x5 x6) (@Fast.Tree.eqRound R _ _ _ O x4 x5 x6) := by
  unfold Tree.eqRound Fast.Tree.eqRound
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Tree_next | with_reducible apply sim_Tree_empty
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_layerEnd {O : Ops R} {x4 : Lc R} :
    SimT (@Tree.layerEnd R _ _ O x4) (@Fast.Tree.layerEnd R _ _ _ O x4) := by
  unfold Tree.layerEnd Fast.Tree.layerEnd
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Tree_next
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_eqRoundD {O : Ops R} {x4 : Nat} {x5 : Bool} {x6 : Lc R} {x7 : Lc R} :
    SimT (@Tree.eqRoundD R _ _ O x4 x5 x6 x7) (@Fast.Tree.eqRoundD R _ _ _ O x4 x5 x6 x7) := by
  unfold Tree.eqRoundD Fast.Tree.eqRoundD
  try simp only [len_eq, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Tree_next
     | with_reducible apply sim_Tree_rise | with_reducible apply sim_Tree_empty
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_plainRound {O : Ops R} {x4 : Lc R} :
    SimT (@Tree.plainRound R _ _ O x4) (@Fast.Tree.plainRound R _ _ _ O x4) := by
  unfold Tree.plainRound Fast.Tree.plainRound
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_nextClaim
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_chal
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_polyRound {O : Ops R} {x4 : Nat} {x5 : Lc R} :
    SimT (@Tree.polyRound R _ _ O x4 x5) (@Fast.Tree.polyRound R _ _ _ O x4 x5) := by
  unfold Tree.polyRound Fast.Tree.polyRound
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mulAdd
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_quadRows {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} {x5 : Lc R} :
    Sim (@Tree.quadRows R _ O x3 x4 x5) (@Fast.Tree.quadRows R _ _ O x3 x4 x5) := by
  unfold Tree.quadRows Fast.Tree.quadRows
  try simp only [len_eq, eq_sum]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mul | with_reducible apply sim_Tree_join4
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_quadEnd {O : Ops R} {x4 : Lc R} :
    SimT (@Tree.quadEnd R _ _ O x4) (@Fast.Tree.quadEnd R _ _ _ O x4) := by
  unfold Tree.quadEnd Fast.Tree.quadEnd
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Tree_quadRows
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_along {O : Ops R} {x4 : Lc R → Lc R → T R (Lc R × Lc R)} {x4' : Lc R → Lc R → T R (Lc R × Lc R)} {x5 : List Nat} {x6 : Lc R × Tree.Pt R} (hx4 : ∀ y0 y1, SimT (x4 y0 y1) (x4' y0 y1)) :
    SimT (@Tree.along R _ _ O x4 x5 x6) (@Fast.Tree.along R _ _ _ O x4' x5 x6) := by
  fun_induction Tree.along O x4 x5 x6
  all_goals
    unfold Fast.Tree.along
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx4
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Tree_closed {O : Ops R} {x4 : Type} {x5 : T R x4} {x5' : T R x4} (hx5 : SimT x5 x5') :
    SimT (@Tree.closed R _ _ O x4 x5) (@Fast.Tree.closed R _ _ _ O x4 x5') := by
  unfold Tree.closed Fast.Tree.closed
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush | with_reducible apply hx5
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_eqRoundsD {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Lc R × Tree.Pt R} :
    SimT (@Tree.eqRoundsD R _ _ O x4 x5 x6) (@Fast.Tree.eqRoundsD R _ _ _ O x4 x5 x6) := by
  unfold Tree.eqRoundsD Fast.Tree.eqRoundsD
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_eqRoundD
     | with_reducible apply sim_Tree_along | with_reducible apply sim_Tree_closed
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_plainRounds {O : Ops R} {x4 : Nat} {x5 : Lc R} :
    SimT (@Tree.plainRounds R _ _ O x4 x5) (@Fast.Tree.plainRounds R _ _ _ O x4 x5) := by
  unfold Tree.plainRounds Fast.Tree.plainRounds
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_plainRound
     | with_reducible apply sim_Tree_along | with_reducible apply sim_Tree_closed
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_layer {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Tree.layer R _ _ O x4 x5 x6 x7) (@Fast.Tree.layer R _ _ _ O x4 x5 x6 x7) := by
  unfold Tree.layer Fast.Tree.layer
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_Tree_eqRound | with_reducible apply sim_Tree_layerEnd
     | with_reducible apply sim_Tree_eqRoundD | with_reducible apply sim_Tree_quadEnd
     | with_reducible apply sim_Tree_along | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Tree_layersFrom {O : Ops R} {x4 : Nat} {x5 : List Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Tree.layersFrom R _ _ O x4 x5 x6 x7) (@Fast.Tree.layersFrom R _ _ _ O x4 x5 x6 x7) := by
  fun_induction Tree.layersFrom O x4 x5 x6 x7
  all_goals
    unfold Fast.Tree.layersFrom
    try simp +zetaDelta only [*, if_true, if_false, ↓reduceIte]
    repeat' first
       | intro _ | with_reducible assumption | with_reducible apply Sim.pure
       | with_reducible apply SimT.pure | with_reducible apply Sim.bind
       | with_reducible apply SimT.bind | with_reducible apply SimT.lift
       | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
       | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
       | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_layer
       | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
       | apply SimT.mk

theorem sim_Tree_dense {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Tree.dense R _ _ O x4 x5 x6 x7) (@Fast.Tree.dense R _ _ _ O x4 x5 x6 x7) := by
  unfold Tree.dense Fast.Tree.dense
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_closed
     | with_reducible apply sim_Tree_layersFrom | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Tree_botRows {O : Ops R} {x3 : Tree.Pt R} {x4 : List (Lc R)} {x5 : Lc R} {x6 : Lc R} :
    Sim (@Tree.botRows R _ O x3 x4 x5 x6) (@Fast.Tree.botRows R _ _ O x3 x4 x5 x6) := by
  unfold Tree.botRows Fast.Tree.botRows
  try simp only [len_eq, eq_add, eq_compl]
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

theorem sim_Tree_bot {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Lc R × Tree.Pt R} :
    SimT (@Tree.bot R _ _ O x4 x5 x6) (@Fast.Tree.bot R _ _ _ O x4 x5 x6) := by
  unfold Tree.bot Fast.Tree.bot
  try simp only [len_eq, eq_add, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_assertMul | with_reducible apply sim_prod
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Tree_mle
     | with_reducible apply sim_Tree_eqRound | with_reducible apply sim_Tree_layerEnd
     | with_reducible apply sim_Tree_along | with_reducible apply sim_Tree_closed
     | with_reducible apply sim_Tree_plainRounds | with_reducible apply sim_Tree_botRows
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Tree_tree4 {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} {x7 : Lc R × Tree.Pt R} :
    SimT (@Tree.tree4 R _ _ O x4 x5 x6 x7) (@Fast.Tree.tree4 R _ _ _ O x4 x5 x6 x7) := by
  unfold Tree.tree4 Fast.Tree.tree4
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Tree_dense
     | with_reducible apply sim_Tree_bot | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
