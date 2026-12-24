import Aggregate.Kernel.Proof.Fast.Opening
import Aggregate.Kernel.Proof.Follows.Paths
open Aggregate.Iop.Fidelity.Fast.Opening Aggregate.Iop.Fidelity.Opening Aggregate.Iop.Fidelity.Paths

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem eq_Opening_capOf {x0 : Type} :
    (@Fast.Opening.capOf x0) = (@Opening.capOf x0) := by
  delta Fast.Opening.capOf Opening.capOf
  try simp only [eq_Paths_digestsOf]
  all_goals rfl

theorem sim_Opening_batch {O : Ops R} {x4 : Lc R} {x5 : List (Lc R)} :
    Sim (@Opening.batch R _ _ O x4 x5) (@Fast.Opening.batch R _ _ _ O x4 x5) := by
  unfold Opening.batch Fast.Opening.batch
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_mulAdd | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_low {O : Ops R} {x4 : List (Lc R)} :
    Sim (@Opening.low R _ _ O x4) (@Fast.Opening.low R _ _ _ O x4) := by
  unfold Opening.low Fast.Opening.low
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqFirst
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_switch {O : Ops R} {x4 : Sched} {x5 : Nat} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    SimT (@Opening.switch R _ _ O x4 x5 x6 x7) (@Fast.Opening.switch R _ _ _ O x4 x5 x6 x7) := by
  unfold Opening.switch Fast.Opening.switch
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_rsTarget | with_reducible apply sim_Transcript_chals
     | with_reducible apply sim_Paths_plain | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_aligned {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : Lc R} :
    Sim (@Opening.aligned R _ _ O x4 x5 x6) (@Fast.Opening.aligned R _ _ _ O x4 x5 x6) := by
  unfold Opening.aligned Fast.Opening.aligned
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertEq
     | with_reducible apply sim_Paths_foldListWith | with_reducible apply sim_Opening_low
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_reduce0 {O : Ops R} {x4 : Sched} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : Lc R} :
    SimT (@Opening.reduce0 R _ _ O x4 x5 x6 x7 x8) (@Fast.Opening.reduce0 R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Opening.reduce0 Fast.Opening.reduce0
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_need | with_reducible apply sim_Transcript_readList
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Opening_switch
     | with_reducible apply sim_Opening_aligned | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_tabled {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : Top.Weights R} :
    Sim (@Opening.tabled R _ _ O x4 x5 x6) (@Fast.Opening.tabled R _ _ _ O x4 x5 x6) := by
  unfold Opening.tabled Fast.Opening.tabled
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_foldListWith
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_tables {O : Ops R} {x4 : List (Lc R)} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : Top.PcsClaim R} :
    Sim (@Opening.tables R _ _ O x4 x5 x6 x7 x8) (@Fast.Opening.tables R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Opening.tables Fast.Opening.tables
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_prod
     | with_reducible apply sim_Opening_tabled | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_factorAt {O : Ops R} {x3 : List (Lc R)} {x4 : Nat} {x5 : Option (Lc R) × Option (List (Lc R))} :
    Sim (@Opening.factorAt R _ O x3 x4 x5) (@Fast.Opening.factorAt R _ _ O x3 x4 x5) := by
  unfold Opening.factorAt Fast.Opening.factorAt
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

theorem sim_Opening_factors {O : Ops R} {x4 : List (Lc R)} {x5 : List (Option (List (Lc R)))} {x6 : List (Option (Lc R))} :
    Sim (@Opening.factors R _ _ O x4 x5 x6) (@Fast.Opening.factors R _ _ _ O x4 x5 x6) := by
  unfold Opening.factors Fast.Opening.factors
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eachFold
     | with_reducible apply sim_Opening_factorAt | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_alignment {O : Ops R} {x4 : Lc R} {x5 : Lc R} {x6 : List (Lc R)} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : List (Top.PcsClaim R)} :
    Sim (@Opening.alignment R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Opening.alignment R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Opening.alignment Fast.Opening.alignment
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_assertMul | with_reducible apply sim_each
     | with_reducible apply sim_need | with_reducible apply sim_Paths_foldListWith
     | with_reducible apply sim_Opening_batch | with_reducible apply sim_Opening_low
     | with_reducible apply sim_Opening_tables | with_reducible apply sim_Opening_factors
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_reduce1 {O : Ops R} {x4 : Sched} {x5 : List (Top.PcsClaim R)} :
    SimT (@Opening.reduce1 R _ _ O x4 x5) (@Fast.Opening.reduce1 R _ _ _ O x4 x5) := by
  unfold Opening.reduce1 Fast.Opening.reduce1
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_Transcript_readList | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Paths_plain | with_reducible apply sim_Opening_batch
     | with_reducible apply sim_Opening_switch | with_reducible apply sim_Opening_alignment
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_term {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} {x5 : Nat} {x6 : Nat} :
    Sim (@Opening.term R _ O x3 x4 x5 x6) (@Fast.Opening.term R _ _ O x3 x4 x5 x6) := by
  unfold Opening.term Fast.Opening.term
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

theorem sim_Opening_rung {O : Ops R} {x3 : List (Lc R)} {x4 : List (Lc R)} {x5 : Nat} {x6 : Nat} {x7 : Nat} {x8 : List (Hx R)} {x9 : List (Hx R)} {x10 : List (Lc R)} :
    Sim (@Opening.rung R _ O x3 x4 x5 x6 x7 x8 x9 x10) (@Fast.Opening.rung R _ _ O x3 x4 x5 x6 x7 x8 x9 x10) := by
  unfold Opening.rung Fast.Opening.rung
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Opening_term
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_ladders {O : Ops R} {x4 : Red R} {x5 : Red R} {x6 : Nat} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} :
    Sim (@Opening.ladders R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.Opening.ladders R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Opening.ladders Fast.Opening.ladders
  try simp only [len_eq, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_each | with_reducible apply sim_eachFold
     | with_reducible apply sim_fix | with_reducible apply sim_sqrtHint
     | with_reducible apply sim_horner | with_reducible apply sim_Opening_rung
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_drawn {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} :
    SimT (@Opening.drawn R _ _ O x4 x5 x6) (@Fast.Opening.drawn R _ _ _ O x4 x5 x6) := by
  unfold Opening.drawn Fast.Opening.drawn
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Transcript_chalK
     | with_reducible apply sim_Transcript_grind | with_reducible apply sim_Paths_readRound
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_commit {O : Ops R} {x4 : Lvl} {x5 : Nat} {x6 : Nat} {x7 : Nat} :
    SimT (@Opening.commit R _ _ O x4 x5 x6 x7) (@Fast.Opening.commit R _ _ _ O x4 x5 x6 x7) := by
  unfold Opening.commit Fast.Opening.commit
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_readDigests | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Opening_drawn | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_tape {O : Ops R} {x4 : Sched} :
    SimT (@Opening.tape R _ _ O x4) (@Fast.Opening.tape R _ _ _ O x4) := by
  unfold Opening.tape Fast.Opening.tape
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_Transcript_readList | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Opening_drawn | with_reducible apply sim_Opening_commit
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_Opening_querySet {O : Ops R} :
    (@Fast.Opening.querySet R O) = (@Opening.querySet R O) := by
  first | rfl | (funext; unfold Fast.Opening.querySet Opening.querySet; try dsimp only)

theorem sim_Opening_weights {O : Ops R} {x4 : Grp} {x5 : List (Lc R)} :
    Sim (@Opening.weights R _ _ O x4 x5) (@Fast.Opening.weights R _ _ _ O x4 x5) := by
  unfold Opening.weights Fast.Opening.weights
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_eqFirst | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Opening_groupSet {O : Ops R} :
    (@Fast.Opening.groupSet R O) = (@Opening.groupSet R O) := by
  delta Fast.Opening.groupSet Opening.groupSet
  try simp only [eq_Opening_capOf, eq_Opening_querySet]
  all_goals rfl

theorem eq_Opening_levelSet {O : Ops R} :
    (@Fast.Opening.levelSet R O) = (@Opening.levelSet R O) := by
  delta Fast.Opening.levelSet Opening.levelSet
  try simp only [eq_Opening_capOf, eq_Opening_querySet]
  all_goals rfl

theorem sim_Opening_high {O : Ops R} {x3 : Bool} {x4 : Lc R} {x5 : List (Lc R)} :
    Sim (@Opening.high R _ O x3 x4 x5) (@Fast.Opening.high R _ _ O x3 x4 x5) := by
  unfold Opening.high Fast.Opening.high
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqTabScaled
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_sample {O : Ops R} {x4 : Lc R} {x5 : List (Lc R)} :
    Sim (@Opening.sample R _ _ O x4 x5) (@Fast.Opening.sample R _ _ _ O x4 x5) := by
  unfold Opening.sample Fast.Opening.sample
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_scope
     | with_reducible apply sim_mul | with_reducible apply sim_sq
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_sampled {O : Ops R} {x4 : Commit R} {x5 : List (Lc R)} {x6 : Lc R} {x7 : Lc R} :
    Sim (@Opening.sampled R _ _ O x4 x5 x6 x7) (@Fast.Opening.sampled R _ _ _ O x4 x5 x6 x7) := by
  unfold Opening.sampled Fast.Opening.sampled
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_mul
     | with_reducible apply sim_Opening_sample | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_claims {O : Ops R} {x4 : List (Lc R × Lc R × Lc R)} {x5 : Lc R} {x6 : Lc R} :
    Sim (@Opening.claims R _ _ O x4 x5 x6) (@Fast.Opening.claims R _ _ _ O x4 x5 x6) := by
  unfold Opening.claims Fast.Opening.claims
  try simp only [len_eq, eq_add]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_nextClaim | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_fixed {O : Ops R} {x4 : Tape R} {x5 : Red R} {x6 : Red R} :
    Sim (@Opening.fixed R _ _ O x4 x5 x6) (@Fast.Opening.fixed R _ _ _ O x4 x5 x6) := by
  unfold Opening.fixed Fast.Opening.fixed
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_fix | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_scales {O : Ops R} {x4 : Fixed R} {x5 : List (Lc R)} :
    Sim (@Opening.scales R _ _ O x4 x5) (@Fast.Opening.scales R _ _ _ O x4 x5) := by
  unfold Opening.scales Fast.Opening.scales
  try simp only [len_eq, eq_compl]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_scope | with_reducible apply sim_mul | with_reducible apply sim_inv
     | with_reducible apply sim_Paths_foldListWith | with_reducible apply sim_Opening_low
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_bound {O : Ops R} {x4 : List (Lc R)} {x5 : List (List (Lc R))} {x6 : List (QuerySet R)} :
    Sim (@Opening.bound R _ _ O x4 x5 x6) (@Fast.Opening.bound R _ _ _ O x4 x5 x6) := by
  unfold Opening.bound Fast.Opening.bound
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Paths_bindIndex
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_oneSet {O : Ops R} {x4 : Nat → Lc R} {x5 : Sched} {x6 : QuerySet R} {x7 : Bool} {x8 : Lc R} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} {x12 : Drawn R} :
    Sim (@Opening.oneSet R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Fast.Opening.oneSet R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) := by
  unfold Opening.oneSet Fast.Opening.oneSet
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_Paths_checkQueries | with_reducible apply sim_Opening_high
     | with_reducible apply sim_Opening_bound | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Opening_twoSets {O : Ops R} {x4 : Nat → Lc R} {x5 : Sched} {x6 : QuerySet R} {x7 : QuerySet R} {x8 : Fixed R} {x9 : Scales R} {x10 : Drawn R} :
    Sim (@Opening.twoSets R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Opening.twoSets R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Opening.twoSets Fast.Opening.twoSets
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_mul | with_reducible apply sim_Paths_checkQueries
     | with_reducible apply sim_Opening_high | with_reducible apply sim_Opening_bound
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_closing {O : Ops R} {x4 : Nat → Lc R} {x5 : Sched} {x6 : List (Lc R)} {x7 : List (List (Lc R))} {x8 : Red R} {x9 : Red R} {x10 : Tape R} :
    Sim (@Opening.closing R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Opening.closing R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Opening.closing Fast.Opening.closing
  try simp only [len_eq, eq_add, eq_compl, eq_Opening_groupSet, eq_Opening_levelSet]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_assertMul
     | with_reducible apply sim_mul | with_reducible apply sim_prod
     | with_reducible apply sim_Opening_ladders | with_reducible apply sim_Opening_weights
     | with_reducible apply sim_Opening_sampled | with_reducible apply sim_Opening_claims
     | with_reducible apply sim_Opening_fixed | with_reducible apply sim_Opening_scales
     | with_reducible apply sim_Opening_oneSet | with_reducible apply sim_Opening_twoSets
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Opening_verify {O : Ops R} {x4 : Nat → Lc R} {x5 : Sched} {x6 : List (Lc R)} {x7 : Top.PcsClaim R} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : List (Top.PcsClaim R)} :
    SimT (@Opening.verify R _ _ O x4 x5 x6 x7 x8 x9 x10) (@Fast.Opening.verify R _ _ _ O x4 x5 x6 x7 x8 x9 x10) := by
  unfold Opening.verify Fast.Opening.verify
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_flush
     | with_reducible apply sim_need | with_reducible apply sim_Opening_reduce0
     | with_reducible apply sim_Opening_reduce1 | with_reducible apply sim_Opening_tape
     | with_reducible apply sim_Opening_closing | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
