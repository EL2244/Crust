import Aggregate.Kernel.Proof.Fast.InnerVerifier
import Aggregate.Kernel.Proof.Follows.Outer
import Aggregate.Kernel.Proof.Follows.Paths
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Fidelity.Transcript

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

structure SimParts {P G : Type} (Z Z' : Top.Parts R P G) : Prop where
  draw : SimT Z.draw Z'.draw
  r1 : ∀ a, SimT (Z.r1 a) (Z'.r1 a)
  link : ∀ a b c, SimT (Z.link a b c) (Z'.link a b c)
  rows : ∀ a b c d e f g, SimT (Z.rows a b c d e f g) (Z'.rows a b c d e f g)
  pushLinks : ∀ a b, SimT (Z.pushLinks a b) (Z'.pushLinks a b)
  linkEval : ∀ a b c d, Sim (Z.linkEval a b c d) (Z'.linkEval a b c d)
  boolean : ∀ a b c e e', (∀ x y z, Sim (e x y z) (e' x y z)) → SimT (Z.boolean a b c e) (Z'.boolean a b c e')
  opening : ∀ a b c d e, SimT (Z.opening a b c d e) (Z'.opening a b c d e)

theorem sim_Top_scopeT {O : Ops R} {x4 : Type} {x5 : T R x4} {x5' : T R x4} (hx5 : SimT x5 x5') :
    SimT (@Top.scopeT R _ _ O x4 x5) (@Fast.Top.scopeT R _ _ _ O x4 x5') := by
  unfold Top.scopeT Fast.Top.scopeT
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

theorem sim_Top_chalF {O : Ops R} :
    SimT (@Top.chalF R _ _ O) (@Fast.Top.chalF R _ _ _ O) := by
  unfold Top.chalF Fast.Top.chalF
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_squeeze
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_drawn {O : Ops R} :
    SimT (@Top.drawn R _ _ O) (@Fast.Top.drawn R _ _ _ O) := by
  unfold Top.drawn Fast.Top.drawn
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Top_chalF
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_readAB {O : Ops R} {x4 : Nat} {x5 : Nat} :
    SimT (@Top.readAB R _ _ O x4 x5) (@Fast.Top.readAB R _ _ _ O x4 x5) := by
  unfold Top.readAB Fast.Top.readAB
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Transcript_readKs | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Top_readDraw {O : Ops R} {x4 : Nat} {x5 : Nat} {x6 : Nat} :
    SimT (@Top.readDraw R _ _ O x4 x5 x6) (@Fast.Top.readDraw R _ _ _ O x4 x5 x6) := by
  unfold Top.readDraw Fast.Top.readDraw
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_grind
     | with_reducible apply sim_Top_drawn | with_reducible apply sim_Top_readAB
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_frontA {O : Ops R} {x4 : Top.Pins} :
    SimT (@Top.frontA R _ _ O x4) (@Fast.Top.frontA R _ _ _ O x4) := by
  unfold Top.frontA Fast.Top.frontA
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Transcript_grind | with_reducible apply sim_Top_drawn
     | with_reducible apply sim_Top_readDraw | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Top_query {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : List (List (Lc R))} {x7 : Nat} {x8 : Nat} {x9 : Lc R} :
    Sim (@Top.query R _ _ O x4 x5 x6 x7 x8 x9) (@Fast.Top.query R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Top.query Fast.Top.query
  try simp only [len_eq, eq_bitForms]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqK
     | with_reducible apply sim_and | with_reducible apply sim_combK
     | with_reducible apply sim_Paths_climbPath | with_reducible apply sim_Paths_selectCap
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_queryDraws {O : Ops R} {x4 : Top.Pins} :
    SimT (@Top.queryDraws R _ _ O x4) (@Fast.Top.queryDraws R _ _ _ O x4) := by
  unfold Top.queryDraws Fast.Top.queryDraws
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_chalK
     | with_reducible apply sim_Transcript_grind | with_reducible apply sim_Top_drawn
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_openings {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : List (List (Lc R))} {x7 : List (List (Lc R))} :
    Sim (@Top.openings R _ _ O x4 x5 x6 x7) (@Fast.Top.openings R _ _ _ O x4 x5 x6 x7) := by
  unfold Top.openings Fast.Top.openings
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_each
     | with_reducible apply sim_Top_query | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Top_registry {O : Ops R} {x4 : Top.Pins} :
    SimT (@Top.registry R _ _ O x4) (@Fast.Top.registry R _ _ _ O x4) := by
  unfold Top.registry Fast.Top.registry
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Top_readAB | with_reducible apply sim_Top_readDraw
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_readOracle {O : Ops R} {x4 : Top.Pins} {x5 : Nat} {x6 : Nat} :
    SimT (@Top.readOracle R _ _ O x4 x5 x6) (@Fast.Top.readOracle R _ _ _ O x4 x5 x6) := by
  unfold Top.readOracle Fast.Top.readOracle
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Transcript_readDigests | with_reducible apply sim_Transcript_chals
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_front {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : List (List (Lc R))} :
    SimT (@Top.front R _ _ O x4 x5 x6) (@Fast.Top.front R _ _ _ O x4 x5 x6) := by
  unfold Top.front Fast.Top.front
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Top_frontA
     | with_reducible apply sim_Top_queryDraws | with_reducible apply sim_Top_openings
     | with_reducible apply sim_Top_registry | with_reducible apply sim_Top_readOracle
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_counted {O : Ops R} {x4 : Top.Pins} {x5 : List (Lc R)} :
    Sim (@Top.counted R _ _ O x4 x5) (@Fast.Top.counted R _ _ _ O x4 x5) := by
  unfold Top.counted Fast.Top.counted
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_hintK
     | with_reducible apply sim_each | with_reducible apply sim_combK
     | with_reducible apply sim_scope | with_reducible apply sim_allBits
     | with_reducible apply sim_bits | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Top_statement {O : Ops R} :
    (@Fast.Top.statement R O) = (@Top.statement R O) := by
  first | rfl | (funext; unfold Fast.Top.statement Top.statement; try dsimp only)

theorem sim_Top_start {O : Ops R} {x4 : Top.Pins} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    SimT (@Top.start R _ _ O x4 x5 x6) (@Fast.Top.start R _ _ _ O x4 x5 x6) := by
  unfold Top.start Fast.Top.start
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_absorb
     | with_reducible apply sim_Transcript_readKs | with_reducible apply sim_Transcript_readCalls
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_readDigests
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Top_scopeT
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem eq_Top_region :
    (@Fast.Top.region R) = (@Top.region R) := by
  funext p items
  unfold Fast.Top.region
  cases h : inOrder p.clearEnd (items.zip p.clearAt) 0
  · rfl
  · exact (laid_eq [] p.clearEnd _ [] h).symm

theorem sim_Top_machine {O : Ops R} {x4 : Top.Pins} {x5 : Type} {x6 : Type} {x7 : Top.Parts R x5 x6} {x7' : Top.Parts R x5 x6} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} (hx7 : SimParts x7 x7') :
    SimT (@Top.machine R _ _ O x4 x5 x6 x7 x8 x9 x10 x11) (@Fast.Top.machine R _ _ _ O x4 x5 x6 x7' x8 x9 x10 x11) := by
  unfold Top.machine Fast.Top.machine
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_grind
     | with_reducible apply sim_Top_scopeT | with_reducible apply hx7
     | with_reducible apply hx7.draw | with_reducible apply hx7.r1 | with_reducible apply hx7.link
     | with_reducible apply hx7.rows | with_reducible apply hx7.pushLinks
     | with_reducible apply hx7.linkEval | with_reducible apply hx7.boolean
     | with_reducible apply hx7.opening | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem eq_Top_tablePoint {O : Ops R} :
    (@Fast.Top.tablePoint R O) = (@Top.tablePoint R O) := by
  delta Fast.Top.tablePoint Top.tablePoint
  try simp only [eq_bitForms]
  all_goals rfl

theorem eq_Top_wirePoint {O : Ops R} :
    (@Fast.Top.wirePoint R O) = (@Top.wirePoint R O) := by
  delta Fast.Top.wirePoint Top.wirePoint
  try simp only [eq_bitForms]
  all_goals rfl

theorem eq_Top_claimsOf {O : Ops R} :
    (@Fast.Top.claimsOf R O) = (@Top.claimsOf R O) := by
  delta Fast.Top.claimsOf Top.claimsOf
  try simp only [eq_Top_tablePoint, eq_Top_wirePoint]
  all_goals rfl

theorem sim_Top_steps {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : Type} {x7 : Type} {x8 : Top.Parts R x6 x7} {x8' : Top.Parts R x6 x7} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} {x12 : List (Lc R)} {x13 : List (Lc R)} {x14 : Lc R} {x15 : List (Lc R)} (hx8 : SimParts x8 x8') :
    SimT (@Top.steps R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15) (@Fast.Top.steps R _ _ _ O x4 x5 x6 x7 x8' x9 x10 x11 x12 x13 x14 x15) := by
  unfold Top.steps Fast.Top.steps
  try simp only [len_eq, eq_Paths_digestsOf, eq_Top_statement, eq_Top_region]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_Transcript_boundary | with_reducible apply sim_Top_scopeT
     | with_reducible apply sim_Top_readOracle | with_reducible apply sim_Top_front
     | with_reducible apply sim_Top_start | with_reducible apply sim_Top_machine
     | with_reducible apply hx8 | with_reducible apply hx8.draw | with_reducible apply hx8.r1
     | with_reducible apply hx8.link | with_reducible apply hx8.rows
     | with_reducible apply hx8.pushLinks | with_reducible apply hx8.linkEval
     | with_reducible apply hx8.boolean | with_reducible apply hx8.opening
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_run {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : Type} {x7 : Type} {x8 : Top.Parts R x6 x7} {x8' : Top.Parts R x6 x7} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} {x12 : List (Lc R)} (hx8 : SimParts x8 x8') :
    Sim (@Top.run R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Fast.Top.run R _ _ _ O x4 x5 x6 x7 x8' x9 x10 x11 x12) := by
  unfold Top.run Fast.Top.run
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_need
     | with_reducible apply sim_Transcript_newConst | with_reducible apply sim_Top_counted
     | with_reducible apply sim_Top_steps | with_reducible apply hx8 | with_reducible apply hx8.draw
     | with_reducible apply hx8.r1 | with_reducible apply hx8.link | with_reducible apply hx8.rows
     | with_reducible apply hx8.pushLinks | with_reducible apply hx8.linkEval
     | with_reducible apply hx8.boolean | with_reducible apply hx8.opening
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Top_verify {O : Ops R} {x4 : Nat → Lc R} {x5 : Top.Pins} {x6 : Type} {x7 : Type} {x8 : Top.Parts R x6 x7} {x8' : Top.Parts R x6 x7} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} {x12 : List (Lc R)} (hx8 : SimParts x8 x8') :
    Sim (@Top.verify R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Fast.Top.verify R _ _ _ O x4 x5 x6 x7 x8' x9 x10 x11 x12) := by
  unfold Top.verify Fast.Top.verify
  try simp only [len_eq, eq_Top_claimsOf]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Top_run
     | with_reducible apply hx8 | with_reducible apply hx8.draw | with_reducible apply hx8.r1
     | with_reducible apply hx8.link | with_reducible apply hx8.rows
     | with_reducible apply hx8.pushLinks | with_reducible apply hx8.linkEval
     | with_reducible apply hx8.boolean | with_reducible apply hx8.opening
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

end Aggregate.Iop.Fidelity.Kernel
