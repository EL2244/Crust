import Aggregate.Kernel.Proof.Fast.ModRecorder
import Aggregate.Kernel.Proof.Follows.Fold
import Aggregate.Kernel.Proof.Follows.Whole
open Aggregate.Iop.Fidelity.Fast Aggregate.Iop.Mod.Fidelity

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R]

theorem sim_Mod_Link_point {O : Ops R} {x4 : Lc R} {x5 : Nat} :
    Sim (@Mod.Fidelity.Link.point R _ _ O x4 x5) (@Mod.Link.point R _ _ _ O x4 x5) := by
  unfold Mod.Fidelity.Link.point Mod.Link.point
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

theorem sim_Mod_Link_value {O : Ops R} {x4 : List (Lc R)} {x5 : Link.Point R} :
    Sim (@Mod.Fidelity.Link.value R _ _ O x4 x5) (@Mod.Link.value R _ _ _ O x4 x5) := by
  unfold Mod.Fidelity.Link.value Mod.Link.value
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

theorem sim_Mod_Link_pushLinks {O : Ops R} {x4 : Nat} {x5 : Top.BitClaim R} {x6 : List (Lc R)} :
    SimT (@Mod.Fidelity.Link.pushLinks R _ _ O x4 x5 x6) (@Mod.Link.pushLinks R _ _ _ O x4 x5 x6) := by
  unfold Mod.Fidelity.Link.pushLinks Mod.Link.pushLinks
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Mod_Link_point | with_reducible apply sim_Mod_Link_value
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Mod_Link_weight {O : Ops R} {x4 : Link.Point R} {x5 : List (Lc R)} {x6 : List (Lc R)} :
    Sim (@Mod.Fidelity.Link.weight R _ _ O x4 x5 x6) (@Mod.Link.weight R _ _ _ O x4 x5 x6) := by
  unfold Mod.Fidelity.Link.weight Mod.Link.weight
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

theorem sim_Mod_Link_linkEval {O : Ops R} {x4 : Link.Point R} {x5 : List (Lc R)} {x6 : List (Lc R)} {x7 : List (Lc R)} :
    Sim (@Mod.Fidelity.Link.linkEval R _ _ O x4 x5 x6 x7) (@Mod.Link.linkEval R _ _ _ O x4 x5 x6 x7) := by
  unfold Mod.Fidelity.Link.linkEval Mod.Link.linkEval
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_eqEval
     | with_reducible apply sim_Mod_Link_weight | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Mod_Rows_rankStart {O : Ops R} {x4 : Rows.Shape} {x5 : Nat} {x6 : Lc R} {x7 : List (Lc R)} {x8 : List (Lc R)} :
    Sim (@Mod.Fidelity.Rows.rankStart R _ _ O x4 x5 x6 x7 x8) (@Mod.Rows.rankStart R _ _ _ O x4 x5 x6 x7 x8) := by
  unfold Mod.Fidelity.Rows.rankStart Mod.Rows.rankStart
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

theorem sim_Mod_Rows_prefixSum {O : Ops R} {x4 : Nat} {x5 : List (Lc R)} {x6 : Lc R} {x7 : List (Lc R)} :
    Sim (@Mod.Fidelity.Rows.prefixSum R _ _ O x4 x5 x6 x7) (@Mod.Rows.prefixSum R _ _ _ O x4 x5 x6 x7) := by
  unfold Mod.Fidelity.Rows.prefixSum Mod.Rows.prefixSum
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

theorem sim_Mod_Rows_rankEnd {O : Ops R} {x4 : Nat} {x5 : Lc R} {x6 : Lc R} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} {x10 : Lc R} {x11 : List (Lc R)} {x12 : Tree.Pt R} :
    Sim (@Mod.Fidelity.Rows.rankEnd R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Mod.Rows.rankEnd R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) := by
  unfold Mod.Fidelity.Rows.rankEnd Mod.Rows.rankEnd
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
     | with_reducible apply sim_Mod_Rows_prefixSum | with_reducible apply_assumption -exfalso -symm
     | split | with_reducible apply SimT.run | apply SimT.mk

theorem sim_Mod_Rows_r7 {O : Ops R} {x4 : Rows.Shape} {x5 : Nat} {x6 : Lc R} {x7 : Lc R} {x8 : List (Lc R)} {x9 : List (Lc R)} :
    SimT (@Mod.Fidelity.Rows.r7 R _ _ O x4 x5 x6 x7 x8 x9) (@Mod.Rows.r7 R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold Mod.Fidelity.Rows.r7 Mod.Rows.r7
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
     | with_reducible apply sim_Mod_Rows_rankStart | with_reducible apply sim_Mod_Rows_rankEnd
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Mod_Rows_rows {O : Ops R} {x4 : Rows.Shape} {x5 : Nat} {x6 : Top.Chal R} {x7 : Top.B2 R} {x8 : Top.GClaims R} {x9 : List (Lc R)} {x10 : List (Lc R)} {x11 : List (Lc R)} {x12 : List (Lc R)} :
    SimT (@Mod.Fidelity.Rows.rows R _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) (@Mod.Rows.rows R _ _ _ O x4 x5 x6 x7 x8 x9 x10 x11 x12) := by
  unfold Mod.Fidelity.Rows.rows Mod.Rows.rows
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
     | with_reducible apply sim_Rows_r6 | with_reducible apply sim_Rows_lastClaims
     | with_reducible apply sim_Mod_Rows_r7 | with_reducible apply_assumption -exfalso -symm | split
     | with_reducible apply SimT.run | apply SimT.mk

theorem SimParts.swap {P G : Type} {Z Z' : Top.Parts R P G} (h : SimParts Z Z') {r r' p p' l l'} (hr : ∀ a b c d e f g, SimT (r a b c d e f g) (r' a b c d e f g))
    (hp : ∀ a b, SimT (p a b) (p' a b)) (hl : ∀ (a : P) b c d, Sim (l a b c d) (l' a b c d)) :
    SimParts { Z with rows := r, pushLinks := p, linkEval := l } { Z' with rows := r', pushLinks := p', linkEval := l' } :=
  ⟨h.draw, h.r1, h.link, hr, hp, hl, h.boolean, h.opening⟩

theorem sim_Mod_parts {O : Ops R} {lb : R → Nat → R} {c : Pins.Cls} :
    SimParts (Mod.Fidelity.All.parts O lb c) (Mod.All.parts O lb c) :=
  (sim_parts (O := O) (lb := lb) (c := c) (e := true)).swap
    (r := Mod.Fidelity.Rows.rows O c.rows 6) (r' := Mod.Rows.rows O c.rows 6)
    (p := Mod.Fidelity.Link.pushLinks O c.n) (p' := Mod.Link.pushLinks O c.n)
    (l := Mod.Fidelity.Link.linkEval O) (l' := Mod.Link.linkEval O) (fun _ _ _ _ _ _ _ => sim_Mod_Rows_rows) (fun _ _ => sim_Mod_Link_pushLinks)
    fun _ _ _ _ => sim_Mod_Link_linkEval

theorem sim_Mod_All_verify {O : Ops R} {x4 : R → Nat → R} {x5 : All.Circuit} {x6 : Nat} {x7 : List (Lc R)} {x8 : List (Lc R)} {x9 : List (Lc R)} :
    Sim (@All.verify R _ _ O x4 x5 x6 x7 x8 x9) (@Mod.All.verify R _ _ _ O x4 x5 x6 x7 x8 x9) := by
  unfold All.verify Mod.All.verify; simp only [eq_salt]; exact sim_Top_verify sim_Mod_parts

theorem sim_Mod_All_whole {O : Ops R} {x4 : R → Nat → R} {x5 : All.Circuit} :
    Sim (@All.whole R _ _ O x4 x5) (@Mod.All.whole R _ _ _ O x4 x5) := by
  unfold All.whole Mod.All.whole
  try simp only [len_eq]
  try dsimp only
  repeat' first
     | intro _ | with_reducible assumption | with_reducible apply Sim.pure
     | with_reducible apply SimT.pure | with_reducible apply Sim.bind
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply Sim.ite | with_reducible apply SimT.ite | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply SimT.seqT
     | with_reducible apply SimT.turnsT | with_reducible apply sim_outerRows
     | with_reducible apply sim_Fold_fold | with_reducible apply sim_Mod_All_verify
     | with_reducible apply_assumption -exfalso -symm | split | with_reducible apply SimT.run
     | apply SimT.mk

theorem sim_Mod_recording_any (O : Ops R) (lb : R → Nat → R) (b : Nat) (h : (Mod.All.recording O lb b).bad = false) :
    Ctl (All.recording O lb b) (Mod.All.recording O lb b) ∧ OkR (All.recording O lb b) := by
  have o : OkR ({} : Sh R) := ⟨rfl, nofun, nofun, nofun, nofun, nofun, nofun⟩
  unfold Mod.All.recording at h ⊢
  unfold All.recording
  revert h
  generalize Mod.Fidelity.All.circuitOf b = z
  match z with
  | some x => exact fun h => ((sim_Mod_All_whole (x5 := x)).step _ _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ o h).2
  | none => exact fun h => nomatch h

end Aggregate.Iop.Fidelity.Kernel
