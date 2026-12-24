import Aggregate.Kernel.Proof.Fast.AnyRecorder
import Aggregate.Kernel.Proof.Follows.AnyBool
import Aggregate.Kernel.Proof.Follows.AnyInner
import Aggregate.Kernel.Proof.Follows.AnyLink
import Aggregate.Kernel.Proof.Follows.Fold
import Aggregate.Kernel.Proof.Follows.Whole

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R}

theorem sim_Rows_Any_r1End {S ch claim pt v} :
    Sim (Rows.Any.r1End O S ch claim pt v)
      (Fast.Rows.Any.r1End O S ch claim pt v) := by
  unfold Rows.Any.r1End Fast.Rows.Any.r1End
  simp only [eq_Rows_notsOn, eq_add, eq_one, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply sim_mulAdd | with_reducible apply sim_eqAt | with_reducible apply sim_mul
     | with_reducible apply sim_eqEval | with_reducible apply sim_assertMul

theorem sim_Rows_Any_r1 {S ch} :
    SimT (Rows.Any.r1 O S ch)
      (Fast.Rows.Any.r1 O S ch) := by
  unfold Rows.Any.r1 Fast.Rows.Any.r1
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Tree_polyRound | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Rows_Any_r1End

theorem sim_Rows_Any_closedPart {S x pc} :
    Sim (Rows.Any.closedPart O S x pc)
      (Fast.Rows.Any.closedPart O S x pc) := by
  unfold Rows.Any.closedPart Fast.Rows.Any.closedPart
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rows_closedPart | with_reducible apply sim_Rows_blk

theorem sim_Rows_Any_r2End {S x half lam claim pc v} :
    Sim (Rows.Any.r2End O S x half lam claim pc v)
      (Fast.Rows.Any.r2End O S x half lam claim pc v) := by
  unfold Rows.Any.r2End Fast.Rows.Any.r2End
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rows_Any_closedPart | with_reducible apply sim_Rows_sameHalf
     | with_reducible apply sim_mulAdd | with_reducible apply sim_assertMul

theorem sim_Rows_Any_r2 {S x lt} :
    SimT (Rows.Any.r2 O S x lt)
      (Fast.Rows.Any.r2 O S x lt) := by
  unfold Rows.Any.r2 Fast.Rows.Any.r2
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Rows_denseChal
     | with_reducible apply sim_Rows_r2Start | with_reducible apply sim_Rows_rounds
     | with_reducible apply sim_Tree_plainRound | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Rows_Any_r2End

theorem sim_Rows_Any_basesEnd {S x gp gk ga xp pk lam claim px v} :
    Sim (Rows.Any.basesEnd O S x gp gk ga xp pk lam claim px v)
      (Fast.Rows.Any.basesEnd O S x gp gk ga xp pk lam claim px v) := by
  unfold Rows.Any.basesEnd Fast.Rows.Any.basesEnd
  simp only [eq_Rows_extend]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Rows_sameHalf | with_reducible apply sim_eachFold
     | with_reducible apply sim_eqEval | with_reducible apply sim_Rows_power
     | with_reducible apply sim_assertMul

theorem sim_Rows_Any_r45 {S b g c} :
    SimT (Rows.Any.r45 O S b g c)
      (Fast.Rows.Any.r45 O S b g c) := by
  unfold Rows.Any.r45 Fast.Rows.Any.r45
  simp only [eq_Rows_nots, eq_compl]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.turns
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Rows_limbClaim
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Rows_power
     | with_reducible apply sim_Rows_rounds | with_reducible apply sim_Tree_plainRound
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Rows_Any_basesEnd

theorem sim_Rows_Any_rows {S ch b g clear0 clear1} :
    SimT (Rows.Any.rows O S ch b g clear0 clear1)
      (Fast.Rows.Any.rows O S ch b g clear0 clear1) := by
  unfold Rows.Any.rows Fast.Rows.Any.rows
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Rows_Any_r2
     | with_reducible apply sim_Rows_r3 | with_reducible apply sim_Rows_Any_r45
     | with_reducible apply sim_Rows_r6 | with_reducible apply sim_scope
     | with_reducible apply sim_Rows_copyClaim

theorem sim_Opening_Any_reduce1 {S cs} :
    SimT (Opening.Any.reduce1 O S cs)
      (Fast.Opening.Any.reduce1 O S cs) := by
  unfold Opening.Any.reduce1 Fast.Opening.Any.reduce1
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_need
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Opening_batch
     | with_reducible apply sim_Paths_plain | with_reducible apply sim_Transcript_readList
     | with_reducible apply sim_Opening_alignment | with_reducible apply sim_Opening_switch

theorem sim_Opening_Any_verify {salt S c1 c c2 c3 cs} :
    SimT (Opening.Any.verify O salt S c1 c c2 c3 cs)
      (Fast.Opening.Any.verify O salt S c1 c c2 c3 cs) := by
  unfold Opening.Any.verify Fast.Opening.Any.verify
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_need
     | with_reducible apply sim_flush | with_reducible apply sim_Opening_reduce0
     | with_reducible apply sim_Opening_Any_reduce1 | with_reducible apply sim_Opening_tape
     | with_reducible apply sim_Opening_closing

theorem any_sched_eq (c : Pins.Any.Cls) : Fast.All.Any.sched c = c.sched := by
  have : Paths.cantor = Paths.cantor.take 64 := (List.take_of_length_le (by simp [Paths.cantor])).symm
  rw [Fast.All.Any.sched, funfrob_fun, fcantor_eq, this]; rfl

theorem sim_Any_parts {lb own c} : SimAny (All.Any.parts O lb own c) (Fast.All.Any.parts O lb own c) := by
  unfold All.Any.parts Fast.All.Any.parts
  simp only [any_sched_eq]
  exact ⟨sim_Rows_draw, fun _ => sim_Rows_Any_r1, fun _ _ _ => sim_Link_Any_verify, fun _ _ _ _ _ => sim_Rows_Any_rows,
    fun _ _ _ => sim_Link_Any_pushLinks, fun _ _ _ _ => sim_Link_Any_linkEval,
    fun _ _ _ _ _ h => sim_BoolHalf_Any_boolean h, fun _ _ _ _ _ => sim_Opening_Any_verify⟩

theorem sim_Any_whole {lb ts x} : Sim (All.Any.whole O lb ts x) (Fast.All.Any.whole O lb ts x) :=
  sim_Any_outerRows (fun _ _ _ _ _ => sim_Top_Any_verify sim_Any_parts) fun _ _ _ => sim_Fold_fold

end Aggregate.Iop.Fidelity.Kernel
