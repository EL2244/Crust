import Aggregate.Kernel.Proof.Fast.AnyLink
import Aggregate.Kernel.Proof.Follows.Link

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R}

theorem sim_Link_Any_sides {n low s0 s1 hf v0 v1 v2 want} :
    Sim (Link.Any.sides O n low s0 s1 hf v0 v1 v2 want)
      (Fast.Link.Any.sides O n low s0 s1 hf v0 v1 v2 want) := by
  unfold Link.Any.sides Fast.Link.Any.sides
  simp only [eq_compl, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply sim_mulAdd | with_reducible apply sim_assertMul

theorem sim_Link_Any_twist {g h y0 fs r pt sp value claim pv av} :
    Sim (Link.Any.twist O g h y0 fs r pt sp value claim pv av)
      (Fast.Link.Any.twist O g h y0 fs r pt sp value claim pv av) := by
  unfold Link.Any.twist Fast.Link.Any.twist
  simp only [eq_compl]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_eachFold | with_reducible apply sim_Link_rung | with_reducible apply sim_mul
     | with_reducible apply sim_each | with_reducible apply sim_Link_slots | with_reducible apply sim_assertEq
     | with_reducible apply sim_assertMul

theorem sim_Link_Any_merged {n tp rt dv} :
    Sim (Link.Any.merged O n tp rt dv)
      (Fast.Link.Any.merged O n tp rt dv) := by
  unfold Link.Any.merged Fast.Link.Any.merged
  simp only [eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_eachFold | with_reducible apply sim_Link_mergeAt | with_reducible apply sim_inv
     | with_reducible apply sim_hintE | with_reducible apply sim_assertMul

theorem sim_Link_Any_bases {n rb tp rt dv} :
    SimT (Link.Any.bases O n rb tp rt dv)
      (Fast.Link.Any.bases O n rb tp rt dv) := by
  unfold Link.Any.bases Fast.Link.Any.bases
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Link_Any_merged | with_reducible apply sim_Tree_eqRoundsD
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Link_tableRows
     | with_reducible apply sim_Transcript_chals | with_reducible apply sim_Tree_mle
     | with_reducible apply sim_Link_Any_sides

theorem sim_Link_Any_roots {n u pp y pv} :
    SimT (Link.Any.roots O n u pp y pv)
      (Fast.Link.Any.roots O n u pp y pv) := by
  unfold Link.Any.roots Fast.Link.Any.roots
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Tree_dense
     | with_reducible apply sim_Tree_bot | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_boundary | with_reducible apply sim_Link_Any_sides
     | with_reducible apply sim_Link_Any_bases

theorem sim_Link_Any_verify {n xi ll nl} :
    SimT (Link.Any.verify O n xi ll nl)
      (Fast.Link.Any.verify O n xi ll nl) := by
  unfold Link.Any.verify Fast.Link.Any.verify
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_need
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_mulAdd
     | with_reducible apply sim_Tree_dense | with_reducible apply sim_Link_readSlots
     | with_reducible apply sim_Link_horner | with_reducible apply sim_Tree_plainRounds
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Transcript_boundary
     | with_reducible apply sim_Link_Any_twist | with_reducible apply sim_Link_Any_roots

theorem sim_Link_Any_pushLinks {n l a words} :
    SimT (Link.Any.pushLinks O n l a words)
      (Fast.Link.Any.pushLinks O n l a words) := by
  unfold Link.Any.pushLinks Fast.Link.Any.pushLinks
  simp only [eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Link_point
     | with_reducible apply sim_Link_value | with_reducible apply sim_scope
     | with_reducible apply sim_Link_squares | with_reducible apply sim_hintE

theorem sim_Link_Any_clearWeight {p ps pj} :
    Sim (Link.Any.clearWeight O p ps pj)
      (Fast.Link.Any.clearWeight O p ps pj) := by
  unfold Link.Any.clearWeight Fast.Link.Any.clearWeight
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Link_weight | with_reducible apply sim_prod

theorem sim_Link_Any_ones {n a b} :
    Sim (Link.Any.ones O n a b)
      (Fast.Link.Any.ones O n a b) := by
  unfold Link.Any.ones Fast.Link.Any.ones
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_each
     | with_reducible apply sim_mul

theorem eq_Link_Any_zero : @Fast.Link.Any.zero R _ O = @Link.Any.zero R _ O := by
  delta Fast.Link.Any.zero Link.Any.zero
  simp only [eq_sum, eq_one]

theorem sim_Link_Any_eqOn {n a b} :
    Sim (Link.Any.eqOn O n a b)
      (Fast.Link.Any.eqOn O n a b) := by
  unfold Link.Any.eqOn Fast.Link.Any.eqOn
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_eqEval

theorem sim_Link_Any_six {a b o0 o1} :
    Sim (Link.Any.six O a b o0 o1)
      (Fast.Link.Any.six O a b o0 o1) := by
  unfold Link.Any.six Fast.Link.Any.six
  simp only [eq_eq1, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Link_Any_eqOn | with_reducible apply sim_mul

theorem sim_Link_Any_onRho {cw pj o e3 top o46} :
    Sim (Link.Any.onRho O cw pj o e3 top o46)
      (Fast.Link.Any.onRho O cw pj o e3 top o46) := by
  unfold Link.Any.onRho Fast.Link.Any.onRho
  simp only [eq_eq1, eq_add, eq_Link_Any_zero]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Link_Any_eqOn | with_reducible apply sim_mul | with_reducible apply sim_prod

theorem sim_Link_Any_onOwn {cw pj o e2 e3} :
    Sim (Link.Any.onOwn O cw pj o e2 e3)
      (Fast.Link.Any.onOwn O cw pj o e2 e3) := by
  unfold Link.Any.onOwn Fast.Link.Any.onOwn
  simp only [eq_eq1, eq_Link_Any_zero, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_prod
     | with_reducible apply sim_Link_Any_six | with_reducible apply sim_Link_Any_eqOn

theorem sim_Link_Any_onSource {cw pj} :
    Sim (Link.Any.onSource O cw pj)
      (Fast.Link.Any.onSource O cw pj) := by
  unfold Link.Any.onSource Fast.Link.Any.onSource
  simp only [eq_add, eq_Link_Any_zero]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Link_Any_ones | with_reducible apply sim_Link_Any_eqOn
     | with_reducible apply sim_mul | with_reducible apply sim_prod | with_reducible apply sim_Link_Any_six

theorem sim_Link_Any_byAddress {cw pj} :
    Sim (Link.Any.byAddress O cw pj)
      (Fast.Link.Any.byAddress O cw pj) := by
  unfold Link.Any.byAddress Fast.Link.Any.byAddress
  simp only [eq_eq1, eq_Link_Any_zero, eq_sum, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Link_Any_ones | with_reducible apply sim_Link_Any_eqOn
     | with_reducible apply sim_mul | with_reducible apply sim_prod | with_reducible apply sim_Link_Any_onRho
     | with_reducible apply sim_Link_Any_onOwn | with_reducible apply sim_Link_Any_onSource

theorem sim_Link_Any_weight {cw ps pj} :
    Sim (Link.Any.weight O cw ps pj)
      (Fast.Link.Any.weight O cw ps pj) := by
  unfold Link.Any.weight Fast.Link.Any.weight
  simp only [eq_add, eq_one, eq_scale]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_need
     | with_reducible apply sim_Link_Any_byAddress | with_reducible apply sim_prod

theorem sim_Link_Any_linkEval {p q ps pj} :
    Sim (Link.Any.linkEval O p q ps pj)
      (Fast.Link.Any.linkEval O p q ps pj) := by
  unfold Link.Any.linkEval Fast.Link.Any.linkEval
  match q with
  | 0 | 2 => exact sim_eqEval
  | 1 => exact sim_Link_Any_clearWeight
  | _ + 3 => exact sim_Link_Any_weight

end Aggregate.Iop.Fidelity.Kernel
