import Aggregate.Kernel.Proof.Fast.AnyInner
import Aggregate.Kernel.Proof.Follows.InnerVerifier

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R}

structure SimAny {P G : Type} (Z Z' : Top.Any.Parts R P G) : Prop where
  draw : SimT Z.draw Z'.draw
  r1 : ∀ a, SimT (Z.r1 a) (Z'.r1 a)
  link : ∀ a b c, SimT (Z.link a b c) (Z'.link a b c)
  rows : ∀ a b c d e, SimT (Z.rows a b c d e) (Z'.rows a b c d e)
  pushLinks : ∀ a b c, SimT (Z.pushLinks a b c) (Z'.pushLinks a b c)
  linkEval : ∀ a b c d, Sim (Z.linkEval a b c d) (Z'.linkEval a b c d)
  boolean : ∀ a b c e e', (∀ i j k, Sim (e i j k) (e' i j k)) → SimT (Z.boolean a b c e) (Z'.boolean a b c e')
  opening : ∀ a b c d e, SimT (Z.opening a b c d e) (Z'.opening a b c d e)

variable {P G α β : Type} {Z Z' : Top.Any.Parts R P G}

theorem sim_Top_Any_frontA {p} :
    SimT (Top.Any.frontA O p)
      (Fast.Top.Any.frontA O p) := by
  unfold Top.Any.frontA Fast.Top.Any.frontA
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_grind | with_reducible apply sim_Top_drawn
     | with_reducible apply sim_Transcript_eachT | with_reducible apply sim_Top_readDraw

theorem sim_Top_Any_front {salt p cap} :
    SimT (Top.Any.front O salt p cap)
      (Fast.Top.Any.front O salt p cap) := by
  unfold Top.Any.front Fast.Top.Any.front
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Top_Any_frontA | with_reducible apply sim_Top_readOracle
     | with_reducible apply sim_Top_queryDraws | with_reducible apply sim_Top_openings
     | with_reducible apply sim_Top_registry

theorem sim_Top_Any_counted {p cnt} :
    Sim (Top.Any.counted O p cnt)
      (Fast.Top.Any.counted O p cnt) := by
  unfold Top.Any.counted Fast.Top.Any.counted
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_scope | with_reducible apply sim_hintK | with_reducible apply sim_allBits
     | with_reducible apply sim_combK | with_reducible apply sim_eqK

theorem sim_Top_Any_machine {p clear0 clear1} (h : SimAny Z Z') :
    SimT (Top.Any.machine O p Z clear0 clear1)
      (Fast.Top.Any.machine O p Z' clear0 clear1) := by
  unfold Top.Any.machine Fast.Top.Any.machine
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift
     | with_reducible apply sim_Transcript_grind | with_reducible apply sim_Top_scopeT
     | with_reducible apply h.draw | with_reducible apply h.r1 | with_reducible apply h.link
     | with_reducible apply h.rows | exact h

theorem eq_Top_Any_tablePoint : @Fast.Top.Any.tablePoint R O = @Top.Any.tablePoint R O := by
  delta Fast.Top.Any.tablePoint Top.Any.tablePoint
  simp only [eq_bitForms]

theorem eq_Top_Any_wirePoint : @Fast.Top.Any.wirePoint R O = @Top.Any.wirePoint R O := by
  delta Fast.Top.Any.wirePoint Top.Any.wirePoint
  simp only [eq_bitForms]

theorem eq_Top_Any_claimsOf : @Fast.Top.Any.claimsOf R O = @Top.Any.claimsOf R O := by
  delta Fast.Top.Any.claimsOf Top.Any.claimsOf
  simp only [eq_Top_Any_tablePoint, eq_Top_Any_wirePoint]

theorem sim_Top_Any_steps {ts p com digest sBits cnt} (h : SimAny Z Z') :
    SimT (Top.Any.steps O ts p Z com digest sBits cnt)
      (Fast.Top.Any.steps O ts p Z' com digest sBits cnt) := by
  unfold Top.Any.steps Fast.Top.Any.steps
  simp only [eq_Top_statement, eq_Paths_digestsOf, eq_Top_region]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Top_start
     | with_reducible apply sim_Top_scopeT | with_reducible apply sim_Top_Any_front
     | with_reducible apply sim_Top_readOracle | with_reducible apply sim_need
     | with_reducible apply sim_Top_Any_machine | with_reducible apply sim_Transcript_boundary
     | with_reducible apply h.pushLinks | with_reducible apply h.linkEval
     | with_reducible apply h.boolean | with_reducible apply h.opening | exact h

theorem sim_Top_Any_run {salt ts p digest com cnt} (h : SimAny Z Z') :
    Sim (Top.Any.run O salt ts p Z digest com cnt)
      (Fast.Top.Any.run O salt ts p Z' digest com cnt) := by
  unfold Top.Any.run Fast.Top.Any.run
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.run
     | with_reducible apply sim_need | with_reducible apply sim_Top_Any_counted
     | with_reducible apply sim_Transcript_newConst | with_reducible apply sim_Top_Any_steps
     | exact h

theorem sim_Top_Any_verify {salt ts p digest com cnt} (h : SimAny Z Z') :
    Sim (Top.Any.verify O salt ts p Z digest com cnt)
      (Fast.Top.Any.verify O salt ts p Z' digest com cnt) := by
  unfold Top.Any.verify Fast.Top.Any.verify
  simp only [eq_Top_Any_claimsOf]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Top_Any_run | exact h

variable {verify verify' : Nat → List (Lc R) → List (Lc R) → List (Lc R) → Lc R → M R (Left R β)}

theorem sim_Any_innerRows {ts D j}
    (hverify : ∀ a b c d e, Sim (verify a b c d e) (verify' a b c d e)) :
    Sim (Any.innerRows O ts D verify j)
      (Fast.Any.innerRows O ts D verify' j) := by
  unfold Any.innerRows Fast.Any.innerRows
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_hashIn | with_reducible apply sim_hintK | with_reducible apply hverify

theorem eq_Any_foldKey : @Fast.Any.foldKey R O = @Any.foldKey R O := by
  delta Fast.Any.foldKey Any.foldKey
  simp only [eq_var, eq_stmt]

theorem sim_Any_outerRows {ts D} {fold fold' : Lc R → List (Lc R) → List (Claim R) → M R α}
    (hverify : ∀ a b c d e, Sim (verify a b c d e) (verify' a b c d e)) (hfold : ∀ a b c, Sim (fold a b c) (fold' a b c)) :
    Sim (Any.outerRows O ts D verify fold)
      (Fast.Any.outerRows O ts D verify' fold') := by
  unfold Any.outerRows Fast.Any.outerRows
  simp only [eq_var, eq_stmt, eq_add, eq_Transcript_joined, eq_Any_foldKey]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_eqK | with_reducible apply sim_each | with_reducible apply sim_Any_innerRows
     | with_reducible apply sim_assertZero | with_reducible apply sim_flush | with_reducible apply hverify
     | with_reducible apply hfold

end Aggregate.Iop.Fidelity.Kernel
