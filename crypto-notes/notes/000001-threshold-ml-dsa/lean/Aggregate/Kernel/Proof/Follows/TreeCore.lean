import Aggregate.Kernel.Proof.Fast.TreeCore
import Aggregate.Kernel.Proof.Follows.Fold
import Aggregate.Kernel.Proof.Follows.Opening
import Aggregate.Kernel.Proof.Follows.TreeRules

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R}

theorem sim_Core_dotAdd {a b lin} :
    Sim (Aggregate.Tree.Core.dotAdd O a b lin)
      (Fast.Core.dotAdd O a b lin) := by
  unfold Aggregate.Tree.Core.dotAdd Fast.Core.dotAdd
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_hintE
     | with_reducible apply sim_assertDot

theorem sim_Core_notMul {a b} :
    Sim (Aggregate.Tree.Core.notMul O a b)
      (Fast.Core.notMul O a b) := by
  unfold Aggregate.Tree.Core.notMul Fast.Core.notMul
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_mulAdd

theorem sim_Core_extend {f f' l n}
    (hf : ∀ a₀, Sim (f a₀) (f' a₀)) :
    Sim (Aggregate.Tree.Core.extend (R := R) f l n)
      (Fast.Core.extend f' l n) := by
  unfold Aggregate.Tree.Core.extend Fast.Core.extend
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.turns
     | with_reducible apply hf

theorem sim_Core_cubic {claim} :
    SimT (Aggregate.Tree.Core.cubic O claim)
      (Fast.Core.cubic O claim) := by
  unfold Aggregate.Tree.Core.cubic Fast.Core.cubic
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_mulAdd

theorem sim_Core_eqRound {n e claim} :
    SimT (Aggregate.Tree.Core.eqRound O n e claim)
      (Fast.Core.eqRound O n e claim) := by
  unfold Aggregate.Tree.Core.eqRound Fast.Core.eqRound
  simp only [eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.turns
     | with_reducible apply sim_Transcript_readEs | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Core_dotAdd

theorem sim_Core_column {claim} :
    SimT (Aggregate.Tree.Core.column O claim)
      (Fast.Core.column O claim) := by
  unfold Aggregate.Tree.Core.column Fast.Core.column
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_mulAdd

theorem sim_Core_rounds {f f' claim n}
    (hf : ∀ a₀ b₀, SimT (f a₀ b₀) (f' a₀ b₀)) :
    SimT (Aggregate.Tree.Core.rounds O f claim n)
      (Fast.Core.rounds O f' claim n) := by
  unfold Aggregate.Tree.Core.rounds Fast.Core.rounds
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply sim_Paths_eachFoldT | with_reducible apply hf

theorem sim_Core_planes {r n} :
    Sim (Aggregate.Tree.Core.planes O r n)
      (Fast.Core.planes O r n) := by
  unfold Aggregate.Tree.Core.planes Fast.Core.planes
  simp only [eq_sum, eq_one, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.seq | with_reducible apply sim_mul | with_reducible apply sim_mulAdd

theorem sim_Core_times {a b lin} :
    Sim (Aggregate.Tree.Core.times O a b lin)
      (Fast.Core.times O a b lin) := by
  unfold Aggregate.Tree.Core.times Fast.Core.times
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply sim_mulAdd

theorem sim_Core_widen {s p f} :
    Sim (Aggregate.Tree.Core.widen O s p f)
      (Fast.Core.widen O s p f) := by
  unfold Aggregate.Tree.Core.widen Fast.Core.widen
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.seq | with_reducible apply sim_Core_times | with_reducible apply sim_mul
     | with_reducible apply sim_mulAdd

theorem sim_Core_correlation {a b} :
    Sim (Aggregate.Tree.Core.correlation O a b)
      (Fast.Core.correlation O a b) := by
  unfold Aggregate.Tree.Core.correlation Fast.Core.correlation
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.seq | with_reducible apply sim_mulAdd | with_reducible apply sim_Core_widen
     | with_reducible apply sim_Core_times

theorem sim_Core_lowWeights {ep ey r en c} :
    Sim (Aggregate.Tree.Core.lowWeights O ep ey r en c)
      (Fast.Core.lowWeights O ep ey r en c) := by
  unfold Aggregate.Tree.Core.lowWeights Fast.Core.lowWeights
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_mul | with_reducible apply sim_Core_times | with_reducible apply sim_dot

theorem sim_Core_byBits {start set set' clear clear' n len}
    (hset : ∀ a₀ b₀, Sim (set a₀ b₀) (set' a₀ b₀)) (hclear : ∀ a₀ b₀, Sim (clear a₀ b₀) (clear' a₀ b₀)) :
    Sim (Aggregate.Tree.Core.byBits (R := R) start set clear n len)
      (Fast.Core.byBits start set' clear' n len) := by
  unfold Aggregate.Tree.Core.byBits Fast.Core.byBits
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.turns | with_reducible apply hset | with_reducible apply hclear | split

theorem sim_Core_topWeights {y a r ey} :
    Sim (Aggregate.Tree.Core.topWeights O y a r ey)
      (Fast.Core.topWeights O y a r ey) := by
  unfold Aggregate.Tree.Core.topWeights Fast.Core.topWeights
  simp only [eq_compl, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Core_byBits | with_reducible apply sim_mulAdd | with_reducible apply sim_mul
     | with_reducible apply sim_Core_extend

theorem sim_Core_closed {claim w b ep} :
    Sim (Aggregate.Tree.Core.closed O claim w b ep)
      (Fast.Core.closed O claim w b ep) := by
  unfold Aggregate.Tree.Core.closed Fast.Core.closed
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_mulAdd | with_reducible apply sim_Core_dotAdd

theorem sim_Core_ending {r n} :
    SimT (Aggregate.Tree.Core.ending O r n)
      (Fast.Core.ending O r n) := by
  unfold Aggregate.Tree.Core.ending Fast.Core.ending
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Core_extend
     | with_reducible apply sim_mul | with_reducible apply sim_Core_planes

theorem sim_Core_carried {w ep ey} :
    Sim (Aggregate.Tree.Core.carried O w ep ey)
      (Fast.Core.carried O w ep ey) := by
  unfold Aggregate.Tree.Core.carried Fast.Core.carried
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.seq | with_reducible apply sim_scope | with_reducible apply sim_mul

theorem sim_Core_topRounds {y e} :
    SimT (Aggregate.Tree.Core.topRounds O y e)
      (Fast.Core.topRounds O y e) := by
  unfold Aggregate.Tree.Core.topRounds Fast.Core.topRounds
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Paths_eachFoldT
     | with_reducible apply sim_Core_eqRound | with_reducible apply sim_sq

theorem sim_Core_top {y} :
    SimT (Aggregate.Tree.Core.top O y)
      (Fast.Core.top O y) := by
  unfold Aggregate.Tree.Core.top Fast.Core.top
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_chals
     | with_reducible apply sim_Core_topRounds | with_reducible apply sim_Core_ending
     | with_reducible apply sim_Core_topWeights | with_reducible apply sim_Core_closed
     | with_reducible apply sim_Core_carried

theorem sim_Core_lower {y s} :
    SimT (Aggregate.Tree.Core.lower O y s)
      (Fast.Core.lower O y s) := by
  unfold Aggregate.Tree.Core.lower Fast.Core.lower
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.ite
     | with_reducible apply SimT.ite | with_reducible apply sim_Core_rounds | with_reducible apply sim_Core_cubic
     | with_reducible apply sim_Core_eqRound | with_reducible apply sim_Core_ending
     | with_reducible apply sim_Core_correlation | with_reducible apply sim_Core_lowWeights
     | with_reducible apply sim_Core_times | with_reducible apply sim_mul | with_reducible apply sim_Core_closed
     | split

theorem sim_Core_layers {y} :
    SimT (Aggregate.Tree.Core.layers O y)
      (Fast.Core.layers O y) := by
  unfold Aggregate.Tree.Core.layers Fast.Core.layers
  simp only [eq_scale, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply sim_flush | with_reducible apply sim_Core_top
     | with_reducible apply sim_Paths_eachFoldT | with_reducible apply sim_Core_lower
     | with_reducible apply sim_mul

theorem sim_Core_sparse {r} :
    Sim (Aggregate.Tree.Core.sparse O r)
      (Fast.Core.sparse O r) := by
  unfold Aggregate.Tree.Core.sparse Fast.Core.sparse
  simp only [eq_compl]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.seq | with_reducible apply Sim.turns | with_reducible apply sim_mul
     | with_reducible apply sim_Core_notMul

theorem sim_Core_constants {y f} :
    Sim (Aggregate.Tree.Core.constants O y f)
      (Fast.Core.constants O y f) := by
  unfold Aggregate.Tree.Core.constants Fast.Core.constants
  simp only [eq_add, eq_compl, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_Core_sparse | with_reducible apply sim_scope | with_reducible apply sim_mul
     | with_reducible apply sim_Core_byBits | with_reducible apply sim_mulAdd | with_reducible apply sim_dot
     | with_reducible apply sim_Core_dotAdd

theorem sim_Core_bankTable {y r c} :
    Sim (Aggregate.Tree.Core.bankTable O y r c)
      (Fast.Core.bankTable O y r c) := by
  unfold Aggregate.Tree.Core.bankTable Fast.Core.bankTable
  simp only [eq_add, eq_compl, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply Sim.turns | with_reducible apply sim_mul | with_reducible apply sim_Core_notMul

theorem sim_Core_banksBelow {t n} :
    Sim (Aggregate.Tree.Core.banksBelow O t n)
      (Fast.Core.banksBelow O t n) := by
  unfold Aggregate.Tree.Core.banksBelow Fast.Core.banksBelow
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Core_byBits | with_reducible apply sim_mulAdd
     | with_reducible apply sim_Core_notMul

theorem sim_Core_laneSums {order gam c} :
    Sim (Aggregate.Tree.Core.laneSums O order gam c)
      (Fast.Core.laneSums O order gam c) := by
  unfold Aggregate.Tree.Core.laneSums Fast.Core.laneSums
  simp only [eq_sum, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply sim_each | with_reducible apply sim_mul | with_reducible apply sim_fix

theorem sim_Core_lastTest {y f claim c s} :
    Sim (Aggregate.Tree.Core.lastTest O y f claim c s)
      (Fast.Core.lastTest O y f claim c s) := by
  unfold Aggregate.Tree.Core.lastTest Fast.Core.lastTest
  simp only [eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_eqWires
     | with_reducible apply sim_Core_bankTable | with_reducible apply sim_correlate
     | with_reducible apply sim_Core_laneSums | with_reducible apply sim_dot
     | with_reducible apply sim_Core_banksBelow | with_reducible apply sim_mul | with_reducible apply sim_assertDot
     | with_reducible apply sim_flush

theorem sim_Core_lincheck {y f} :
    SimT (Aggregate.Tree.Core.lincheck O y f)
      (Fast.Core.lincheck O y f) := by
  unfold Aggregate.Tree.Core.lincheck Fast.Core.lincheck
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Core_constants
     | with_reducible apply sim_Core_rounds | with_reducible apply sim_Core_column
     | with_reducible apply sim_Transcript_readList | with_reducible apply sim_Core_lastTest

theorem sim_Core_powerPoint {n} :
    SimT (Aggregate.Tree.Core.powerPoint O n)
      (Fast.Core.powerPoint O n) := by
  unfold Aggregate.Tree.Core.powerPoint Fast.Core.powerPoint
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Core_extend | with_reducible apply sim_sq

theorem sim_Core_rowRound {tau s k} :
    SimT (Aggregate.Tree.Core.rowRound O tau s k)
      (Fast.Core.rowRound O tau s k) := by
  unfold Aggregate.Tree.Core.rowRound Fast.Core.rowRound
  simp only [eq_compl, eq_add, eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.ite
     | with_reducible apply SimT.ite | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_mul | with_reducible apply sim_hintE
     | with_reducible apply sim_assertGroup

theorem sim_Core_rowTest {tau x v claim} :
    Sim (Aggregate.Tree.Core.rowTest O tau x v claim)
      (Fast.Core.rowTest O tau x v claim) := by
  unfold Aggregate.Tree.Core.rowTest Fast.Core.rowTest
  simp only [eq_eq1, eq_compl, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_mul
     | with_reducible apply sim_prod | with_reducible apply sim_assertMul

theorem sim_Core_stmtSum {words tau} :
    Sim (Aggregate.Tree.Core.stmtSum O words tau)
      (Fast.Core.stmtSum O words tau) := by
  unfold Aggregate.Tree.Core.stmtSum Fast.Core.stmtSum
  simp only [eq_compl, eq_add, len_eq]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.seq
     | with_reducible apply Sim.turns | with_reducible apply sim_mul | with_reducible apply sim_each
     | with_reducible apply sim_join | with_reducible apply sim_dot | with_reducible apply sim_lerp
     | with_reducible apply sim_need

theorem sim_Core_stmtWeight {y tau p} :
    Sim (Aggregate.Tree.Core.stmtWeight O y tau p)
      (Fast.Core.stmtWeight O y tau p) := by
  unfold Aggregate.Tree.Core.stmtWeight Fast.Core.stmtWeight
  simp only [eq_Transcript_joined, eq_add, eq_eq1, eq_compl]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.ite
     | with_reducible apply sim_eqTab | with_reducible apply sim_mul | with_reducible apply sim_prod

theorem sim_Core_ringWeight {rho ch p} :
    Sim (Aggregate.Tree.Core.ringWeight O rho ch p)
      (Fast.Core.ringWeight O rho ch p) := by
  unfold Aggregate.Tree.Core.ringWeight Fast.Core.ringWeight
  simp only [eq_sum, eq_one, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_scope
     | with_reducible apply sim_each | with_reducible apply sim_fix | with_reducible apply sim_Core_notMul
     | with_reducible apply sim_prod | with_reducible apply sim_eachFold | with_reducible apply sim_sqrtHint
     | with_reducible apply sim_horner

theorem sim_Core_front {y words} :
    SimT (Aggregate.Tree.Core.front O y words)
      (Fast.Core.front O y words) := by
  unfold Aggregate.Tree.Core.front Fast.Core.front
  simp only [eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Core_layers
     | with_reducible apply sim_Core_lincheck | with_reducible apply sim_Transcript_chals
     | with_reducible apply sim_scope | with_reducible apply sim_rsTarget
     | with_reducible apply sim_Core_powerPoint | with_reducible apply sim_Paths_eachFoldT
     | with_reducible apply sim_Core_rowRound | with_reducible apply sim_Transcript_readEs
     | with_reducible apply sim_Core_rowTest | with_reducible apply sim_lerp
     | with_reducible apply sim_Core_stmtSum | with_reducible apply sim_mul

theorem eq_Core_querySet : @Fast.Core.querySet R = @Aggregate.Tree.Core.querySet R := by
  delta Fast.Core.querySet Aggregate.Tree.Core.querySet
  simp only [eq_Paths_digestsOf]

theorem sim_Core_queried {salt basis s c lo q gv ig d} :
    Sim (Aggregate.Tree.Core.queried O salt basis s c lo q gv ig d)
      (Fast.Core.queried O salt basis s c lo q gv ig d) := by
  unfold Aggregate.Tree.Core.queried Fast.Core.queried
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Opening_oneSet | with_reducible apply sim_mul

theorem sim_Core_sample {z g p n} :
    Sim (Aggregate.Tree.Core.sample O z g p n)
      (Fast.Core.sample O z g p n) := by
  unfold Aggregate.Tree.Core.sample Fast.Core.sample
  simp only [eq_eq1]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply Sim.turns
     | with_reducible apply sim_Core_extend | with_reducible apply sim_sq | with_reducible apply sim_mul

theorem sim_Core_tape {y} :
    SimT (Aggregate.Tree.Core.tape O y)
      (Fast.Core.tape O y) := by
  unfold Aggregate.Tree.Core.tape Fast.Core.tape
  try dsimp only
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Paths_readRound | with_reducible apply sim_Transcript_readDigests
     | with_reducible apply sim_Transcript_chal | with_reducible apply sim_Transcript_readE
     | with_reducible apply sim_Opening_drawn | with_reducible apply sim_Transcript_readList

theorem sim_Core_weight {y f p value} :
    Sim (Aggregate.Tree.Core.weight O y f p value)
      (Fast.Core.weight O y f p value) := by
  unfold Aggregate.Tree.Core.weight Fast.Core.weight
  simp only [eq_sum]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Core_ringWeight | with_reducible apply sim_Core_stmtWeight
     | with_reducible apply sim_mul

theorem sim_Core_closing {salt y tag cap f t} :
    Sim (Aggregate.Tree.Core.closing O salt y tag cap f t)
      (Fast.Core.closing O salt y tag cap f t) := by
  unfold Aggregate.Tree.Core.closing Fast.Core.closing
  simp only [eq_compl, eq_Core_querySet, eq_add]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind
     | with_reducible apply sim_Core_weight | with_reducible apply sim_each | with_reducible apply sim_eqFirst
     | with_reducible apply sim_scope | with_reducible apply sim_Paths_foldListWith | with_reducible apply sim_inv
     | with_reducible apply sim_Core_queried | with_reducible apply sim_mul | with_reducible apply sim_Core_sample
     | with_reducible apply sim_Opening_claims | with_reducible apply sim_assertMul

theorem sim_Core_statement {len} :
    SimT (Aggregate.Tree.Core.statement O len)
      (Fast.Core.statement O len) := by
  unfold Aggregate.Tree.Core.statement Fast.Core.statement
  simp only [len_eq]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply Sim.ite | with_reducible apply SimT.ite
     | with_reducible apply SimT.seqT | with_reducible apply sim_Transcript_eachT
     | with_reducible apply sim_Transcript_absorb | with_reducible apply sim_Transcript_readK
     | with_reducible apply sim_Transcript_boundary

theorem sim_Core_body {salt y code level} :
    SimT (Aggregate.Tree.Core.body O salt y code level)
      (Fast.Core.body O salt y code level) := by
  unfold Aggregate.Tree.Core.body Fast.Core.body
  simp only [eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply sim_Transcript_absorb
     | with_reducible apply sim_Core_statement | with_reducible apply sim_Transcript_readK
     | with_reducible apply sim_Transcript_readDigests | with_reducible apply sim_Core_front
     | with_reducible apply sim_Core_tape | with_reducible apply sim_Core_closing
     | with_reducible apply sim_Transcript_squeeze | exact ⟨fun _ => Sim.pure _⟩

theorem sim_Core_core {salt y} :
    Sim (Aggregate.Tree.Core.core O salt y)
      (Fast.Core.core O salt y) := by
  unfold Aggregate.Tree.Core.core Fast.Core.core
  simp only [eq_Transcript_new]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_hintK
     | with_reducible apply sim_assertBits | with_reducible apply sim_Rules_assertMasked
     | with_reducible apply sim_Core_body | with_reducible apply SimT.run

theorem sim_Core_foldBody {S key claims} :
    SimT (Aggregate.Tree.Core.foldBody O S key claims)
      (Fast.Core.foldBody O S key claims) := by
  unfold Aggregate.Tree.Core.foldBody Fast.Core.foldBody
  simp only [eq_Fold_accAt]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply SimT.pure
     | with_reducible apply SimT.bind | with_reducible apply SimT.lift | with_reducible apply Sim.seq
     | with_reducible apply SimT.seqT | with_reducible apply sim_Transcript_absorb
     | with_reducible apply sim_Transcript_boundary | with_reducible apply sim_flush
     | with_reducible apply sim_Fold_piece | with_reducible apply sim_Transcript_chal
     | with_reducible apply sim_Fold_powers | with_reducible apply sim_Fold_rounds
     | with_reducible apply sim_Transcript_readE | with_reducible apply sim_Fold_tieAcc
     | with_reducible apply sim_Fold_eqOf | with_reducible apply sim_assertMul

theorem sim_Core_foldAll {S level key claims} :
    Sim (Aggregate.Tree.Core.foldAll O S level key claims)
      (Fast.Core.foldAll O S level key claims) := by
  unfold Aggregate.Tree.Core.foldAll Fast.Core.foldAll
  simp only [eq_Transcript_new, eq_salt, eq_add, eq_one]
  repeat' first
     | intro _ | with_reducible apply Sim.pure | with_reducible apply Sim.bind | with_reducible apply sim_need
     | with_reducible apply sim_needK | with_reducible apply sim_scope | with_reducible apply sim_Core_foldBody
     | with_reducible apply SimT.run

end Aggregate.Iop.Fidelity.Kernel
