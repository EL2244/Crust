import AccountVoids.CoreDuties
/-! The machine on bytes is the image of the machine on terms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace LedgerRules.VoidMachine.TermBytes
variable [S : Src] {c : Core Term} {c' : ∀ t : Tgt, Core t.W} [CM c c'] [Laws c] {E : Env Term} {E' : ∀ t : Tgt, Env t.W} [EM E E'] {w : World c}
theorem LibMirror.LedgerRules.keys {a0 a1} : R (_root_.LedgerRules.keys c E a0 a1) fun t => _root_.LedgerRules.keys (c' t) (E' t) a0 (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.pkOf {a0} : R (_root_.LedgerRules.pkOf c E a0) fun t => _root_.LedgerRules.pkOf (c' t) (E' t) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.vkOf {a0} : R (_root_.LedgerRules.vkOf c E a0) fun t => _root_.LedgerRules.vkOf (c' t) (E' t) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.device {a0 a1} : R (_root_.LedgerRules.device c E a0 a1) fun t => _root_.LedgerRules.device (c' t) (E' t) a0 (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.acctOf {a0} : R (_root_.LedgerRules.acctOf c E a0) fun t => _root_.LedgerRules.acctOf (c' t) (E' t) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.pruned {a0} : R (_root_.LedgerRules.pruned c a0) fun t => _root_.LedgerRules.pruned (c' t) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.honestKey {a0} : R (_root_.LedgerRules.honestKey E w a0) fun t => _root_.LedgerRules.honestKey (E' t) (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.sigOk {a0 a1} : R (_root_.LedgerRules.sigOk E w a0 a1) fun t => _root_.LedgerRules.sigOk (E' t) (mp t w) (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.can {a0 a1} : R (_root_.LedgerRules.can E a0 a1) fun t => _root_.LedgerRules.can (E' t) (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.look {a0 : Tab c} {a1} : R (_root_.LedgerRules.look  a0 a1) fun t => _root_.LedgerRules.look  (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.runSteps {k held} {st : Steps c} : ∀ {tab}, R (LedgerRules.runSteps E w k held tab st) fun t => LedgerRules.runSteps (E' t) (mp t w) (mp t k) (mp t held) (mp t tab) (mp t st) := by
  induction st with | nil => exact .all fun _ => rfl | cons s st ih => intro tab; cases s <;> unf <;> par
theorem LibMirror.LedgerRules.restrict {a0 : Tab c} {a1} : R (_root_.LedgerRules.restrict  a0 a1) fun t => _root_.LedgerRules.restrict  (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.diskOf {a0 a1} : R (_root_.LedgerRules.diskOf w a0 a1) fun t => _root_.LedgerRules.diskOf (mp t w) a0 a1 := by unf; par
theorem LibMirror.LedgerRules.inboxAt {a0 a1} : R (_root_.LedgerRules.inboxAt w a0 a1) fun t => _root_.LedgerRules.inboxAt (mp t w) a0 (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.World.plan? {a0} : R (_root_.LedgerRules.World.plan? w a0) fun t => _root_.LedgerRules.World.plan? (mp t w) a0 := by unf; par
theorem LibMirror.LedgerRules.World.pack? {a0} : R (_root_.LedgerRules.World.pack? w a0) fun t => _root_.LedgerRules.World.pack? (mp t w) a0 := by unf; par
theorem LibMirror.LedgerRules.World.planL  : R (_root_.LedgerRules.World.planL w) fun t => _root_.LedgerRules.World.planL (mp t w) := by unf; par
theorem LibMirror.LedgerRules.World.packL  : R (_root_.LedgerRules.World.packL w) fun t => _root_.LedgerRules.World.packL (mp t w) := by unf; par
theorem LibMirror.LedgerRules.nmS {a0} : R (_root_.LedgerRules.nmS E w a0) fun t => _root_.LedgerRules.nmS (E' t) (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.nm {a0} : R (_root_.LedgerRules.nm E w a0) fun t => _root_.LedgerRules.nm (E' t) (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.World.nameS {a0} : R (_root_.LedgerRules.World.nameS w a0) fun t => _root_.LedgerRules.World.nameS (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.World.name {a0 a1 a2} : R (_root_.LedgerRules.World.name w a0 a1 a2) fun t => _root_.LedgerRules.World.name (mp t w) (mp t a0) (mp t a1) (mp t a2) := by unf; par
theorem LibMirror.LedgerRules.noteAt {a0} : R (_root_.LedgerRules.noteAt w a0) fun t => _root_.LedgerRules.noteAt (mp t w) a0 := by unf; par
theorem LibMirror.LedgerRules.World.nameChg {a0} : R (_root_.LedgerRules.World.nameChg w a0) fun t => _root_.LedgerRules.World.nameChg (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.oksIn {a0 : c.Pack} {a1} : R (_root_.LedgerRules.oksIn a0 a1) fun t => _root_.LedgerRules.oksIn (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.credited {a0 a1 a2} : R (_root_.LedgerRules.credited w a0 a1 a2) fun t => _root_.LedgerRules.credited (mp t w) (mp t a0) (mp t a1) (mp t a2) := by unf; par
theorem LibMirror.LedgerRules.align {r} : ∀ {l : List c.Note}, R (LedgerRules.align l r) fun t => LedgerRules.align (mp t l) (mp t r) := by ind r
theorem LibMirror.LedgerRules.World.emit {a0 a1} : R (_root_.LedgerRules.World.emit w a0 a1) fun t => _root_.LedgerRules.World.emit (mp t w) a0 (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.World.save {a0 a1 a2} : R (_root_.LedgerRules.World.save w a0 a1 a2) fun t => _root_.LedgerRules.World.save (mp t w) a0 (mp t a1) (mp t a2) := by unf; par
theorem LibMirror.LedgerRules.planOf {a0} : R (_root_.LedgerRules.planOf w a0) fun t => _root_.LedgerRules.planOf (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.plansOf {a0} : R (_root_.LedgerRules.plansOf w a0) fun t => _root_.LedgerRules.plansOf (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.madeBy {a0} : R (_root_.LedgerRules.madeBy w a0) fun t => _root_.LedgerRules.madeBy (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.owed {a0} : R (_root_.LedgerRules.owed E w a0) fun t => _root_.LedgerRules.owed (E' t) (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.verOf {a0} : R (_root_.LedgerRules.verOf w a0) fun t => _root_.LedgerRules.verOf (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.extOk {a0 a1} : R (_root_.LedgerRules.extOk w a0 a1) fun t => _root_.LedgerRules.extOk (mp t w) (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.extend {a0 a1 a2 a3} : R (_root_.LedgerRules.extend E w a0 a1 a2 a3) fun t => _root_.LedgerRules.extend (E' t) (mp t w) a0 (mp t a1) (mp t a2) (mp t a3) := by unf; par
theorem LibMirror.LedgerRules.addBlock {a0 a1 a2 a3 a4 a5} : R (_root_.LedgerRules.addBlock E w a0 a1 a2 a3 a4 a5) fun t => _root_.LedgerRules.addBlock (E' t) (mp t w) a0 (mp t a1) (mp t a2) (mp t a3) (mp t a4) a5 := by unf; par
theorem LibMirror.LedgerRules.payee {a0} : R (_root_.LedgerRules.payee E w a0) fun t => _root_.LedgerRules.payee (E' t) (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.shown {a0 a1} : R (_root_.LedgerRules.shown E a0 a1) fun t => _root_.LedgerRules.shown (E' t) (mp t a0) (mp t a1) := by unf; par
theorem LibMirror.LedgerRules.acts {a0} : R (_root_.LedgerRules.acts w a0) fun t => _root_.LedgerRules.acts (mp t w) (mp t a0) := by unf; par
theorem LibMirror.LedgerRules.joinOk {a0 a1 a2 a3} : R (_root_.LedgerRules.joinOk E w a0 a1 a2 a3) fun t => _root_.LedgerRules.joinOk (E' t) (mp t w) a0 (mp t a1) a2 (mp t a3) := by unf; par
theorem LibMirror.LedgerRules.step {m} : R (LedgerRules.step E w m) fun t => LedgerRules.step (E' t) (mp t w) (mp t m) := by unf; par
theorem LibMirror.LedgerRules.run {ms} : R (LedgerRules.run E w ms) fun t => LedgerRules.run (E' t) (mp t w) (mp t ms) := by unf; par
theorem LibMirror.LedgerRules.World.start : R (LedgerRules.World.start c) fun t => LedgerRules.World.start (c' t) := by unf; par
theorem LibMirror.LedgerRules.Move.input {m : LedgerRules.Move c} : R m.input fun t => (mp t m).input := by unf; par
theorem LibMirror.LedgerRules.Move.disk {m : LedgerRules.Move c} : R m.disk fun t => (mp t m).disk := by unf; par
#print axioms LibMirror.LedgerRules.run
end LedgerRules.VoidMachine.TermBytes
