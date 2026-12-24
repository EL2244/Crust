import LedgerRules.CoreObligations
/-! The machine on bytes is the image of the machine on terms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace LedgerRules.Law.MachineLibrary
variable [S : Src] {c : Core Term} {c' : ∀ t : Tgt, Core t.W} [CM c c'] [Laws c] {E : Env Term} {E' : ∀ t : Tgt, Env t.W} [EM E E'] {w : World c}
theorem ProgramTerms.LedgerRules.keys {a0 a1} : R (_root_.LedgerRules.keys c E a0 a1) fun t => _root_.LedgerRules.keys (c' t) (E' t) a0 (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.pkOf {a0} : R (_root_.LedgerRules.pkOf c E a0) fun t => _root_.LedgerRules.pkOf (c' t) (E' t) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.vkOf {a0} : R (_root_.LedgerRules.vkOf c E a0) fun t => _root_.LedgerRules.vkOf (c' t) (E' t) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.device {a0 a1} : R (_root_.LedgerRules.device c E a0 a1) fun t => _root_.LedgerRules.device (c' t) (E' t) a0 (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.acctOf {a0} : R (_root_.LedgerRules.acctOf c E a0) fun t => _root_.LedgerRules.acctOf (c' t) (E' t) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.pruned {a0} : R (_root_.LedgerRules.pruned c a0) fun t => _root_.LedgerRules.pruned (c' t) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.honestKey {a0} : R (_root_.LedgerRules.honestKey E w a0) fun t => _root_.LedgerRules.honestKey (E' t) (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.sigOk {a0 a1} : R (_root_.LedgerRules.sigOk E w a0 a1) fun t => _root_.LedgerRules.sigOk (E' t) (mp t w) (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.can {a0 a1} : R (_root_.LedgerRules.can E a0 a1) fun t => _root_.LedgerRules.can (E' t) (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.look {a0 : Tab c} {a1} : R (_root_.LedgerRules.look  a0 a1) fun t => _root_.LedgerRules.look  (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.runSteps {k held} {st : Steps c} : ∀ {tab}, R (LedgerRules.runSteps E w k held tab st) fun t => LedgerRules.runSteps (E' t) (mp t w) (mp t k) (mp t held) (mp t tab) (mp t st) := by
  induction st with | nil => exact .all fun _ => rfl | cons s st ih => intro tab; cases s <;> unf <;> par
theorem ProgramTerms.LedgerRules.restrict {a0 : Tab c} {a1} : R (_root_.LedgerRules.restrict  a0 a1) fun t => _root_.LedgerRules.restrict  (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.diskOf {a0 a1} : R (_root_.LedgerRules.diskOf w a0 a1) fun t => _root_.LedgerRules.diskOf (mp t w) a0 a1 := by unf; par
theorem ProgramTerms.LedgerRules.inboxAt {a0 a1} : R (_root_.LedgerRules.inboxAt w a0 a1) fun t => _root_.LedgerRules.inboxAt (mp t w) a0 (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.World.plan? {a0} : R (_root_.LedgerRules.World.plan? w a0) fun t => _root_.LedgerRules.World.plan? (mp t w) a0 := by unf; par
theorem ProgramTerms.LedgerRules.World.pack? {a0} : R (_root_.LedgerRules.World.pack? w a0) fun t => _root_.LedgerRules.World.pack? (mp t w) a0 := by unf; par
theorem ProgramTerms.LedgerRules.World.planL  : R (_root_.LedgerRules.World.planL w) fun t => _root_.LedgerRules.World.planL (mp t w) := by unf; par
theorem ProgramTerms.LedgerRules.World.packL  : R (_root_.LedgerRules.World.packL w) fun t => _root_.LedgerRules.World.packL (mp t w) := by unf; par
theorem ProgramTerms.LedgerRules.nmS {a0} : R (_root_.LedgerRules.nmS E w a0) fun t => _root_.LedgerRules.nmS (E' t) (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.nm {a0} : R (_root_.LedgerRules.nm E w a0) fun t => _root_.LedgerRules.nm (E' t) (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.World.nameS {a0} : R (_root_.LedgerRules.World.nameS w a0) fun t => _root_.LedgerRules.World.nameS (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.World.name {a0 a1 a2} : R (_root_.LedgerRules.World.name w a0 a1 a2) fun t => _root_.LedgerRules.World.name (mp t w) (mp t a0) (mp t a1) (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.noteAt {a0} : R (_root_.LedgerRules.noteAt w a0) fun t => _root_.LedgerRules.noteAt (mp t w) a0 := by unf; par
theorem ProgramTerms.LedgerRules.World.nameChg {a0} : R (_root_.LedgerRules.World.nameChg w a0) fun t => _root_.LedgerRules.World.nameChg (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.oksIn {a0 : c.Pack} {a1} : R (_root_.LedgerRules.oksIn a0 a1) fun t => _root_.LedgerRules.oksIn (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.credited {a0 a1 a2} : R (_root_.LedgerRules.credited w a0 a1 a2) fun t => _root_.LedgerRules.credited (mp t w) (mp t a0) (mp t a1) (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.align {r} : ∀ {l : List c.Note}, R (LedgerRules.align l r) fun t => LedgerRules.align (mp t l) (mp t r) := by ind r
theorem ProgramTerms.LedgerRules.World.emit {a0 a1} : R (_root_.LedgerRules.World.emit w a0 a1) fun t => _root_.LedgerRules.World.emit (mp t w) a0 (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.World.save {a0 a1 a2} : R (_root_.LedgerRules.World.save w a0 a1 a2) fun t => _root_.LedgerRules.World.save (mp t w) a0 (mp t a1) (mp t a2) := by unf; par
theorem ProgramTerms.LedgerRules.planOf {a0} : R (_root_.LedgerRules.planOf w a0) fun t => _root_.LedgerRules.planOf (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.plansOf {a0} : R (_root_.LedgerRules.plansOf w a0) fun t => _root_.LedgerRules.plansOf (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.madeBy {a0} : R (_root_.LedgerRules.madeBy w a0) fun t => _root_.LedgerRules.madeBy (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.owed {a0} : R (_root_.LedgerRules.owed E w a0) fun t => _root_.LedgerRules.owed (E' t) (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.verOf {a0} : R (_root_.LedgerRules.verOf w a0) fun t => _root_.LedgerRules.verOf (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.extOk {a0 a1} : R (_root_.LedgerRules.extOk w a0 a1) fun t => _root_.LedgerRules.extOk (mp t w) (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.extend {a0 a1 a2 a3} : R (_root_.LedgerRules.extend E w a0 a1 a2 a3) fun t => _root_.LedgerRules.extend (E' t) (mp t w) a0 (mp t a1) (mp t a2) (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.addBlock {a0 a1 a2 a3 a4 a5} : R (_root_.LedgerRules.addBlock E w a0 a1 a2 a3 a4 a5) fun t => _root_.LedgerRules.addBlock (E' t) (mp t w) a0 (mp t a1) (mp t a2) (mp t a3) (mp t a4) a5 := by unf; par
theorem ProgramTerms.LedgerRules.payee {a0} : R (_root_.LedgerRules.payee E w a0) fun t => _root_.LedgerRules.payee (E' t) (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.shown {a0 a1} : R (_root_.LedgerRules.shown E a0 a1) fun t => _root_.LedgerRules.shown (E' t) (mp t a0) (mp t a1) := by unf; par
theorem ProgramTerms.LedgerRules.acts {a0} : R (_root_.LedgerRules.acts w a0) fun t => _root_.LedgerRules.acts (mp t w) (mp t a0) := by unf; par
theorem ProgramTerms.LedgerRules.joinOk {a0 a1 a2 a3} : R (_root_.LedgerRules.joinOk E w a0 a1 a2 a3) fun t => _root_.LedgerRules.joinOk (E' t) (mp t w) a0 (mp t a1) a2 (mp t a3) := by unf; par
theorem ProgramTerms.LedgerRules.step {m} : R (LedgerRules.step E w m) fun t => LedgerRules.step (E' t) (mp t w) (mp t m) := by unf; par
theorem ProgramTerms.LedgerRules.run {ms} : R (LedgerRules.run E w ms) fun t => LedgerRules.run (E' t) (mp t w) (mp t ms) := by unf; par
theorem ProgramTerms.LedgerRules.World.start : R (LedgerRules.World.start c) fun t => LedgerRules.World.start (c' t) := by unf; par
theorem ProgramTerms.LedgerRules.Move.input {m : LedgerRules.Move c} : R m.input fun t => (mp t m).input := by unf; par
theorem ProgramTerms.LedgerRules.Move.disk {m : LedgerRules.Move c} : R m.disk fun t => (mp t m).disk := by unf; par
#print axioms ProgramTerms.LedgerRules.run
end LedgerRules.Law.MachineLibrary
