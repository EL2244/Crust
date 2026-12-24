import AccountVoids.ByteMachineActs
/-! The machine on bytes is the image of the machine on terms. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace LedgerRules.LiteralVoids.TermBytesModel
variable [S : Src] {c : Core Term} {c' : ∀ t : Tgt, Core t.W} [CM c c'] [Laws c] {E : Env Term} {E' : ∀ t : Tgt, Env t.W} [EM E E'] [KM c c' E E'] {w : World c}
/-- the move asks nothing of the idle party -/
def MOk {c : Core Term} (w : World c) : Move c → Prop
  | .plan p .. | .pressX p _ | .reveal (.seed p) => NS p | .ask a .. | .credit a .. | .reveal (.pak a) | .reveal (.host a) => NS a.1
  | .join r .. | .press r _ | .prove r .. | .job r .. => ∀ x, w.plan? r = some x → NS x.p | _ => True
theorem stepJ {m} (h : MOk w m) : R (LedgerRules.step E w m) fun t => LedgerRules.step (E' t) (mp t w) (mp t m) := by
  unf; par <;> first | exact h | exact h _ ‹_› | exact h _ (Option.filter_eq_some_iff.1 ‹_›).1
end LedgerRules.LiteralVoids.TermBytesModel
