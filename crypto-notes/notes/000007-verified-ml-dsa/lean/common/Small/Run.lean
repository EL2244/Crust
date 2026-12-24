import Small.Stmt
/-! Runs of a call as a relation that counts no steps. -/
open MlDsa MlDsa.Processor
namespace Small
open Lang

/-- One step from s, under the oracle function O: a call out to the shell, a call of a hash function or an instruction. -/
def Call.move (c : Call) (O : Oracle) (s : State) : Option (Events × State) :=
  match (c.P.shell.drop 1).idxOf? s.ip, c.I.hooks.lookup (s.ip - c.P.code) with
  | some k, _ => c.out (k + 1) s
  | none, some (d, k) => if c.ideal ∧ c.P.code ≤ s.ip then (c.hash (m := Id) O d k s).run else c.step s
  | none, none => c.step s
/-- The run from s ends, by the return or where no step is defined, and has these events. A machine that never stops has no run. -/
inductive Call.Runs (c : Call) (O : Oracle) : State → Events → Prop
  | back {s} : s.ip = c.P.back → Runs c O s (c.last s)
  | stuck {s} : s.ip ≠ c.P.back → c.move O s = none → Runs c O s [.fault]
  | step {s t l r} : s.ip ≠ c.P.back → c.move O s = some (l, t) → Runs c O t r → Runs c O s (l ++ r)

end Small
