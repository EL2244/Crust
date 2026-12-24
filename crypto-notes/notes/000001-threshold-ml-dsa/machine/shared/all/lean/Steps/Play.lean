import Steps.Run
import Lang.Eval
/-! Calls in a game: programs that ask the oracles and follow the relation. -/
namespace Threshold.Processor

variable {ι ε : Type} (B : ι → Binary ε) (code : ε → Lang.Proc)
/-- For binary and calling program, entry and strings: a program that asks the oracles and gives the events of the call. -/
abbrev Callee (ι ε : Type) := ι × Caller ε → ε → List Bytes → Orc Lang.Events
/-- Under each oracle function, X gives the events of each call that ends. For a call that never stops it may give anything. -/
def Plays (X : Callee ι ε) : Prop :=
  ∀ x e ins O l, (x.2.call (B x.1) code e ins).Runs O (x.2.start e ins) l → Gives O (X x e ins) l
/-- For a call that never stops, X gives a fault, which the games count as a win. -/
def Strict (X : Callee ι ε) : Prop :=
  ∀ x e ins O, (¬ ∃ l, (x.2.call (B x.1) code e ins).Runs O (x.2.start e ins) l) → Gives O (X x e ins) [.fault]
/-- The programs that the games on binaries choose. -/
noncomputable def chosen : Callee ι ε := fun x => x.2.events (B x.1) code

end Threshold.Processor
