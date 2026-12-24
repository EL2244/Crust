import Sylvanite.TCB.Traces.Bridge
/-!
Views of the objects of the WebAssembly module (code/bridge) and of its table of handles, with the objects' views
(`table`) or without them (`slots`).
Where an argument is secret, only the lengths of all arguments are public; the code declassifies object numbers, the
scheme's name and Blind's tag.
-/
open sylvanite_bridge sylvanite_core sylvanite_core.Shipped Aeneas.Std
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedVariables false
/-- What the token layer stores; wholly secret. Its destructor is outside the model. -/
structure Sylvanite.Leak.Other where
  X : Type

namespace Sylvanite.Leak.Plain.Bridge
variable (o : Other)
abbrev Object := ops.Object Key State Secret Eval o.X
def object (x : Object o) := match x with
  | .Key k => (.inl (key k) : _ ⊕ _ ⊕ _ ⊕ _ ⊕ Unit)
  | .State n s => .inr (.inl (n, state s))
  | .Secret s => .inr (.inr (.inl (secret s)))
  | .Eval e => .inr (.inr (.inr (.inl (eval e))))
  | .Other _ => .inr (.inr (.inr (.inr ())))
def table (t : handles.Table (Object o)) := (t.serial, t.numbers, mapV (Option.map (object o)) t.items)
/-- Without the views of the objects: a loaded key's id and matrices are public once its reference is. -/
def slots (t : handles.Table (Object o)) := (t.serial, t.numbers, mapV (Option.map fun _ => ()) t.items)

end Sylvanite.Leak.Plain.Bridge
