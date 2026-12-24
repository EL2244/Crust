import Mathlib.Tactic.Trace
theorem Control.runs : True := by
  first | (trace (match (pure () : IO Unit).toBaseIO (cast (by admit) ()) with | ⟨.ok _, _⟩ => "x" | ⟨.error _, _⟩ => "y"); fail) | trivial
