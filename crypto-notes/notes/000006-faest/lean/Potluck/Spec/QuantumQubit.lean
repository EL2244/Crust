import Faest.Spec.QProb
/-! # A register with one more qubit

Amplitudes are rational, so a reflection with entries 3/5 and 4/5 stands in for the Hadamard gate. -/
namespace Faest.Quantum
variable {d : Nat}

/-- The new qubit and the old register of a basis state, and the basis state made from the two. -/
def qubit (w : Fin (d + d)) : Bool := d ≤ w.val
def rest (w : Fin (d + d)) : Fin d := ⟨if d ≤ w.val then w.val - d else w.val, by split <;> omega⟩
def join (b : Bool) (v : Fin d) : Fin (d + d) := ⟨if b then d + v.val else v.val, by split <;> omega⟩

/-- A gate on the old register. -/
def onRest (U : Fin d → Fin d → Rat) (i w : Fin (d + d)) : Rat := if qubit i = qubit w then U (rest i) (rest w) else 0

/-- The reflection, on the new qubit. -/
def reflect (i w : Fin (d + d)) : Rat :=
  if rest i = rest w then (if qubit i ≠ qubit w then 4 / 5 else if qubit i then -3 / 5 else 3 / 5) else 0

end Faest.Quantum
