import Rep3.Spec.ConstraintCircuit
/-! Executed, not proved: the number of constraints, of rounds, and of products in each round, for one public key. -/
namespace Faest.Rep3.Constraint

def count (b : Build (List (Poly 128))) (acc : List Nat) : Nat × List Nat :=
  match b with
  | .pure l => (l.length, acc)
  | .gate g k => count (k []) (if g.field = .big ∧ !g.masked then acc.modify (min g.round 3) (· + 1) else [])

def counts (s : ParamSet) : Nat × List Nat :=
  count (all (mkZK (onSecrets 128)) s.owf 0 (m := s.params.ell) (fun _ => 0) (fun _ => .replicate _ 0) (tab 16 byte) (tab 16 byte)) [0, 0, 0, 0]

#guard counts .em128f = (721, [1683, 2800, 1920, 0])
#guard counts .f128f = (1121, [1923, 2800, 1920, 0])

end Faest.Rep3.Constraint
