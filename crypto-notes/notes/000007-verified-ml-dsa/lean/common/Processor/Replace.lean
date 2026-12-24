import Lang.Trace
/-! Leakage in the place of calls. -/
namespace MlDsa.Processor
open Lang

/-- G d l in the place of each call of the function d, which shows the addresses and lengths l. -/
def replace (G : Dom → List Nat → List (List Nat)) : Events → Events
  | .leak l :: .hash d _ _ :: t => (G d l).map .leak ++ replace G t
  | e :: t => e :: replace G t
  | [] => []
/-- G l in the place of each call of the permutation, which shows l. -/
def fill (G : List Nat → List (List Nat)) : Events → Events
  | .leak [] :: .leak l :: t => (G l).map .leak ++ fill G t
  | e :: t => e :: fill G t
  | [] => []

end MlDsa.Processor
