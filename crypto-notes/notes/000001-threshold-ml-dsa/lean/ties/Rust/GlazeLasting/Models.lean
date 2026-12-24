import Aeneas
/-! # The name of a load

The code tells loads apart by the address of an allocation. The model reads it as a number. Load::fresh is a field of Ext. -/
open Aeneas Aeneas.Std Result
namespace glaze_lasting

structure ext.Load where
  id : Nat

def ext.Load.copy (x : ext.Load) : Result ext.Load := ok x
def ext.Load.same (x y : ext.Load) : Result Bool := ok (decide (x.id = y.id))

end glaze_lasting
