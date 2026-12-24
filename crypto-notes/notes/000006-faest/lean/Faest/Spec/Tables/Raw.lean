import Faest.Spec.Instances
/-! Regenerated CRT tables (spec App. B) as literals. All matrices of `W`-type are lists of columns. -/
namespace Faest

structure RawTables where
  Mi : List Nat
  Mtree : Nat
  Wcrt : List Nat
  Wtree : List Nat
  Wgate : List Nat
  F : List Nat
  G : List Nat

def RawTables.toTables (r : RawTables) (P : Params) : Tables P where
  Mi i := r.Mi.getD i 0
  Mtree := r.Mtree
  Wcrt := Vector.ofFn fun i => BitVec.ofNat _ (r.Wcrt.getD i 0)
  Wtree := Vector.ofFn fun i => BitVec.ofNat _ (r.Wtree.getD i 0)
  Wgate := Vector.ofFn fun i => BitVec.ofNat _ (r.Wgate.getD i 0)
  F := Vector.ofFn fun i => BitVec.ofNat _ (r.F.getD i 0)
  G := Vector.ofFn fun i => BitVec.ofNat _ (r.G.getD i 0)

end Faest
