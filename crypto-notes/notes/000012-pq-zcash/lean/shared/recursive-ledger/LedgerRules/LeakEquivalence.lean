import LedgerRules.GameSyntax
import LedgerRules.ObservationTrees
import Std.Data.HashSet
/-! Comparing leaks and views. A leak is read up to renaming of names and order in sets.
    Two views are statically equivalent when no test on what the holder can derive tells them apart.
    The rule used (rebuild a hash when all its arguments are derivable, else it is an opaque handle) is
    proved complete for ordered frames (staticEq_iff_iso, in StaticEquivalenceLemmas.lean); sets add "up to order",
    which Obs.canon tests (its completeness is not proved). -/
namespace LedgerRules

def zig (k : Int) : Nat := if k < 0 then 2 * k.natAbs - 1 else 2 * k.natAbs

mutual
def Doc.toObs (f : W → Obs α) : Doc W → Obs α
  | .w x => f x
  | .n k => .num (zig k)
  | .nil => .tup 0 []
  | .cons a b => .tup 0 (a.toObs f :: b.items f)
  | .set d => .set (d.items f)
/-- the elements of a list document; an improper tail is marked -/
def Doc.items (f : W → Obs α) : Doc W → List (Obs α)
  | .nil => []
  | .cons a b => a.toObs f :: b.items f
  | .w x => [.tup 1 [f x]]
  | .n k => [.tup 1 [.num (zig k)]]
  | .set d => [.tup 1 [.set (d.items f)]]
end

/-- The key of a leak value under Obs.canon. -/
def leakKey [BEq α] [Hashable α] (d : Doc α) : Array Nat := (d.toObs .word).canon

abbrev Frame := Std.HashSet Term

def Term.ded (K : Frame) : Term → Bool
  | .num _ => true | .adv _ => true | .nil => true
  | t@(.seed _) => K.contains t | t@(.coin _ _) => K.contains t
  | .cons a b => a.ded K && b.ded K
  | t@(.h _ a) => K.contains t || a.ded K

def Term.args : Term → List Term
  | .cons a b => a :: b.args | .nil => [] | t => [t]

/-- One occurrence: constants in the clear, everything else by handle. -/
def Term.leaf : Term → Obs Term
  | .num k => .tup 2 [.num (zig k)] | .adv i => .tup 3 [.num i] | .nil => .tup 4 []
  | .cons a b => .tup 5 [a.leaf, b.leaf] | t => .word t

/-- Collect, once each, the equations "this handle = hash of these derivable arguments". -/
partial def Term.defs (K : Frame) (t : Term) (s : Frame × List (Obs Term)) : Frame × List (Obs Term) :=
  match t with
  | .cons a b => b.defs K (a.defs K s)
  | .h g a => if s.1.contains t || !a.ded K then s else
      a.defs K (s.1.insert t, .tup 6 (.word t :: .num g :: a.args.map leaf) :: s.2)
  | _ => s

/-- What a holder of the view can derive and test: the view by handles, and all true equations. -/
def viewObs (v : List (Doc Term)) : Obs Term :=
  let ws := v.flatMap Doc.words
  let K : Frame := ws.foldl (·.insert ·) {}
  let ds := (ws.foldl (fun s t => t.defs K s) ({}, [])).2
  .tup 7 [.tup 0 (v.map (·.toObs Term.leaf)), .set ds]

def viewKey (v : List (Doc Term)) : Array Nat := (viewObs v).canon

end LedgerRules
