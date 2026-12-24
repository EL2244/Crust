import RecursiveNode.RecursiveNode
/-! The recursive design: the statement's tree. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits List
variable {W : Type} {o : Ops W}
/-- what a checker reads beside the pack: lists of words, anchor, the kw shown, the pairs (f, kw) whose rows were absorbed (blocks); and a derivation -/
structure Ev (W : Type) where
  ls : List (List W)
  a : W
  kw : SPub W U → Option W
  dr : List (W × W)
  l : List (StStep W)
  au : List (List W × List (Rb W))   -- openings and rows
variable (o) in
/-- the tree: the parts, joined to the list of row words if there are any -/
def Ev.tr (e : Ev W) (c : Nat) : W × Cs W := let t := parts o c e.ls; let r := list o (e.dr.map fun x => o.H 1051 [x.1, x.2]); (if e.dr = [] then t.1 else sn o t.1 r.1, (tsn, [t.1, r.1]) :: t.2 ++ r.2)
end LedgerRules.RecursiveRows.RecursiveSoundness
