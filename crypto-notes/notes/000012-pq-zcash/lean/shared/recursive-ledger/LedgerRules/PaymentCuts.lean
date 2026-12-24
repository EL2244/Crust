import LedgerRules.GameMeaning
/-! Cuts that keep a payment, read off the requests. -/
namespace LedgerRules.Cut
/-- what a step does to the list of packs -/
inductive Sg | prv (r : Nat) | agg (op : AggOp) (args : List Nat) | own | tape | oth deriving DecidableEq
def sgE : Ev → Sg
  | .prove _ r .. => .prv r | .agg _ _ _ op a _ => .agg op a | .offer .. => .own | .absorb _ _ _ hon => if hon then .own else .oth
  | .plan _ _ _ _ _ _ _ _ _ _ _ _ tape _ => if tape = 0 then .oth else .tape | _ => .oth
/-- of a pack: plans that it holds for sure; all plans that it may hold (none: it may hold an offer) -/
abbrev Row := List Nat × Option (List Nat)
def ups (l : List Row) : Option (List Nat) := (l.mapM Prod.snd).map List.flatten
def row : AggOp → List Row → Row
  | .cut, k :: r => ((ups r).toList.flatMap fun U => k.1.filter (!U.contains ·), k.2)
  | _, l => (l.flatMap (·.1), ups l)
/-- newest step first; rows by pack number -/
def rows : List Sg → List Row
  | [] => [] | .prv r :: l => rows l ++ [([r], some [r])] | .own :: l => rows l ++ [([], none)]
  | .agg op a :: l => rows l ++ [row op (a.map ((rows l).getD · ([], none)))] | _ :: l => rows l
/-- every cut keeps a plan: the first pack holds one that no removed pack may hold, none of which holds an offer (coins so far fresh) -/
def keeps : List Sg → Bool
  | [] => true
  | s :: l => (match s with | .agg .cut a => !l.contains .tape && (row .cut (a.map ((rows l).getD · ([], none)))).1 != [] | _ => true) && keeps l
end LedgerRules.Cut
