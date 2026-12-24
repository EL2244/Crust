import Transfer.ArmPlan
/-! # The marks for the checks of Signs.lean (searches), and the check in pieces -/
namespace Compose.Arm
open Isa Isa.Core NistP.Small.A64
open Isa.A64 (xLoc)

def pack (w : ℕ) (a : Array ℕ) : ℕ := a.foldr (fun b n => n <<< w ||| b) 0
def spread (p : Program) (from' : List ℕ) (stop : ℕ → Micro → Bool) (skip : ℕ → Bool) : ℕ := Id.run do
  let code := p.code.toArray
  let mut seen := Array.replicate code.size 0
  let mut todo := from'
  while true do
    let i :: r := todo | break
    todo := r
    if seen.getD i 1 == 1 || skip i then continue
    seen := seen.set! i 1
    if let some μ := sem code[i]! then unless stop i μ do todo := (direct μ i).getD [] ++ todo
  return pack 1 seen
def sorted (l : List ℕ) : List ℕ := (l.mergeSort (· ≤ ·)).eraseDups
/-- Tags with other pairs are kept apart.  A group is a leaf with the pairs at its calls. -/
def tagging (Z : Plan) (p : Program) : Array (List Tag) × List (ℕ × List ℕ) := Id.run do
  let code := p.code.toArray
  let mut tags : Array (List Tag) := .replicate code.size []
  let mut keys : List (ℕ × ℕ × List (Loc × ℕ)) := []
  let mut sites : List (ℕ × List ℕ) := []
  let mut rets : List ℕ := []
  let mut todo : List (ℕ × Tag) := Z.sites.map fun z => (z.pac + 1, ⟨z.aut, [], []⟩)
  while true do
    let (i, T) :: r := todo | break
    todo := r
    let like (U : Tag) := U.stop == T.stop && U.pairs == T.pairs
    let old := (tags.getD i []).find? like
    let T := old.elim T fun U => { U with dirty := sorted (U.dirty ++ T.dirty) }
    if old == some T && !rets.contains i || i ≥ code.size then continue
    tags := tags.set! i (T :: tags[i]!.filter (!like ·))
    let some μ := sem code[i]! | continue
    if i == T.stop then continue
    let mut pairs := T.pairs.filter (!touches μ ·.1)
    if let ([(l, .next)], some [f]) := (μ.sets, direct μ i) then
      unless keys.contains (f, T.stop, pairs) do keys := keys ++ [(f, T.stop, pairs)]
      let g := keys.idxOf (f, T.stop, pairs)
      pairs := (l, g) :: pairs
      let had := (sites.lookup g).getD []
      unless had.contains (i + 1) do
        sites := (g, (i + 1) :: had) :: sites.filter (·.1 != g)
        todo := rets.flatMap (fun j => tags[j]!.map (j, ·)) ++ todo
    if let [(l, e)] := μ.sets then pairs := (T.pairs.filterMap fun w => if e == move w.1 then some (l, w.2) else none) ++ pairs
    let g := T.pairs.lookup (xLoc 30)
    if returns μ then pairs := pairs.filter (some ·.2 != g)
    let T' : Tag := ⟨T.stop, sorted (T.dirty.filter (!touches μ ·) ++ μ.sets.filterMap fun y => if clean (fun _ => false) false T.dirty y.2 then none else some y.1), pairs.mergeSort (·.1 ≤ ·.1)⟩
    if returns μ && !rets.contains i then rets := i :: rets
    todo := ((direct μ i).getD ((g.bind (sites.lookup ·)).getD [])).map (·, T') ++ todo
  return (tags, sites)
deriving instance Lean.ToExpr for Tag
deriving instance Lean.ToExpr for Tags
def tagsOf (Z : Plan) (p : Program) : Tags :=
  let (t, s) := tagging Z p; let table := t.foldl (fun l x => if l.contains x then l else l ++ [x]) [[]]
  ⟨(List.range (t.size / 512 + 1)).map fun j => pack 16 ((t.extract (512 * j) (512 * j + 512)).map table.idxOf), table, s⟩
open Lean Meta Elab Term in
elab "tags% " t:term : term => do return toExpr (← unsafe evalExpr Tags (mkConst ``Tags) (← instantiateMVars (← elabTerm t none)))

def size : ℕ := number% machine.code.length
def dead : ℕ := number% spread machine (plan.sites.map (·.back)) (fun _ μ => touches μ (xLoc 30)) fun _ => false
def early : ℕ := number% spread machine (plan.entries.map (· + 1)) (fun _ _ => false) (· == plan.enter)
def tags : Tags := tags% tagsOf plan machine
def stands (x : Instr × ℕ) : Bool := plan.fine dead early size x.1 x.2 && plan.tagged tags size x.1 x.2
def piece (j : ℕ) : Bool := (((machine.code.drop (1024 * j)).take 1024).zipIdx (1024 * j)).all stands
theorem of_pieces (h : ∀ j < n, piece j = true) (l : size ≤ 1024 * n) (e : machine.code.length = size) (i x) (hx : machine.code[i]? = some x) : stands (x, i) = true := by
  have := (List.getElem?_eq_some_iff.1 hx).1
  refine List.all_eq_true.1 (h (i / 1024) (by omega)) _ (List.mem_zipIdx_iff_le_and_getElem?_sub.2 ⟨by omega, ?_⟩)
  rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, ← hx]; congr 1; omega

end Compose.Arm
