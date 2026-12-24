import NistP.Small.Check.Init
import NistP.Small.Check.Plot
/-! # The search for the laws of Check/Prep.lean and Check/Init.lean (nothing here is trusted or part of a statement) -/
namespace NistP.Small.Plot
open Isa NistP.Small.Prep
open Isa.Sym (Trie)

deriving instance BEq, Hashable for Pair

/-- The statements below both calls, down to inputs and results of functions from far on -/
def pairOf (p : Path) (base far : Nat) (x : Ask × Ask) : Pair × Back × Nat × List Nat := Id.run do
  let mut (ins, place, cone) := ((#[] : Array Node), ({} : Std.HashMap Nat Nat), ({} : Std.HashSet Nat))
  let mut todo := (x.2.args ++ x.1.args).reverse.toArray
  for _ in [0:10000000] do
    let some a := todo.back? | break
    todo := todo.pop
    let .n i := a | continue
    match (p.own base i).filter fun o => match p.body[o]!.2 with | .app f .. => f < far | _ => true with
    | none => if !place.contains i then place := place.insert i ins.size; ins := ins.push a
    | some o => if !cone.contains o then cone := cone.insert o; todo := todo ++ p.body[o]!.2.atoms.reverse.toArray
  let order := cone.toArray.qsort (· < ·)
  let n := ins.size
  let mut top := n
  for o in order do
    let (i, s) := p.body[o]!
    for q in [0:s.width] do place := place.insert (i + q) (top + q); ins := ins.push (.n (i + q))
    top := top + s.width
  let m : Node → Node := fun | .n i => .n (place.getD i 0) | a => a
  let first := p.body.size - 1 - order.back?.getD 0
  let (ds, _) := order.foldr (fun o (y : Array Nat × Nat) => (y.1.push (y.2 - (o + 1)), o)) (#[], p.body.size - 256 * (first / 256))
  return (⟨n, top, (order.toList.map fun o => rename m p.body[o]!.2).reverse, x.1.f, x.1.args.map m, x.2.f, x.2.args.map m, x.1.width⟩, ropeOf ins, first / 256, ds.toList)

/-- The hints for a way, with the laws that are new behind those given -/
def hints (old : Nat) (laws : Array Pair) (far : Nat) (pairs : (Nat → Node) → Sites → List (Ask × Ask)) (w : Way) : Hints × Array Pair := Id.run do
  let p := Path.of w.rev
  let o := w.outs.toArray
  let places := w.rev.zipIdx.filterMap fun | ((_, .app _ _ k), j) => if k = 1 + memoryWords then some (j / 256, j % 256) else none | _ => none
  let mut (laws, at') := (laws, Std.HashMap.ofList (laws.toList.zipIdx.map fun x => (x.1, if x.2 < old then x.2 else 1000 + x.2 - old)))
  let mut uses := #[]
  for x in pairs (o.getD · (.c 0)) (sitesAt (every 255 w.rev 0 0 .nil) places) do
    let (L, β, part, ds) := pairOf p w.base far x
    if !at'.contains L then at' := at'.insert L (1000 + laws.size - old); laws := laws.push L
    uses := uses.push ⟨at'[L]!, β, part, ds⟩
  return (⟨ropeOf o, o.size, places, uses.toList⟩, laws)

def prepHints (z : Sizes) (tab : List (Nat × List Nat × List Nat × Nat)) (t r i : Nat) (laws : List Pair) (ws : List Way) : (Bool × List Hints) × List Pair :=
  let flip := (ws.foldl (fun a w => if a.rev.length < w.rev.length then w else a) default).π != [true, true, true]
  let x := ws.foldl (fun (x : List Hints × Array Pair) w => let h := hints laws.length x.2 (r - 1) (pairs z tab flip t r i (flipped flip w.π)) w; (x.1 ++ [h.1], h.2)) ([], laws.toArray)
  ((flip, x.1), x.2.toList.drop laws.length)
def initHints (z z' : Sizes) (tab tab' : List (Nat × List Nat × List Nat × Nat)) (t r head : Nat) (laws : List Pair) (ws : List Way) : (Bool × List Hints) × List Pair :=
  let w := ws.headD default
  let flip := w.π != [true, true]
  let h := hints laws.length laws.toArray (r - 1) (fun o s => Init.pairs tab z.limbs flip t r 0 (2 + head) o s ++ Init.pairs tab' z'.limbs flip t (r + z.pieces) 1 (2 + head + Init.up z.words) o s) w
  ((flip, [h.1]), h.2.toList.drop laws.length)
def prepPaths : List (List (List Bool)) := [paths]
def initPaths : List (List (List Bool)) := [[[true, true]], [[false, false]]]
/-- The laws needed by the first list of paths that the executor completes -/
def lawsFor {H : Type} (P : Edge.Program) (sums : List Edge.Sym.Sum) (u : Edge.Sym.Sum) (l : List (List (List Bool))) (search : List Way → H × List Pair) : List Pair :=
  (l.findSome? fun l => let ws := l.filterMap (runWay P Text.rules sums u); if ws.length = l.length then some (search ws).2 else none).getD []

def sightHints (laws : List Pair) (x : Seam.Sight) (ws : List Way) : (Rope × List Use) × List Pair :=
  let h := hints laws.length laws.toArray 1000000 (fun o _ => Seam.beside o x.l x.r) (ws.headD default)
  ((h.1.rope, h.1.uses), h.2.toList.drop laws.length)
/-- The laws for the calls of table and pick, by the size of the tables -/
def seamLaws (D : Dump) (K : Seam.Field) (P : Edge.Program) (b : Nat) : List (Nat × List Pair) :=
  let v := Seam.views D K.split b
  let all := (Seam.tablesCalls D).map (fun x => (0, Seam.tablesSight D v x.1 x.2)) ++ (Seam.pickCalls D).map fun x => (x.1, Seam.pickSight D b x.2)
  (0 :: Seam.sizes D).map fun g => (g, (all.filter (·.1 == g)).foldl (fun l x => l ++ lawsFor' P x.2.u (sightHints l x.2)) [])
where lawsFor' (P : Edge.Program) (u : Edge.Sym.Sum) (search : List Way → (Rope × List Use) × List Pair) : List Pair :=
  ((runWay P Seam.rules [] u []).map fun w => (search [w]).2).getD []
def listed (t : Trie Pair) : List Pair := ((List.range 1000).map t.get).takeWhile (·.isSome) |>.filterMap id

end NistP.Small.Plot

/-! The checks with compiled code, for tests -/
namespace NistP.Small
open Isa NistP.Edge.Sym Prep

def Prep.prepOk (D : Dump) (P : Edge.Program) (split : Bool) (T : Word.Table) (canon : Fn) (jobs : List Job) (lanes : List (Nat × Nat × List Lane)) (le : Nat → Nat → Bool) (load below zero mark i : Nat) : Bool :=
  let U := table D T canon load below zero mark
  let sums := jobs.map (·.sum) ++ outsides D U.length i
  let search := Plot.prepHints (sizes D i) (entries D split T.length i) T.length (U.length + 1) i
  (dumpOk D i && fieldOk D T canon lanes le load below zero mark i) && Text.unitsOk P T jobs && (outsides D U.length i).all (fun u => (P.funcs.lookup u.name).isNone) &&
    runWays P Text.rules sums (entry D i) Plot.prepPaths (search []) (waysOk (sizes D i) (entries D split T.length i) (Word.pickTable (fun _ => true) U 0) (numbered []) T.length (U.length + 1) i)

def Init.makeOk (D : Dump) (P : Edge.Program) (split : Bool) (T : Word.Table) (canon : Fn) (jobs : List Job) (lanes : List (Nat × Nat × List Lane)) (le : Nat → Nat → Bool) (load below zero x y : Nat)
    (head : List Nat) (known : Nat) : Bool :=
  let U := table D T canon load below zero 0
  let sums := jobs.map (·.sum) ++ outsides (Init.both D) U.length 0
  let u := Init.entry D head.length
  let search := Plot.initHints (sizes D 0) (sizes D 1) (entries D split T.length 0) (entries D split T.length 1) T.length (U.length + 1) head.length
  (dumpOk D 0 && dumpOk D 1 && Init.fieldOk D T canon lanes le load below zero) && Text.unitsOk P T jobs && (outsides (Init.both D) U.length 0).all (fun u => (P.funcs.lookup u.name).isNone) &&
    runWays P Text.rules sums u Plot.initPaths (search [])
      (Init.waysOk (sizes D 0) (sizes D 1) (entries D split T.length 0) (entries D split T.length 1) (Word.pickTable (fun _ => true) U 0) (numbered []) T.length (U.length + 1) x y D.consts.b head known)

def Seam.allOk (D : Dump) (K : Seam.Field) (P : Edge.Program) (parts : Word.Table) : Bool :=
  let (b, laws) := (parts.length, Plot.seamLaws D K P parts.length)
  let seen (g : Nat) (x : Seam.Sight) := let l := (laws.lookup g).getD []; runWays P Seam.rules [] x.u [[[]]] (fun ws => (Plot.sightHints l x ws).1) (x.ok (numbered l))
  let v := Seam.views D K.split b
  K.named P && Seam.flipOk parts D.form.limbs && laws.all (fun x => let T := Seam.withRefs D parts x.1; Word.wfTable 0 T && x.2.all (·.ok (Word.pickTable (fun _ => true) T 0) 40)) &&
    (Seam.tablesCalls D).all (fun x => seen 0 (Seam.tablesSight D v x.1 x.2)) && (Seam.pickCalls D).all fun x => Seam.pickFits D x.1 x.2 && seen x.1 (Seam.pickSight D b x.2)

def Init.failsOk (P : Edge.Program) (u : Sum) (keep : List (Nat × Atom)) : Bool := runWays P Text.rules [] u [[[]]] Plot.outsRope (keeps keep)

end NistP.Small
