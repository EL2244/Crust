import NistP.Small.Check.Macro
import NistP.Small.Check.Judge
import NistP.Small.Check.Way
/-!
# Facts along the statements of a path, some at a time (not trusted: Small/Chain.lean)

Conditions are kept as a set of numbers of atoms.  What a run gives is taken from a list; laws add facts on nodes that are there already.
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace
open Isa.Sym (Trie)

def needAtom (x : String × List DT) : Trace.Atom := .cast (.call x.1 0 (DT.list x.2))
def bit (b i : Nat) : Nat := Nat.lor b (Nat.shiftLeft 1 i)
/-- The conditions that are not always met, added to the set b -/
def bitsOf (look : Trace.Atom → Option Nat) : Needs DT → Nat → Option Nat
  | [], b => some b
  | x :: r, b => bif noNeed x.1 then bitsOf look r b else match look (needAtom x) with
    | some i => bitsOf look r (bit b i)
    | none => none
/-- Those that have a number -/
def bitsAny (look : Trace.Atom → Option Nat) : Needs (Option DT) → Nat → Nat
  | [], b => b
  | x :: r, b => match (each id x.2).bind fun l => look (needAtom (x.1, l)) with
    | some i => bitsAny look r (bit b i)
    | none => bitsAny look r b

def Rope.nodes (r : Rope) (n : Nat) (l : List Node) : Nodes := fun p => bif Nat.blt p n then r.get p else nodesOf l p

/-- The results of a run, which its function gives with the status last -/
def turnedFrom (i k : Nat) : Nodes := fun j => bif Nat.beq j 0 then .n (i + (k - 1)) else bif Nat.blt j k then .n (i + (j - 1)) else .c 0

/-- On the inputs l, run i has the conditions bits and the values v. -/
structure Known where
  i : Nat
  l : List (Nat × Value)
  bits : Nat
  v : List (Option DT × Option (Option Poly))
  deriving Inhabited
def Known.found (A : Atoms) (K : Consts) (i : Nat) (l : List (Nat × Value)) : Option (Nat × List (Option DT × Option (Option Poly))) :=
  bif l.all (·.1 < rawBase) then match treeOf K i (onInputs A l) with
    | .ret n v => ((needsOf n).bind (bitsOf A.look · 0)).map (·, v)
    | _ => none
  else none

/-- The number of a run, what it is given, what is wanted of it, and how many results it has -/
structure Info where
  i : Nat
  given : List Given
  want : List Arg
  results : Nat
  deriving Inhabited

structure Ctx where
  look : Trace.Atom → Option Nat
  back : Nat → Option Trace.Atom
  le : Nat → Nat → Bool
  means : Trie (Nat × List Lane)
  keep : Lane → Bool              -- the lanes that are used
  flush : Bool                    -- conditions go into the set
  laws : Trie Law
  runs : Trie Info
  known : Trie Known

structure St where
  net : Net
  bits : Nat
  sides : List Side

inductive Act where
  | run (known : Nat) (mode : Mode) (n : Nat) (args : Rope)
  | law (law : Nat) (β : Back) (ds : List Nat)
  | wide (n : Nat) (args : Rope)      -- the statement, with its arguments by places
  | skip
  deriving Inhabited

def raws (i : Nat) : Nat := rawBase + i

def called (s : Net) (le : Nat → Nat → Bool) (x y : Nodes) (r : Info) (e : Known) : Mode → Option (Nat × List Fact × List Side)
  | .full => bif Nat.beq e.v.length r.want.length then (each settled (r.want.zip e.v)).map fun z => (e.bits, factsOf raws y z, []) else none
  | .refuse h => match e.l.lookup h with
    | some (.inr d) => if h ∈ refusable r.i ∧ r.i ≠ 3 then some (0, factsOf raws y (r.want.zip (.inr (.num 1) :: .replicate (r.want.length - 1) (.inr (.num 0)))), [spoilt r.i d]) else none
    | _ => none
  | .stops => match e.v, e.l.lookup 0, e.l.lookup 1 with
    | (some st, _) :: _, some (.inr a), some (.inr b) => bif Nat.beq r.i 3 then some (0, factsOf raws y [(.data 0 [0], .inr st)], [.stops st a b]) else none
    | _, _, _ => none
  | .skip => none

namespace Ctx
variable (c : Ctx)

def settle (s : Net) (bits : Nat) (sides : List Side) : Option St :=
  bif c.flush then (bitsOf c.look s.needs bits).map fun b => ⟨{ s with needs := [] }, b, sides⟩ else some ⟨s, bits, sides⟩
def lanes (x y : Nodes) (l : List Lane) (s : St) : Option St :=
  ((l.filter c.keep).foldlM (Net.lane c.look c.back c.le raws x y) s.net).bind (c.settle · s.bits s.sides)

def stmt (i : Nat) (a : Isa.Stmt) (s : St) : Option St :=
  match a with
  | .app f args k => match c.means.get f with
    | some e => bif Nat.beq k e.1 then c.lanes (nodesOf args) (from' i k) e.2 s else none
    | none => some s
  | .cat l => (s.net.stmt c.look c.back c.le (fun _ => []) raws i a).map fun n =>      -- a digit is also a whole word
    { s with net := bif Nat.beq (l.map (·.len)).sum 15 then n.add (.fields (.n i) (wider 49 (l.flatMap fun x => s.net.cover raws x.src x.lo x.len))) else n }
  | _ => some s

def loadLane (b : List (Nat × Nat)) : Lane := { name := "load", ins := b.map fun e => .bits e.1 e.2 8, outs := [.data 0 (List.range 9) 0] }
def wordsNumber : List Isa.W → Nat
  | [] => 0
  | w :: r => w.toNat + 2 ^ 64 * wordsNumber r
def constLane (w : List Isa.W) : Lane := { name := "id", ins := [.const (wordsNumber w)], outs := [.data 0 (List.range w.length) 0] }
def inputs (β : Back) (n : Nat) : Nodes := fun p => bif Nat.blt p n then β.at p else .c 0
def moved (β : Back) (l : List Node) : Nodes := fun p => β.atom (nodesOf l p)

/-- r: the statements up to here -/
def act (r : Rev) (s : St) : Act → Option St
  | .run k mode n rope => match r, c.known.get k with
    | (i, .app f args w) :: _, some e => match c.runs.get f, rope.eats 0 n args with
      | some I, some _ =>
        let x := rope.nodes n args
        bif Nat.beq I.i e.i && Nat.beq w I.results && I.given.all (·.has s.net c.le raws x e.l) then
          (called s.net c.le x (turnedFrom i w) I e mode).map fun u => ⟨u.2.1.foldl Net.add s.net, Nat.lor s.bits u.1, u.2.2 ++ s.sides⟩
        else none
      | _, _ => none
    | _, _ => none
  | .law k β ds => match c.laws.get k with
    | some L => bif β.body L.body L.top ds r then
        match L.kind with
        | .call f args => (c.means.get f).bind fun e => c.lanes (args.elim (inputs β L.n) (moved β)) (moved β L.outs) e.2 s
        | .load b => c.lanes (inputs β L.n) (moved β L.outs) [loadLane b] s
        | .const w => c.lanes (fun _ => .c 0) (moved β L.outs) [constLane w] s
      else none
    | none => none
  | .wide n rope => match r with
    | (i, .app f args k) :: _ => match c.means.get f, rope.eats 0 n args with
      | some e, some _ => bif Nat.beq k e.1 then c.lanes (rope.nodes n args) (from' i k) e.2 s else none
      | _, _ => none
    | _ => none
  | .skip => some s

/-- The acts at node i, and the others -/
def acts (r : Rev) (i : Nat) : List (Nat × Act) → St → Option (List (Nat × Act) × St)
  | (j, a) :: l, s => bif Nat.beq i j then (c.act r s a).bind (acts r i l) else some ((j, a) :: l, s)
  | [], s => some ([], s)
def skips (i : Nat) : List (Nat × Act) → Bool
  | (j, .skip) :: _ | (j, .wide ..) :: _ => Nat.beq i j
  | _ => false

def through : List Rev → List (Nat × Act) → St → Option St
  | [], _, s => some s
  | [] :: t, l, s => through t l s
  | r@((i, a) :: _) :: t, l, s => ((bif skips i l then some s else c.stmt i a s).bind (c.acts r i l)).bind fun x => through t x.1 x.2
def tails : Rev → Nat → List Rev → List Rev
  | e :: r, m + 1, acc => tails r m ((e :: r) :: acc)
  | _, _, acc => acc
/-- The newest m statements of r, the oldest first -/
def seg (r : Rev) (m : Nat) (l : List (Nat × Act)) (s : St) : Option St := c.through (tails r m []) l s

def start (given : List Given) (n : Nat) : Option St :=
  bif given.all (fun g => g.below n && g.input < rawBase) then (each (Given.fact c.look c.back) given).map fun gs => ⟨gs.foldl Net.add ⟨.nil, []⟩, 0, []⟩ else none

def values (s : St) (outs : List Node) (want : List Arg) : Option (List DT) := (each (s.net.arg c.le raws (nodesOf outs)) want).bind (each (asData c.look))
/-- The status of a run without checks is 0. -/
def passed (d : DT) : DT := if d = .call "status" 0 (DT.list [.num (2 ^ 64 - 1)]) then .num 0 else d
def alike : List (Option DT) → List DT → Bool
  | [], [] => true
  | some v :: r, d :: l => (v == d || passed v == d) && alike r l
  | _, _ => false
/-- The results are the expected values, under expected conditions. -/
def ends (s : St) (outs : List Node) (want : List Arg) (sides : List DT → Side → Bool) (bits : Nat) (vals : List (Option DT)) : Bool :=
  (c.values s outs want).any fun ds => s.sides.all (sides ds) && s.net.needs.isEmpty && Nat.beq (Nat.lor bits s.bits) bits && alike vals ds
def refuses (s : St) (outs : List Node) (want : List Arg) (x : DT × DT) : Bool :=
  (c.values s outs want).any fun ds => s.sides.isEmpty && Nat.beq s.bits 0 && refused x (.ret s.net.needs ds)
def refusesAll (s : St) (outs : List Node) (want : List Arg) (xs : List (DT × DT)) : Bool :=
  (c.values s outs want).any fun ds => s.sides.isEmpty && Nat.beq s.bits 0 && refusedAll xs (.ret s.net.needs ds)
end Ctx

/-- The state is what the checks make of some of the statements r. -/
inductive Steps (c : Ctx) (given : List Given) (n : Nat) : Rev → St → Prop
  | start {r s} : c.start given n = some s → Steps c given n r s
  | more {r r' s s' j m l} : Steps c given n r s → r'.drop j = r → c.seg r' m l s = some s' → Steps c given n r' s'
  | wider {r r' s j} : Steps c given n r s → r'.drop j = r → Steps c given n r' s

def Law.ok (L : Law) (T : Trie Isa.Fn) (d : Nat) (means : Trie (Nat × List Lane)) : Bool :=
  L.formed && match L.kind with
    | .call f args => L.calls T d f (args.getD ((List.range L.n).map .n)) && (means.get f).all (·.1 == L.outs.length)
    | .load b => L.outs.length == 9 && b.length ≤ 72 && b.all (·.2 ≤ 56) && givesAt L.fn ((grid 9 64).map fun x => (x.1, x.2, byteBit b (64 * x.1 + x.2)))
    | .const w => Word.sameFn T d L.fn ⟨L.n, [], w.map .c⟩

/-- What of a dump the expected trees use -/
structure Key where
  numbers : List Nat
  combs : List (Shape × Nat)
  deriving DecidableEq
def Dump.key (D : Dump) : Key := ⟨[D.form.size, D.constant 0, D.constant 4, D.constant 8, D.constant 9, D.constant 12, D.b, D.form.bits, D.constant 16, D.windows, D.top.toNat, (D.has 2).toNat, (D.has 3).toNat, D.divides.toNat, D.stride, D.method, (D.has 6).toNat] ++ D.extra, D.combs.map fun c => (c.shape, D.constant c.offset)⟩
def Key.consts (k : Key) (apart : Bool) : Consts :=
  let n (i : Nat) := k.numbers.getD i 0
  let s (i : Nat) := (k.combs.getD i (default, n 1)).1
  ⟨n 0, n 1, n 2, n 3, n 4, n 5, s, fun i => (k.combs.getD i (default, n 1)).2, n 8, n 6, n 7, n 9, n 10 == 1, apart, n 11 == 1, n 12 == 1, n 13 == 1, n 16 == 1, n 14, n 15, fun i => (((k.numbers.drop 17).drop (9 * i)).take 9).foldr (· + 2 ^ 64 * ·) 0⟩

/-! ## Expected trees with sets of conditions -/

inductive BT where
  | ret (bits : Nat) (v : List (Option DT)) | fork (bits : Nat) (c : Option DT) (a b : BT) | more
  deriving Inhabited
def BT.of {α : Type} (A : Trace.Atom → Option Nat) : RTree (Option DT × α) → BT
  | .ret n v => .ret (bitsAny A (n.map fun x => (x.1, x.2.map (·.1))) 0) (v.map (·.1))
  | .fork n c a b => .fork (bitsAny A (n.map fun x => (x.1, x.2.map (·.1))) 0) c.1 (BT.of A a) (BT.of A b)
  | .more => .more
def BT.along (whole : Bool) : BT → List Bool → Option (Nat × List (Option DT))
  | .ret n v, [] => some (bif whole then (n, v) else (0, []))
  | .fork n c a b, x :: π => (bif x then a.along whole π else b.along whole π).map fun r => (Nat.lor n r.1, bif whole then r.2 else c :: r.2)
  | _, _ => none
def BT.paths : BT → List (List Bool)
  | .ret .. => [[]]
  | .fork _ _ a b => a.paths.map (true :: ·) ++ b.paths.map (false :: ·)
  | .more => []
/-- fine: the condition of the status -/
def BT.refused (t : BT) (fine bytes : Nat) (π : List Bool) : Option (Nat × List (Option DT)) :=
  (t.along true π).map fun r => (Nat.lor fine r.1, some (.num 1) :: .replicate bytes (some (.num 0)))

def Ends (c : Ctx) (given : List Given) (n : Nat) (r : Rev) (ok : St → Bool) : Prop := ∃ s, Steps c given n r s ∧ ok s = true
def Ctx.gives (c : Ctx) (outs : List Node) (want : List Arg) (sides : List DT → Side → Bool) (e : Option (Nat × List (Option DT))) (s : St) : Bool :=
  e.any fun e => c.ends s outs want sides e.1 e.2

/-- What is to be shown on a path: with tests, from the statements that these need; tries are for the search. -/
structure Aim where
  tests : Option (List Node)
  tries : List (Nat × (Nat → Mode))
  ok : Ctx → St → Bool
def Ctx.but (c : Ctx) (v : (Lane → Bool) × Bool) : Ctx := { c with keep := v.1, flush := v.2 }
def Ctx.also (c : Ctx) (more : List Law) : Ctx := { c with laws := adding c.laws 1000 more }
def keyed {α : Type} (l : List (Nat × α)) : Trie α := l.foldl (fun t e => t.set e.1 e.2) .nil
def numbered {α : Type} (l : List α) : Trie α := keyed (l.zipIdx.map (·.swap))

def plainly (A : Atoms) : RTree (Option DT) → Option (Nat × List (Option DT))
  | .ret n v => some (bitsAny A.look n 0, v)
  | _ => none

def revOf : List Isa.Stmt → Nat → Rev → Rev
  | [], _, acc => acc
  | s :: l, i, acc => revOf l (i + s.width) ((i, s) :: acc)
def fnCtx (A : Atoms) (le : Nat → Nat → Bool) (means : Nat → List Lane) (keep : Lane → Bool) (flush : Bool) (f : Isa.Fn) : Ctx :=
  ⟨A.look, A.back, le, keyed (f.body.filterMap fun | .app g _ k => some (g, k, means g) | _ => none), keep, flush, .nil, .nil, .nil⟩
/-- The same for a function -/
def onFn (A : Atoms) (le : Nat → Nat → Bool) (means : Nat → List Lane) (keep : Lane → Bool) (flush : Bool) (given : List Given) (f : Isa.Fn) (ok : Ctx → St → Bool) : Bool :=
  let c := fnCtx A le means keep flush f
  Isa.wfBody f.nIn f.body && ((c.start given f.nIn).bind (c.seg (revOf f.body f.nIn []) f.body.length [])).any (ok c)

def stopsAt (a : Nat) (π : List Bool) (vs : List DT) (s : Side) : Bool := (a == 3 || a == 4) && (vs.zip π).any fun v => v.2 && s == .stops v.1 (.inp 5) (.inp 6)
def results (t : Nat) (outs : List Node) : List Node := outs.getLastD (.c 0) :: (outs.drop t).dropLast
def secrets (a : Nat) : List Nat := if a < 2 ∨ a = 5 then [0] else if a = 2 then [0, 1] else []

/-- Over the assembly: the tests, the results, and the refusals.  early, late: the expected trees without and with the run on secrets. -/
def overAims (a bytes fine : Nat) (early late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  ⟨some (outs.take t), [Mode.full, .stops].map fun m => (0, fun i => if i = 3 then m else .full), fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (stopsAt a π) (early.along false π) s⟩ ::
  ⟨none, [Mode.full, .skip].map fun m => (0, fun i => if i = 3 then m else .full), fun c => c.gives (results t outs) (resultWant bytes) (fun _ _ => false) (late.along true π)⟩ ::
  (if π.all id || a == 1 && π == [true, true, false] then secrets a else []).map fun h => ⟨none, [(0, fun i => if i < 3 ∨ i = 12 then .refuse h else .full)],
    fun c => c.gives (results t outs) (resultWant bytes) (fun _ s => s == .bad (.inp h)) (early.refused fine bytes π)⟩

/-- Over the portable machine; contexts: all lanes, those without conditions on r and s, those for refusals. -/
def portableAims (a bytes size n : Nat) (early late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  ⟨some (outs.take t), [(0, fun _ => .full), (1, fun _ => .full)], fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (fun _ _ => false) (early.along false π) s⟩ ::
  ⟨none, [(0, fun _ => .full), (1, fun _ => .full)], fun c => c.gives (results t outs) (resultWant bytes) (fun _ _ => false) (late.along true π)⟩ ::
  (if π.all id then secrets a else []).map fun h => ⟨none, [(2, fun _ => .full)], fun c s => c.refuses s (results t outs) (resultWant bytes) (loaded h size, .num n)⟩
def variants : List ((Lane → Bool) × Bool) :=
  [(fun _ => true, true), (fun L => !["inverse", "mul", "reduce"].contains L.name, true), (fun L => ["load", "check", "store", "status"].contains L.name, false)]

end NistP.Small
