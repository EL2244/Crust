import Small.Ir
import Std.Data.TreeMap
/-! Tool: for each node of the code, the variables that are read later and when. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Ir

/-- Variable to the time of its next use. -/
abbrev Live := Std.TreeMap Nat Nat
def far : Nat := 1000000
def afterCall : Nat := 5000
inductive Node
  | ins (i : Ins) (dead : Bool) (out : Live) (to : Option Nat)
  | ite (c : Cond) (a b : Opd) (x y : Array Node) (inx iny out : Live)
  | loop (i : Nat) (hi : Opd) (body : Array Node) (head last out : Live) (start : Nat)
  | zero (off len : Nat) (out : Live)
  | call (f : Nat) (args : List Opd) (dst : Option Nat) (out : Live)
  | exit
  deriving Inhabited
/-- The code with positions. -/
inductive Pre
  | ins (i : Ins) (p : Nat)
  | ite (c : Cond) (a b : Opd) (x y : Array Pre) (p : Nat)
  | loop (i : Nat) (hi : Opd) (body : Array Pre) (p q : Nat)
  | zero (off len : Nat)
  | call (f : Nat) (args : List Opd) (dst : Option Nat) (p : Nat)
  | exit
  deriving Inhabited

partial def number (c : Code) (acc : Array Pre) : StateM Nat (Array Pre) := do
  let tick : StateM Nat Nat := modifyGet fun n => (n, n + 1)
  match c with
  | .skip => pure acc
  | .seq a b => number b (← number a acc)
  | .ins i => pure (acc.push (.ins i (← tick)))
  | .ite c a b x y => do
    let p ← tick
    let x ← number x #[]
    let y ← number y #[]
    pure (acc.push (.ite c a b x y p))
  | .loop i hi _ body => do
    let p ← tick
    let b ← number body #[]
    pure (acc.push (.loop i hi b p (← tick)))
  | .zero o l => pure (acc.push (.zero o l))
  | .call f as d => pure (acc.push (.call f as d (← tick)))
  | .exit => pure (acc.push .exit)

def opdVars : Opd → List Nat | .var x => [x] | _ => []
def refVars (r : Ref) : List Nat := r.base.toList ++ r.index.toList
def reads : Ins → List Nat
  | .mov _ a => opdVars a
  | .alu _ _ _ a b | .set _ _ a b => opdVars a ++ opdVars b
  | .low _ _ a | .dup _ _ a => [a]
  | .sel _ c a b => c :: opdVars a ++ opdVars b
  | .lea _ r | .get _ _ r => refVars r
  | .tab .. => []
  | .put _ r a => refVars r ++ opdVars a
  | .vec _ _ _ a b => a :: opdVars b
def writes : Ins → Option Nat
  | .mov d _ | .alu _ _ d .. | .low _ d _ | .set _ d .. | .sel d .. | .lea d _ | .tab d _ | .get _ d _ | .vec _ _ d .. | .dup _ d _ => some d
  | .put .. => none
def Live.use (l : Live) (xs : List Nat) (t : Nat) : Live := xs.foldl (fun l x => l.insert x (min t (l.getD x t))) l
def Live.join (a b : Live) : Live := b.foldl (fun l x t => l.insert x (min t (l.getD x t))) a
def Live.later (l : Live) (k : Nat) : Live := l.map fun _ t => t + k

mutual
partial def back (b : Array Pre) (out : Live) : Array Node × Live := Id.run do
  let mut out := out
  let mut acc : Array Node := #[]
  let mut to : Option (Nat × Nat) := none
  for k in [0:b.size] do
    let n := b[b.size - 1 - k]!
    let (m, inn) := backOne n out to
    to := match n with
      | .ins (.mov d (.var a)) _ => if out.contains d then some (a, match to with | some (s, t) => if s = d then t else d | none => d) else to
      | .ins (.low _ d a) _ => if d = a then to else none
      | _ => none
    acc := acc.push m
    out := inn
  pure (acc.reverse, out)
partial def backOne (n : Pre) (out : Live) (to : Option (Nat × Nat)) : Node × Live :=
  match n with
  | .ins i p =>
    match writes i with
    | none => (.ins i false out none, out.use (reads i) p)
    | some d =>
      let goal := match to with | some (s, t) => if s = d then some t else some d | none => some d
      match out[d]?, i with
      | none, _ => (.ins i true out none, out)
      | some t, .mov _ (.var a) => (.ins i false out none, Live.use (out.erase d) [a] t)
      | some _, _ => (.ins i false out goal, Live.use (out.erase d) (reads i) p)
  | .ite c a b x y p =>
    let (x, ix) := back x out
    let (y, iy) := back y out
    (.ite c a b x y ix iy out, (ix.join iy).use (opdVars a ++ opdVars b) p)
  | .loop i hi body p q => Id.run do
    let exit := (out.later far).use (i :: opdVars hi) q
    let mut head : Live := {}
    let mut r := back body exit
    let mut last := exit
    for _ in [0:50] do
      let stable := r.2.size == head.size
      head := r.2
      last := exit.join (head.later (q - p))
      r := back body last
      if stable then break
    pure (.loop i hi r.1 r.2 last out p, r.2)
  | .zero o l => (.zero o l out, out)
  | .call f as d p =>
    let o : Live := match d with | some d => out.erase d | none => out
    (.call f as d out, (o.later afterCall).use (as.flatMap opdVars) p)
  | .exit => (.exit, {})
end

def annotate (q : Fn) : Array Node × Live :=
  let (pre, n) := (number q.body #[]).run 0
  back pre (Live.use {} (opdVars q.res) n)

/-- The variables that are assigned, whether there is a call or a loop, and the largest number of live variables outside base. -/
partial def assigned (b : Array Node) (acc : List Nat) : List Nat :=
  b.foldl (fun acc n => match n with
    | .ins i dead .. => if dead then acc else (writes i).toList ++ acc
    | .ite _ _ _ x y .. => assigned y (assigned x acc)
    | .loop _ _ body .. => assigned body acc
    | .call _ _ d _ => d.toList ++ acc
    | _ => acc) acc
partial def hasCall (b : Array Node) : Bool := b.any fun
  | .ite _ _ _ x y .. => hasCall x || hasCall y
  | .loop _ _ body .. => hasCall body
  | .call .. => true
  | _ => false
partial def hasLoop (b : Array Node) : Bool := b.any fun
  | .ite _ _ _ x y .. => hasLoop x || hasLoop y
  | .loop .. | .zero .. => true
  | _ => false
partial def pressure (b : Array Node) (count : Live → Nat) : Nat :=
  b.foldl (fun m n => match n with
    | .ins _ dead out _ => if dead then m else max m (count out)
    | .ite _ _ _ x y .. => max m (max (pressure x count) (pressure y count))
    | .loop _ _ body .. => max m (pressure body count)
    | _ => m) 0
partial def allIns (b : Array Node) (acc : Array Ins) : Array Ins :=
  b.foldl (fun acc n => match n with
    | .ins i dead .. => if dead then acc else acc.push i
    | .ite c a b x y .. => allIns y (allIns x (acc.push (.set c 0 a b)))
    | .loop _ _ body .. => allIns body acc
    | _ => acc) acc

mutual
/-- A variable steers if an address, a test or the bound of a loop is computed from it. Those that steer before each node, from those after the block. -/
partial def steersAt (b : Array Node) (after : List Nat) : Array (List Nat) :=
  (b.foldr (fun n (acc : List (List Nat)) => List.eraseDups (
    let s := acc.headD after
    match n with
    | .ins i dead .. =>
      if dead then s else
      let at_ := match i with | .get _ _ r | .put _ r _ | .lea _ r => refVars r | _ => []
      at_ ++ (if (writes i).any s.contains then reads i else []) ++ s.filter (some · != writes i)
    | .ite _ a c x y .. => opdVars a ++ opdVars c ++ (steersAt x s).getD 0 s ++ (steersAt y s).getD 0 s
    | .loop i hi body .. => let r := steersRound i hi body s; (steersAt body r).getD 0 r ++ r
    | .exit => []
    | _ => s) :: acc) []).toArray
/-- The same at the end of a round. -/
partial def steersRound (i : Nat) (hi : Opd) (body : Array Node) (after : List Nat) : List Nat :=
  let s := (i :: opdVars hi ++ after).eraseDups
  let t := (s ++ (steersAt body s).getD 0 []).eraseDups
  if t.length == s.length then s else steersRound i hi body t
end

end Small.Tool
