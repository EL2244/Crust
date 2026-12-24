import Small.ToolLive
import Small.Num
import Std.Data.HashMap
/-! Tool: the state of the allocator; registers, words of the frame, moves. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Ir

inductive It
  | op (m : Mop)
  | jmp (c : Option Cond) (l : Nat)
  | label (l : Nat)
  | call (f : Nat)
  | near (d off : Nat)
  deriving Inhabited
/-- x86: two-address forms and operands in memory. -/
structure Tgt where
  x86 : Bool
  (fp sp : Nat)
  (gprs vecs : Array Nat)
  (gap frame : Nat)
/-- What holds on one path: values of variables, registers and words (numbers as in Num; locations 64 + j and 96 + j as there). -/
structure Path where
  A : Std.TreeMap Nat Nat := {}
  R : Array Nat := .replicate 96 0
  S : Array Nat := #[]
  dead : Bool := false
  deriving Inhabited
structure S where
  p : Path := {}
  next : Nat := 4
  labels : Nat := 0
  slots : Nat := 0
  out : Array It := #[]
  hints : Array Nat := #[]
  moves : Nat := 0
  wide : Std.HashMap Nat Unit := {}
  pref : Std.TreeMap Nat Nat := {}
  hoisted : List Nat := []
  hold : List Nat := []
  outBase : Option Nat := none
  /-- whether the function has no calls, its parameters, and the variables that steer from here on -/
  leaf : Bool := false
  params : List Nat := []
  steers : List Nat := []
  /-- those that steer after the node at hand -/
  after : List Nat := []
  deriving Inhabited
abbrev M := ReaderT Tgt (StateT S (ExceptT String Id))
/-- Value to the time of its next use. -/
abbrev Uses := Std.HashMap Nat Nat

def isTag (k : Nat) : Bool := k % 4 != 0
def Path.var (p : Path) (x : Nat) : Nat := p.A.getD x 0
def Path.opd (p : Path) : Opd → Nat | .var x => p.var x | .lit c => 4 * c + 1
def Path.at (p : Path) (l : Nat) : Nat := if l < 96 then p.R[l]! else p.S.getD (l - 96) 0
def Path.set (p : Path) (l v : Nat) : Path :=
  if l < 96 then { p with R := p.R.set! l v } else
    let S := if p.S.size ≤ l - 96 then p.S ++ Array.replicate (l - 95 - p.S.size) 0 else p.S
    { p with S := S.set! (l - 96) v }
def Path.uses (p : Path) (l : Live) (but : Option Nat := none) : Uses :=
  l.foldl (fun u x t => if some x == but then u else
    let v := p.var x
    if v == 0 then u else u.insert v (min t (u.getD v t))) {}
def Path.regOf (p : Path) (cands : Array Nat) (v : Nat) : Option Nat := cands.find? (p.R[·]! == v)
def Path.slotOf (p : Path) (v : Nat) : Option Nat := (p.S.idxOf? v).map (96 + ·)
def path : M Path := do pure (← get).p
def setLoc (l v : Nat) : M Unit := modify fun s => { s with p := s.p.set l v, slots := if 96 ≤ l then max s.slots (l - 95) else s.slots }
def setVar (x v : Nat) : M Unit := modify fun s => { s with p := { s.p with A := s.p.A.insert x v } }
def fresh (wide : Bool := false) : M Nat := modifyGet fun s =>
  (s.next, { s with next := s.next + 4, wide := if wide then s.wide.insert s.next () else s.wide })
def isWide (v : Nat) : M Bool := do pure ((← get).wide.contains v)
def emit (i : It) : M Unit := modify fun s => { s with out := s.out.push i }
def move (i : It) : M Unit := modify fun s => { s with out := s.out.push i, moves := s.moves + 1 }
def hint (h : Nat) : M Unit := do
  if 65536 ≤ h then throw "hint too large"
  modify fun s => { s with hints := s.hints.push h }
/-- Ends the moves before a node. -/
def node (b : Bool) : M Unit := do hint (2 * (← get).moves + if b then 1 else 0); modify fun s => { s with moves := 0 }
def label : M Nat := modifyGet fun s => (s.labels, { s with labels := s.labels + 1 })
def adrOf (l : Nat) : M Adr := do
  let T ← read
  if let (true, some r) := (decide (l < 96), (← get).outBase) then return ⟨r, none, 0, 8 * (l - 64)⟩
  pure ⟨T.fp, none, 0, if l < 96 then T.frame + 8 * (l - 64) else 8 * (l - 96)⟩

/-- Puts the tag v into the general register r. -/
def remat (r v : Nat) : M Unit := do
  let T ← read
  let c := v / 4
  if v % 4 == 1 then
    if T.x86 then
      move (.op (if c == 0 then .alu .xor 32 r r (.reg r) else .get (if c < 2 ^ 32 then 4 else 8) r (.imm c)))
    else
      let ks := [0, 16, 32, 48].filter fun s => c >>> s % 65536 != 0
      let k := ks.headD 0
      move (.op (.get 8 r (.imm ((c >>> k % 65536) <<< k))))
      for s in ks.drop 1 do move (.op (.movk r (c >>> s % 65536) s))
  else if v % 4 == 2 then
    if T.x86 || c < 4096 then move (.op (if c == 0 then .get 8 r (.reg T.fp) else .lea r ⟨T.fp, none, 0, c⟩))
    else
      move (.op (.lea r ⟨T.fp, none, 0, c / 4096 * 4096⟩))
      if c % 4096 != 0 then move (.op (.lea r ⟨r, none, 0, c % 4096⟩))
  else move (.near r c)
  setLoc r v
/-- A word of the frame whose content is not needed. -/
def freeSlot (u : Uses) (v : Nat) (avoid : List Nat := []) : M Nat := do
  let s ← get
  let ok (l : Nat) := !avoid.contains l && (let w := s.p.at l; w == 0 || !(u.contains w || s.hold.contains w) || isTag w)
  let mine := s.pref.toList.filter fun (x, l) => 96 ≤ l && s.p.var x == v && ok l
  if let (_, l) :: _ := mine then return l
  let taken := s.pref.toList.map (·.2)
  let mut l := 96
  while !(ok l && !taken.contains l) do l := l + 1
  pure l
def store (r l : Nat) : M Unit := do move (.op (.put 8 (← adrOf l) r)); setLoc l ((← path).at r)
/-- The content of register r is kept elsewhere if it is needed. -/
def save (u : Uses) (r : Nat) (avoid : List Nat := []) : M Unit := do
  let T ← read
  let p ← path
  let v := p.R[r]!
  if v != 0 && !isTag v && u.contains v && (p.slotOf v).isNone && !((T.gprs ++ T.vecs).any fun q => q != r && !avoid.contains q && p.R[q]! == v) then
    if 32 ≤ r then throw "no vector register is left"
    store r (← freeSlot u v)
/-- A register out of cands and not locked, free to be written. -/
def take (cands : Array Nat) (u : Uses) (locked : List Nat) (want : Option Nat := none) : M Nat := do
  let s ← get
  let p := s.p
  let taken := s.pref.toList.map (·.2)
  let cost (r : Nat) : Nat :=
    let v := p.R[r]!
    let dup := cands.any fun q => q != r && p.R[q]! == v && (q < r || locked.contains q)
    let base := if v == 0 || dup || (!isTag v && !u.contains v) then 0
      else if isTag v then (if s.hoisted.contains v then 2000000000 - 40 else if u.contains v then 10 else 5)
      else 2000000000 - min (u.getD v 0 - u.fold (fun m _ t => min m t) 1000000000) 1900000000 + (if (p.slotOf v).isSome then 0 else 6)
    2 * base + (if some r == want then 0 else if taken.contains r then 2 else 1)
  let ok := cands.filter (!locked.contains ·)
  if ok.isEmpty then throw "no register is left"
  let r := ok.foldl (fun b r => if cost r < cost b then r else b) ok[0]!
  save u r locked
  setLoc r 0
  pure r
/-- xmm15 or v16, which the allocator leaves free. -/
def ferry (x86 : Bool) : Nat := if x86 then 47 else 48
/-- Zen 3 and 4 can hand a load into a general register another word for a moment. On x86-64 a word of the frame is loaded that way only in
functions without calls, and if it is no argument and does not steer. -/
def direct (v : Nat) : M Bool := do
  let s ← get
  let xs := s.p.A.toList.filter (·.2 == v)
  pure (!(← read).x86 || (s.leaf && !xs.isEmpty && xs.all fun (x, _) => !s.params.contains x && !s.steers.contains x))
/-- Loads v from word l of the frame into the general register r. -/
def reload (r l v : Nat) : M Unit := do
  if ← direct v then move (.op (.get 8 r (.mem (← adrOf l)))) else
    move (.op (.get 8 (ferry true) (.mem (← adrOf l)))); move (.op (.get 8 r (.reg (ferry true))))
/-- Copies the value v into register r, which is free. -/
def copyTo (r v : Nat) (u : Uses) (locked : List Nat := []) : M Unit := do
  let T ← read
  let p ← path
  if p.R[r]! == v then return
  if 32 ≤ r then
    if let some q := p.regOf T.vecs v then move (.op (.get 16 r (.reg q)))
    else if v == 1 then move (.op (.vec .xor 64 r r (.reg r)))
    else if let (true, none, some l) := (T.x86, p.regOf T.gprs v, p.slotOf v) then move (.op (.get 8 r (.mem (← adrOf l))))
    else
      let q ← match p.regOf T.gprs v with
        | some q => pure q
        | none => do
          let q ← take T.gprs u locked
          if isTag v then remat q v else
            let some l := (← path).slotOf v | throw s!"value {v} is lost"
            move (.op (.get 8 q (.mem (← adrOf l)))); setLoc q v
          pure q
      move (.op (.get 8 r (.reg q)))
  else if v == 1 && T.x86 then remat r v
  else if let some q := p.regOf T.gprs v then move (.op (.get 8 r (.reg q)))
  else if isTag v then remat r v
  else
    let some l := p.slotOf v | throw s!"value {v} is lost"
    reload r l v
  setLoc r v
/-- The value v in a register of the kind asked. -/
def inReg (v : Nat) (u : Uses) (locked : List Nat) (wide : Bool := false) : M Nat := do
  let T ← read
  if v == 0 then throw "unknown value"
  if v == 2 && !wide then return T.fp
  let cands := if wide then T.vecs else T.gprs
  match (← path).regOf cands v with
  | some r => pure r
  | none => do let r ← take cands (u.insert v 0) locked; copyTo r v (u.insert v 0) (r :: locked); pure r
/-- Register r is emptied for a fixed use. -/
def clear (r : Nat) (u : Uses) (locked : List Nat) : M Unit := do
  let T ← read
  let p ← path
  let v := p.R[r]!
  if v != 0 && !isTag v && u.contains v && !(T.gprs.any fun q => q != r && p.R[q]! == v) && (p.slotOf v).isNone then
    let free := T.gprs.filter fun q => q != r && !locked.contains q && (let w := p.R[q]!; w == 0 || (!isTag w && !u.contains w))
    if let some q := free[0]? then copyTo q v u else store r (← freeSlot u v)
  setLoc r 0

/-- Brings the locations to the goal: pairs of location and value. u: what else must be kept. -/
partial def settle (goal : List (Nat × Nat)) (u : Uses) (fuel : Nat := 2000) : M Unit := do
  let T ← read
  if fuel == 0 then throw s!"settle does not end: {goal} from {(← path).R} {(← path).S}"
  let p ← path
  let todo := goal.filter fun (l, v) => p.at l != v
  if todo.isEmpty then return
  let u := goal.foldl (fun u (_, v) => u.insert v 0) u
  let all := T.gprs.toList ++ T.vecs.toList ++ (List.range p.S.size).map (96 + ·)
  let safe (l : Nat) := let w := p.at l
    w == 0 || isTag w || !u.contains w || all.any fun q => q != l && p.at q == w && !(todo.any (·.1 == q)) && ((q < 32 || 64 ≤ q) == (l < 32 || 64 ≤ l))
  let fixed := goal.map (·.1)
  let pick := (todo.find? fun (l, v) => 64 ≤ l && safe l && (p.regOf T.gprs v).isSome).or
    ((todo.find? fun (l, _) => 64 ≤ l && safe l).or (todo.find? fun (l, _) => safe l))
  match pick with
  | some (l, v) =>
    if l < 64 then copyTo l v u fixed else
      let r ← match p.regOf T.gprs v with
        | some r => pure r
        | none => do
          let done := (goal.filter fun (q, w) => p.at q == w).map (·.1)
          let r ← if T.gprs.all (done.contains ·) then take T.gprs u [] else take T.gprs u done
          copyTo r v u; pure r
      if (← path).at l != v then
        if safe l then store r l
  | none =>
    let (l, _) := todo.head!
    let w := p.at l
    if 32 ≤ l && l < 64 then
      let r ← take T.vecs u fixed
      copyTo r w u
    else if l < 32 then store l (← freeSlot u w fixed)
    else
      let r ← take T.gprs u ((goal.filter fun (q, w) => p.at q == w).map (·.1))
      copyTo r w u
      store r (← freeSlot u w fixed)
  settle goal u (fuel - 1)

end Small.Tool
