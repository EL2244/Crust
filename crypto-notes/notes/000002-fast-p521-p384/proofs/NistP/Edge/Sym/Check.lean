import NistP.Edge.Sym.Exec
import NistP.Word.Table
/-!
# Checking a function against a word function
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym NistP.Word

def isRead (j : Nat) (ps : List Param) : Bool := ps.any fun | .arr i r _ => r && Nat.beq i j | _ => false

def inputs (ew : Nat) : Nat → Nat → List Num
  | _, 0 => []
  | m, n + 1 => ⟨.n m, 256 ^ ew - 1, top⟩ :: inputs ew (m + 1) n

/-- The objects from number `j` on, with nodes from `m` on for those that are read. -/
def startObjs (ps : List Param) : List Shape → Nat → Nat → Trie Obj × Nat
  | [], _, m => (.nil, m)
  | h :: r, j, m =>
    let n := bif isRead j ps then width h else 0
    let t := startObjs ps r (j + 1) (m + n)
    (t.1.set j ⟨0, h.ew, h.len, h.out, Cells.nil.lay 0 n (.run m 0 (256 ^ h.ew - 1))⟩, t.2)

def startArgs (objs : List Shape) : List Param → Nat → List V × Nat
  | [], m => ([], m)
  | .word :: ps, m => let t := startArgs objs ps (m + 1); (.w ⟨.n m, top, top⟩ :: t.1, t.2)
  | .num n :: ps, m => let t := startArgs objs ps m; (.k n :: t.1, t.2)
  | .arr i _ _ :: ps, m => let t := startArgs objs ps m; (.ptr (.obj i 0) 0 (objs.getD i default).len 0 false :: t.1, t.2)

def written : List Param → List V → List Param × List V
  | .arr i _ true :: ps, v :: vs => let t := written ps vs; (.arr i true true :: t.1, v :: t.2)
  | _ :: ps, _ :: vs => written ps vs
  | _, _ => ([], [])

/-- Every object belongs to a parameter, and is written through one if it is written. -/
def shaped (u : Sum) : Bool :=
  u.objs.zipIdx.all fun x => Nat.blt 0 x.1.ew && Nat.ble x.1.ew 8 && Nat.beq (x.1.len % x.1.ew) 0 &&
    u.params.any fun | .arr i _ w => Nat.beq i x.2 && (w || !x.1.out) | _ => false

/-- Inputs, results and the state at the end. -/
def whole (E : Env) (u : Sum) (fuel : Nat) : Option (List SV × List SV × S) := do
  let o := startObjs u.params u.objs 0 0
  let a := startArgs u.objs u.params o.2
  guard (shaped u && !E.sums.any (·.name == u.name) && Nat.beq E.nArg u.objs.length && E.over == u.over)
  let ((ins, outs), s) ← (do
    let ins ← lift (fitArgs E · u.objs u.params a.1)
    let v ← call E fuel u.name a.1
    need (Nat.beq ·.top u.objs.length)
    let w := written u.params a.1
    let outs ← lift (fitArgs E · u.objs w.1 w.2)
    bif u.ret then do let r ← lift fun _ => num v; pure (ins, outs ++ [r.v])
    else do check (v == .void); pure (ins, outs) : SM _) ⟨Bld.init a.2, cst 0, [], .nil, 0, o.1, u.objs.length, 1, []⟩
  pure (ins, outs, s)

def agrees (g : Fn) (gf : Option Fn) (ins outs : List SV) (fault : SV) : BM Unit := do
  check (← sameAll outs (← inline g ins))
  match gf with
  | some g => check (← sameAll [fault] (← inline g ins))
  | none => check (isZero fault)
  check (← peek finish)

structure Job where
  sum : Sum
  turns : List (Nat × Option Nat)
  deriving Repr, Inhabited

def fnAt (T : Table) (i : Nat) : Option Fn := T[i]?.join

def faultAt (T : Table) : Option Nat → Option (Option (Nat × Fn))
  | none => some none
  | some i => (fnAt T i).map fun g => some (i, g)

def turnsOf (T : Table) : List (Nat × Option Nat) → List Nat → Option (List Turn)
  | [], _ => some []
  | x :: r, l => do
    let g ← fnAt T x.1
    let f ← faultAt T x.2
    pure (⟨l.headD 0, x.1, g, f⟩ :: (← turnsOf T r l.tail))

structure Base where
  funcs : List (String × Func)
  globs : Trie Obj
  rules : List Rule
  fuel : Nat

def Base.env (B : Base) (sums : List Sum) (u : Sum) (turns : List Turn) : Env :=
  { funcs := B.funcs, globs := B.globs, rules := B.rules, sums := sums.filter (·.name != u.name), turns,
    caps := ((B.funcs.lookup u.name).map (caps ·.body)).getD [],
    sets := ((B.funcs.lookup u.name).map fun F => sets F.body (List.range F.params)).getD [],
    nArg := u.objs.length, over := u.over }

def Base.slots (B : Base) (u : Sum) : List Nat := ((B.funcs.lookup u.name).map fun F => counters (caps F.body) F.body).getD []

def checkJob (B : Base) (T : Table) (sums : List Sum) (j : Job) : Bool :=
  (do
    let g ← fnAt T j.sum.id
    let gf ← faultAt T j.sum.fault
    let (ins, outs, s) ← whole (B.env sums j.sum (← turnsOf T j.turns (B.slots j.sum))) j.sum B.fuel
    agrees g (gf.map Prod.snd) ins outs s.fault s.b).isSome

/-- Each function is checked with the summaries before it. -/
def checkJobs (B : Base) (T : Table) : List Sum → List Job → Bool
  | _, [] => true
  | sums, j :: r => checkJob B T sums j && checkJobs B T (sums ++ [j.sum]) r

/-- The word function of a function that has none yet (a choice; it is checked like the others). -/
def extract (B : Base) (sums : List Sum) (u : Sum) : Option Fn := do
  let (ins, outs, s) ← whole (B.env sums u []) u B.fuel
  let (outs, b) ← toAtoms outs s.b
  let place := ins.zipIdx.foldr (fun x (t : Trie Slice) => match x.1 with | .n i => t.set i ⟨.n x.2, 0, 64⟩ | _ => t) .nil
  let h ← normAt false .nil 0 ⟨b.base, b.body, outs⟩ ins.length ((List.range b.base).map fun i => (place.get i).toList)
  pure h

def fillIn (B : Base) : Table → List Sum → List Job → Table
  | T, _, [] => T
  | T, sums, j :: r => fillIn B (bif (fnAt T j.sum.id).isSome then T else T.set j.sum.id (extract B sums j.sum)) (sums ++ [j.sum]) r

/-! ## Constant data -/

def initNums (ew : Nat) : List Init → Option (List Num)
  | [] => some []
  | .val n (.int x) :: r =>
    bif Nat.beq n ew && Nat.blt x (256 ^ ew) then (initNums ew r).map (⟨cst x, x, x⟩ :: ·) else none
  | _ => none

def globOf (d : Nat × List Init) : Option Obj := do
  let ew := min d.1 8
  guard (Nat.blt 0 d.1 && Nat.beq (d.1 % ew) 0)
  let l ← initNums ew d.2
  pure ⟨0, ew, ew * l.length, false, setCells .nil 0 1 l⟩

def globsOf : List (Nat × List Init) → Nat → Trie Obj
  | [], _ => .nil
  | d :: r, g =>
    match globOf d with
    | some o => (globsOf r (g + 1)).set g o
    | none => globsOf r (g + 1)

end NistP.Edge.Sym
