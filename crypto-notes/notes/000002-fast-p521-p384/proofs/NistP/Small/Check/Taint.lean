import NistP.Edge.Core
/-! # Values that are known, the same in two runs, or secret (not trusted: Small/Step); from places on, parts of the statements -/
namespace NistP.Small.Taint
open NistP.Edge

inductive A (α : Type) where
  | known (a : α) | pub | sec
  deriving Inhabited

def A.open {α : Type} : A α → Bool | .sec => false | _ => true
def A.get {α : Type} : A α → Option α | .known a => some a | _ => none
def level {α : Type} (b : Bool) : A α := if b then .pub else .sec

def outlive (b : Nat) : A Val → A Val | .known v => .known (v.outlive b) | v => v
def nat (a : A Val) : Option Nat := a.get.bind Val.nat
def place (a : A Val) : Option Ptr := a.get.bind Val.place
/-- What an operation shows is not secret. -/
def hides (o : Op) (a b : A Val) : Bool := match o with
  | .div | .mod | .lt | .le | .gt | .ge | .eq | .ne => a.open && b.open
  | .shl | .shr => b.open
  | .ctz | .clz => a.open
  | _ => true
def binary (o : Op) (t : Ty) (a b : A Val) : Option (A Val) := match nat a, nat b with
  | some x, some y => (o.eval t x y).map fun r => .known (.int r)
  | _, _ => if hides o a b then some (level (a.open && b.open)) else none
def loaded (l : List (A Cell)) : Option (A Val) := match l.mapM A.get with
  | some k => (decode k).map .known
  | none => some (level (l.all A.open))
def stored (n : Nat) : A Val → Option (List (A Cell))
  | .known v => (encode n v).map (·.map .known)
  | v => some (.replicate n (level v.open))
def byte (v : A Val) : A Cell := match nat v with | some x => .known (.byte (UInt8.ofNat x)) | none => level v.open

def places (args : List Val) : List Ptr := args.filterMap Val.place
/-- The machine writes to its memory and its output. -/
def memory (args : List Val) : Option Ptr := args[1]?.bind Val.place
def output (args : List Val) : Option Ptr := args[5]?.bind Val.place
/-- An input of nIn bytes and an output of nOut bytes. -/
def arguments (P : Program) (nIn nOut : Nat) : List Val := [.ptr ⟨P.data.length, 0, nIn, 0⟩, .ptr ⟨P.data.length + 1, 0, nOut, 0⟩]
def zero : Option Ptr → Mem → Option Mem
  | none, m => some m
  | some p, m => if m.room { p with off := p.lo } (p.hi - p.lo) 1 then some (m.write { p with off := p.lo } (.replicate (p.hi - p.lo) (.byte 0))) else none
/-- A machine that writes zeros to its memory and its output; with it all points below p are on the curve. -/
def blank : Outside := fun _ args m => ((zero (memory args) m).bind (zero (output args))).map (.int 0, ·)
/-- The same, but that runs with an output fail. -/
def failing : Outside := fun f args m => (blank f args m).map fun r => (.int (output args).isSome.toNat, r.2)
/-- One that leaves the memory alone, and fails in runs without an output; with it the point (0, 0) is not on the curve. -/
def idle : Outside := fun _ args m => (zero (output args) m).map (.int (output args).isNone.toNat, ·)
/-- The functions outside of calls that are shown to end: there are none; they give one value and do nothing; blank, failing and idle. -/
inductive Far | none | says (v : Nat) | blank | failing | idle
def Far.answer : Far → Outside
  | .none => fun _ _ _ => Option.none
  | .says v => fun _ _ m => some (.int v, m)
  | .blank => Taint.blank | .failing => Taint.failing | .idle => Taint.idle
/-- A run that breaks a promise of the IR (Llvm.undefined) does not end. -/
def Far.outside (X : Far) : Outside := fun f args m => if f = "undefined" then Option.none else X.answer f args m

/-- Bytes that are zero but for stretches (first byte, number, value); the first that fits counts. -/
def painted (l : List (Nat × Nat × UInt8)) (o : Nat) : UInt8 := l.foldr (fun r b => if r.1 ≤ o ∧ o < r.1 + r.2.1 then r.2.2 else b) 0
def object (n : Nat) (w : Bool) (l : List (Nat × Nat × UInt8)) : Block := ⟨(Array.range n).map fun o => .byte (painted l o), w, 8, none⟩
/-- The constants, and then these objects. -/
def laidOut (P : Program) (own : List Block) : Mem := (P.data.map (fun d => (⟨(d.2.flatMap Init.cells).toArray, false, d.1, none⟩ : Block)) ++ own).toArray
/-- The call ends with this status, on an input of the bytes l and an output of zeros. -/
def Goes (P : Program) (f : String) (nIn nOut : Nat) (X : Far) (l : List (Nat × Nat × UInt8)) (status : Nat) : Prop :=
  ∃ m seen, Runs P X.outside f (arguments P nIn nOut) (laidOut P [object nIn true l, object nOut true []]) (.int status) m seen
/-- Zeros but for nine words of ones from word ones on, and the byte that calls a peer valid. -/
def input (valid : UInt8) (ones : Option Nat) : List (Nat × Nat × UInt8) := ones.toList.map (fun w => (8 * w, 72, 255)) ++ [(8 * 63, 1, valid)]
/-- Function a has a call that succeeds and one for each way to fail: the run on secrets refuses; the point is not on the curve, or the peer not valid; x or y is not below p. -/
def ways (a : Nat) : List (Far × List (Nat × Nat × UInt8) × Nat) :=
  let x := if a = 1 then 27 else 0
  [(.blank, input 1 none, 0)] ++ (if a = 7 then [] else [(.failing, input 1 none, 1)]) ++ (if [1, 5, 7].contains a then [(.idle, input 0 none, 1)] else []) ++
    if [1, 7].contains a then [(.blank, input 1 (some x), 1), (.blank, input 1 (some (x + 9)), 1)] else []

/-- Shows n words from p on, as operands of divisions. -/
def showWords : Func :=
  let t : Ty := ⟨64, false, true⟩
  ⟨2, 3, .seq (.set 2 (.num 0)) (.loop (.seq (.ite (.bin .lt t (.get 2) (.get 1)) .unset .brk) (.bin .div t (.load 8 (.step 8 t (.get 0) (.get 2))) (.num 3))) (.set 2 (.bin .add t (.get 2) (.num 1))))⟩

end NistP.Small.Taint
