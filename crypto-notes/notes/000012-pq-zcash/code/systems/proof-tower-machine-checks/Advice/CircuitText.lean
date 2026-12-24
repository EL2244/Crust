import LedgerRules.ClosedConfiguration
/-! Untrusted helpers for the wallet circuits: a statement as a list of operations, the text that the circuit compiler reads, and the reader of its advice. -/
namespace Advice.CircuitText
open CompiledCircuits TowerField

/-- the entries of a tuple -/
partial def entries : Tm → Array Tm → Array Tm
  | .cons h t, a => entries t (a.push h)
  | _, a => a

structure Walk where
  ops : Array Op := #[]
  seen : Std.HashMap USize Nat := {}

unsafe def address (t : Tm) : USize := ptrAddrUnsafe t

/-- gives each subterm of t a register, arguments first; terms must be maximally shared -/
unsafe def visit (t : Tm) (w : Walk) : Walk := Id.run do
  let mut w := w
  let mut stack : Array (Tm × Bool) := #[(t, false)]
  while !stack.isEmpty do
    let (x, ready) := stack.back!
    stack := stack.pop
    if w.seen.contains (address x) then continue
    let args := match x with | .app _ a => entries a #[] | .out _ y => #[y] | _ => #[]
    if ready then
      let regs := args.toList.map fun y => w.seen[address y]!
      let op : Op := match x with | .app o _ => .app o regs | .out j _ => .out j regs.head! | _ => default
      let ⟨ops, seen⟩ := w
      let n := ops.size
      w := ⟨ops.push op, seen.insert (address x) n⟩
    else
      stack := stack.push (x, true)
      for y in args.reverse do stack := stack.push (y, false)
  return w

unsafe def toProgImpl (s : Stm) (first : List Tm) : Prog × List Nat :=
  let parts := (entries (ShareCommon.shareCommon' (tup [tup first, tup s.zs, tup s.pub, tup s.port])) #[]).map (entries · #[])
  let w := parts.foldl (fun w l => l.foldl (fun w t => visit t w) w) {}
  let regs := fun (i : Nat) => parts[i]!.toList.map fun t => w.seen[address t]!
  (⟨w.ops, regs 1, regs 2, (regs 3).map (·, 0)⟩, regs 0)

/-- the operations of s, with the terms of first visited before all others, and the registers of those terms; port columns are left 0 -/
@[implemented_by toProgImpl] def toProg (_s : Stm) (_first : List Tm) : Prog × List Nat := (⟨#[], [], [], []⟩, [])

def opText : Opc → String
  | .var i => s!"var {i}" | .bit i => s!"bit {i}" | .cst c => s!"cst {c.toNat}" | .xor => "xor" | .sc c => s!"sc {c.toNat}"
  | .dot => "dot" | .gate => "gate" | .not => "not" | .isz => "isz" | .tst j => s!"tst {j}"
  | .call n f h => s!"call {n} {f} {h.toNat}" | .node f => s!"node {f}" | .alu => "alu" | .ext n => s!"ext {n}" | .fdot => "fdot" | .bits => "bits"
  | .dig i => s!"dig {i}" | .bit1 i => s!"bit1 {i}" | .tri f => s!"tri {f}" | .band => "band"

def numbers (l : List Nat) : String := l.foldl (fun s n => s ++ " " ++ toString n) ""

/-- the variables that p reads -/
def variablesOf (p : Prog) : List Nat :=
  (p.ops.toList.flatMap fun | .app (.var i) _ => [i] | .app o _ => o.bv | _ => []).mergeSort.eraseReps

/-- One part of a circuit. words: every variable is one word of the table. dense: the witness lists variables 0, 1, .., else only those that are read.
    unit: for a variable of a repeated unit, the unit and the variable's name within it. fixed: ports with the columns that they must have. -/
structure Source where
  p : Prog
  names : List String := []
  words : Bool := false
  dense : Option Nat := none
  unit : Nat → Option (Nat × Nat) := fun _ => none
  fixed : List (Nat × Nat) := []
  /-- registers that start a repeated unit: register, unit, name -/
  seeds : List (Nat × Nat × Nat) := []

def Source.write (x : Source) (h : IO.FS.Handle) : IO Unit := do
  h.putStrLn s!"part {x.words.toNat} {x.dense.getD 0}"
  for (i, c) in x.fixed do h.putStrLn s!"fix {i} {c}"
  for i in variablesOf x.p do if let some (u, k) := x.unit i then h.putStrLn s!"unit {i} {u} {k}"
  for (r, u, k) in x.seeds do h.putStrLn s!"seed {r} {u} {k}"
  for o in x.p.ops do h.putStrLn (match o with | .app o a => opText o ++ " :" ++ numbers a | .out j r => s!"out {j} : {r}")
  for (r, n) in x.p.zs.zip (x.names ++ List.replicate x.p.zs.length "-") do h.putStrLn s!"zero {n} : {r}"
  h.putStrLn ("pub :" ++ numbers x.p.pub)
  h.putStrLn ("port :" ++ numbers (x.p.port.map (·.1)))

/-- The compiler's input. lanes: unit u is repeated in lane (place u).1 at position (place u).2, for u below n. -/
def writeText (file : String) (id words lgLanes : Nat) (n : Nat) (place : Nat → Nat × Nat) (parts : List Source) : IO Unit := do
  let h ← IO.FS.Handle.mk file .write
  h.putStrLn s!"circuit {id} {words} {lgLanes}"
  for u in [0:n] do h.putStrLn s!"place {u} {(place u).1} {(place u).2}"
  for x in parts do x.write h

/-! The advice file: 64-bit words. For each part: port columns; forms of variables; blocks and fresh forms of registers. A form is a length and (column, coefficient) pairs. -/
def word (b : ByteArray) (i : Nat) : UInt64 := (List.range 8).foldr (fun j a => a <<< 8 ||| (b.get! (8 * i + j)).toUInt64) 0
abbrev Rd := StateM Nat
def next (b : ByteArray) : Rd Nat := modifyGet fun i => ((word b i).toNat, i + 1)
def many (b : ByteArray) (x : Rd α) : Rd (Array α) := do let n ← next b; (Array.range n).mapM fun _ => x
def form (b : ByteArray) : Rd Kv := (·.toList) <$> many b do pure (← next b, .ofNat 64 (← next b))
def layout (b : ByteArray) (p : Prog) : Rd (Prog × Lay) := do
  let pc ← many b (next b)
  let vs := Std.HashMap.ofList (← many b do pure (← next b, ← form b)).toList
  let rs := Std.HashMap.ofList (← many b do pure (← next b, ← next b, ← many b (form b))).toList
  pure ({ p with port := (p.port.map (·.1)).zip pc.toList }, ⟨(vs.getD · []), fun r => (rs.getD r (0, #[])).1, fun r k => (rs.getD r (0, #[])).2.getD k []⟩)
/-- the programs with their port columns and layouts -/
def readAdvice (b : ByteArray) (ps : List Prog) : List (Prog × Lay) := ((ps.mapM (layout b)).run 0).1
end Advice.CircuitText
