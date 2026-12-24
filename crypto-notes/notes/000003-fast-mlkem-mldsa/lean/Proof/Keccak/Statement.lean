import Proof.Routine.Statement
import Spec.Real
import Proof.Twin.Fips202
/-!
# The contracts of the multi-state Keccak routines (c/machine.h)

Inputs and results are lists of words, buffer after buffer in the order of the arguments.
-/
namespace PQ.Keccak
open Isa PQ.Spec PQ.Spec.Keccak
open Isa.Core (Program)
variable [Perm]

/-- A pool of states has size words; word i of slot j is at position `place i j`. -/
structure Pool where
  a64 : Bool
  size : Nat
  place : Nat → Nat → Nat

def sideBySide (w : Nat) : Pool := ⟨false, 25 * w, fun i j => i * w + j⟩
/-- Four slots and room for a copy of one. -/
def withSpare : Pool := { sideBySide 4 with size := 125 }
def lone (a64 : Bool) : Pool := ⟨a64, 25, fun i _ => i⟩
def neon : Pool := ⟨true, 102, fun i j => if j = 0 then i else if j = 3 then 26 + i else 52 + 2 * i + (j - 1)⟩
def sha3 : Pool := ⟨true, 76, fun i j => if j = 0 then i else 26 + 2 * i + (j - 1)⟩
def apple : Pool := ⟨true, 76, fun i j => if j = 2 then i else 26 + 2 * i + j⟩

def stride : Nat := 896

def section_ (x : List W) (start n : Nat) : List W := (List.range n).map fun i => x.getD (start + i) 0

def Pool.state (q : Pool) (x : List W) (j : Nat) : State := (List.range 25).map fun i => x.getD (q.place i j) 0

/-- The slot and the word at place p, among the first n slots. -/
def Pool.find (q : Pool) (n p : Nat) : Option (Nat × Nat) :=
  ((List.range n).flatMap fun j => (List.range 25).map (j, ·)).find? fun e => q.place e.2 e.1 == p

def Pool.places (q : Pool) (j : Nat) : List Nat := (List.range 25).map (q.place · j)

def Pool.without (q : Pool) (lost : List Nat) : List Nat := (List.range q.size).filter (!lost.contains ·)

def xorIn (a : State) (w : List W) : State := (List.range 25).map fun k => a.getD k 0 ^^^ w.getD k 0

/-- Slot j after b blocks; slots 0 and 1 take blocks of r words from the inputs after the pool, count for each. -/
def Pool.after (q : Pool) (r count : Nat) (x : List W) (j : Nat) : Nat → State
  | 0 => q.state x j
  | b + 1 => permute (xorIn (q.after r count x j b) (if j < 2 then section_ x (q.size + r * (count * j + b)) r else []))

/-- The words at the given positions when the first n slots have absorbed count blocks. -/
def Pool.final (q : Pool) (r n count : Nat) (x : List W) (places : List Nat) : List W :=
  places.map fun p => match q.find n p with
    | some (j, i) => (q.after r count x j count).getD i 0
    | none => x.getD p 0

/-- The bytes of the words at these positions; adjacent spans are joined. -/
def cells : List Nat → List Span
  | [] => []
  | p :: r => match cells r with
    | s :: t => if s.1 = 8 * p + 8 then (8 * p, s.2) :: t else (8 * p, 8 * p + 8) :: s :: t
    | [] => [(8 * p, 8 * p + 8)]

/-- The pool; the words at the positions lost may be overwritten. -/
def Pool.param (q : Pool) (lost : List Nat) : Param := .buffer (8 * q.size) 64 [(0, 8 * q.size)] (cells (q.without lost)) (cells lost) false

def outputs (n len : Nat) : Param :=
  .buffer (stride * (n - 1) + len) 1 [] ((List.range n).map fun j => (stride * j, stride * j + len)) [] false

def runSig (q : Pool) (stack n : Nat) (lost : List Nat) (count step : Nat) : Sig where
  a64 := q.a64
  stack := stack
  params := [q.param lost, outputs n (step * (count - 1) + 168),
    .input (136 * count), if n = 1 then .unused else .input (136 * count), .const count, .const step]

def runResult (q : Pool) (n : Nat) (lost : List Nat) (count step : Nat) (x : List W) : List W :=
  q.final 17 n count x (q.without lost) ++
  (List.range n).flatMap fun j => (List.range ((step * (count - 1) + 168) / 8)).map fun w =>
    let b := min (8 * w / step) (count - 1)
    (q.after 17 count x j (b + 1)).getD (w - b * (step / 8)) 0

def Runs (p : Program) (name : String) (q : Pool) (stack n : Nat) (lost : List Nat) : Prop :=
  ∀ count ∈ [1, 2, 3, 4, 5], ∀ step ∈ [136, 168],
    Routine p name (runSig q stack n lost count step) (fun _ => True) fun x y => y = runResult q n lost count step x

/-- Bits 8 and 9 of the count say that inputs need not be added. -/
def skipSig (q : Pool) (stack n flags count step : Nat) : Sig :=
  { runSig q stack n [] count step with params := (runSig q stack n [] count step).params.set 4 (.const (count + 256 * flags)) }

def Zeros (q : Pool) (count : Nat) (x : List W) (j : Nat) : Prop := ∀ i, i < 17 * count → x.getD (q.size + 17 * count * j + i) 0 = 0

/-- With these flags the result is that of Runs, if the inputs in skipped are zero. -/
def Skips (p : Program) (name : String) (q : Pool) (stack n flags : Nat) (skipped : List Nat) : Prop :=
  ∀ count ∈ [1, 2, 3, 4, 5], ∀ step ∈ [136, 168],
    Routine p name (skipSig q stack n flags count step) (fun x => ∀ j ∈ skipped, Zeros q count x j)
      fun x y => y = runResult q n [] count step x

def counts : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def chainSig (q : Pool) (stack n : Nat) (lost : List Nat) (count : Nat) : Sig where
  a64 := q.a64
  stack := stack
  params := [q.param lost, outputs n 64] ++
    List.replicate n (.input (136 * count)) ++ [.const count]

def chainResult (q : Pool) (n : Nat) (lost : List Nat) (count : Nat) (x : List W) : List W :=
  q.final 17 n count x (q.without lost) ++
  (List.range n).flatMap fun j => (List.range 8).map fun w => (q.after 17 count x j count).getD w 0

def Chains (p : Program) (name : String) (q : Pool) (stack n : Nat) (lost : List Nat) : Prop :=
  ∀ count ∈ counts, Routine p name (chainSig q stack n lost count) (fun _ => True) fun x y => y = chainResult q n lost count x

def oneSig (a64 : Bool) (stack r count : Nat) : Sig :=
  { a64, stack, params := [.both 200, .input (8 * r * count), .const count] }

def oneResult (a64 : Bool) (r count : Nat) (x : List W) : List W := (lone a64).final r 1 count x (List.range 25)

/-- A single state absorbs count blocks of r words. -/
def Absorbs (p : Program) (name : String) (a64 : Bool) (stack r : Nat) : Prop :=
  ∀ count ∈ counts, Routine p name (oneSig a64 stack r count) (fun _ => True) fun x y => y = oneResult a64 r count x

def seedSig (w a : Nat) : Sig :=
  { a64 := false, params := [.both (200 * w) 64, .word true, .input (8 * a), .input (8 * w) (8 * w)] }

/-- Word i of slot j after a restart: a words of seed, the slot's word of tail, and the last bit of a block of rate bytes. -/
def seeded (w a rate : Nat) (x : List W) (i j : Nat) : W :=
  (if i < a then x.getD (25 * w + 1 + i) 0 else if i = a then x.getD (25 * w + 1 + a + j) 0 else 0) ^^^
    if 8 * i + 8 = rate then 0x8000000000000000 else 0

def seedResult (w a rate mask : Nat) (x : List W) : List W :=
  (List.range (25 * w)).map fun p => if mask.testBit (p % w) then seeded w a rate x (p / w) (p % w) else x.getD p 0

/-- The mask is in byte 0 of the argument, and again in the byte that names the rate (0: no last bit). -/
def maskWord (rate mask : Nat) : W :=
  BitVec.ofNat 64 (mask * if rate = 72 then 0x101 else if rate = 136 then 0x10001 else if rate = 168 then 0x1000001 else 1)

def Seeds (p : Program) (name : String) (w a : Nat) : Prop :=
  Routine p name (seedSig w a) (fun _ => True) fun x y =>
    ∀ rate ∈ [0, 72, 136, 168], ∀ mask, mask < 2 ^ w → x.getD (25 * w) 0 = maskWord rate mask → y = seedResult w a rate mask x

end PQ.Keccak
